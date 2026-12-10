import Lean

/-!
# Exhaustive axiom audit

Run with `lake env lean --run verification/Axioms.lean` from the project root.
An optional output path receives a machine-readable report on success.
The release check in `scripts/check.sh` builds all current sources first,
running this program alone audits the existing compiled objects.
Every source module in `MathPhys`, `Froehlich`, `StrongCoupling`, and `ExcitationLowerBound` is imported with its private
data. Declaration ownership comes from Lean's environment, so declarations in
other namespaces, private helpers, and generated kernel declarations are all
checked. Only `propext`, `Classical.choice`, and `Quot.sound` are permitted.
The audit also checks the ownership, vocabulary and proof dependencies of
both zero-momentum bounds.

This verification program runs separately from the mathematics.
It fails if a source module cannot be imported, a declaration is unavailable,
the library is empty, or any declaration uses an unapproved axiom. An unused
axiom or unfinished private proof is therefore rejected as well.
-/

open Lean System

namespace AxiomAudit

private def allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]

private def bounds : Array Name :=
  #[`ExcitationLowerBound.excitation_lower_bound,
    `ExcitationLowerBound.library_excitation_lower_bound]

private def requiredProofs : Array Name :=
  #[`StrongCoupling.Bogoliubov.quadratic_variational_identity,
    `StrongCoupling.Localization.number_cutoff,
    `Spatial.Analysis.finite_measure_orbit_detection,
    `Spatial.Analysis.fixedTubeCutoff,
    `Spatial.Analysis.sharpLiftedTrialHomogeneity]

/-- Discover all source modules, including modules omitted from an umbrella. -/
private partial def collectModules (path : FilePath) (modulePrefix : Name) : IO (Array Name) := do
  let mut modules := #[]
  for entry in ← path.readDir do
    if ← entry.path.isDir then
      modules := modules ++ (← collectModules entry.path (modulePrefix.str entry.fileName))
    else if entry.path.extension == some "lean" then
      let some stem := entry.path.fileStem
        | throw <| IO.userError s!"Cannot determine module name for {entry.path}"
      modules := modules.push (modulePrefix.str stem)
  return modules

private def sourceModules : IO (Array Name) := do
  let mut modules := #[]
  for root in #[`MathPhys, `Froehlich, `StrongCoupling, `ExcitationLowerBound] do
    let path := FilePath.mk root.toString
    unless ← path.isDir do
      throw <| IO.userError s!"Missing library source directory: {path}"
    unless ← (path.withExtension "lean").pathExists do
      throw <| IO.userError s!"Missing library root module: {root}"
    modules := modules.push root ++ (← collectModules path root)
  return modules.qsort Name.lt

/-- Follow both types and proof terms through the local mathematical libraries. -/
private def checkBound (modules : Std.HashSet Name) (target : Name) : CoreM Unit := do
  let env ← getEnv
  let owner (n : Name) :=
    (env.getModuleIdxFor? n).bind (fun i => env.header.moduleNames[i.toNat]?)
  unless owner target == some `ExcitationLowerBound.Main do
    throwError "Expected theorem in ExcitationLowerBound.Main: {target}"
  let some (.thmInfo thm) := env.checked.get.find? target
    | throwError "Missing theorem: {target}"
  for dep in thm.type.getUsedConstants do
    let some m := owner dep
      | throwError "Missing declaration owner for {dep}"
    if (`StrongCoupling.Spatial).isPrefixOf m || (`ExcitationLowerBound).isPrefixOf m then
      throwError "The public statement of {target} refers to {dep} from {m}"
  let mut pending := [target]
  let mut seen : NameSet := {}
  while let name :: rest := pending do
    pending := rest
    if seen.contains name then continue
    seen := seen.insert name
    let some m := owner name
      | continue
    unless modules.contains m do continue
    let some info := env.checked.get.find? name
      | throwError "Missing dependency {name} from {m}"
    for dep in info.getUsedConstantsAsSet do
      unless seen.contains dep do pending := dep :: pending
  for n in requiredProofs do
    unless seen.contains n do throwError "{target} omits expected proof dependency {n}"
  IO.println s!"Verified production proof dependencies of {target}."

/-- Check every kernel declaration belonging to one of the source modules. -/
private def check (modules : Array Name) : CoreM Nat := do
  let env ← getEnv
  for moduleName in modules do
    unless env.header.moduleNames.contains moduleName do
      throwError "Source module was not imported: {moduleName}"
  let moduleSet := Std.HashSet.ofArray modules
  for m in env.header.moduleNames do
    if (`verification).isPrefixOf m then
      throwError "Production libraries import verification module {m}"
    if #[`Froehlich, `MathPhys, `StrongCoupling, `ExcitationLowerBound].any (·.isPrefixOf m) &&
        !moduleSet.contains m then
      throwError "Production libraries import untracked mathematical module {m}"
  for target in bounds do checkBound moduleSet target
  let count ← env.constants.foldM (init := 0) fun count name _ => do
    let some owner := env.getModuleIdxFor? name
      | throwError "Imported declaration has no recorded module: {name}"
    let some moduleName := env.header.moduleNames[owner.toNat]?
      | throwError "Module data is unavailable for declaration: {name}"
    unless moduleSet.contains moduleName do
      return count
    let some info := env.checked.get.find? name
      | throwError "Kernel declaration is unavailable: {name} in {moduleName}"
    if info matches .axiomInfo _ then
      throwError "Library introduces an axiom: {name} in {moduleName}"
    if info.isUnsafe then
      throwError "Unsafe library declaration: {name} in {moduleName}"
    let axioms ← collectAxioms name
    let unexpected := axioms.filter fun ax => !allowed.contains ax
    unless unexpected.isEmpty do
      throwError "Unexpected axioms for {name} in {moduleName}: {unexpected}"
    return count + 1
  if count == 0 then
    throwError "No library declarations were audited"
  return count

/-- Loading Lean's environment extensions executes trusted compiler initializers.
This IO entry point is not imported by the mathematical libraries. -/
unsafe def run (output : Option FilePath) : IO Unit := do
  let modules ← sourceModules
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let imports := modules.map fun n => ({ module := n, importAll := true } : Import)
  let env ← importModules imports {} (loadExts := true) (level := .private)
  let context : Core.Context := {
    fileName := "verification/Axioms.lean"
    fileMap := FileMap.ofString ""
    options := ({} : Options).set `maxRecDepth (10000 : Nat) }
  let count ← (check modules).toIO' context { env }
  if let some path := output then
    IO.FS.writeFile path <| (Json.mkObj [
      ("status", toJson ("passed" : String)),
      ("declarations", toJson count),
      ("main_theorems", toJson (bounds.map Name.toString)),
      ("required_proof_dependencies", toJson (requiredProofs.map Name.toString)),
      ("source_modules", toJson modules.size),
      ("modules", toJson (modules.map Name.toString)),
      ("allowed_axioms", toJson (allowed.map Name.toString))]).pretty ++ "\n"
  IO.println s!"Axiom audit passed: {count} declarations in {modules.size} source modules."
  IO.println "Allowed axioms: propext, Classical.choice, Quot.sound."

end AxiomAudit

unsafe def main (args : List String) : IO UInt32 := do
  try
    let output ← match args with
      | [] => pure none
      | [path] => pure (some (System.FilePath.mk path))
      | _ => throw <| IO.userError "Usage: Axioms.lean [report.json]"
    AxiomAudit.run output
    return 0
  catch error =>
    IO.eprintln s!"Axiom audit failed: {error}"
    return 1
