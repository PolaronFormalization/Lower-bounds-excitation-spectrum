module

public import MathPhys.QFT.Fock.Permutation
public import Mathlib.Topology.Algebra.Module.ClosedSubmodule
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Symmetric particle sectors

The bosonic `n`-particle sector consists of functions fixed by every
coordinate permutation. It is a closed subspace of the ambient L² sector.
The zero-particle sector is the scalar field `ℂ` itself.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace Fock

/-- The submodule of permutation-invariant square-integrable functions. -/
def symmetricSubmodule (n : ℕ) : Submodule ℂ (AmbientSector n) where
  carrier := {u | ∀ τ : Equiv.Perm (Fin n), permutation n τ u = u}
  zero_mem' := by intro τ; exact map_zero _
  add_mem' := by
    intro u v hu hv τ
    rw [map_add, hu τ, hv τ]
  smul_mem' := by
    intro c u hu τ
    rw [map_smul, hu τ]

/-- The closed symmetric subspace of the ambient sector. -/
def symmetricSector (n : ℕ) : ClosedSubmodule ℂ (AmbientSector n) where
  toSubmodule := symmetricSubmodule n
  isClosed' := by
    have h : (symmetricSubmodule n : Set (AmbientSector n)) =
        ⋂ τ : Equiv.Perm (Fin n), {u | permutation n τ u = u} := by
      ext u
      simp only [SetLike.mem_coe, Set.mem_iInter, Set.mem_ofPred_eq]
      rfl
    change IsClosed (symmetricSubmodule n : Set (AmbientSector n))
    rw [h]
    exact isClosed_iInter (fun τ => isClosed_eq (permutation n τ).continuous continuous_id)

/-- Symmetry expressed as almost-everywhere coordinate invariance. -/
theorem symmetricSector_mem_iff (n : ℕ) (u : AmbientSector n) :
    u ∈ symmetricSector n ↔ ∀ τ : Equiv.Perm (Fin n),
      (fun k => u (fun i => k (τ i))) =ᵐ[sectorMeasure n] u := by
  change (∀ τ, permutation n τ u = u) ↔ _
  apply forall_congr'
  intro τ
  simpa only [permute_eq] using permutation_fixed_iff n τ u

/-- The bosonic sectors, with a scalar zero-particle sector. -/
def Sector : ℕ → Type
  | 0 => ℂ
  | n + 1 => symmetricSector (n + 1)

instance (n : ℕ) : NormedAddCommGroup (Sector n) := by
  cases n with
  | zero => exact inferInstanceAs (NormedAddCommGroup ℂ)
  | succ n => exact inferInstanceAs (NormedAddCommGroup (symmetricSector (n + 1)))

instance sectorInnerProductSpace (n : ℕ) : InnerProductSpace ℂ (Sector n) := by
  cases n with
  | zero => exact inferInstanceAs (InnerProductSpace ℂ ℂ)
  | succ n => exact inferInstanceAs (InnerProductSpace ℂ (symmetricSector (n + 1)))

instance (n : ℕ) : NormedSpace ℂ (Sector n) := (sectorInnerProductSpace n).toNormedSpace

instance (n : ℕ) : CompleteSpace (Sector n) := by
  cases n with
  | zero => exact inferInstanceAs (CompleteSpace ℂ)
  | succ n => exact inferInstanceAs (CompleteSpace (symmetricSector (n + 1)))

end Fock
