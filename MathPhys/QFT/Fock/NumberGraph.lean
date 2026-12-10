module

public import MathPhys.QFT.Fock.NumberEnergy
public import MathPhys.QFT.Fock.NumberDomains
public import MathPhys.QFT.Fock.EnergyField
public import MathPhys.QFT.Fock.Field
public import MathPhys.Analysis.Operators.DiagonalGraph

/-!
# Complete coordinates for the number operator domain

The reciprocal `(N+1)⁻¹` maps Fock coordinates onto the exact maximal
domain of `N`. In these complete coordinates both the number action and
the ordinary fields are bounded. These maps support closed-graph
arguments without giving the inherited domain subtype a false graph norm.
-/

@[expose] public section

noncomputable section

namespace Fock

def numberGraphEmbedding : Space →L[ℂ] Space :=
  lp.reciprocalDiagonal Sector (fun n => (n : ℝ) + 1)
    (fun n => by linarith [Nat.cast_nonneg (α := ℝ) n])

@[simp] theorem numberGraphEmbedding_apply (u : Space) (n : ℕ) :
    numberGraphEmbedding u n = (((((n : ℝ) + 1)⁻¹) : ℝ) : ℂ) • u n := rfl

theorem numberEmbedding_square (u : Space) :
    numberEmbedding (numberEmbedding u) = numberGraphEmbedding u := by
  apply lp.ext
  funext n
  rw [numberEmbedding_apply, numberEmbedding_apply, numberGraphEmbedding_apply, smul_smul,
    ← Complex.ofReal_mul, ← pow_two, inv_pow, numberWeight_sq]

def numberGraphRoot : Space →ₗ[ℂ] NumberRoot := numberInput.comp numberEmbedding.toLinearMap

@[simp] theorem numberGraphRoot_coe (u : Space) : (numberGraphRoot u : Space) = numberGraphEmbedding u :=
  numberEmbedding_square u

def numberGraphAction : Space →L[ℂ] Space := ContinuousLinearMap.id ℂ Space - numberGraphEmbedding

theorem numberGraph_mem (u : Space) :
    (numberGraphEmbedding u, numberGraphAction u) ∈ number.graph := by
  change (numberGraphEmbedding u, numberGraphAction u) ∈ (lp.diagonal Sector (fun n => (n : ℝ))).graph
  rw [lp.diagonal_graph_iff]
  intro n
  change u n - numberGraphEmbedding u n = (n : ℂ) • numberGraphEmbedding u n
  rw [numberGraphEmbedding_apply]
  have hn : (1 : ℂ) - (((((n : ℝ) + 1)⁻¹) : ℝ) : ℂ) =
      (n : ℂ) * (((((n : ℝ) + 1)⁻¹) : ℝ) : ℂ) := by
    push_cast
    field_simp [show (n : ℂ) + 1 ≠ 0 by exact_mod_cast (by positivity : (n : ℝ) + 1 ≠ 0)]
    ring
  calc
    _ = ((1 : ℂ) - (((((n : ℝ) + 1)⁻¹) : ℝ) : ℂ)) • u n := by rw [sub_smul, one_smul]
    _ = _ := by rw [hn, mul_smul]

def numberGraphInput : Space →ₗ[ℂ] number.domain :=
  numberGraphEmbedding.toLinearMap.codRestrict _ (fun u => by
    change numberGraphEmbedding u ∈ number.domain
    obtain ⟨v, hv, _⟩ := number.mem_graph_iff.mp (numberGraph_mem u)
    change (v : Space) = numberGraphEmbedding u at hv
    rw [← hv]
    exact v.property)

@[simp] theorem numberGraphInput_coe (u : Space) : (numberGraphInput u : Space) = numberGraphEmbedding u := rfl

theorem numberGraphInput_action (u : Space) : number (numberGraphInput u) = numberGraphAction u :=
  number.mem_graph_snd_inj (number.mem_graph (numberGraphInput u)) (numberGraph_mem u) rfl

/-- The inverse graph coordinates are the actual shifted number action. -/
def numberGraphCoordinates (u : number.domain) : Space :=
  shiftedNumberPower 1 ⟨u, by
    apply numberPower_domain_le_shifted 1 zero_le_one
    simpa only [numberPower_one] using u.property⟩

@[simp] theorem numberGraphCoordinates_apply (u : number.domain) (n : ℕ) :
    numberGraphCoordinates u n = (((n : ℝ) + 1 : ℝ) : ℂ) • (u : Space) n := by
  change shiftedNumberPower 1 _ n = _
  rw [shiftedNumberPower_apply, Real.rpow_one]

theorem numberGraphCoordinates_norm_sq (u : number.domain) (n : ℕ) :
    ‖numberGraphCoordinates u n‖ ^ 2 = ((n : ℝ) + 1) ^ 2 * ‖(u : Space) n‖ ^ 2 := by
  rw [numberGraphCoordinates_apply, norm_smul, mul_pow, Complex.norm_real,
    Real.norm_of_nonneg (by positivity : 0 ≤ (n : ℝ) + 1)]

theorem numberGraphEmbedding_coordinates (u : number.domain) :
    numberGraphEmbedding (numberGraphCoordinates u) = (u : Space) := by
  apply lp.ext
  funext n
  rw [numberGraphEmbedding_apply]
  change (((((n : ℝ) + 1)⁻¹) : ℝ) : ℂ) • (shiftedNumberPower 1 _ n) = (u : Space) n
  rw [shiftedNumberPower_apply, Real.rpow_one, smul_smul, ← Complex.ofReal_mul,
    inv_mul_cancel₀ (by positivity : (n : ℝ) + 1 ≠ 0), Complex.ofReal_one, one_smul]

theorem numberGraphInput_coordinates (u : number.domain) :
    numberGraphInput (numberGraphCoordinates u) = u :=
  Subtype.ext (numberGraphEmbedding_coordinates u)

theorem numberGraphAction_coordinates (u : number.domain) :
    numberGraphAction (numberGraphCoordinates u) = number u := by
  rw [← numberGraphInput_action, numberGraphInput_coordinates]

/-- The same maximal number-domain vector in its number-root domain. -/
def numberRootInput (u : number.domain) : NumberRoot := numberGraphRoot (numberGraphCoordinates u)

@[simp] theorem numberRootInput_coe (u : number.domain) : (numberRootInput u : Space) = u :=
  (numberGraphRoot_coe _).trans (numberGraphEmbedding_coordinates u)

theorem number_domain_le_root : number.domain ≤ (numberPower (1 / 2)).domain := by
  intro u hu
  have h := (numberRootInput ⟨u, hu⟩).property
  rwa [numberRootInput_coe] at h

def numberRootInclusion : number.domain →ₗ[ℂ] NumberRoot := Submodule.inclusion number_domain_le_root

@[simp] theorem numberRootInclusion_apply (u : number.domain) : numberRootInclusion u = numberRootInput u :=
  Subtype.ext (numberRootInput_coe u).symm

def numberGraphField (f : OneParticleSpace) : Space →L[ℂ] Space :=
  (numberEnergy.creationMap f + numberEnergy.annihilationMap f).comp numberEmbedding

theorem numberGraphField_apply (f : OneParticleSpace) (u : Space) :
    numberGraphField f u = field f (numberGraphRoot u) := rfl

end Fock
