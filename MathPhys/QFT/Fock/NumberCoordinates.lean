module

public import MathPhys.QFT.Fock.NumberEnergy
public import MathPhys.QFT.Fock.ExponentialCore
public import MathPhys.QFT.Fock.EnergyField
public import MathPhys.QFT.Fock.Field

/-!
# Number-root coordinates and their exponential core

The shifted square-root action is the inverse of the number-form
embedding. Its normalized number-root action is bounded. Weighted
exponential coordinates span a dense subspace whose physical vectors
belong even to the number operator domain.
-/

@[expose] public section

noncomputable section

open scoped Topology

namespace Fock

def numberRootCoordinates (u : NumberRoot) : Space :=
  shiftedNumberPower (1 / 2) (shiftedRootInput u)

theorem numberEmbedding_coordinates (u : NumberRoot) :
    numberEmbedding (numberRootCoordinates u) = (u : Space) := by
  apply lp.ext
  funext n
  rw [numberEmbedding_apply]
  change (((numberWeight n)⁻¹ : ℝ) : ℂ) • (shiftedNumberPower (1 / 2) (shiftedRootInput u) n) = _
  rw [shiftedRoot_apply]
  simp only [Nat.cast_add, Nat.cast_one, shiftedRootInput_coe]
  change (((numberWeight n)⁻¹ : ℝ) : ℂ) • ((numberWeight n : ℂ) • (u : Space) n) = _
  rw [smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ (numberWeight_pos n).ne',
    Complex.ofReal_one, one_smul]

theorem numberInput_coordinates (u : NumberRoot) : numberInput (numberRootCoordinates u) = u :=
  Subtype.ext (numberEmbedding_coordinates u)

theorem numberRootMap_bound (u : Space) : ‖numberPower (1 / 2) (numberInput u)‖ ≤ ‖u‖ := by
  have h := numberRoot_norm_le_shifted (numberInput u)
  rwa [numberInput_shifted] at h

def numberRootMap : Space →L[ℂ] Space :=
  ((numberPower (1 / 2)).toFun.comp numberInput).mkContinuous 1 (fun u => by
    change ‖numberPower (1 / 2) (numberInput u)‖ ≤ 1 * ‖u‖
    simpa only [one_mul] using numberRootMap_bound u)

@[simp] theorem numberRootMap_apply (u : Space) :
    numberRootMap u = numberPower (1 / 2) (numberInput u) := rfl

theorem numberRootMap_coordinates (u : NumberRoot) :
    numberRootMap (numberRootCoordinates u) = numberPower (1 / 2) u := by
  rw [numberRootMap_apply, numberInput_coordinates]

theorem numberEmbedding_weightedExponential (g : OneParticleSpace) :
    numberEmbedding (weightedExponential (1 / 2) (by norm_num) g) = exponential g := by
  apply lp.ext
  funext n
  rw [numberEmbedding_apply, weightedExponential_apply, ← Real.sqrt_eq_rpow]
  change (((numberWeight n)⁻¹ : ℝ) : ℂ) • ((numberWeight n : ℂ) • exponentialSector g n) = _
  rw [smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ (numberWeight_pos n).ne',
    Complex.ofReal_one, one_smul, exponential_apply]

def numberRootCore : Submodule ℂ Space := Submodule.span ℂ (Set.range
  (fun g : (⊤ : Submodule ℂ OneParticleSpace) => weightedExponential (1 / 2) (by norm_num) g))

theorem numberRootCore_dense : Dense (numberRootCore : Set Space) :=
  weightedExponential_span_dense (1 / 2) (by norm_num) ⊤ (by simp)

theorem numberRootCore_subtype_dense : DenseRange numberRootCore.subtype := by
  change Dense (Set.range (Subtype.val : numberRootCore → Space))
  rw [Subtype.range_coe_subtype]
  exact numberRootCore_dense

theorem numberRootCore_mem_number (u : numberRootCore) : numberEmbedding (u : Space) ∈ number.domain := by
  have hle : numberRootCore ≤ number.domain.comap numberEmbedding.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro u ⟨g, rfl⟩
    change numberEmbedding (weightedExponential (1 / 2) (by norm_num) g) ∈ number.domain
    rw [numberEmbedding_weightedExponential]
    exact exponential_mem_number g
  exact hle u.property

end Fock
