module
public import StrongCoupling.Spatial.Analysis.L2Quotient

/-! Congruence for the existing bounded multiplier, independent of its chosen
bound and measurability proofs. -/
@[expose] public section
noncomputable section
open MeasureTheory
namespace Spatial.Analysis
variable {K X E : Type*} [RCLike K] [MeasurableSpace X]
  [MeasurableSpace K] [BorelSpace K] [NormedAddCommGroup E] [NormedSpace K E]
  {μ : Measure X}

/-- Almost-equal bounded coefficients give the identical represented operator. -/
theorem boundedMultiplier_congr {a b : X → K} (ha : Measurable a) (hb : Measurable b)
    {C D : ℝ} (hC : ∀ᵐ x ∂μ, ‖a x‖ ≤ C) (hD : ∀ᵐ x ∂μ, ‖b x‖ ≤ D)
    (hab : a =ᵐ[μ] b) :
    boundedMultiplier (E := E) a ha hC = boundedMultiplier (E := E) b hb hD := by
  apply ContinuousLinearMap.ext
  intro u
  apply Lp.ext
  filter_upwards [boundedMultiplier_ae a ha hC u, boundedMultiplier_ae b hb hD u, hab]
    with x hau hbu hx
  rw [← hau, ← hbu, hx]

end Spatial.Analysis
