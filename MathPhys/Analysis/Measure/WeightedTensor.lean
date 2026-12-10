module

public import MathPhys.Analysis.Measure.Tensor
public import MathPhys.Analysis.Measure.Multiplier

/-!
# A weighted tensor estimate

A bounded measurable product multiplier applied to `f ⊗ u` is controlled
by the uniform integral of its squared coefficient against `|f|²` in the
first variable. Fubini gives the estimate on actual L² classes, with no
choice of pointwise representative in the conclusion.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter

namespace MathPhys.L2

variable {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {μ : Measure X} {ν : Measure Y} [SigmaFinite μ] [SigmaFinite ν]

/-- Uniform first-variable integral bounds control a weighted simple tensor. -/
theorem weightedTensor_norm_sq_le (m : X × Y → ℂ) (hm : Measurable m)
    {M C : ℝ} (hM : ∀ p, ‖m p‖ ≤ M) (f : Lp ℂ 2 μ) (u : Lp E 2 ν)
    (hC : ∀ y, (∫ x, ‖m (x, y)‖ ^ 2 * ‖f x‖ ^ 2 ∂μ) ≤ C) :
    ‖boundedMultiplier m hm (Eventually.of_forall hM) (tensor f u)‖ ^ 2 ≤ C * ‖u‖ ^ 2 := by
  let w := boundedMultiplier m hm (Eventually.of_forall hM) (tensor f u)
  let g : X × Y → ℝ := fun p => ‖m p‖ ^ 2 * ‖f p.1‖ ^ 2 * ‖u p.2‖ ^ 2
  have he : (fun p => ‖w p‖ ^ 2) =ᵐ[μ.prod ν] g := by
    filter_upwards [boundedMultiplier_ae m hm (Eventually.of_forall hM) (tensor f u),
      tensor_ae f u] with p hw ht
    rw [← hw, ht, norm_smul, norm_smul, mul_pow, mul_pow]
    dsimp only [g]
    ring
  have hg : Integrable g (μ.prod ν) :=
    ((Lp.memLp w).integrable_norm_pow (p := 2) (by norm_num)).congr he
  have hi : Integrable (fun y => (∫ x, ‖m (x, y)‖ ^ 2 * ‖f x‖ ^ 2 ∂μ) * ‖u y‖ ^ 2) ν := by
    simpa only [g, integral_mul_const] using hg.integral_prod_right
  calc
    ‖w‖ ^ 2 = ∫ p, g p ∂μ.prod ν := (norm_sq (𝕜 := ℂ) w).trans (integral_congr_ae he)
    _ = ∫ y, (∫ x, ‖m (x, y)‖ ^ 2 * ‖f x‖ ^ 2 ∂μ) * ‖u y‖ ^ 2 ∂ν := by
      rw [integral_prod_symm g hg]
      simp only [g, integral_mul_const]
    _ ≤ ∫ y, C * ‖u y‖ ^ 2 ∂ν := integral_mono hi
      (((Lp.memLp u).integrable_norm_pow (p := 2) (by norm_num)).const_mul C)
      (fun y => mul_le_mul_of_nonneg_right (hC y) (sq_nonneg _))
    _ = C * ‖u‖ ^ 2 := by rw [integral_const_mul, ← norm_sq (𝕜 := ℂ)]

end MathPhys.L2
