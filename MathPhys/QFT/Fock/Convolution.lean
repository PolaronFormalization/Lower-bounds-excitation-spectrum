module

public import MathPhys.QFT.Fock.ConvolutionSector

/-!
# The convolution quantity in the annihilation estimate

The squared coefficient divided by `1 + |q-k|²` is integrable for every
square-integrable smearing vector. Its integral is nonnegative and at most
the squared one-particle norm. Uniform bounds on this quantity give the
Frank–Schlein estimate on free graph coordinates.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter

namespace Fock

/-- The convolution integral controlling momentum-weighted annihilation. -/
def convolutionIntegral (f : OneParticleSpace) (q : Momentum) : ℝ :=
  ∫ k, ‖f k‖ ^ 2 / (1 + ‖q - k‖ ^ 2)

theorem convolution_integrable (f : OneParticleSpace) (q : Momentum) :
    Integrable (fun k => ‖f k‖ ^ 2 / (1 + ‖q - k‖ ^ 2)) := by
  apply ((Lp.memLp f).integrable_norm_pow (p := 2) (by norm_num)).mono'
    (((Lp.stronglyMeasurable f).norm.pow 2).div
      ((continuous_const.add ((continuous_const.sub continuous_id).norm.pow 2)).stronglyMeasurable)).aestronglyMeasurable
  exact Eventually.of_forall (fun k => by
    change ‖‖f k‖ ^ 2 / (1 + ‖q - k‖ ^ 2)‖ ≤ ‖f k‖ ^ 2
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact div_le_self (sq_nonneg _) (by nlinarith [sq_nonneg ‖q - k‖]))

theorem convolutionIntegral_nonneg (f : OneParticleSpace) (q : Momentum) :
    0 ≤ convolutionIntegral f q := integral_nonneg (fun _ => by positivity)

theorem convolutionIntegral_le (f : OneParticleSpace) (q : Momentum) :
    convolutionIntegral f q ≤ ‖f‖ ^ 2 := by
  rw [MathPhys.L2.norm_sq (𝕜 := ℂ)]
  exact integral_mono (convolution_integrable f q)
    ((Lp.memLp f).integrable_norm_pow (p := 2) (by norm_num))
    (fun k => div_le_self (sq_nonneg _) (by nlinarith [sq_nonneg ‖q - k‖]))

theorem splitCoordinates_zero_symm_first (n : ℕ) (p : Momentum) (k : Configuration n) :
    (splitCoordinates n 0).symm (p, k) 0 = p :=
  congrArg Prod.fst ((splitCoordinates n 0).apply_symm_apply (p, k))

theorem splitCoordinates_zero_symm_tail (n : ℕ) (p : Momentum) (k : Configuration n) :
    (fun i => (splitCoordinates n 0).symm (p, k) i.succ) = k := by
  simpa only [splitCoordinates_apply, Fin.succAbove_zero] using
    congrArg Prod.snd ((splitCoordinates n 0).apply_symm_apply (p, k))

end Fock
