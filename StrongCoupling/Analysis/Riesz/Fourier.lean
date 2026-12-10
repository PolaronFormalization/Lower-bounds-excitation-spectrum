module

public import StrongCoupling.Analysis.Riesz.HeatKernel
public import MathPhys.Analysis.Fourier.Map
public import StrongCoupling.Analysis.Riesz.HeatMixture
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import StrongCoupling.Analysis.Riesz.Multiplier

/-!
# Physical Fourier transform of the heat-regularized Riesz kernel

Using the Fourier convention of PolaronLibrary, the transform of the
regularized kernel is the heat multiplier times the physical amplitude.
At every nonzero momentum its limit is `(2π)^(-3/2) / |p|`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped InnerProductSpace
open MeasureTheory Set Filter
open MathPhys.L2
open scoped Topology

namespace StrongCoupling.Analysis.Riesz

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

private lemma heatKernel_gaussian_prefactor {t : ℝ} (ht : 0 < t) :
    (((4 * Real.pi * t) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) *
      ((Real.pi : ℂ) / ((1 / (4 * t) : ℝ) : ℂ)) ^
        (Module.finrank ℝ ℝ³ / 2 : ℂ) = 1 := by
  have hA : 0 < 4 * Real.pi * t := mul_pos (mul_pos (by norm_num) Real.pi_pos) ht
  have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hdim : Module.finrank ℝ ℝ³ = 3 := by
    simp
  have hb : (Real.pi : ℂ) / ((1 / (4 * t) : ℝ) : ℂ) =
      ((4 * Real.pi * t : ℝ) : ℂ) := by
    push_cast
    field_simp [htC]
  rw [hdim, hb]
  simp only [Nat.cast_ofNat]
  have hpow : (((4 * Real.pi * t) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) =
      ((4 * Real.pi * t : ℝ) : ℂ) ^ (3 / 2 : ℂ) := by
    simpa only [Complex.ofReal_div, Complex.ofReal_ofNat] using
      Complex.ofReal_cpow hA.le ((3 : ℝ) / 2)
  rw [← hpow, ← Complex.ofReal_mul, ← Real.rpow_add hA]
  norm_num

private lemma fourierPhase_mul_heatKernel (t : ℝ)
    (k x : ℝ³) :
    fourierPhase k x * (heatKernel t x : ℂ) =
      (((4 * Real.pi * t) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) *
        Complex.exp (-((1 / (4 * t) : ℝ) : ℂ) * (‖x‖ : ℂ) ^ 2 +
          (-Complex.I) * (⟪k, x⟫_ℝ : ℂ)) := by
  unfold fourierPhase heatKernel
  rw [Complex.ofReal_mul, Complex.ofReal_exp]
  calc
    _ = (((4 * Real.pi * t) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) *
        (Complex.exp (((-⟪x, k⟫_ℝ : ℝ) : ℂ) * Complex.I) *
          Complex.exp ((-‖x‖ ^ 2 / (4 * t) : ℝ) : ℂ)) := by
          push_cast
          ring
    _ = _ := by
      rw [← Complex.exp_add]
      congr 2
      rw [real_inner_comm x k]
      push_cast
      ring

/-- The ordinary complex phase integral has characteristic function `exp(-t|k|²)`. -/
theorem integral_fourierPhase_heatKernel {t : ℝ} (ht : 0 < t)
    (k : ℝ³) :
    (∫ x : ℝ³, fourierPhase k x * (heatKernel t x : ℂ)) =
      (Real.exp (-t * ‖k‖ ^ 2) : ℂ) := by
  have hb : 0 < ((1 / (4 * t) : ℝ) : ℂ).re := by
    change 0 < 1 / (4 * t)
    positivity
  have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hexponent : (-Complex.I) ^ 2 * (‖k‖ : ℂ) ^ 2 /
      (4 * ((1 / (4 * t) : ℝ) : ℂ)) = ((-t * ‖k‖ ^ 2 : ℝ) : ℂ) := by
    have hI : (-Complex.I) ^ 2 = (-1 : ℂ) := by norm_num
    rw [hI]
    push_cast
    field_simp [htC]
  calc
    (∫ x : ℝ³, fourierPhase k x * (heatKernel t x : ℂ)) =
        (((4 * Real.pi * t) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) *
          ∫ x : ℝ³,
            Complex.exp (-((1 / (4 * t) : ℝ) : ℂ) * (‖x‖ : ℂ) ^ 2 +
              (-Complex.I) * (⟪k, x⟫_ℝ : ℂ)) := by
      simp_rw [fourierPhase_mul_heatKernel]
      exact integral_const_mul _ _
    _ = _ := by
      rw [GaussianFourier.integral_cexp_neg_mul_sq_norm_add hb (-Complex.I) k,
        ← mul_assoc, heatKernel_gaussian_prefactor ht, one_mul, hexponent,
        ← Complex.ofReal_exp]

/-- The Fourier normalization contributes the factor `(2π)^(-3/2)`. -/
theorem fourierIntegral_heatKernel {t : ℝ} (ht : 0 < t)
    (k : ℝ³) :
    fourierIntegral (fun x => (heatKernel t x : ℂ)) k =
      (dilationAmplitude ℝ³ (2 * Real.pi) : ℂ) * (Real.exp (-t * ‖k‖ ^ 2) : ℂ) := by
  unfold fourierIntegral
  change (dilationAmplitude ℝ³ (2 * Real.pi) : ℂ) *
    (∫ x, fourierPhase k x * (heatKernel t x : ℂ)) = _
  rw [integral_fourierPhase_heatKernel ht]

/-- The real weighted heat integrand before the constant `1/√π`. -/
def cutoffIntegrand (t : ℝ) (x : ℝ³) : ℝ :=
  t ^ (-(1 : ℝ) / 2) * heatKernel t x

/-- The Riesz kernel with both endpoints of the time integral cut off. -/
def cutoffKernel (ε R : ℝ) (x : ℝ³) : ℝ :=
  (1 / Real.sqrt Real.pi) * ∫ t in Icc ε R, cutoffIntegrand t x

lemma measurable_cutoffIntegrand :
    Measurable (fun q : ℝ × ℝ³ => cutoffIntegrand q.1 q.2) := by
  have hm := (measurable_fst.pow_const (-(1 : ℝ) / 2)).mul measurable_heatKernel_joint
  simpa only [cutoffIntegrand, Pi.mul_def] using hm

lemma integrableOn_cutoffWeight {ε R : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun t : ℝ => t ^ (-(1 : ℝ) / 2)) (Icc ε R) volume := by
  apply ContinuousOn.integrableOn_Icc
  exact continuousOn_id.rpow_const (fun t ht => Or.inl (ne_of_gt (hε.trans_le ht.1)))

lemma integral_norm_cutoffIntegrand {t : ℝ} (ht : 0 < t) :
    (∫ x, ‖cutoffIntegrand t x‖) = t ^ (-(1 : ℝ) / 2) := by
  have hn : (fun x => ‖cutoffIntegrand t x‖) =
      (fun x => cutoffIntegrand t x) := by
    funext x
    exact Real.norm_of_nonneg
      (mul_nonneg (Real.rpow_nonneg ht.le _) (heatKernel_nonneg ht x))
  rw [hn]
  change (∫ x, t ^ (-(1 : ℝ) / 2) * heatKernel t x) = _
  rw [integral_const_mul, integral_heatKernel ht, mul_one]

/-- Absolute joint integrability on the finite positive-time interval. -/
theorem integrable_cutoffIntegrand {ε R : ℝ} (hε : 0 < ε) :
    Integrable (fun q : ℝ × ℝ³ => cutoffIntegrand q.1 q.2)
      ((volume.restrict (Icc ε R)).prod volume) := by
  apply (integrable_prod_iff measurable_cutoffIntegrand.aestronglyMeasurable).mpr
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact (integrable_heatKernel (hε.trans_le ht.1)).const_mul _
  · apply (integrableOn_cutoffWeight (R := R) hε).congr
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact (integral_norm_cutoffIntegrand (hε.trans_le ht.1)).symm

/-- The cutoff kernel is spatially integrable. -/
theorem integrable_cutoffKernel {ε R : ℝ} (hε : 0 < ε) :
    Integrable (cutoffKernel ε R) volume :=
  (integrable_cutoffIntegrand (R := R) hε).integral_prod_right.const_mul _

private lemma integral_phase_cutoffIntegrand {t : ℝ} (ht : 0 < t)
    (p : ℝ³) :
    (∫ x, fourierPhase p x * (cutoffIntegrand t x : ℂ)) =
      ((t ^ (-(1 : ℝ) / 2) * Real.exp (-t * ‖p‖ ^ 2) : ℝ) : ℂ) := by
  have he : (fun x => fourierPhase p x * (cutoffIntegrand t x : ℂ)) =
      (fun x => ((t ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) *
        (fourierPhase p x * (heatKernel t x : ℂ))) := by
    funext x
    rw [cutoffIntegrand, Complex.ofReal_mul]
    ring
  rw [he, integral_const_mul, integral_fourierPhase_heatKernel ht, Complex.ofReal_mul]

/-- The finite-cutoff Fourier multiplier has exactly the existing physical
amplitude. This assertion concerns an ordinary integrable representative. -/
theorem fourierIntegral_cutoffKernel {ε R : ℝ}
    (hε : 0 < ε) (_hεR : ε ≤ R) (p : ℝ³) :
    fourierIntegral (fun x => (cutoffKernel ε R x : ℂ)) p =
      (dilationAmplitude ℝ³ (2 * Real.pi) : ℂ) * (1 / Real.sqrt Real.pi : ℂ) *
        ((∫ t in Icc ε R, t ^ (-(1 : ℝ) / 2) * Real.exp (-t * ‖p‖ ^ 2) : ℝ) : ℂ) := by
  have hreal := integrable_cutoffIntegrand (R := R) hε
  have hphase : AEStronglyMeasurable
      (fun q : ℝ × ℝ³ => fourierPhase p q.2)
      ((volume.restrict (Icc ε R)).prod volume) :=
    ((fourierPhase_continuous p).measurable.comp measurable_snd).aestronglyMeasurable
  have hj : Integrable (fun q : ℝ × ℝ³ =>
      fourierPhase p q.2 * (cutoffIntegrand q.1 q.2 : ℂ))
      ((volume.restrict (Icc ε R)).prod volume) := by
    apply hreal.ofReal.bdd_mul (c := 1) hphase
    exact Eventually.of_forall (fun q => (fourierPhase_norm p q.2).le)
  have he (x : ℝ³) :
      fourierPhase p x * (cutoffKernel ε R x : ℂ) =
        (1 / Real.sqrt Real.pi : ℂ) *
          ∫ t in Icc ε R, fourierPhase p x * (cutoffIntegrand t x : ℂ) := by
    rw [cutoffKernel, Complex.ofReal_mul, ← integral_complex_ofReal, integral_const_mul]
    push_cast
    ring
  unfold fourierIntegral
  change (dilationAmplitude ℝ³ (2 * Real.pi) : ℂ) *
    (∫ x, fourierPhase p x * (cutoffKernel ε R x : ℂ)) = _
  simp_rw [he]
  rw [integral_const_mul, ← integral_integral_swap hj]
  have ht : (∫ t in Icc ε R, ∫ x,
      fourierPhase p x * (cutoffIntegrand t x : ℂ)) =
      ∫ t in Icc ε R,
        ((t ^ (-(1 : ℝ) / 2) * Real.exp (-t * ‖p‖ ^ 2) : ℝ) : ℂ) := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro t ht
    exact integral_phase_cutoffIntegrand (hε.trans_le ht.1) p
  rw [ht, integral_complex_ofReal]
  ring

/-- The diagonal time cutoffs converge to the original spatial kernel off its pole. -/
theorem tendsto_cutoffKernel {x : ℝ³} (hx : x ≠ 0) :
    Tendsto (fun n : ℕ => cutoffKernel (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1) x)
      atTop (𝓝 (rieszKernel x)) := by
  rw [rieszKernel_eq_heat hx]
  exact (tendsto_setIntegral_positiveTimeCutoff _
    (integrableOn_heatKernel_weighted_time hx)).const_mul _

/-- Pointwise Fourier limit of the integrable heat cutoffs, away from zero momentum. -/
theorem tendsto_fourierIntegral_cutoffKernel {p : ℝ³} (hp : p ≠ 0) :
    Tendsto (fun n : ℕ =>
      fourierIntegral (fun x => (cutoffKernel (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1) x : ℂ)) p)
      atTop (𝓝 ((dilationAmplitude ℝ³ (2 * Real.pi) : ℂ) * (‖p‖⁻¹ : ℝ))) := by
  have h := (Complex.continuous_ofReal.tendsto _).comp
    (tendsto_cutoffMultiplier (norm_pos_iff.mpr hp))
  apply (h.const_mul (dilationAmplitude ℝ³ (2 * Real.pi) : ℂ)).congr'
  filter_upwards with n
  have hn : 1 ≤ (n : ℝ) + 1 := by simp
  have hnr : 1 / ((n : ℝ) + 1) ≤ (n : ℝ) + 1 :=
    (one_div_le_one_div_of_le zero_lt_one hn).trans (by simp)
  rw [fourierIntegral_cutoffKernel (by positivity) hnr]
  simp only [Function.comp_apply, cutoffMultiplier, multiplierIntegrand, Complex.ofReal_mul]
  push_cast
  ring

/-- The same limit with the three-dimensional normalization evaluated explicitly. -/
theorem tendsto_fourierIntegral_cutoffKernel_explicit {p : ℝ³} (hp : p ≠ 0) :
    Tendsto (fun n : ℕ =>
      fourierIntegral (fun x => (cutoffKernel (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1) x : ℂ)) p)
      atTop (𝓝 (((2 * Real.pi) ^ (-(3 : ℝ) / 2) / ‖p‖ : ℝ) : ℂ)) := by
  simpa [dilationAmplitude, div_eq_mul_inv] using tendsto_fourierIntegral_cutoffKernel hp

end StrongCoupling.Analysis.Riesz
