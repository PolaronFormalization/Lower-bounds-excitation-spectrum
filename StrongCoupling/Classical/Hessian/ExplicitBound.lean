module

public import MathPhys.Analysis.Measure.Multiplier
public import StrongCoupling.Analysis.Riesz
public import StrongCoupling.Analysis.Riesz.PowerBounds
public import StrongCoupling.Analysis.Sobolev
public import StrongCoupling.Analysis.Sobolev.Motions
public import StrongCoupling.Analysis.Sobolev.WeightIntegral
public import StrongCoupling.Classical.Hessian.Operator.Convolution

/-!
# An explicit uniform bound on the Fourier columns
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2
open StrongCoupling.Analysis.Sobolev StrongCoupling.Analysis.Riesz

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open MeasureTheory Filter Set Metric
open scoped ENNReal
namespace StrongCoupling.Pekar
local notation "E" => ℝ³

/-- The near contribution in the source split is exactly 4π. -/
lemma hessian_near_inverse_square_integral :
    (∫ q : E in ball 0 1, (‖q‖ ^ 2)⁻¹) = 4 * Real.pi := by
  classical
  obtain ⟨C,hC,hn⟩ := interior_power_integrable_bound 2 (by norm_num) (by norm_num)
  let F : ℝ → ℝ := (Iio 1).indicator (fun r => (r ^ 2)⁻¹)
  have he : (fun q : E => F ‖q‖) =
      (ball (0 : E) 1).indicator (fun q => ‖q‖ ^ (-(2 : ℝ))) := by
    funext q
    by_cases h : ‖q‖ < 1
    · simp [F,h]
    · simp [F,h]
  have hi : Integrable (fun q : E => F ‖q‖) volume := by
    rw [he,integrable_indicator_iff measurableSet_ball]
    exact (hn 1 (by norm_num)).1
  have hscalar : (∫ r in Ioi (0 : ℝ), r ^ 2 * F r) = 1 := by
    have hid : (fun r : ℝ => r ^ 2 * F r) =ᵐ[volume.restrict (Ioi 0)]
        (Iio 1).indicator (fun _ : ℝ => (1 : ℝ)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      change 0 < r at hr
      by_cases h : r < 1
      · simp only [F,Set.indicator_apply,Set.mem_Iio,ite_eq_left h]
        exact mul_inv_cancel₀ (pow_ne_zero 2 (ne_of_gt hr))
      · simp [F,h]
    rw [integral_congr_ae hid,integral_indicator measurableSet_Iio,
      Measure.restrict_restrict measurableSet_Iio]
    norm_num [Iio_inter_Ioi,Real.volume_Ioo]
  have hrad := integral_radial_spatial_real F hi
  rw [hscalar,mul_one] at hrad
  have he' : (fun q : E => F ‖q‖) = (ball (0 : E) 1).indicator (fun q => (‖q‖ ^ 2)⁻¹) := by
    funext q
    simp only [F,mem_ball_zero_iff,indicator_apply,Set.mem_Iio]
  rw [he',integral_indicator measurableSet_ball] at hrad
  exact hrad

/-- The far square contribution in the source split is exactly 4π. -/
lemma hessian_far_inverse_fourth_integral :
    (∫ q : E in (ball 0 1)ᶜ, (‖q‖ ^ 4)⁻¹) = 4 * Real.pi := by
  classical
  obtain ⟨C,hC,hf⟩ := exterior_power_integrable_bound 4 (by norm_num)
  let s : Set E := (ball 0 1)ᶜ
  have hsub : s ⊆ {q : E | (1/2 : ℝ) < ‖q‖} := by
    intro q hq
    have h : 1 ≤ ‖q‖ := by simpa [s,mem_ball_zero_iff] using hq
    change (1/2 : ℝ) < ‖q‖
    linarith
  have hi0 : IntegrableOn (fun q : E => (‖q‖ ^ 4)⁻¹) s volume := by
    have hi := (hf (1/2) (by norm_num)).1.mono_set hsub
    apply hi.congr
    exact Eventually.of_forall (fun q => by norm_num [Real.rpow_neg,inv_pow])
  let F : ℝ → ℝ := (Ici 1).indicator (fun r => (r ^ 4)⁻¹)
  have he : (fun q : E => F ‖q‖) = s.indicator (fun q => (‖q‖ ^ 4)⁻¹) := by
    funext q
    simp only [F,s,indicator_apply,mem_Ici,mem_compl_iff,mem_ball_zero_iff,not_lt]
  have hi : Integrable (fun q : E => F ‖q‖) volume := by
    rw [he,integrable_indicator_iff measurableSet_ball.compl]
    exact hi0
  have hscalar : (∫ r in Ioi (0 : ℝ), r ^ 2 * F r) = 1 := by
    have hid : (fun r : ℝ => r ^ 2 * F r) =ᵐ[volume.restrict (Ioi 0)]
        (Ici 1).indicator (fun r : ℝ => r ^ (-(2 : ℝ))) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      change 0 < r at hr
      by_cases h : 1 ≤ r
      · simp only [F,Set.indicator_apply,Set.mem_Ici,ite_eq_left h,Real.rpow_neg hr.le,Real.rpow_two]
        field_simp

      · simp [F,h]
    have hinter : Ici (1 : ℝ) ∩ Ioi 0 = Ici 1 := inter_eq_left.mpr (by intro r hr; change 1 ≤ r at hr; change 0 < r; linarith)
    rw [integral_congr_ae hid,integral_indicator measurableSet_Ici,
      Measure.restrict_restrict measurableSet_Ici,hinter,integral_Ici_eq_integral_Ioi,
      integral_Ioi_rpow_of_lt (by norm_num : -(2 : ℝ) < -1) (by norm_num : (0 : ℝ) < 1)]
    norm_num
  have hrad := integral_radial_spatial_real F hi
  rw [hscalar,mul_one,he,integral_indicator measurableSet_ball.compl] at hrad
  exact hrad

/-- Explicit constant from the radial integrals in the convolution bound. -/
def hessianColumnIntegralConstant : ℝ := 4 * Real.pi + 2 * Real.pi ^ (3/2 : ℝ)

/-- The precise unit-ball/Cauchy–Schwarz bound for every shifted singular row. -/
theorem hessian_uniform_convolution_explicit (k : E) :
    (∫ q : E, 1 / ((1+‖q+k‖ ^ 2)*‖q‖ ^ 2)) ≤ hessianColumnIntegralConstant := by
  classical
  let a : E → ℝ := fun q => (1+‖q+k‖ ^ 2)⁻¹
  let b : E → ℝ := fun q => (‖q‖ ^ 2)⁻¹
  let s : Set E := ball 0 1
  have ha0 (q : E) : 0 ≤ a q := by dsimp [a]; positivity
  have hb0 (q : E) : 0 ≤ b q := by dsimp [b]; positivity
  have ha1 (q : E) : a q ≤ 1 := by
    dsimp [a]
    exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg ‖q+k‖])
  have heq : (fun q : E => 1 / ((1+‖q+k‖ ^ 2)*‖q‖ ^ 2)) = (fun q => a q*b q) := by
    funext q
    simp only [a,b,one_div,mul_inv]
  obtain ⟨C,hC,hold⟩ := exists_hessian_uniform_convolution_bound
  have hi : Integrable (fun q => a q*b q) volume := by
    rw [← heq]
    exact (hold k).1
  obtain ⟨Cn,hCn,hn⟩ := interior_power_integrable_bound 2 (by norm_num) (by norm_num)
  have hbnear : IntegrableOn b s volume := by
    apply ((hn 1 (by norm_num)).1).congr
    exact Eventually.of_forall (fun q => by norm_num [b,Real.rpow_neg,inv_pow])
  have hnear : (∫ q : E in s, a q*b q) ≤ 4 * Real.pi := by
    have hh := integral_mono_ae hi.restrict hbnear
      (Eventually.of_forall (fun q => (mul_le_mul_of_nonneg_right (ha1 q) (hb0 q)).trans_eq (one_mul _)))
    simpa only [b,s,hessian_near_inverse_square_integral] using hh
  have ha2 : Integrable (fun q => a q ^ 2) volume := by
    have hh := integrable_inverseQuadraticWeightSq.comp_add_right k
    simpa only [a,inv_pow] using hh
  have ha2Mass : (∫ q : E, a q ^ 2) = Real.pi ^ 2 := by
    have hh := (integral_add_right_eq_self
      (fun q : E => ((1+‖q‖ ^ 2)^2)⁻¹) k).trans integral_inverseQuadraticWeightSq
    simpa only [a,inv_pow] using hh
  obtain ⟨Cf,hCf,hf⟩ := exterior_power_integrable_bound 4 (by norm_num)
  have hsub : sᶜ ⊆ {q : E | (1/2 : ℝ) < ‖q‖} := by
    intro q hq
    have hh : 1 ≤ ‖q‖ := by simpa [s,mem_ball_zero_iff] using hq
    change (1/2 : ℝ) < ‖q‖
    linarith
  have hbfar : IntegrableOn (fun q => b q ^ 2) sᶜ volume := by
    apply ((hf (1/2) (by norm_num)).1.mono_set hsub).congr
    exact Eventually.of_forall (fun q => by norm_num [b,Real.rpow_neg,inv_pow,pow_mul]; ring)
  have hbfarMass : (∫ q : E in sᶜ, b q ^ 2) = 4 * Real.pi := by
    simpa only [b,s,inv_pow,← pow_mul] using hessian_far_inverse_fourth_integral
  have ham : MemLp a 2 (volume.restrict sᶜ) :=
    (memLp_two_iff_integrable_sq (by dsimp [a]; fun_prop)).mpr ha2.restrict
  have hbm : MemLp b 2 (volume.restrict sᶜ) :=
    (memLp_two_iff_integrable_sq (by dsimp [b]; fun_prop)).mpr hbfar
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Eventually.of_forall ha0) (Eventually.of_forall hb0)
    (by simpa using ham) (by simpa using hbm)
  have hcs' : (∫ q : E in sᶜ, a q*b q) ≤
      Real.sqrt (∫ q : E in sᶜ, a q ^ 2) * Real.sqrt (4*Real.pi) := by
    simpa only [Real.rpow_two,← Real.sqrt_eq_rpow,hbfarMass] using hcs
  have hmass : (∫ q : E in sᶜ, a q ^ 2) ≤ Real.pi ^ 2 := by
    rw [← ha2Mass]
    exact setIntegral_le_integral ha2 (Eventually.of_forall (fun q => sq_nonneg (a q)))
  have hfar := hcs'.trans (mul_le_mul_of_nonneg_right
    (Real.sqrt_le_sqrt hmass) (Real.sqrt_nonneg _))
  have hsqrt : Real.sqrt (Real.pi ^ 2) * Real.sqrt (4*Real.pi) = 2 * Real.pi ^ (3/2 : ℝ) := by
    rw [Real.sqrt_sq_eq_abs,abs_of_pos Real.pi_pos,Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    have hrpow : Real.pi ^ (3/2 : ℝ) = Real.pi * Real.sqrt Real.pi := by
      rw [show (3/2 : ℝ) = 1+1/2 by norm_num,Real.rpow_add Real.pi_pos,
        Real.rpow_one,← Real.sqrt_eq_rpow]
    rw [hrpow]
    norm_num
    ring
  rw [hsqrt] at hfar
  rw [heq,← integral_add_compl (s := s) measurableSet_ball hi]
  exact add_le_add hnear hfar

/-- Tonelli and the same shear retain the exact numerical row bound. -/
theorem hessianKernel_lintegral_explicit_bound (f : E → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z : E × E, f (z.1-z.2) *
      ENNReal.ofReal (1 / ((1+‖z.1‖ ^ 2)*‖z.2‖ ^ 2))
      ∂((volume : Measure E).prod (volume : Measure E))) ≤
      ENNReal.ofReal hessianColumnIntegralConstant * ∫⁻ x : E, f x := by
  let C := hessianColumnIntegralConstant
  obtain ⟨_,_,hold⟩ := exists_hessian_uniform_convolution_bound
  have hK (r : E) : Integrable (fun q : E => 1 / ((1+‖q+r‖ ^ 2)*‖q‖ ^ 2)) volume ∧
      (∫ q : E, 1 / ((1+‖q+r‖ ^ 2)*‖q‖ ^ 2)) ≤ C :=
    ⟨(hold r).1,hessian_uniform_convolution_explicit r⟩
  let W : E × E → ℝ := fun z => 1 / ((1 + ‖z.2 + z.1‖ ^ 2) * ‖z.2‖ ^ 2)
  let G : E × E → ℝ≥0∞ := fun z => f z.1 * ENNReal.ofReal (W z)
  have hW : Measurable W := by dsimp only [W]; fun_prop
  have hG : Measurable G := by
    change Measurable ((f ∘ Prod.fst) * (fun z : E × E => ENNReal.ofReal (W z)))
    exact (hf.comp measurable_fst).mul (ENNReal.measurable_ofReal.comp hW)
  have hrow (r : E) : (∫⁻ q : E, ENNReal.ofReal (W (r, q))) ≤ ENNReal.ofReal C := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hK r).1
      (Eventually.of_forall (fun q : E => by change 0 ≤ 1 / ((1 + ‖q + r‖ ^ 2) * ‖q‖ ^ 2); positivity))]
    exact ENNReal.ofReal_le_ofReal (hK r).2
  have hbound : (∫⁻ z : E × E, G z
      ∂((volume : Measure E).prod (volume : Measure E))) ≤ ENNReal.ofReal C * ∫⁻ x : E, f x := by
    rw [lintegral_prod G hG.aemeasurable]
    calc
      _ = ∫⁻ r : E, f r * ∫⁻ q : E, ENNReal.ofReal (W (r, q)) := by
        apply lintegral_congr
        intro r
        exact lintegral_const_mul (f r)
          (ENNReal.measurable_ofReal.comp (hW.comp measurable_prodMk_left))
      _ ≤ ∫⁻ r : E, f r * ENNReal.ofReal C :=
        lintegral_mono (fun r => mul_le_mul' le_rfl (hrow r))
      _ = _ := by
        rw [lintegral_mul_const _ hf]
        exact mul_comm _ _
  let S := productShear (fun q : E => -q) measurable_neg
  have hs := productShear_lintegral (volume : Measure E) (fun q : E => -q) measurable_neg G hG
  have heq : (fun z : E × E => G (S z)) =
      (fun z => f (z.1 - z.2) * ENNReal.ofReal
        (1 / ((1 + ‖z.1‖ ^ 2) * ‖z.2‖ ^ 2))) := by
    funext z
    change f (z.1 + -z.2) * ENNReal.ofReal
      (1 / ((1 + ‖z.2 + (z.1 + -z.2)‖ ^ 2) * ‖z.2‖ ^ 2)) = _
    rw [show z.2 + (z.1 + -z.2) = z.1 by abel]
    simp only [sub_eq_add_neg]
  rw [heq] at hs
  exact hs.trans_le hbound

private lemma lintegral_ofReal_L2_norm_sq {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f : Lp ℂ 2 μ) :
    (∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2) ∂μ) = ENNReal.ofReal (‖f‖ ^ 2) := by
  have hi := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall (fun x => sq_nonneg ‖f x‖)),
    ← MathPhys.L2.norm_sq (𝕜 := ℂ) f]

/-- Exact numerical kernel norm bound on the already verified physical kernel. -/
theorem hessianMomentumKernelClass_norm_explicit (ψ : L²₃) :
    ‖hessianMomentumKernelClass ψ‖ ^ 2 ≤
      dilationAmplitude ℝ³ (2*Real.pi) ^ 2 * hessianColumnIntegralConstant * ‖ψ‖ ^ 2 := by
  let F := physicalFourier ℝ³ ℂ ψ
  let f : E → ℝ≥0∞ := fun x => ENNReal.ofReal (‖F x‖ ^ 2)
  let A := dilationAmplitude ℝ³ (2*Real.pi)
  have hf : Measurable f :=
    ENNReal.measurable_ofReal.comp ((Lp.stronglyMeasurable F).measurable.norm.pow_const 2)
  have hc : 0 ≤ hessianColumnIntegralConstant := by unfold hessianColumnIntegralConstant; positivity
  have heq (z : E × E) : ENNReal.ofReal (‖hessianMomentumKernel ψ z‖ ^ 2) =
      ENNReal.ofReal (A ^ 2) * (f (z.1-z.2) *
        ENNReal.ofReal (1 / ((1+‖z.1‖ ^ 2)*‖z.2‖ ^ 2))) := by
    rw [hessianMomentumKernel_norm_sq,ENNReal.ofReal_mul (sq_nonneg _),
      ENNReal.ofReal_mul (sq_nonneg _)]
  have hbound : ENNReal.ofReal (‖hessianMomentumKernelClass ψ‖ ^ 2) ≤
      ENNReal.ofReal (A ^ 2 * hessianColumnIntegralConstant * ‖ψ‖ ^ 2) := by
    calc
      _ = ∫⁻ z : E × E, ENNReal.ofReal (‖hessianMomentumKernel ψ z‖ ^ 2)
          ∂((volume : Measure E).prod (volume : Measure E)) := by
        rw [← lintegral_ofReal_L2_norm_sq]
        apply lintegral_congr_ae
        filter_upwards [hessianMomentumKernelClass_ae ψ] with z hz
        rw [hz]
      _ = ENNReal.ofReal (A ^ 2) * ∫⁻ z : E × E, f (z.1-z.2) *
          ENNReal.ofReal (1 / ((1+‖z.1‖ ^ 2)*‖z.2‖ ^ 2))
          ∂((volume : Measure E).prod (volume : Measure E)) := by
        simp_rw [heq]
        exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (A ^ 2) * (ENNReal.ofReal hessianColumnIntegralConstant * ∫⁻ x : E, f x) :=
        mul_le_mul' le_rfl (hessianKernel_lintegral_explicit_bound f hf)
      _ = _ := by
        rw [lintegral_ofReal_L2_norm_sq]
        change ENNReal.ofReal (A ^ 2) *
          (ENNReal.ofReal hessianColumnIntegralConstant * ENNReal.ofReal (‖(physicalFourier ℝ³ ℂ) ψ‖ ^ 2)) = _
        rw [(physicalFourier ℝ³ ℂ).norm_map,
          ← ENNReal.ofReal_mul hc,← ENNReal.ofReal_mul (sq_nonneg _)]
        congr 1
        ring
  have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
  simpa only [ENNReal.toReal_ofReal (sq_nonneg _),
    ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg (sq_nonneg A) hc) (sq_nonneg ‖ψ‖))] using ht

end StrongCoupling.Pekar

end
