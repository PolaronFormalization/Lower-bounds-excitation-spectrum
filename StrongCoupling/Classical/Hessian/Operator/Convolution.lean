module

public import StrongCoupling.Analysis.Riesz.Duality
public import StrongCoupling.Analysis.Riesz.PowerBounds
public import StrongCoupling.Analysis.Riesz.Representation
public import StrongCoupling.Analysis.Sobolev.Motions
public import StrongCoupling.Analysis.Sobolev.WeightIntegral
public import StrongCoupling.Analysis.Spectral.KernelOperator
public import StrongCoupling.Classical.Functional

/-!
# Square integrability of the momentum kernel
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2 StrongCoupling.Analysis.Sobolev StrongCoupling.Analysis.Riesz StrongCoupling.Analysis.Spectral

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open MeasureTheory Filter Set Metric
namespace StrongCoupling.Pekar

/-- A uniform bound on the singular convolution, independent of the shift. -/
theorem exists_hessian_uniform_convolution_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℝ³,
      Integrable (fun q : ℝ³ =>
        1 / ((1 + ‖q + k‖ ^ 2) * ‖q‖ ^ 2)) volume ∧
      (∫ q : ℝ³, 1 / ((1 + ‖q + k‖ ^ 2) * ‖q‖ ^ 2)) ≤ C := by
  obtain ⟨Cn, hCn, hn⟩ := interior_power_integrable_bound 2 (by norm_num) (by norm_num)
  obtain ⟨Cf, hCf, hf⟩ := exterior_power_integrable_bound 4 (by norm_num)
  refine ⟨Cn + (1 / 2 : ℝ) * (Real.pi ^ 2 + 2 * Cf), by positivity, ?_⟩
  intro k
  let a : ℝ³ → ℝ := fun q => (1 + ‖q + k‖ ^ 2)⁻¹
  let b : ℝ³ → ℝ := fun q => (‖q‖⁻¹) ^ 2
  let s : Set ℝ³ := ball 0 1
  have ha0 (q) : 0 ≤ a q := inv_nonneg.mpr (by positivity)
  have hb0 (q) : 0 ≤ b q := sq_nonneg _
  have ha1 (q) : a q ≤ 1 := by
    have hh : (1 : ℝ) ≤ 1 + ‖q + k‖ ^ 2 := by nlinarith [sq_nonneg ‖q + k‖]
    simpa only [inv_one] using inv_anti₀ (by norm_num : (0 : ℝ) < 1) hh
  have hca : Continuous a :=
    (continuous_const.add ((continuous_id.add continuous_const).norm.pow 2)).inv₀
      (fun q : ℝ³ => by change 1 + ‖q + k‖ ^ 2 ≠ 0; positivity)
  have hmb : Measurable b := measurable_norm.fun_inv.pow_const 2
  have hm : AEStronglyMeasurable (fun q => a q * b q)
      (volume : Measure ℝ³) :=
    (hca.measurable.mul hmb).aestronglyMeasurable
  have hpow2 (q : ℝ³) : ‖q‖ ^ (-(2 : ℝ)) = b q := by
    norm_num [b, inv_pow]
  have hpow4 (q : ℝ³) : ‖q‖ ^ (-(4 : ℝ)) = b q ^ 2 := by
    norm_num [b, inv_pow, pow_mul]
    ring
  have hbnear : IntegrableOn b s volume :=
    ((hn 1 (by norm_num)).1).congr (Eventually.of_forall hpow2)
  have hbnearMass : (∫ q : ℝ³ in s, b q) ≤ Cn := by
    have hh := (hn 1 (by norm_num)).2
    rw [show (fun q : ℝ³ => ‖q‖ ^ (-(2 : ℝ))) = b from funext hpow2] at hh
    simpa only [Real.one_rpow, mul_one] using hh
  have hnear : IntegrableOn (fun q => a q * b q) s volume := by
    apply hbnear.mono' hm.restrict
    exact Eventually.of_forall (fun q => by
      rw [Real.norm_of_nonneg (mul_nonneg (ha0 q) (hb0 q))]
      exact (mul_le_mul_of_nonneg_right (ha1 q) (hb0 q)).trans_eq (one_mul _))
  have hnearBound : (∫ q : ℝ³ in s, a q * b q) ≤ Cn := by
    apply (integral_mono_ae hnear hbnear ?_).trans hbnearMass
    exact Eventually.of_forall (fun q =>
      (mul_le_mul_of_nonneg_right (ha1 q) (hb0 q)).trans_eq (one_mul _))
  have ha2 : Integrable (fun q => a q ^ 2) (volume : Measure ℝ³) := by
    have hh := (measurePreserving_add_right (volume : Measure ℝ³) k).integrable_comp_of_integrable
      integrable_inverseQuadraticWeightSq
    simpa only [a, Function.comp_def, inv_pow] using hh
  have ha2Mass : (∫ q : ℝ³, a q ^ 2) = Real.pi ^ 2 := by
    have hh := (integral_add_right_eq_self
      (fun q : ℝ³ => ((1 + ‖q‖ ^ 2) ^ 2)⁻¹) k).trans
        integral_inverseQuadraticWeightSq
    simpa only [a, inv_pow] using hh
  have hsub : sᶜ ⊆ {q : ℝ³ | (1 / 2 : ℝ) < ‖q‖} := by
    intro q hq
    have hh : 1 ≤ ‖q‖ := le_of_not_gt (fun h => hq (mem_ball_zero_iff.mpr h))
    change (1 / 2 : ℝ) < ‖q‖
    linarith
  have ht4 := hf (1 / 2) (by norm_num)
  have hbfar : IntegrableOn (fun q => b q ^ 2) sᶜ volume :=
    (ht4.1.mono_set hsub).congr (Eventually.of_forall hpow4)
  have hbfarMass : (∫ q : ℝ³ in sᶜ, b q ^ 2) ≤ 2 * Cf := by
    have hh := setIntegral_mono_set ht4.1
      (Eventually.of_forall (fun q => Real.rpow_nonneg (norm_nonneg q) (-(4 : ℝ))))
      (Eventually.of_forall hsub)
    have hr : (1 / 2 : ℝ) ^ (3 - (4 : ℝ)) = 2 := by norm_num
    have hbnd := ht4.2
    rw [hr] at hbnd
    have heq : (fun q : ℝ³ => ‖q‖ ^ (-(4 : ℝ))) =
        (fun q => b q ^ 2) := funext hpow4
    rw [heq] at hh hbnd
    exact hh.trans (by simpa only [mul_comm Cf] using hbnd)
  have hmajor : IntegrableOn (fun q => (1 / 2 : ℝ) * (a q ^ 2 + b q ^ 2)) sᶜ volume :=
    (ha2.restrict.add hbfar).const_mul _
  have hyoung (q : ℝ³) : a q * b q ≤ (1 / 2 : ℝ) * (a q ^ 2 + b q ^ 2) := by
    nlinarith [sq_nonneg (a q - b q)]
  have hfar : IntegrableOn (fun q => a q * b q) sᶜ volume := by
    apply hmajor.mono' hm.restrict
    exact Eventually.of_forall (fun q => by
      rw [Real.norm_of_nonneg (mul_nonneg (ha0 q) (hb0 q))]
      exact hyoung q)
  have hfarBound : (∫ q : ℝ³ in sᶜ, a q * b q) ≤
      (1 / 2 : ℝ) * (Real.pi ^ 2 + 2 * Cf) := by
    have hh := integral_mono_ae hfar hmajor (Eventually.of_forall hyoung)
    rw [integral_const_mul, integral_add ha2.restrict hbfar] at hh
    have hmass := setIntegral_le_integral (s := sᶜ) ha2
      (Eventually.of_forall (fun q => sq_nonneg (a q)))
    rw [ha2Mass] at hmass
    nlinarith
  have hi : Integrable (fun q => a q * b q) volume := by
    simpa only [union_compl_self, integrableOn_univ] using hnear.union hfar
  have hsum := integral_add_compl (s := s) measurableSet_ball hi
  have hbound : (∫ q : ℝ³, a q * b q) ≤
      Cn + (1 / 2 : ℝ) * (Real.pi ^ 2 + 2 * Cf) := by
    rw [← hsum]
    exact add_le_add hnearBound hfarBound
  have heq : (fun q : ℝ³ => 1 / ((1 + ‖q + k‖ ^ 2) * ‖q‖ ^ 2)) =
      (fun q => a q * b q) := by
    funext q
    simp only [a, b, one_div, mul_inv, inv_pow]
  rw [heq]
  exact ⟨hi, hbound⟩

end StrongCoupling.Pekar

end

section

open MeasureTheory Filter
open scoped ENNReal
namespace StrongCoupling.Pekar
local notation "E" => ℝ³

theorem exists_hessianKernel_lintegral_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : E → ℝ≥0∞, Measurable f →
      (∫⁻ z : E × E, f (z.1 - z.2) *
        ENNReal.ofReal (1 / ((1 + ‖z.1‖ ^ 2) * ‖z.2‖ ^ 2))
        ∂((volume : Measure E).prod (volume : Measure E))) ≤
      ENNReal.ofReal C * ∫⁻ x : E, f x := by
  obtain ⟨C, hC, hK⟩ := exists_hessian_uniform_convolution_bound
  refine ⟨C, hC, ?_⟩
  intro f hf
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

end StrongCoupling.Pekar

end

section

open MeasureTheory Filter
open scoped ENNReal
namespace StrongCoupling.Pekar
local notation "E" => ℝ³

/-- The physical momentum kernel, with A=(2π)^(-3/2). -/
def hessianMomentumKernel (ψ : L²₃) (z : E × E) : ℂ :=
  (dilationAmplitude ℝ³ (2 * Real.pi) / Real.sqrt (1 + ‖z.1‖ ^ 2) / ‖z.2‖ : ℝ) •
    (physicalFourier ℝ³ ℂ) ψ (z.1 - z.2)

lemma hessianMomentumKernel_apply (ψ : L²₃) (p q : E) :
    hessianMomentumKernel ψ (p, q) =
      (dilationAmplitude ℝ³ (2 * Real.pi) : ℂ) * (physicalFourier ℝ³ ℂ) ψ (p - q) /
        ((Real.sqrt (1 + ‖p‖ ^ 2) : ℂ) * (‖q‖ : ℂ)) := by
  simp only [hessianMomentumKernel, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_inv, div_eq_mul_inv, mul_inv]
  ring

lemma hessianMomentumKernel_stronglyMeasurable (ψ : L²₃) :
    StronglyMeasurable (hessianMomentumKernel ψ) := by
  have hc : Measurable (fun z : E × E =>
      dilationAmplitude ℝ³ (2 * Real.pi) / Real.sqrt (1 + ‖z.1‖ ^ 2) / ‖z.2‖) := by fun_prop
  have hF : StronglyMeasurable (fun z : E × E =>
      (physicalFourier ℝ³ ℂ) ψ (z.1 - z.2)) := by
    simpa only [Function.comp_def, Pi.sub_apply] using
      (Lp.stronglyMeasurable ((physicalFourier ℝ³ ℂ) ψ)).comp_measurable
        (measurable_fst.sub measurable_snd)
  change StronglyMeasurable ((fun z : E × E =>
    dilationAmplitude ℝ³ (2 * Real.pi) / Real.sqrt (1 + ‖z.1‖ ^ 2) / ‖z.2‖) •
      (fun z : E × E => (physicalFourier ℝ³ ℂ) ψ (z.1 - z.2)))
  exact hc.stronglyMeasurable.smul hF

lemma hessianMomentumKernel_norm_sq (ψ : L²₃) (z : E × E) :
    ‖hessianMomentumKernel ψ z‖ ^ 2 = dilationAmplitude ℝ³ (2 * Real.pi) ^ 2 *
      (‖(physicalFourier ℝ³ ℂ) ψ (z.1 - z.2)‖ ^ 2 *
        (1 / ((1 + ‖z.1‖ ^ 2) * ‖z.2‖ ^ 2))) := by
  simp only [hessianMomentumKernel, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, div_pow]
  rw [Real.sq_sqrt (by positivity : 0 ≤ 1 + ‖z.1‖ ^ 2)]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- The convolution estimate bounds the squared product-space norm of the momentum kernel. -/
theorem hessianMomentumKernel_memLp (ψ : L²₃) :
    MemLp (hessianMomentumKernel ψ) 2
      ((volume : Measure E).prod (volume : Measure E)) := by
  obtain ⟨C, hC, hb⟩ := exists_hessianKernel_lintegral_bound
  let F := (physicalFourier ℝ³ ℂ) ψ
  let f : E → ℝ≥0∞ := fun x => ENNReal.ofReal (‖F x‖ ^ 2)
  let A : ℝ := dilationAmplitude ℝ³ (2 * Real.pi)
  have hf : Measurable f :=
    ENNReal.measurable_ofReal.comp ((Lp.stronglyMeasurable F).measurable.norm.pow_const 2)
  have hF2 : Integrable (fun x : E => ‖F x‖ ^ 2) (volume : Measure E) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable F)).mp (Lp.memLp F)
  have hfinite : (∫⁻ x : E, f x) < ∞ :=
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall (fun x : E => sq_nonneg ‖F x‖))).mp
      hF2.hasFiniteIntegral
  have heq (z : E × E) : ENNReal.ofReal (‖hessianMomentumKernel ψ z‖ ^ 2) =
      ENNReal.ofReal (A ^ 2) * (f (z.1 - z.2) *
        ENNReal.ofReal (1 / ((1 + ‖z.1‖ ^ 2) * ‖z.2‖ ^ 2))) := by
    rw [hessianMomentumKernel_norm_sq, ENNReal.ofReal_mul (sq_nonneg _),
      ENNReal.ofReal_mul (sq_nonneg _)]
  have hlin : (∫⁻ z : E × E, ENNReal.ofReal (‖hessianMomentumKernel ψ z‖ ^ 2)
      ∂((volume : Measure E).prod (volume : Measure E))) = ENNReal.ofReal (A ^ 2) *
        ∫⁻ z : E × E, f (z.1 - z.2) *
          ENNReal.ofReal (1 / ((1 + ‖z.1‖ ^ 2) * ‖z.2‖ ^ 2))
          ∂((volume : Measure E).prod (volume : Measure E)) := by
    simp_rw [heq]
    exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have hbound := mul_le_mul' (le_refl (ENNReal.ofReal (A ^ 2))) (hb f hf)
  have htop : ENNReal.ofReal (A ^ 2) * (ENNReal.ofReal C * ∫⁻ x : E, f x) < ∞ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfinite)
  have hsq : Integrable (fun z : E × E => ‖hessianMomentumKernel ψ z‖ ^ 2)
      ((volume : Measure E).prod (volume : Measure E)) :=
    ⟨((hessianMomentumKernel_stronglyMeasurable ψ).norm.pow 2).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall
        (fun z : E × E => sq_nonneg ‖hessianMomentumKernel ψ z‖))).mpr
          ((hlin.trans_le hbound).trans_lt htop)⟩
  exact (memLp_two_iff_integrable_sq_norm
    (hessianMomentumKernel_stronglyMeasurable ψ).aestronglyMeasurable).mpr hsq

def hessianMomentumKernelClass (ψ : L²₃) :
    Lp ℂ 2 ((volume : Measure E).prod (volume : Measure E)) :=
  (hessianMomentumKernel_memLp ψ).toLp (hessianMomentumKernel ψ)

lemma hessianMomentumKernelClass_ae (ψ : L²₃) :
    hessianMomentumKernelClass ψ =ᵐ[(volume : Measure E).prod (volume : Measure E)] hessianMomentumKernel ψ :=
  (hessianMomentumKernel_memLp ψ).coeFn_toLp

def hessianMomentumKernelOperator (ψ : L²₃) : L²₃ →L[ℂ] L²₃ :=
  kernelOperator (hessianMomentumKernelClass ψ)

end StrongCoupling.Pekar

end
