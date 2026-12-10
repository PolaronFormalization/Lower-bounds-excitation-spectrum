module

public import MathPhys.Analysis.Fourier.Modulation
public import MathPhys.Analysis.Measure.Dominated
public import MathPhys.Analysis.Measure.Shear
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import StrongCoupling.Analysis.Riesz.Transform
public import StrongCoupling.Analysis.Sobolev.Dilation

/-!
# Euclidean motions on the electron and field spaces

Translations become phase multipliers under the physical Fourier transform.
The phase orbit is differentiable in a coordinate direction whenever the
corresponding linear multiplier is square integrable. A separate estimate
assembles directional derivatives into a Fréchet derivative.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2 StrongCoupling.Analysis.Riesz
open MeasureTheory Filter
open scoped InnerProductSpace Topology

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

namespace StrongCoupling.Analysis.Sobolev

lemma fourierPhase_add (k l x : ℝ³) : fourierPhase (k+l) x = fourierPhase k x * fourierPhase l x := by
  unfold fourierPhase
  rw [inner_add_right,Complex.ofReal_add,neg_add,add_mul,Complex.exp_add]

lemma fourierPhase_add_space (k x y : ℝ³) : fourierPhase k (x+y) = fourierPhase k x * fourierPhase k y := by
  unfold fourierPhase
  rw [inner_add_left,Complex.ofReal_add,neg_add,add_mul,Complex.exp_add]

lemma fourierPhase_comm (k x : ℝ³) : fourierPhase k x = fourierPhase x k := by
  unfold fourierPhase
  rw [real_inner_comm]

def schwartzTranslation (y : ℝ³) : SchwartzMap ℝ³ ℂ →L[ℂ] SchwartzMap ℝ³ ℂ :=
  SchwartzMap.compCLMOfAntilipschitz ℂ (by fun_prop : (fun x : ℝ³ => x-y).HasTemperateGrowth)
    (IsometryEquiv.subRight y).isometry.antilipschitzWith

lemma schwartzTranslation_apply (y : ℝ³) (f : SchwartzMap ℝ³ ℂ) (x : ℝ³) :
    schwartzTranslation y f x = f (x-y) := rfl

lemma translation_schwartz (y : ℝ³) (f : SchwartzMap ℝ³ ℂ) :
    translation y (f.toLp 2) = (schwartzTranslation y f).toLp 2 := by
  apply Lp.ext
  filter_upwards [translation_ae y (f.toLp 2),
    (measurePreserving_sub_right (volume : Measure ℝ³) y).quasiMeasurePreserving.ae
      (f.coeFn_toLp 2 (volume : Measure ℝ³)),
    (schwartzTranslation y f).coeFn_toLp 2 (volume : Measure ℝ³)] with x ht hf hs
  rw [ht,hf,hs,schwartzTranslation_apply]

lemma fourierIntegral_translation (y : ℝ³) (f : ℝ³ → ℂ) (p : ℝ³) :
    fourierIntegral (fun x => f (x-y)) p = fourierPhase y p • fourierIntegral f p := by
  have he : (∫ x, fourierPhase p x • f (x-y)) = fourierPhase p y • ∫ x, fourierPhase p x • f x := by
    calc
      _ = ∫ x, fourierPhase p (x+y) • f ((x+y)-y) :=
        (integral_add_right_eq_self (fun x => fourierPhase p x • f (x-y)) y).symm
      _ = ∫ x, fourierPhase p y • (fourierPhase p x • f x) := by
        apply integral_congr_ae
        exact Eventually.of_forall (fun x => by
          change fourierPhase p (x+y) • f ((x+y)-y) = fourierPhase p y • (fourierPhase p x • f x)
          rw [add_sub_cancel_right,fourierPhase_add_space,mul_smul]
          exact smul_comm _ _ _)
      _ = _ := integral_smul _ _
  unfold fourierIntegral
  rw [he,fourierPhase_comm p y]
  exact smul_comm _ _ _

lemma schwartzTranslation_coe (y : ℝ³) (f : SchwartzMap ℝ³ ℂ) :
    (schwartzTranslation y f : ℝ³ → ℂ) = fun x => f (x-y) := rfl

lemma schwartzFourier_translation (y : ℝ³) (f : SchwartzMap ℝ³ ℂ) :
    schwartzFourier (schwartzTranslation y f) = schwartzModulation y (schwartzFourier f) := by
  ext p
  rw [schwartzFourier_apply,schwartzTranslation_coe,fourierIntegral_translation,
    schwartzModulation_apply,schwartzFourier_apply]

lemma physicalFourier_translation (y : ℝ³) (u : Lp ℂ 2 (volume : Measure ℝ³)) :
    (physicalFourier ℝ³ ℂ) (translation y u) = modulation y ((physicalFourier ℝ³ ℂ) u) := by
  have hd := SchwartzMap.denseRange_toLpCLM (E := ℝ³) (F := ℂ) (p := 2)
    (μ := (volume : Measure ℝ³)) (by norm_num)
  refine hd.induction_on u (isClosed_eq
    ((physicalFourier ℝ³ ℂ).continuous.comp (translation y).continuous)
    ((modulation y).continuous.comp (physicalFourier ℝ³ ℂ).continuous)) ?_
  intro f
  change (physicalFourier ℝ³ ℂ) (translation y (f.toLp 2 (volume : Measure ℝ³))) =
    modulation y ((physicalFourier ℝ³ ℂ) (f.toLp 2 (volume : Measure ℝ³)))
  rw [translation_schwartz,physicalFourier_schwartz,physicalFourier_schwartz,
    modulation_schwartz,schwartzFourier_translation]

end StrongCoupling.Analysis.Sobolev

end

section

open MeasureTheory
namespace StrongCoupling.Analysis.Sobolev

lemma measurePreserving_spatialTranslation (a : ℝ³) :
    MeasurePreserving (fun x => x - a) (volume : Measure ℝ³) volume :=
  measurePreserving_sub_right volume a

lemma measurePreserving_spatialOrthogonal
    (U : ℝ³ ≃ₗᵢ[ℝ] ℝ³) :
    MeasurePreserving U (volume : Measure ℝ³) volume :=
  U.measurePreserving

end StrongCoupling.Analysis.Sobolev

end

section

open MeasureTheory
open scoped ENNReal
namespace StrongCoupling.Analysis.Sobolev

/-- The nonnegative Lebesgue integral detects a.e. zero, without an integrability assumption. -/
theorem lintegral_volume_eq_zero_iff {f : ℝ³ → ℝ≥0∞}
    (hf : Measurable f) : (∫⁻ x, f x ∂volume) = 0 ↔ f =ᵐ[volume] 0 :=
  lintegral_eq_zero_iff' hf.aemeasurable

/-- For real Bochner integrals, integrability is essential to the zero criterion. -/
theorem integral_volume_eq_zero_iff {f : ℝ³ → ℝ}
    (hf : 0 ≤ f) (hi : Integrable f volume) :
    (∫ x, f x ∂volume) = 0 ↔ f =ᵐ[volume] 0 :=
  integral_eq_zero_iff_of_nonneg hf hi

/-- Continuous representatives equal almost everywhere are equal everywhere. -/
theorem continuous_eq_of_ae_eq_volume {F : Type*} [TopologicalSpace F] [T2Space F]
    {f g : ℝ³ → F} (hf : Continuous f) (hg : Continuous g)
    (h : f =ᵐ[volume] g) : f = g :=
  (Continuous.ae_eq_iff_eq volume hf hg).mp h

/-- Pointwise positivity of a continuous function forces a positive extended integral. -/
theorem lintegral_ofReal_volume_pos {f : ℝ³ → ℝ}
    (hf : Continuous f) {x : ℝ³} (hx : 0 < f x) :
    0 < ∫⁻ y, ENNReal.ofReal (f y) ∂volume := by
  have hc := ENNReal.continuous_ofReal.comp hf
  apply (lintegral_pos_iff_support hc.measurable).mpr
  exact IsOpen.measure_pos volume hc.isOpen_support
    ⟨x, ne_of_gt (ENNReal.ofReal_pos.mpr hx)⟩

/-- Pointwise positivity also forces a positive real integral when it is integrable. -/
theorem integral_volume_pos {f : ℝ³ → ℝ}
    (hf : Continuous f) (hi : Integrable f volume) (hn : 0 ≤ f)
    {x : ℝ³} (hx : 0 < f x) : 0 < ∫ y, f y ∂volume :=
  integral_pos_of_integrable_nonneg_ne_zero hf hi hn (ne_of_gt hx)

end StrongCoupling.Analysis.Sobolev

end

section

open MeasureTheory Filter Set
open scoped ENNReal
namespace StrongCoupling.Analysis.Sobolev
section Shear
variable {Y : Type*} [MeasurableSpace Y] (ν : Measure Y)

def productShear (g : Y → ℝ³) (hg : Measurable g) : ℝ³ × Y ≃ᵐ ℝ³ × Y where
  toFun p := (p.1 + g p.2,p.2)
  invFun p := (p.1 - g p.2,p.2)
  left_inv _ := Prod.ext (add_sub_cancel_right _ _) rfl
  right_inv _ := Prod.ext (sub_add_cancel _ _) rfl
  measurable_toFun := (measurable_fst.add (hg.comp measurable_snd)).prodMk measurable_snd
  measurable_invFun := (measurable_fst.sub (hg.comp measurable_snd)).prodMk measurable_snd

lemma productShear_apply (g : Y → ℝ³) (hg : Measurable g) (p : ℝ³ × Y) :
    productShear g hg p = (p.1+g p.2,p.2) := rfl

lemma productShear_inverse (g : Y → ℝ³) (hg : Measurable g) :
    (productShear g hg).symm = productShear (fun y => -g y) hg.neg := by
  apply MeasurableEquiv.ext
  funext p
  change (p.1 - g p.2,p.2) = (p.1 + -g p.2,p.2)
  rw [sub_eq_add_neg]

variable [SigmaFinite ν]

lemma productShear_lintegral (g : Y → ℝ³) (hg : Measurable g)
    (a : ℝ³ × Y → ℝ≥0∞) (ha : Measurable a) :
    (∫⁻ p, a (productShear g hg p) ∂((volume : Measure ℝ³).prod ν)) =
      ∫⁻ p, a p ∂((volume : Measure ℝ³).prod ν) := by
  have h₁ := lintegral_prod_symm' (μ := (volume : Measure ℝ³)) (ν := ν)
    (a ∘ productShear g hg) (ha.comp (productShear g hg).measurable)
  have h₂ := lintegral_prod_symm' (μ := (volume : Measure ℝ³)) (ν := ν) a ha
  simp only [Function.comp_apply] at h₁
  rw [h₁,h₂]
  apply lintegral_congr
  intro y
  change (∫⁻ q, a (q+g y,y) ∂(volume : Measure ℝ³)) =
    ∫⁻ q, a (q,y) ∂(volume : Measure ℝ³)
  exact lintegral_add_right_eq_self (fun q : ℝ³ => a (q,y)) (g y)

end Shear
end StrongCoupling.Analysis.Sobolev

end

section

open MeasureTheory Filter
open scoped Topology InnerProductSpace ENNReal Interval
namespace StrongCoupling.Analysis.Sobolev

def phaseAt (f : L²₃) (x : ℝ³) : L²₃ :=
  boundedMultiplier (fun k => fourierPhase k x) (by
    unfold fourierPhase
    fun_prop) (C := 1) (Eventually.of_forall (fun k => (fourierPhase_norm k x).le)) f

lemma phaseAt_ae (f : L²₃) (x : ℝ³) :
    phaseAt f x =ᵐ[(volume : Measure ℝ³)] fun k => fourierPhase k x * f k :=
  (boundedMultiplier_ae _ _ _ f).symm

lemma phaseAt_norm (f : L²₃) (x : ℝ³) : ‖phaseAt f x‖ = ‖f‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [MathPhys.L2.norm_sq (𝕜 := ℂ),MathPhys.L2.norm_sq (𝕜 := ℂ)]
  apply integral_congr_ae
  filter_upwards [phaseAt_ae f x] with k hk
  rw [hk,norm_mul,fourierPhase_norm,one_mul]

lemma phaseAt_continuous (f : L²₃) : Continuous (phaseAt f) := by
  apply continuous_iff_seqContinuous.mpr
  intro xN x hx
  let rep (x : ℝ³) (k : ℝ³) := fourierPhase k x * f k
  have hm (x : ℝ³) : AEStronglyMeasurable (rep x) (volume : Measure ℝ³) :=
    (Lp.memLp (phaseAt f x)).aestronglyMeasurable.congr (phaseAt_ae f x)
  have hl : ∀ᵐ k ∂(volume : Measure ℝ³), Tendsto (fun n => rep (xN n) k) atTop (𝓝 (rep x k)) :=
    Eventually.of_forall (fun k => (((fourierPhase_continuous k).tendsto x).comp hx).mul_const (f k))
  have hg : Measurable (fun k => ‖f k‖) := (Lp.stronglyMeasurable f).measurable.norm
  have hi := (Lp.memLp f).integrable_norm_pow (p := 2) (by norm_num)
  have hb (n : ℕ) : ∀ᵐ k ∂(volume : Measure ℝ³), ‖rep (xN n) k‖ ≤ ‖f k‖ :=
    Eventually.of_forall (fun k => by
      change ‖fourierPhase k (xN n) * f k‖ ≤ ‖f k‖
      rw [norm_mul,fourierPhase_norm,one_mul])
  obtain ⟨hs,hf,ht⟩ := tendsto_toLp_of_dominated (𝕜 := ℂ) (fun n => hm (xN n)) hl hg hi hb
  have he (y : ℝ³) (hy : MemLp (rep y) 2 (volume : Measure ℝ³)) :
      hy.toLp (rep y) = phaseAt f y := by
    apply Lp.ext
    exact (MemLp.coeFn_toLp hy).trans (phaseAt_ae f y).symm
  have he' : (fun n => ‖(hs n).toLp (rep (xN n)) - hf.toLp (rep x)‖) =
      fun n => ‖phaseAt f (xN n) - phaseAt f x‖ := by
    funext n
    rw [he (xN n) (hs n),he x hf]
  rw [he'] at ht
  exact tendsto_iff_norm_sub_tendsto_zero.mpr ht

def scalarLinePhase (a t : ℝ) : ℂ := Complex.exp ((↑(-a*t) : ℂ)*Complex.I)

def phaseLineCoefficient (a : ℝ) : ℂ := (↑(-a) : ℂ)*Complex.I

lemma scalarLinePhase_norm (a t : ℝ) : ‖scalarLinePhase a t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

lemma scalarLinePhase_hasDerivAt (a t : ℝ) :
    HasDerivAt (scalarLinePhase a) (scalarLinePhase a t * phaseLineCoefficient a) t := by
  have h : HasDerivAt (fun r : ℝ => -a*r) (-a) t := by
    let L : ℝ →L[ℝ] ℝ := (-a) • ContinuousLinearMap.id ℝ ℝ
    have hL : L 1 = -a := by
      change -a * 1 = -a
      rw [mul_one]
    have h := L.hasDerivAt (x := t)
    rw [hL] at h
    exact h
  exact (h.ofReal_comp.mul_const Complex.I).cexp

lemma scalarLinePhase_continuous (a : ℝ) : Continuous (scalarLinePhase a) :=
  continuous_iff_continuousAt.mpr (fun t => (scalarLinePhase_hasDerivAt a t).continuousAt)

lemma phaseLineCoefficient_norm (a : ℝ) : ‖phaseLineCoefficient a‖ = |a| := by
  rw [phaseLineCoefficient,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_neg]

lemma scalarLinePhase_sub_one_bound (a : ℝ) :
    ‖scalarLinePhase a 1 - 1‖ ≤ |a| := by
  let d := fun t : ℝ => scalarLinePhase a t * phaseLineCoefficient a
  have hd : Continuous d := (scalarLinePhase_continuous a).mul continuous_const
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := scalarLinePhase a) (f' := d) (a := 0) (b := 1)
    (fun t _ => scalarLinePhase_hasDerivAt a t) (hd.intervalIntegrable 0 1)
  have h₀ : scalarLinePhase a 0 = 1 := by simp [scalarLinePhase]
  rw [h₀] at hi
  rw [← hi]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
    (f := d) (C := |a|) (fun t _ => by
      change ‖scalarLinePhase a t * phaseLineCoefficient a‖ ≤ _
      rw [norm_mul,scalarLinePhase_norm,phaseLineCoefficient_norm,one_mul])
  simpa only [sub_zero,abs_one,mul_one] using hb

lemma scalarLinePhase_increment_bound (a h : ℝ) : ‖scalarLinePhase a h - 1‖ ≤ |h| * |a| := by
  have he : scalarLinePhase a h = scalarLinePhase (a*h) 1 := by
    unfold scalarLinePhase
    rw [neg_mul, mul_one]
  rw [he]
  exact (scalarLinePhase_sub_one_bound (a*h)).trans_eq (by rw [abs_mul,mul_comm])

lemma phaseAt_line (k x : ℝ³) (j : Fin 3) (t : ℝ) :
    fourierPhase k (x + t • axis j) = fourierPhase k x * scalarLinePhase (k j) t := by
  rw [fourierPhase_add_space]
  congr 1
  unfold fourierPhase scalarLinePhase axis
  rw [real_inner_smul_left,EuclideanSpace.inner_single_left]
  simp only [map_one,one_mul,Complex.ofReal_mul,Complex.ofReal_neg]
  congr 2
  ring

def phaseAxisCoefficientRep (f : L²₃) (j : Fin 3) (k : ℝ³) : ℂ :=
  phaseLineCoefficient (k j) * f k

lemma phaseAxisCoefficient_memLp (f : L²₃) (j : Fin 3)
    (hj : MemLp (fun k => (k j : ℂ)*f k) 2 (volume : Measure ℝ³)) :
    MemLp (phaseAxisCoefficientRep f j) 2 (volume : Measure ℝ³) := by
  apply (hj.const_smul (-Complex.I)).ae_eq
  apply Eventually.of_forall
  intro k
  unfold phaseAxisCoefficientRep phaseLineCoefficient
  simp only [Pi.smul_apply,smul_eq_mul,Complex.ofReal_neg]
  ring

def phaseAxisCoefficient (f : L²₃) (j : Fin 3)
    (hj : MemLp (fun k => (k j : ℂ)*f k) 2 (volume : Measure ℝ³)) : L²₃ :=
  (phaseAxisCoefficient_memLp f j hj).toLp _

lemma phaseAxisCoefficient_ae (f : L²₃) (j : Fin 3)
    (hj : MemLp (fun k => (k j : ℂ)*f k) 2 (volume : Measure ℝ³)) :
    phaseAxisCoefficient f j hj =ᵐ[(volume : Measure ℝ³)] phaseAxisCoefficientRep f j :=
  MemLp.coeFn_toLp _

def phaseAxisDiffRep (f : L²₃) (j : Fin 3) (x : ℝ³) (h : ℝ) (k : ℝ³) : ℂ :=
  h⁻¹ • (fourierPhase k (x+h • axis j)*f k - fourierPhase k x*f k)

def phaseAxisDiff (f : L²₃) (j : Fin 3) (x : ℝ³) (h : ℝ) : L²₃ :=
  h⁻¹ • (phaseAt f (x+h • axis j) - phaseAt f x)

lemma phaseAxisDiff_ae (f : L²₃) (j : Fin 3) (x : ℝ³) (h : ℝ) :
    phaseAxisDiff f j x h =ᵐ[(volume : Measure ℝ³)] phaseAxisDiffRep f j x h := by
  let v := phaseAt f (x+h • axis j)
  let w := phaseAt f x
  filter_upwards [Lp.coeFn_smul h⁻¹ (v-w),Lp.coeFn_sub v w,phaseAt_ae f (x+h • axis j),
    phaseAt_ae f x] with k h₁ h₂ h₃ h₄
  change (h⁻¹ • (v-w)) k = _
  rw [h₁,Pi.smul_apply,h₂,Pi.sub_apply]
  change h⁻¹ • (v k-w k) = _
  rw [h₃,h₄]
  rfl

lemma phaseAxisDiffRep_bound (f : L²₃) (j : Fin 3) (x : ℝ³) (h : ℝ) (k : ℝ³) :
    ‖phaseAxisDiffRep f j x h k‖ ≤ ‖phaseAxisCoefficientRep f j k‖ := by
  unfold phaseAxisDiffRep phaseAxisCoefficientRep
  rw [phaseAt_line,norm_smul,Real.norm_eq_abs,abs_inv,norm_mul,phaseLineCoefficient_norm]
  have he : fourierPhase k x * scalarLinePhase (k j) h * f k - fourierPhase k x * f k =
      fourierPhase k x * (scalarLinePhase (k j) h - 1) * f k := by ring
  rw [he,norm_mul,norm_mul,fourierPhase_norm,one_mul,← mul_assoc]
  by_cases hh : h = 0
  · simpa [hh] using (mul_nonneg (abs_nonneg (k j)) (norm_nonneg (f k)))
  have hb := mul_le_mul_of_nonneg_left (scalarLinePhase_increment_bound (k j) h)
    (inv_nonneg.mpr (abs_nonneg h))
  rw [← mul_assoc,inv_mul_cancel₀ (abs_ne_zero.mpr hh),one_mul] at hb
  exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)

lemma phaseAxisRep_hasDerivAt (f : L²₃) (j : Fin 3) (x k : ℝ³) :
    HasDerivAt (fun h : ℝ => fourierPhase k (x+h • axis j) * f k)
      (fourierPhase k x * phaseAxisCoefficientRep f j k) 0 := by
  have hz : scalarLinePhase (k j) 0 = 1 := by simp [scalarLinePhase]
  simp only [phaseAt_line,phaseAxisCoefficientRep]
  have hd := (((scalarLinePhase_hasDerivAt (k j) 0).const_mul (fourierPhase k x)).mul_const (f k))
  rw [hz,one_mul,mul_assoc] at hd
  exact hd

lemma phaseAxisDiffRep_tendsto (f : L²₃) (j : Fin 3) (x k : ℝ³) :
    Tendsto (fun h => phaseAxisDiffRep f j x h k) (𝓝[≠] (0:ℝ))
      (𝓝 (fourierPhase k x * phaseAxisCoefficientRep f j k)) := by
  have h := (phaseAxisRep_hasDerivAt f j x k).tendsto_slope_zero
  simpa only [zero_add,zero_smul,add_zero,phaseAxisDiffRep] using h

lemma phaseAt_axis_hasDerivAt (f : L²₃) (j : Fin 3)
    (hj : MemLp (fun k => (k j : ℂ)*f k) 2 (volume : Measure ℝ³)) (x : ℝ³) :
    HasDerivAt (fun h : ℝ => phaseAt f (x+h • axis j))
      (phaseAt (phaseAxisCoefficient f j hj) x) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simp only [zero_add,zero_smul,add_zero]
  change Tendsto (phaseAxisDiff f j x) (𝓝[≠] (0:ℝ)) (𝓝 (phaseAt (phaseAxisCoefficient f j hj) x))
  apply tendsto_iff_seq_tendsto.mpr
  intro hN hh
  let v := phaseAxisCoefficient f j hj
  let u := phaseAt v x
  let g : ℝ³ → ℝ := fun k => ‖v k‖
  let rep : ℝ³ → ℂ := fun k => fourierPhase k x * phaseAxisCoefficientRep f j k
  have hu : u =ᵐ[(volume : Measure ℝ³)] rep := by
    filter_upwards [phaseAt_ae v x,phaseAxisCoefficient_ae f j hj] with k h₁ h₂
    exact h₁.trans (congrArg (fourierPhase k x * ·) h₂)
  have hm (n : ℕ) : AEStronglyMeasurable (phaseAxisDiffRep f j x (hN n)) (volume : Measure ℝ³) :=
    (Lp.memLp (phaseAxisDiff f j x (hN n))).aestronglyMeasurable.congr (phaseAxisDiff_ae f j x _)
  have hl : ∀ᵐ k ∂(volume : Measure ℝ³),
      Tendsto (fun n => phaseAxisDiffRep f j x (hN n) k) atTop (𝓝 (rep k)) :=
    Eventually.of_forall (fun k => (phaseAxisDiffRep_tendsto f j x k).comp hh)
  have hg : Measurable g := (Lp.stronglyMeasurable v).measurable.norm
  have hgi : Integrable (fun k => g k^2) (volume : Measure ℝ³) :=
    (Lp.memLp v).integrable_norm_pow (p := 2) (by norm_num)
  have hb (n : ℕ) : ∀ᵐ k ∂(volume : Measure ℝ³),
      ‖phaseAxisDiffRep f j x (hN n) k‖ ≤ g k := by
    filter_upwards [phaseAxisCoefficient_ae f j hj] with k hk
    exact (phaseAxisDiffRep_bound f j x (hN n) k).trans_eq (congrArg norm hk.symm)
  obtain ⟨hs,hf,ht⟩ := tendsto_toLp_of_dominated (𝕜 := ℂ) hm hl hg hgi hb
  have he (n : ℕ) : (hs n).toLp (phaseAxisDiffRep f j x (hN n)) = phaseAxisDiff f j x (hN n) := by
    apply Lp.ext
    exact (MemLp.coeFn_toLp (hs n)).trans (phaseAxisDiff_ae f j x _).symm
  have he' : hf.toLp rep = u := by
    apply Lp.ext
    exact (MemLp.coeFn_toLp hf).trans hu.symm
  simp_rw [he,he'] at ht
  exact tendsto_iff_norm_sub_tendsto_zero.mpr ht

lemma phaseAt_axisDerivative_continuous (f : L²₃) (j : Fin 3)
    (hj : MemLp (fun k => (k j : ℂ)*f k) 2 (volume : Measure ℝ³)) :
    Continuous (phaseAt (phaseAxisCoefficient f j hj)) :=
  phaseAt_continuous _

section AxisAssembly
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

def axisDerivativeCLM (d : Fin 3 → F) : ℝ³ →L[ℝ] F :=
  ∑ j : Fin 3, (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) j).smulRight (d j)

omit [CompleteSpace F] in
lemma axisDerivativeCLM_apply [CompleteSpace F] (d : Fin 3 → F) (h : ℝ³) :
    axisDerivativeCLM d h = ∑ j : Fin 3, h j • d j := by
  simp only [axisDerivativeCLM,sum_apply,ContinuousLinearMap.smulRight_apply]
  rfl

omit [CompleteSpace F] in
lemma axisDerivative_at_param [CompleteSpace F] {f : ℝ³ → F} {d : Fin 3 → ℝ³ → F}
    (hd : ∀ j x, HasDerivAt (fun t : ℝ => f (x+t • axis j)) (d j x) 0)
    (j : Fin 3) (x : ℝ³) (a : ℝ) :
    HasDerivAt (fun t : ℝ => f (x+t • axis j)) (d j (x+a • axis j)) a := by
  have h := hd j (x+a • axis j)
  have ht := (hasDerivAt_id a).sub_const a
  have ht' : HasDerivAt (fun t : ℝ => t-a) 1 a := ht
  have hh : HasDerivAt (fun t : ℝ => f ((x+a • axis j)+(t-a) • axis j))
      (d j (x+a • axis j)) a := by
    have he : a-a = (0:ℝ) := sub_self _
    have h' : HasDerivAt (fun t : ℝ => f ((x+a • axis j)+t • axis j))
        (d j (x+a • axis j)) (a-a) := he.symm ▸ h
    have hp := HasDerivAt.scomp (h := fun t : ℝ => t-a) a h' ht'
    rw [one_smul] at hp
    exact hp
  have he : (fun t : ℝ => f ((x+a • axis j)+(t-a) • axis j)) =
      fun t : ℝ => f (x+t • axis j) := by
    funext t
    rw [add_assoc, ← add_smul, show a + (t - a) = t by ring]
  rwa [he] at hh

lemma axis_segment_remainder {f : ℝ³ → F} {d : Fin 3 → ℝ³ → F}
    (hd : ∀ j x, HasDerivAt (fun t : ℝ => f (x+t • axis j)) (d j x) 0)
    (hc : ∀ j, Continuous (d j)) (j : Fin 3) (x y : ℝ³) (a : ℝ) :
    f (y+a • axis j) - f y - a • d j x =
      ∫ t in 0..a, (d j (y+t • axis j) - d j x) := by
  have hcont : Continuous (fun t : ℝ => d j (y+t • axis j)) :=
    (hc j).comp (by fun_prop)
  have hi : IntervalIntegrable (fun t : ℝ => d j (y+t • axis j)) volume 0 a :=
    hcont.intervalIntegrable _ _
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => axisDerivative_at_param hd j y t) hi
  simp only [zero_smul,add_zero] at h
  rw [intervalIntegral.integral_sub hi intervalIntegrable_const,h,intervalIntegral.integral_const,sub_zero]

lemma abs_le_of_mem_uIcc_zero {t a : ℝ} (ht : t ∈ Set.uIcc 0 a) : |t| ≤ |a| := by
  by_cases h : 0 ≤ a
  · rw [Set.uIcc_of_le h] at ht
    rw [abs_of_nonneg ht.1,abs_of_nonneg h]
    exact ht.2
  · have ha := le_of_not_ge h
    rw [Set.uIcc_of_ge ha] at ht
    rw [abs_of_nonpos ht.2,abs_of_nonpos ha]
    exact neg_le_neg ht.1

lemma axis_segment_bound {f : ℝ³ → F} {d : Fin 3 → ℝ³ → F}
    (hd : ∀ j x, HasDerivAt (fun t : ℝ => f (x+t • axis j)) (d j x) 0)
    (hc : ∀ j, Continuous (d j)) (j : Fin 3) (x y : ℝ³) (a δ ε : ℝ)
    (hy : ‖y-x‖ + |a| < δ)
    (hnear : ∀ z, ‖z-x‖ < δ → ‖d j z - d j x‖ ≤ ε) :
    ‖f (y+a • axis j) - f y - a • d j x‖ ≤ ε * |a| := by
  rw [axis_segment_remainder hd hc]
  have hbound : ‖∫ t in 0..a, (d j (y+t • axis j) - d j x)‖ ≤ ε * |a-0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    apply hnear
    have he : y + t • axis j - x = (y-x) + t • axis j := by abel
    rw [he]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul,Real.norm_eq_abs,axis_norm,mul_one]
    exact (add_le_add_right (abs_le_of_mem_uIcc_zero (Set.uIoc_subset_uIcc ht)) _).trans_lt hy
  simpa only [sub_zero] using hbound

lemma axisDerivative_hasFDerivAt {f : ℝ³ → F} {d : Fin 3 → ℝ³ → F}
    (hd : ∀ j x, HasDerivAt (fun t : ℝ => f (x+t • axis j)) (d j x) 0)
    (hc : ∀ j, Continuous (d j)) (x : ℝ³) :
    HasFDerivAt f (axisDerivativeCLM (fun j => d j x)) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff]
  intro ε hε
  have hnear : ∀ᶠ z in 𝓝 x, ∀ j : Fin 3, ‖d j z-d j x‖ ≤ ε/3 := by
    apply Filter.eventually_all.mpr
    intro j
    filter_upwards [((hc j).continuousAt (x := x)).eventually (Metric.ball_mem_nhds (d j x) (by positivity : 0 < ε/3))]
      with z hz
    rw [← dist_eq_norm]
    exact (show dist (d j z) (d j x) < ε/3 from hz).le
  obtain ⟨δ,hδ,hδnear⟩ := Metric.mem_nhds_iff.mp hnear
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ³) (by positivity : 0 < δ/3)] with h hh
  have hsmall : ‖h‖ < δ/3 := by simpa only [Metric.mem_ball,dist_zero_right] using hh
  let y₁ := x + h (0:Fin 3) • axis 0
  let y₂ := y₁ + h (1:Fin 3) • axis 1
  let y₃ := y₂ + h (2:Fin 3) • axis 2
  have hy₃ : y₃ = x+h := by
    change ((x + h (0:Fin 3) • axis 0) + h 1 • axis 1) + h 2 • axis 2 = x+h
    calc
      _ = x + (h (0:Fin 3) • axis 0 + h 1 • axis 1 + h 2 • axis 2) := by abel
      _ = _ := congrArg (x + ·) (axis_expansion h)
  have hcoord (j : Fin 3) : |h j| ≤ ‖h‖ := PiLp.norm_apply_le h j
  have hy₁ : ‖y₁-x‖ ≤ ‖h‖ := by
    have he : y₁-x = h (0:Fin 3) • axis 0 := by dsimp [y₁]; abel
    rw [he,norm_smul,Real.norm_eq_abs,axis_norm,mul_one]
    exact hcoord 0
  have hy₂ : ‖y₂-x‖ ≤ 2*‖h‖ := by
    have he : y₂-x = (y₁-x) + h (1:Fin 3) • axis 1 := by dsimp [y₂]; abel
    rw [he]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,Real.norm_eq_abs,axis_norm,mul_one]
    linarith [hcoord 1]
  have hb (j : Fin 3) (z : ℝ³) (hz : ‖z-x‖ < δ) : ‖d j z-d j x‖ ≤ ε/3 :=
    hδnear (show z ∈ Metric.ball x δ from by rwa [Metric.mem_ball,dist_eq_norm]) j
  have h₀ := axis_segment_bound hd hc 0 x x (h 0) δ (ε/3) (by
    rw [sub_self,norm_zero,zero_add]
    linarith [hcoord 0]) (hb 0)
  have h₁ := axis_segment_bound hd hc 1 x y₁ (h 1) δ (ε/3) (by linarith [hcoord 1]) (hb 1)
  have h₂ := axis_segment_bound hd hc 2 x y₂ (h 2) δ (ε/3) (by linarith [hcoord 2]) (hb 2)
  change ‖f (x+h)-f x-axisDerivativeCLM (fun j => d j x) h‖ ≤ ε*‖h‖
  rw [axisDerivativeCLM_apply,Fin.sum_univ_three,← hy₃]
  let e₀ := f y₁ - f x - h (0:Fin 3) • d 0 x
  let e₁ := f y₂ - f y₁ - h (1:Fin 3) • d 1 x
  let e₂ := f y₃ - f y₂ - h (2:Fin 3) • d 2 x
  have he : f y₃ - f x - (h (0:Fin 3) • d 0 x + h 1 • d 1 x + h 2 • d 2 x) = e₀+e₁+e₂ := by
    dsimp [e₀,e₁,e₂]
    abel
  rw [he]
  have hnorm₀ : ‖e₀‖ ≤ (ε/3) * |h (0:Fin 3)| := h₀
  have hnorm₁ : ‖e₁‖ ≤ (ε/3) * |h (1:Fin 3)| := h₁
  have hnorm₂ : ‖e₂‖ ≤ (ε/3) * |h (2:Fin 3)| := h₂
  calc
    _ ≤ ‖e₀‖+‖e₁‖+‖e₂‖ := (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ ≤ (ε/3)*‖h‖ + (ε/3)*‖h‖ + (ε/3)*‖h‖ :=
      add_le_add (add_le_add (hnorm₀.trans (mul_le_mul_of_nonneg_left (hcoord 0) (by positivity)))
        (hnorm₁.trans (mul_le_mul_of_nonneg_left (hcoord 1) (by positivity))))
        (hnorm₂.trans (mul_le_mul_of_nonneg_left (hcoord 2) (by positivity)))
    _ = _ := by ring

end AxisAssembly
end StrongCoupling.Analysis.Sobolev

end
