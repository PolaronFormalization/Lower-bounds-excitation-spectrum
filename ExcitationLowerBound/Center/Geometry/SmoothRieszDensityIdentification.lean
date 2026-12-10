import StrongCoupling.Analysis.Riesz.Coulomb
import StrongCoupling.Analysis.Riesz.Duality
import StrongCoupling.Analysis.Riesz.Interpolation
import StrongCoupling.Analysis.Riesz.Kernels
import StrongCoupling.Analysis.Riesz.Polarization
import StrongCoupling.Analysis.Riesz.Tests
import StrongCoupling.Analysis.Sobolev.Cutoff
import StrongCoupling.Analysis.Sobolev.Derivatives
import StrongCoupling.Analysis.Sobolev.DirectionalProductRule
import StrongCoupling.Analysis.Sobolev.Limits
import StrongCoupling.Analysis.Sobolev.Profiles
import StrongCoupling.Analysis.Sobolev.Scale
import StrongCoupling.Analysis.Sobolev.Test
import StrongCoupling.Analysis.Sobolev.WeakGraph
import StrongCoupling.Classical.Decay.Comparison
import StrongCoupling.Classical.Functional.Basic
import StrongCoupling.Classical.Functional.Infimum
import StrongCoupling.Classical.Minimizers.Centered
import StrongCoupling.Spatial.Analysis.SmoothTestDensity

/-!
# Smooth Riesz Density Identification
-/

section

noncomputable section
open MeasureTheory
open scoped ContDiff
namespace Spatial.Analysis

/-- The actual smooth density of the original centered electron representative. -/
def pekarSmoothDensity (x : Spatial.EuclideanSpace3) : ℝ := ‖StrongCoupling.Pekar.centeredRepresentative x‖^2

theorem pekarSmoothDensity_contDiff : ContDiff ℝ ∞ pekarSmoothDensity :=
  (contDiff_norm_sq ℂ).comp StrongCoupling.Pekar.centeredRepresentative_contDiff

theorem pekarSmoothDensity_ae : pekarSmoothDensity =ᵐ[volume] StrongCoupling.Pekar.electronDensity StrongCoupling.Pekar.centeredMinimizer := by
  filter_upwards [StrongCoupling.Pekar.centeredRepresentative_ae] with x hx
  exact congrArg (fun z : ℂ => ‖z‖^2) hx.symm

theorem integrable_pekarSmoothDensity : Integrable pekarSmoothDensity volume :=
  (memLp_one_iff_integrable.mp (StrongCoupling.Pekar.memLp_electronDensity_one StrongCoupling.Pekar.centeredMinimizer)).congr pekarSmoothDensity_ae.symm

theorem integral_pekarSmoothDensity : (∫ x, pekarSmoothDensity x)=1 := by
  calc
    _ = ∫ x, ‖StrongCoupling.Pekar.centeredMinimizer.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1) x‖^2 := integral_congr_ae pekarSmoothDensity_ae
    _ = ‖StrongCoupling.Pekar.centeredMinimizer.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)‖^2 := (l2_norm_sq (𝕜 := ℂ) _).symm
    _ = 1 := StrongCoupling.Pekar.centeredMinimizer_mass

theorem pekarSmoothDensity_pos (x : Spatial.EuclideanSpace3) : 0 < pekarSmoothDensity x := by
  apply sq_pos_of_pos
  apply norm_pos_iff.mpr
  intro hz
  have hp := StrongCoupling.Pekar.centeredRepresentative_pos x
  rw [hz,Complex.zero_re] at hp
  exact lt_irrefl (0:ℝ) hp

theorem pekarSmoothDensity_radial (x y : Spatial.EuclideanSpace3) (hxy : ‖x‖=‖y‖) :
    pekarSmoothDensity x=pekarSmoothDensity y := by
  unfold pekarSmoothDensity
  rw [StrongCoupling.Pekar.centeredRepresentative_radial x y hxy]

theorem pekarSmoothDensity_complexSquare (x : Spatial.EuclideanSpace3) :
    pekarSmoothDensity x=(StrongCoupling.Pekar.centeredRepresentative x*StrongCoupling.Pekar.centeredRepresentative x).re := by
  rw [pekarSmoothDensity,Complex.sq_norm,Complex.normSq_apply,Complex.mul_re,StrongCoupling.Pekar.centeredRepresentative_im]
  ring

end Spatial.Analysis

end
end

section

noncomputable section
open scoped ContDiff
namespace Spatial.Analysis
variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem coordinateWordDerivative_contDiff_infty (f : Spatial.EuclideanSpace3 → F)
    (hf : ContDiff ℝ ∞ f) (w : List (Fin 3)) : ContDiff ℝ ∞ (StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w f) := by
  induction w with
  | nil => exact hf
  | cons j w ih =>
    exact ((contDiff_infty_iff_fderiv.mp ih).2).clm_apply contDiff_const

theorem coordinateWordDerivative_clm (L : F →L[ℝ] G) (f : Spatial.EuclideanSpace3 → F)
    (hf : ContDiff ℝ ∞ f) (w : List (Fin 3)) :
    StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w (fun x => L (f x))=fun x => L (StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w f x) := by
  induction w with
  | nil => rfl
  | cons j w ih =>
    change (fun x => fderiv ℝ (StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w (fun x => L (f x))) x (momentumAxis j))=_
    rw [ih]
    funext x
    have hd := L.hasFDerivAt.comp x
      (((coordinateWordDerivative_contDiff_infty f hf w).differentiable (by simp) x).hasFDerivAt)
    have he := congrArg (fun D : Spatial.EuclideanSpace3 →L[ℝ] G => D (momentumAxis j)) hd.fderiv
    simp only [ContinuousLinearMap.comp_apply] at he
    convert he using 1 <;> rfl

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory Filter
open scoped ContDiff
namespace Spatial.Analysis

theorem pekarSmoothDensity_word_exponential {a : ℝ} (ha : 0 < a)
    (haμ : a < Real.sqrt (-3*StrongCoupling.Pekar.massEnergy 1)) :
    ∀ w : List (Fin 3), ∃ B : ℝ, 0 ≤ B ∧ ∀ x,
      ‖StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w pekarSmoothDensity x‖ ≤ B*Real.exp (-a*‖x‖) := by
  have hU := StrongCoupling.Pekar.centeredRepresentative_contDiff
  have hUb := (StrongCoupling.Pekar.centeredRepresentative_exponential_decay ha haμ).1
  have hUbounded : ∀ w : List (Fin 3), ∃ B : ℝ, 0 ≤ B ∧
      ∀ x, ‖StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w StrongCoupling.Pekar.centeredRepresentative x‖ ≤ B := by
    intro w
    obtain ⟨B,hB,hBw⟩ := hUb w
    refine ⟨B,hB,?_⟩
    intro x
    have he : Real.exp (-a*‖x‖) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (norm_nonneg x))
    exact (hBw x).trans ((mul_le_mul_of_nonneg_left he hB).trans_eq (mul_one _))
  intro w
  obtain ⟨B,hB,hBw⟩ := StrongCoupling.Analysis.Sobolev.exists_coordinateWord_product_exponential_bound
    StrongCoupling.Pekar.centeredRepresentative StrongCoupling.Pekar.centeredRepresentative hU hU hUbounded a w.length
    (fun v _ => hUb v) w le_rfl
  refine ⟨B,hB,?_⟩
  have he : pekarSmoothDensity=fun x => Complex.reCLM
      (StrongCoupling.Pekar.centeredRepresentative x*StrongCoupling.Pekar.centeredRepresentative x) :=
    funext pekarSmoothDensity_complexSquare
  intro x
  rw [he,coordinateWordDerivative_clm Complex.reCLM _ (hU.mul hU) w]
  calc
    ‖Complex.reCLM (StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w
        (fun y => StrongCoupling.Pekar.centeredRepresentative y*StrongCoupling.Pekar.centeredRepresentative y) x)‖ ≤
      ‖StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w (fun y => StrongCoupling.Pekar.centeredRepresentative y*StrongCoupling.Pekar.centeredRepresentative y) x‖ := by
        change |(StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w
          (fun y => StrongCoupling.Pekar.centeredRepresentative y*StrongCoupling.Pekar.centeredRepresentative y) x).re| ≤ _
        exact Complex.abs_re_le_norm _
    _ ≤ _ := hBw x

theorem exists_pekarSmoothDensity_word_exp_bounds :
    ∃ a : ℝ, 0 < a ∧ ∀ w : List (Fin 3), ∃ B : ℝ, 0 ≤ B ∧ ∀ x,
      ‖StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w pekarSmoothDensity x‖ ≤ B*Real.exp (-a*‖x‖) := by
  have hμ : 0 < Real.sqrt (-3*StrongCoupling.Pekar.massEnergy 1) :=
    Real.sqrt_pos.mpr (by have hn := StrongCoupling.Pekar.massEnergy_one_neg; linarith)
  exact ⟨Real.sqrt (-3*StrongCoupling.Pekar.massEnergy 1)/2,half_pos hμ,
    pekarSmoothDensity_word_exponential (half_pos hμ) (half_lt_self hμ)⟩

theorem pekarSmoothDensity_word_bounded (w : List (Fin 3)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w pekarSmoothDensity x‖ ≤ B := by
  obtain ⟨a,ha,hall⟩ := exists_pekarSmoothDensity_word_exp_bounds
  obtain ⟨B,hB,hbound⟩ := hall w
  refine ⟨B,hB,?_⟩
  intro x
  have he : Real.exp (-a*‖x‖) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (norm_nonneg x))
  exact (hbound x).trans ((mul_le_mul_of_nonneg_left he hB).trans_eq (mul_one _))

theorem integrable_pekarSmoothDensity_word (w : List (Fin 3)) :
    Integrable (StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w pekarSmoothDensity) volume := by
  obtain ⟨a,ha,hall⟩ := exists_pekarSmoothDensity_word_exp_bounds
  obtain ⟨B,hB,hbound⟩ := hall w
  have hi : Integrable (fun x : Spatial.EuclideanSpace3 => B*Real.exp (-a*‖x‖)) volume := by
    simpa only [pow_zero,one_mul] using (StrongCoupling.Pekar.integrable_spatial_norm_pow_mul_exp 0 ha).const_mul B
  exact hi.mono' (coordinateWordDerivative_contDiff_infty pekarSmoothDensity pekarSmoothDensity_contDiff w).continuous.aestronglyMeasurable
    (Eventually.of_forall hbound)

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory Filter
open scoped Topology ContDiff ENNReal
namespace Spatial.Analysis

def smoothRieszDensityCutoff (ρ : Spatial.EuclideanSpace3 → ℝ) (hρ : ContDiff ℝ ∞ ρ)
    (R : ℝ) (hR : 0 < R) : StrongCoupling.Analysis.Sobolev.Test :=
  StrongCoupling.Analysis.Sobolev.Test.ofRealFunction (fun x => StrongCoupling.Analysis.Sobolev.spatialCutoff R x*ρ x)
    ((StrongCoupling.Analysis.Sobolev.spatialCutoff_contDiff R).mul hρ) (StrongCoupling.Analysis.Sobolev.spatialCutoff_hasCompactSupport hR).mul_right

theorem smoothRieszDensityCutoff_apply (ρ : Spatial.EuclideanSpace3 → ℝ) (hρ : ContDiff ℝ ∞ ρ)
    (R : ℝ) (hR : 0 < R) (x : Spatial.EuclideanSpace3) :
    (smoothRieszDensityCutoff ρ hρ R hR).val x=((StrongCoupling.Analysis.Sobolev.spatialCutoff R x*ρ x:ℝ):ℂ) := rfl

theorem smoothRieszDensityCutoff_toLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (ρ : Spatial.EuclideanSpace3 → ℝ)
    (hρ : ContDiff ℝ ∞ ρ) (hp : MemLp ρ p volume) (R : ℝ) (hR : 0 < R) :
    StrongCoupling.Analysis.Sobolev.Test.toLp p (smoothRieszDensityCutoff ρ hρ R hR)=
      StrongCoupling.Analysis.Sobolev.cutoffLp p R ((hp.ofReal (K := ℂ)).toLp (fun x => (ρ x:ℂ))) := by
  apply Lp.ext
  filter_upwards [StrongCoupling.Analysis.Sobolev.Test.toLp_ae p (smoothRieszDensityCutoff ρ hρ R hR),
    StrongCoupling.Analysis.Sobolev.cutoffLp_ae p R ((hp.ofReal (K := ℂ)).toLp (fun x => (ρ x:ℂ))),
    (hp.ofReal (K := ℂ)).coeFn_toLp] with x ht hc hu
  rw [ht,hc,smoothRieszDensityCutoff_apply,StrongCoupling.Analysis.Sobolev.cutoffRepresentative,Complex.ofReal_mul]
  exact congrArg (fun z : ℂ => (StrongCoupling.Analysis.Sobolev.spatialCutoff R x:ℂ)*z) hu.symm

theorem smoothRieszDensityCutoff_toLp_tendsto (p : ℝ≥0∞) [Fact (1 ≤ p)] (hptop : p ≠ ⊤)
    (ρ : Spatial.EuclideanSpace3 → ℝ) (hρ : ContDiff ℝ ∞ ρ) (hp : MemLp ρ p volume) :
    Tendsto (fun n : ℕ => StrongCoupling.Analysis.Sobolev.Test.toLp p
      (smoothRieszDensityCutoff ρ hρ ((n:ℝ)+1) (by positivity))) atTop
      (𝓝 ((hp.ofReal (K := ℂ)).toLp (fun x => (ρ x:ℂ)))) := by
  have he : (fun n : ℕ => StrongCoupling.Analysis.Sobolev.Test.toLp p
      (smoothRieszDensityCutoff ρ hρ ((n:ℝ)+1) (by positivity)))=
      (fun n : ℕ => StrongCoupling.Analysis.Sobolev.cutoffLp p ((n:ℝ)+1) ((hp.ofReal (K := ℂ)).toLp (fun x => (ρ x:ℂ)))) :=
    funext (fun n => smoothRieszDensityCutoff_toLp p ρ hρ hp _ _)
  rw [he]
  exact StrongCoupling.Analysis.Sobolev.cutoffLp_tendsto p hptop _

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory Set
namespace Spatial.Analysis

/-- The original order-one Riesz kernel split at unit distance. -/
def rieszKernelOneNear (z : Spatial.EuclideanSpace3) : ℝ :=
  (Metric.ball (0 : Spatial.EuclideanSpace3) 1).indicator StrongCoupling.Analysis.Riesz.rieszKernel z

def rieszKernelOneFar (z : Spatial.EuclideanSpace3) : ℝ :=
  (Metric.ball (0 : Spatial.EuclideanSpace3) 1)ᶜ.indicator StrongCoupling.Analysis.Riesz.rieszKernel z

theorem rieszKernelOne_unit_split (z : Spatial.EuclideanSpace3) :
    StrongCoupling.Analysis.Riesz.rieszKernel z=rieszKernelOneNear z+rieszKernelOneFar z := by
  by_cases hz : z ∈ Metric.ball (0 : Spatial.EuclideanSpace3) 1
  · have hc : z ∉ (Metric.ball (0 : Spatial.EuclideanSpace3) 1)ᶜ := by
      simpa only [mem_compl_iff,not_not] using hz
    simp only [rieszKernelOneNear,rieszKernelOneFar,indicator_of_mem hz,
      indicator_of_notMem hc,add_zero]
  · have hc : z ∈ (Metric.ball (0 : Spatial.EuclideanSpace3) 1)ᶜ := hz
    simp only [rieszKernelOneNear,rieszKernelOneFar,indicator_of_notMem hz,
      indicator_of_mem hc,zero_add]

theorem integrable_rieszKernelOneNear : Integrable rieszKernelOneNear volume :=
  (integrable_indicator_iff measurableSet_ball).mpr (StrongCoupling.Analysis.Riesz.integrableOn_ball_rieszKernel 1 (by norm_num))

theorem measurable_rieszKernelOneFar : Measurable rieszKernelOneFar :=
  StrongCoupling.Analysis.Riesz.measurable_rieszKernel.indicator measurableSet_ball.compl

theorem rieszKernelOne_le_outside_unit (z : Spatial.EuclideanSpace3) (hz : 1 ≤ ‖z‖) :
    StrongCoupling.Analysis.Riesz.rieszKernel z ≤ 1/(2*Real.pi^2) := by
  have hsq : 1 ≤ ‖z‖^2 := by nlinarith
  have hp : 0 < 2*Real.pi^2 := by positivity
  change 1/(2*Real.pi^2*‖z‖^2) ≤ 1/(2*Real.pi^2)
  apply (div_le_div_iff₀ (mul_pos hp (by linarith : 0 < ‖z‖^2)) hp).mpr
  nlinarith [mul_le_mul_of_nonneg_left hsq hp.le]

theorem rieszKernelOneFar_norm_bound (z : Spatial.EuclideanSpace3) :
    ‖rieszKernelOneFar z‖ ≤ 1/(2*Real.pi^2) := by
  by_cases hz : z ∈ (Metric.ball (0 : Spatial.EuclideanSpace3) 1)ᶜ
  · rw [rieszKernelOneFar,indicator_of_mem hz,Real.norm_eq_abs,
      abs_of_nonneg (StrongCoupling.Analysis.Riesz.rieszKernel_nonneg z)]
    apply rieszKernelOne_le_outside_unit
    have h := hz
    simp only [mem_compl_iff,Metric.mem_ball,dist_zero_right,not_lt] at h
    exact h
  · rw [rieszKernelOneFar,indicator_of_notMem hz,norm_zero]
    positivity

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory Filter
namespace Spatial.Analysis

def rieszBoundedDensityConvolution (ρ : Spatial.EuclideanSpace3 → ℝ)
    (y : Spatial.EuclideanSpace3) : ℝ := ∫ z, StrongCoupling.Analysis.Riesz.rieszKernel z*ρ (y-z)

theorem integrable_rieszBoundedDensityConvolution
    (ρ : Spatial.EuclideanSpace3 → ℝ) (hρ : Integrable ρ volume)
    (A : ℝ) (hA : ∀ x, |ρ x| ≤ A) (y : Spatial.EuclideanSpace3) :
    Integrable (fun z => StrongCoupling.Analysis.Riesz.rieszKernel z*ρ (y-z)) volume := by
  have ht := ((volume : Measure Spatial.EuclideanSpace3).measurePreserving_sub_left y).integrable_comp_of_integrable hρ
  change Integrable (fun z => ρ (y-z)) volume at ht
  have hn : Integrable (fun z => rieszKernelOneNear z*ρ (y-z)) volume :=
    integrable_rieszKernelOneNear.mul_bdd ht.aestronglyMeasurable
      (Eventually.of_forall (fun z => by simpa only [Real.norm_eq_abs] using hA (y-z)))
  have hf : Integrable (fun z => rieszKernelOneFar z*ρ (y-z)) volume :=
    ht.bdd_mul measurable_rieszKernelOneFar.aestronglyMeasurable
      (Eventually.of_forall rieszKernelOneFar_norm_bound)
  have he : (fun z => StrongCoupling.Analysis.Riesz.rieszKernel z*ρ (y-z))=
      (fun z => rieszKernelOneNear z*ρ (y-z))+(fun z => rieszKernelOneFar z*ρ (y-z)) := by
    funext z
    rw [Pi.add_apply,rieszKernelOne_unit_split,add_mul]
  rw [he]
  exact hn.add hf

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory Filter
open scoped Topology ContDiff
namespace Spatial.Analysis

theorem smoothRieszDensityCutoff_asRepresentative (ρ : Spatial.EuclideanSpace3 → ℝ)
    (hρ : ContDiff ℝ ∞ ρ) (R : ℝ) (hR : 0 < R) (x : Spatial.EuclideanSpace3) :
    (smoothRieszDensityCutoff ρ hρ R hR).val x=StrongCoupling.Analysis.Sobolev.cutoffRepresentative R (fun z => (ρ z:ℂ)) x := by
  rw [smoothRieszDensityCutoff_apply,StrongCoupling.Analysis.Sobolev.cutoffRepresentative,Complex.ofReal_mul]

theorem tendsto_smoothRieszDensityCutoff_convolution (ρ : Spatial.EuclideanSpace3 → ℝ)
    (hρ : ContDiff ℝ ∞ ρ) (hiρ : Integrable ρ volume) (A : ℝ) (hA : ∀ x, |ρ x| ≤ A)
    (y : Spatial.EuclideanSpace3) :
    Tendsto (fun n : ℕ => StrongCoupling.Analysis.Riesz.testConvolution (smoothRieszDensityCutoff ρ hρ ((n:ℝ)+1) (by positivity)) y)
      atTop (𝓝 ((rieszBoundedDensityConvolution ρ y:ℝ):ℂ)) := by
  let F (n : ℕ) (z : Spatial.EuclideanSpace3) : ℂ :=
    StrongCoupling.Analysis.Riesz.rieszKernel z • (smoothRieszDensityCutoff ρ hρ ((n:ℝ)+1) (by positivity)).val (y-z)
  let f (z : Spatial.EuclideanSpace3) : ℂ := ((StrongCoupling.Analysis.Riesz.rieszKernel z*ρ (y-z):ℝ):ℂ)
  have he (n : ℕ) (z : Spatial.EuclideanSpace3) : F n z=
      (StrongCoupling.Analysis.Sobolev.spatialCutoff ((n:ℝ)+1) (y-z):ℂ)*f z := by
    dsimp only [F,f]
    rw [smoothRieszDensityCutoff_apply,Complex.real_smul]
    push_cast
    ring
  have hb (n : ℕ) : ∀ᵐ z ∂volume, ‖F n z‖ ≤ ‖StrongCoupling.Analysis.Riesz.rieszKernel z*ρ (y-z)‖ := by
    filter_upwards [] with z
    rw [he,norm_mul,Complex.norm_real,Real.norm_of_nonneg (StrongCoupling.Analysis.Sobolev.spatialCutoff_nonneg _ _)]
    change StrongCoupling.Analysis.Sobolev.spatialCutoff ((n:ℝ)+1) (y-z)*‖f z‖ ≤ _
    have hf : ‖f z‖=‖StrongCoupling.Analysis.Riesz.rieszKernel z*ρ (y-z)‖ := Complex.norm_real _
    rw [hf]
    exact (mul_le_mul_of_nonneg_right (StrongCoupling.Analysis.Sobolev.spatialCutoff_le_one _ _) (norm_nonneg _)).trans_eq (one_mul _)
  have hl : ∀ᵐ z ∂volume, Tendsto (fun n => F n z) atTop (𝓝 (f z)) := by
    filter_upwards [] with z
    apply tendsto_const_nhds.congr'
    filter_upwards [StrongCoupling.Analysis.Sobolev.cutoffRepresentative_eventually_eq (fun x => (ρ x:ℂ)) (y-z)] with n hn
    dsimp only [F,f]
    rw [smoothRieszDensityCutoff_asRepresentative,hn,Complex.real_smul,←Complex.ofReal_mul]
  have hd := tendsto_integral_of_dominated_convergence
    (fun z => ‖StrongCoupling.Analysis.Riesz.rieszKernel z*ρ (y-z)‖)
    (fun n => (StrongCoupling.Analysis.Riesz.integrable_testConvolution_integrand
      (smoothRieszDensityCutoff ρ hρ ((n:ℝ)+1) (by positivity)) y).aestronglyMeasurable)
    (integrable_rieszBoundedDensityConvolution ρ hiρ A hA y).norm hb hl
  have hi : (∫ z, f z)=((rieszBoundedDensityConvolution ρ y:ℝ):ℂ) := integral_complex_ofReal
  rw [hi] at hd
  convert hd using 1; rfl

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory Filter
open scoped Topology ContDiff ENNReal NNReal
namespace Spatial.Analysis
private lemma sixFifths_coe : ((6/5:ℝ≥0):ℝ≥0∞)=(6/5:ℝ≥0∞) := by
  rw [ENNReal.coe_div (by norm_num : (5:ℝ≥0) ≠ 0)]
  norm_num
private local instance : Fact (1 ≤ (6/5:ℝ≥0∞)) := ⟨by
  rw [←sixFifths_coe]
  exact_mod_cast (show (1:ℝ≥0) ≤ 6/5 by
    exact_mod_cast (show (1:ℝ) ≤ 6/5 by norm_num))⟩

theorem rieszRealDensityValue_ae_convolution (ρ : Spatial.EuclideanSpace3 → ℝ)
    (hρ : ContDiff ℝ ∞ ρ) (h1 : MemLp ρ 1 volume) (h3 : MemLp ρ 3 volume)
    (A : ℝ) (hA : ∀ x, |ρ x| ≤ A) :
    StrongCoupling.Analysis.Riesz.densityValue ρ h1 h3 =ᵐ[volume]
      (fun y => ((rieszBoundedDensityConvolution ρ y:ℝ):ℂ)) := by
  let φ (n : ℕ) := smoothRieszDensityCutoff ρ hρ ((n:ℝ)+1) (by positivity)
  have h6 := StrongCoupling.Analysis.Riesz.memLp_sixFifths_of_one_three h1 h3
  have ht : Tendsto (fun n : ℕ => StrongCoupling.Analysis.Riesz.dualSobolevOperator (StrongCoupling.Analysis.Sobolev.Test.toLp (6/5) (φ n)))
      atTop (𝓝 (StrongCoupling.Analysis.Riesz.densityValue ρ h1 h3)) := by
    have hc := smoothRieszDensityCutoff_toLp_tendsto (6/5) (by rw [←sixFifths_coe]; exact ENNReal.coe_ne_top) ρ hρ h6
    have hd := (StrongCoupling.Analysis.Riesz.dualSobolevOperator.continuous.tendsto
      ((h6.ofReal (K := ℂ)).toLp (fun x => (ρ x:ℂ)))).comp hc
    convert hd using 1 <;> rfl
  obtain ⟨σ,hσ,hsub⟩ := StrongCoupling.Analysis.Sobolev.exists_strictMono_tendsto_ae_representatives ht
    (fun n => (StrongCoupling.Analysis.Riesz.dualSobolevOperator_test_ae (φ n)).symm)
    (Eventually.of_forall (fun _ => rfl))
  filter_upwards [hsub] with y hy
  exact tendsto_nhds_unique hy ((tendsto_smoothRieszDensityCutoff_convolution ρ hρ
    (memLp_one_iff_integrable.mp h1) A hA y).comp hσ.tendsto_atTop)

/-- AE changes of a density give the same original dual Riesz L2 class. -/
theorem rieszRealDensityValue_congr_ae
    (ρ σ : Spatial.EuclideanSpace3 → ℝ)
    (h1 : MemLp ρ 1 volume) (h3 : MemLp ρ 3 volume)
    (k1 : MemLp σ 1 volume) (k3 : MemLp σ 3 volume)
    (he : ρ =ᵐ[volume] σ) : StrongCoupling.Analysis.Riesz.densityValue ρ h1 h3=StrongCoupling.Analysis.Riesz.densityValue σ k1 k3 := by
  unfold StrongCoupling.Analysis.Riesz.densityValue
  apply congrArg StrongCoupling.Analysis.Riesz.dualSobolevOperator
  apply Lp.ext
  filter_upwards [((StrongCoupling.Analysis.Riesz.memLp_sixFifths_of_one_three h1 h3).ofReal (K := ℂ)).coeFn_toLp,
    ((StrongCoupling.Analysis.Riesz.memLp_sixFifths_of_one_three k1 k3).ofReal (K := ℂ)).coeFn_toLp,he] with x hx hy heq
  exact hx.trans ((congrArg (fun t : ℝ => (t:ℂ)) heq).trans hy.symm)

end Spatial.Analysis

end
end
