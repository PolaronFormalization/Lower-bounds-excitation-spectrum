import ExcitationLowerBound.Center.Geometry.CoordinateWordLocalCongruence
import ExcitationLowerBound.Center.Geometry.PekarNearDensityTransfer
import ExcitationLowerBound.Center.Geometry.SmoothRieszDensityIdentification
import StrongCoupling.Analysis.Riesz.Kernels
import StrongCoupling.Analysis.Sobolev.Derivatives
import StrongCoupling.Analysis.Sobolev.Scale
import StrongCoupling.Classical.Decay.Comparison
import StrongCoupling.Spatial.Analysis.SmoothTestDensity
import StrongCoupling.Spatial.Analysis.WeakDerivatives

/-!
# Pekar Density Word Differentiation
-/

section

noncomputable section
open Set
open scoped ContDiff
namespace Spatial.Analysis

/-- Constants are chosen BEFORE the cutoff radius, using the actual fixed
spatial cutoff and the original density. -/
theorem pekarFarDensity_word_uniform_exponential :
    ∃ a : ℝ, 0 < a ∧ ∀ w : List (Fin 3), ∃ B : ℝ, 0 ≤ B ∧
      ∀ R : ℝ, 1 ≤ R → ∀ x : Spatial.EuclideanSpace3,
        ‖StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w (pekarFarDensity R) x‖ ≤ B*Real.exp (-a*‖x‖) := by
  obtain ⟨a,ha,hall⟩ := exists_pekarSmoothDensity_word_exp_bounds
  let f (R : Ici (1:ℝ)) (x : Spatial.EuclideanSpace3) : ℝ := 1-StrongCoupling.Analysis.Sobolev.spatialCutoff R.val x
  have hf (R : Ici (1:ℝ)) : ContDiff ℝ ∞ (f R) := contDiff_const.sub (StrongCoupling.Analysis.Sobolev.spatialCutoff_contDiff R.val)
  have hfb : ∀ v : List (Fin 3), ∃ C : ℝ, 0 ≤ C ∧ ∀ R : Ici (1:ℝ), ∀ x,
      ‖StrongCoupling.Analysis.Sobolev.coordinateWordDerivative v (f R) x‖ ≤ C := by
    intro v
    obtain ⟨C,hC,hbound⟩ := spatialCutoff_complement_word_uniform_ge_one v
    exact ⟨C,hC,fun R x => hbound R.val R.property x⟩
  refine ⟨a,ha,?_⟩
  intro w
  obtain ⟨B,hB,hbound⟩ := exists_coordinateWord_real_family_product_exponential_bound f
    pekarSmoothDensity hf pekarSmoothDensity_contDiff hfb a w.length (fun v _ => hall v) w le_rfl
  refine ⟨B,hB,?_⟩
  intro R hR x
  exact hbound ⟨R,hR⟩ x

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis

theorem rieszBoundedDensityConvolution_electronIntegral (ρ : Spatial.EuclideanSpace3 → ℝ)
    (y : Spatial.EuclideanSpace3) :
    rieszBoundedDensityConvolution ρ y=∫ x, StrongCoupling.Analysis.Riesz.rieszKernel (y-x)*ρ x := by
  have he := ((volume : Measure Spatial.EuclideanSpace3).measurePreserving_sub_left y).integral_comp
    (Homeomorph.subLeft y).measurableEmbedding (fun x => StrongCoupling.Analysis.Riesz.rieszKernel (y-x)*ρ x)
  simpa only [sub_sub_cancel,rieszBoundedDensityConvolution] using he

theorem integrable_rieszBoundedDensity_electronIntegrand
    (ρ : Spatial.EuclideanSpace3 → ℝ) (hρ : Integrable ρ volume)
    (A : ℝ) (hA : ∀ x, |ρ x| ≤ A) (y : Spatial.EuclideanSpace3) :
    Integrable (fun x => StrongCoupling.Analysis.Riesz.rieszKernel (y-x)*ρ x) volume := by
  have hi := integrable_rieszBoundedDensityConvolution ρ hρ A hA y
  have he := ((volume : Measure Spatial.EuclideanSpace3).measurePreserving_sub_left y).integrable_comp_of_integrable hi
  simpa only [Function.comp_def,sub_sub_cancel] using he

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis

theorem spatial_exp_negative_norm_le_one {a : ℝ} (ha : 0 ≤ a) (x : Spatial.EuclideanSpace3) :
    Real.exp (-a*‖x‖) ≤ 1 :=
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) (norm_nonneg _))

theorem integrable_rieszKernelOne_exp {a : ℝ} (ha : 0 < a) :
    Integrable (fun z : Spatial.EuclideanSpace3 => ‖StrongCoupling.Analysis.Riesz.rieszKernel z‖*Real.exp (-a*‖z‖)) volume := by
  have hi : Integrable (fun x : Spatial.EuclideanSpace3 => Real.exp (-a*‖x‖)) volume := by
    simpa only [pow_zero,one_mul] using StrongCoupling.Pekar.integrable_spatial_norm_pow_mul_exp 0 ha
  have hb : ∀ x : Spatial.EuclideanSpace3, |Real.exp (-a*‖x‖)| ≤ 1 := by
    intro x
    rw [abs_of_nonneg (Real.exp_pos _).le]
    exact spatial_exp_negative_norm_le_one ha.le x
  have h := integrable_rieszBoundedDensityConvolution (fun x => Real.exp (-a*‖x‖)) hi 1 hb 0
  simp only [zero_sub,norm_neg] at h
  have he : (fun z : Spatial.EuclideanSpace3 => ‖StrongCoupling.Analysis.Riesz.rieszKernel z‖*Real.exp (-a*‖z‖))=
      (fun z => StrongCoupling.Analysis.Riesz.rieszKernel z*Real.exp (-a*‖z‖)) := by
    funext z
    rw [Real.norm_eq_abs,abs_of_nonneg (StrongCoupling.Analysis.Riesz.rieszKernel_nonneg z)]
  rw [he]
  exact h

theorem spatial_exp_difference_local_bound {a : ℝ} (ha : 0 ≤ a)
    (x y z : Spatial.EuclideanSpace3) (hx : dist x y ≤ 1) :
    Real.exp (-a*‖x-z‖) ≤ Real.exp (a*(‖y‖+1))*Real.exp (-a*‖z‖) := by
  have h1 := dist_triangle x y 0
  rw [dist_zero_right,dist_zero_right] at h1
  have h2 := norm_sub_le x (x-z)
  rw [sub_sub_cancel] at h2
  have hn : ‖z‖ ≤ ‖x-z‖+‖y‖+1 := by linarith only [h1,h2,hx]
  have hm := mul_le_mul_of_nonneg_left hn ha
  have h3 : -a*‖x-z‖ ≤ a*(‖y‖+1)+(-a*‖z‖) := by nlinarith only [hm]
  calc
    _ ≤ Real.exp (a*(‖y‖+1)+(-a*‖z‖)) := Real.exp_le_exp.mpr h3
    _ = _ := Real.exp_add _ _

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory Filter
namespace Spatial.Analysis

theorem integrable_pekarFarDensity_word (R : ℝ) (hR : 1 ≤ R) (w : List (Fin 3)) :
    Integrable (StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w (pekarFarDensity R)) volume := by
  obtain ⟨a,ha,hall⟩ := pekarFarDensity_word_uniform_exponential
  obtain ⟨B,_,hbound⟩ := hall w
  have hi : Integrable (fun x : Spatial.EuclideanSpace3 => B*Real.exp (-a*‖x‖)) volume := by
    simpa only [pow_zero,one_mul] using (StrongCoupling.Pekar.integrable_spatial_norm_pow_mul_exp 0 ha).const_mul B
  exact hi.mono' (coordinateWordDerivative_contDiff_infty (pekarFarDensity R) (pekarFarDensity_contDiff R) w).continuous.aestronglyMeasurable
    (Eventually.of_forall (hbound R hR))

theorem pekarFarDensity_word_bounded (R : ℝ) (hR : 1 ≤ R) (w : List (Fin 3)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, |StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w (pekarFarDensity R) x| ≤ B := by
  obtain ⟨a,ha,hall⟩ := pekarFarDensity_word_uniform_exponential
  obtain ⟨B,hB,hbound⟩ := hall w
  refine ⟨B,hB,?_⟩
  intro x
  have h := (hbound R hR x).trans ((mul_le_mul_of_nonneg_left
    (spatial_exp_negative_norm_le_one ha.le x) hB).trans_eq (mul_one _))
  simpa only [Real.norm_eq_abs] using h

theorem integrable_pekarFarDensity_word_electronIntegrand (R : ℝ) (hR : 1 ≤ R)
    (w : List (Fin 3)) (y : Spatial.EuclideanSpace3) :
    Integrable (fun x => StrongCoupling.Analysis.Riesz.rieszKernel (y-x)*StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w (pekarFarDensity R) x) volume := by
  obtain ⟨B,_,hbound⟩ := pekarFarDensity_word_bounded R hR w
  exact integrable_rieszBoundedDensity_electronIntegrand _ (integrable_pekarFarDensity_word R hR w) B hbound y

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis

/-- Convolutions of density derivatives. -/
def pekarDensityWordConvolution (w : List (Fin 3)) (y : Spatial.EuclideanSpace3) : ℝ :=
  rieszBoundedDensityConvolution (StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w pekarSmoothDensity) y

theorem pekarDensityWordConvolution_nil : pekarDensityWordConvolution []=pekarFieldConvolutionRepresentative := rfl

theorem integrable_pekarDensityWordConvolution_integrand (w : List (Fin 3)) (y : Spatial.EuclideanSpace3) :
    Integrable (fun z => StrongCoupling.Analysis.Riesz.rieszKernel z*StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w pekarSmoothDensity (y-z)) volume := by
  obtain ⟨A,_,hA⟩ := pekarSmoothDensity_word_bounded w
  apply integrable_rieszBoundedDensityConvolution _ (integrable_pekarSmoothDensity_word w) A
  intro x
  simpa only [Real.norm_eq_abs] using hA x

theorem pekarDensityWordConvolution_bounded (w : List (Fin 3)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y, |pekarDensityWordConvolution w y| ≤ C := by
  obtain ⟨A,hA,hbound⟩ := pekarSmoothDensity_word_bounded w
  let C := A*rieszNearKernelNormMass+(1/(2*Real.pi^2))*
    (∫ x, ‖StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w pekarSmoothDensity x‖)
  have hnear := rieszNearKernelNormMass_nonneg
  have hint : 0 ≤ ∫ x, ‖StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w pekarSmoothDensity x‖ := integral_nonneg (fun _ => norm_nonneg _)
  refine ⟨C,by dsimp only [C]; exact add_nonneg (mul_nonneg hA hnear) (mul_nonneg (by positivity) hint),?_⟩
  intro y
  have hρA : ∀ x, |StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w pekarSmoothDensity x| ≤ A := by
    intro x
    simpa only [Real.norm_eq_abs] using hbound x
  have hb := rieszBoundedDensityConvolution_bound (StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w pekarSmoothDensity)
    (integrable_pekarSmoothDensity_word w) A hρA y
  change ‖pekarDensityWordConvolution w y‖ ≤ C at hb
  simpa only [Real.norm_eq_abs] using hb

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace Spatial.Analysis

theorem continuous_rieszBoundedDensityConvolution_of_exp
    (ρ : Spatial.EuclideanSpace3 → ℝ) (hρ : Continuous ρ)
    {a B : ℝ} (ha : 0 < a) (hB : 0 ≤ B)
    (hbound : ∀ x, |ρ x| ≤ B*Real.exp (-a*‖x‖)) :
    Continuous (rieszBoundedDensityConvolution ρ) := by
  rw [continuous_iff_continuousAt]
  intro y
  change Tendsto (fun x => ∫ z, StrongCoupling.Analysis.Riesz.rieszKernel z*ρ (x-z)) (𝓝 y)
    (𝓝 (∫ z, StrongCoupling.Analysis.Riesz.rieszKernel z*ρ (y-z)))
  let K : ℝ := B*Real.exp (a*(‖y‖+1))
  let g (z : Spatial.EuclideanSpace3) : ℝ := K*(‖StrongCoupling.Analysis.Riesz.rieszKernel z‖*Real.exp (-a*‖z‖))
  have hg : Integrable g volume := (integrable_rieszKernelOne_exp ha).const_mul K
  apply tendsto_integral_filter_of_dominated_convergence g
  · apply Eventually.of_forall
    intro x
    have hc : Continuous (fun z : Spatial.EuclideanSpace3 => ρ (x-z)) :=
      hρ.comp (continuous_const.sub continuous_id)
    exact StrongCoupling.Analysis.Riesz.measurable_rieszKernel.aestronglyMeasurable.mul hc.aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds y (by norm_num : (0:ℝ) < 1)] with x hx
    filter_upwards [] with z
    have hx' : dist x y ≤ 1 := (Metric.mem_ball.mp hx).le
    have hs := spatial_exp_difference_local_bound ha.le x y z hx'
    have hb : ‖ρ (x-z)‖ ≤ B*Real.exp (-a*‖x-z‖) := by
      simpa only [Real.norm_eq_abs] using hbound (x-z)
    calc
      ‖StrongCoupling.Analysis.Riesz.rieszKernel z*ρ (x-z)‖ = ‖StrongCoupling.Analysis.Riesz.rieszKernel z‖*‖ρ (x-z)‖ := norm_mul _ _
      _ ≤ ‖StrongCoupling.Analysis.Riesz.rieszKernel z‖*(B*Real.exp (-a*‖x-z‖)) := mul_le_mul_of_nonneg_left hb (norm_nonneg _)
      _ ≤ ‖StrongCoupling.Analysis.Riesz.rieszKernel z‖*(B*(Real.exp (a*(‖y‖+1))*Real.exp (-a*‖z‖))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs hB) (norm_nonneg _)
      _ = g z := by dsimp only [g,K]; ring
  · exact hg
  · filter_upwards [] with z
    have hc : Continuous (fun x : Spatial.EuclideanSpace3 => StrongCoupling.Analysis.Riesz.rieszKernel z*ρ (x-z)) :=
      continuous_const.mul (hρ.comp (continuous_id.sub continuous_const))
    exact hc.tendsto y

end Spatial.Analysis

end
end

section

noncomputable section
namespace Spatial.Analysis

theorem continuous_pekarDensityWordConvolution (w : List (Fin 3)) :
    Continuous (pekarDensityWordConvolution w) := by
  obtain ⟨a,ha,hall⟩ := exists_pekarSmoothDensity_word_exp_bounds
  obtain ⟨B,hB,hbound⟩ := hall w
  apply continuous_rieszBoundedDensityConvolution_of_exp (StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w pekarSmoothDensity)
    (coordinateWordDerivative_contDiff_infty pekarSmoothDensity pekarSmoothDensity_contDiff w).continuous ha hB
  intro x
  simpa only [Real.norm_eq_abs] using hbound x

theorem continuous_pekarFieldConvolutionRepresentative : Continuous pekarFieldConvolutionRepresentative := by
  simpa only [pekarDensityWordConvolution_nil] using continuous_pekarDensityWordConvolution []

end Spatial.Analysis

end
end

section

noncomputable section
open scoped BigOperators InnerProductSpace
namespace Spatial.Analysis
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem spatialAxis_expansion (x : Spatial.EuclideanSpace3) :
    (∑ j : Fin 3, x j • momentumAxis j)=x := by
  simpa only [EuclideanSpace.basisFun_apply,EuclideanSpace.basisFun_repr,momentumAxis] using
    (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr x

theorem spatialCoordinate_abs_le_norm (x : Spatial.EuclideanSpace3) (j : Fin 3) : |x j| ≤ ‖x‖ := by
  have h := abs_real_inner_le_norm x (momentumAxis j)
  rw [inner_momentumAxis,momentumAxis_norm,mul_one] at h
  exact h

theorem spatialAxis_clm_norm_le_sum (L : Spatial.EuclideanSpace3 →L[ℝ] F) :
    ‖L‖ ≤ ∑ j : Fin 3, ‖L (momentumAxis j)‖ := by
  apply L.opNorm_le_bound (Finset.sum_nonneg (fun _ _ => norm_nonneg _))
  intro x
  calc
    ‖L x‖ = ‖L (∑ j : Fin 3, x j • momentumAxis j)‖ := congrArg (fun z => ‖L z‖) (spatialAxis_expansion x).symm
    _ = ‖∑ j : Fin 3, x j • L (momentumAxis j)‖ := by rw [map_sum]; simp only [map_smul]
    _ ≤ ∑ j : Fin 3, ‖x j • L (momentumAxis j)‖ := norm_sum_le _ _
    _ = ∑ j : Fin 3, |x j| *‖L (momentumAxis j)‖ := by
      apply Finset.sum_congr rfl
      intro j _
      rw [norm_smul,Real.norm_eq_abs]
    _ ≤ ∑ j : Fin 3, ‖x‖*‖L (momentumAxis j)‖ := by
      apply Finset.sum_le_sum
      intro j _
      exact mul_le_mul_of_nonneg_right (spatialCoordinate_abs_le_norm x j) (norm_nonneg _)
    _ = (∑ j : Fin 3, ‖L (momentumAxis j)‖)*‖x‖ := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      ring

end Spatial.Analysis

end
end

section

noncomputable section
open scoped BigOperators
namespace Spatial.Analysis

theorem pekarSmoothDensity_word_fderiv_bound (a : ℝ)
    (hall : ∀ w : List (Fin 3), ∃ B : ℝ, 0 ≤ B ∧ ∀ x,
      ‖StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w pekarSmoothDensity x‖ ≤ B*Real.exp (-a*‖x‖))
    (w : List (Fin 3)) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x,
      ‖fderiv ℝ (StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w pekarSmoothDensity) x‖ ≤ C*Real.exp (-a*‖x‖) := by
  classical
  have hex : ∀ j : Fin 3, ∃ B : ℝ, 0 ≤ B ∧ ∀ x,
      ‖StrongCoupling.Analysis.Sobolev.coordinateWordDerivative (j::w) pekarSmoothDensity x‖ ≤ B*Real.exp (-a*‖x‖) := fun j => hall (j::w)
  choose B hB hbound using hex
  refine ⟨∑ j : Fin 3, B j,Finset.sum_nonneg (fun j _ => hB j),?_⟩
  intro x
  calc
    _ ≤ ∑ j : Fin 3, ‖fderiv ℝ (StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w pekarSmoothDensity) x (momentumAxis j)‖ :=
      spatialAxis_clm_norm_le_sum _
    _ = ∑ j : Fin 3, ‖StrongCoupling.Analysis.Sobolev.coordinateWordDerivative (j::w) pekarSmoothDensity x‖ := rfl
    _ ≤ ∑ j : Fin 3, B j*Real.exp (-a*‖x‖) := Finset.sum_le_sum (fun j _ => hbound j x)
    _ = _ := (Finset.sum_mul _ _ _).symm

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory Filter
open scoped ContDiff Topology
namespace Spatial.Analysis

theorem rieszConvolution_fderiv_data_of_exp
    (ρ : Spatial.EuclideanSpace3 → ℝ) (hρ : ContDiff ℝ ∞ ρ)
    {a B C : ℝ} (ha : 0 < a) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (h0 : ∀ x, |ρ x| ≤ B*Real.exp (-a*‖x‖))
    (h1 : ∀ x, ‖fderiv ℝ ρ x‖ ≤ C*Real.exp (-a*‖x‖))
    (y : Spatial.EuclideanSpace3) :
    Integrable (fun z => StrongCoupling.Analysis.Riesz.rieszKernel z • fderiv ℝ ρ (y-z)) volume ∧
      HasFDerivAt (rieszBoundedDensityConvolution ρ)
        (∫ z, StrongCoupling.Analysis.Riesz.rieszKernel z • fderiv ℝ ρ (y-z)) y := by
  let F (x z : Spatial.EuclideanSpace3) : ℝ := StrongCoupling.Analysis.Riesz.rieszKernel z*ρ (x-z)
  let D (x z : Spatial.EuclideanSpace3) : Spatial.EuclideanSpace3 →L[ℝ] ℝ :=
    StrongCoupling.Analysis.Riesz.rieszKernel z • fderiv ℝ ρ (x-z)
  let K : ℝ := C*Real.exp (a*(‖y‖+1))
  let g (z : Spatial.EuclideanSpace3) : ℝ := K*(‖StrongCoupling.Analysis.Riesz.rieszKernel z‖*Real.exp (-a*‖z‖))
  have hg : Integrable g volume := (integrable_rieszKernelOne_exp ha).const_mul K
  have hiExp : Integrable (fun x : Spatial.EuclideanSpace3 => B*Real.exp (-a*‖x‖)) volume := by
    simpa only [pow_zero,one_mul] using (StrongCoupling.Pekar.integrable_spatial_norm_pow_mul_exp 0 ha).const_mul B
  have hiρ : Integrable ρ volume := hiExp.mono' hρ.continuous.aestronglyMeasurable
    (Eventually.of_forall (fun x => by simpa only [Real.norm_eq_abs] using h0 x))
  have hA : ∀ x, |ρ x| ≤ B := fun x => (h0 x).trans
    ((mul_le_mul_of_nonneg_left (spatial_exp_negative_norm_le_one ha.le x) hB).trans_eq (mul_one _))
  have hFm : ∀ᶠ x in 𝓝 y, AEStronglyMeasurable (F x) volume := by
    apply Eventually.of_forall
    intro x
    have hc : Continuous (fun z : Spatial.EuclideanSpace3 => ρ (x-z)) :=
      hρ.continuous.comp (continuous_const.sub continuous_id)
    exact StrongCoupling.Analysis.Riesz.measurable_rieszKernel.aestronglyMeasurable.mul hc.aestronglyMeasurable
  have hFi : Integrable (F y) volume := integrable_rieszBoundedDensityConvolution ρ hiρ B hA y
  have hDm : AEStronglyMeasurable (D y) volume := by
    have hc : Continuous (fun z : Spatial.EuclideanSpace3 => fderiv ℝ ρ (y-z)) :=
      (hρ.continuous_fderiv (by simp)).comp (continuous_const.sub continuous_id)
    exact StrongCoupling.Analysis.Riesz.measurable_rieszKernel.aestronglyMeasurable.smul hc.aestronglyMeasurable
  have hDb : ∀ᵐ z ∂volume, ∀ x ∈ Metric.ball y 1, ‖D x z‖ ≤ g z := by
    filter_upwards [] with z
    intro x hx
    have hs := spatial_exp_difference_local_bound ha.le x y z (Metric.mem_ball.mp hx).le
    calc
      ‖D x z‖ = ‖StrongCoupling.Analysis.Riesz.rieszKernel z‖*‖fderiv ℝ ρ (x-z)‖ := norm_smul _ _
      _ ≤ ‖StrongCoupling.Analysis.Riesz.rieszKernel z‖*(C*Real.exp (-a*‖x-z‖)) := mul_le_mul_of_nonneg_left (h1 (x-z)) (norm_nonneg _)
      _ ≤ ‖StrongCoupling.Analysis.Riesz.rieszKernel z‖*(C*(Real.exp (a*(‖y‖+1))*Real.exp (-a*‖z‖))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs hC) (norm_nonneg _)
      _ = g z := by dsimp only [g,K]; ring
  have hDi : Integrable (D y) volume := hg.mono' hDm
    (hDb.mono (fun z hz => hz y (Metric.mem_ball_self (by norm_num : (0:ℝ) < 1))))
  have hdiff : ∀ᵐ z ∂volume, ∀ x ∈ Metric.ball y 1, HasFDerivAt (fun x => F x z) (D x z) x := by
    filter_upwards [] with z
    intro x _
    have hsub : HasFDerivAt (fun t : Spatial.EuclideanSpace3 => t-z)
        (ContinuousLinearMap.id ℝ Spatial.EuclideanSpace3) x := (hasFDerivAt_id x).sub_const z
    have hd := (((hρ.differentiable (by simp)) (x-z)).hasFDerivAt.comp x hsub).const_smul (StrongCoupling.Analysis.Riesz.rieszKernel z)
    simp only [Function.comp_def,ContinuousLinearMap.comp_id] at hd
    convert hd using 1
  have hd := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (Metric.ball_mem_nhds y (by norm_num : (0:ℝ) < 1)) hFm hFi hDm hDb hg hdiff
  refine ⟨hDi,?_⟩
  convert hd using 1; rfl

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis

def pekarDensityWordDerivativeMap (w : List (Fin 3)) (x : Spatial.EuclideanSpace3) :
    Spatial.EuclideanSpace3 →L[ℝ] ℝ :=
  ∫ z, StrongCoupling.Analysis.Riesz.rieszKernel z • fderiv ℝ (StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w pekarSmoothDensity) (x-z)

theorem pekarDensityWordDifferentiation (w : List (Fin 3)) (x : Spatial.EuclideanSpace3) :
    Integrable (fun z => StrongCoupling.Analysis.Riesz.rieszKernel z • fderiv ℝ (StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w pekarSmoothDensity) (x-z)) volume ∧
      HasFDerivAt (pekarDensityWordConvolution w) (pekarDensityWordDerivativeMap w x) x := by
  obtain ⟨a,ha,hall⟩ := exists_pekarSmoothDensity_word_exp_bounds
  obtain ⟨B,hB,h0⟩ := hall w
  obtain ⟨C,hC,h1⟩ := pekarSmoothDensity_word_fderiv_bound a hall w
  apply rieszConvolution_fderiv_data_of_exp (StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w pekarSmoothDensity)
    (coordinateWordDerivative_contDiff_infty pekarSmoothDensity pekarSmoothDensity_contDiff w) ha hB hC
  · intro y
    simpa only [Real.norm_eq_abs] using h0 y
  · exact h1

theorem pekarDensityWordConvolution_fderiv (w : List (Fin 3)) (x : Spatial.EuclideanSpace3) :
    fderiv ℝ (pekarDensityWordConvolution w) x=pekarDensityWordDerivativeMap w x :=
  (pekarDensityWordDifferentiation w x).2.fderiv

theorem pekarDensityWordDerivativeMap_axis (w : List (Fin 3)) (x : Spatial.EuclideanSpace3) (j : Fin 3) :
    pekarDensityWordDerivativeMap w x (momentumAxis j)=pekarDensityWordConvolution (j::w) x := by
  unfold pekarDensityWordDerivativeMap
  rw [ContinuousLinearMap.integral_apply (pekarDensityWordDifferentiation w x).1]
  rfl

end Spatial.Analysis

end
end
