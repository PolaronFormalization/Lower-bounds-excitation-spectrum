import ExcitationLowerBound.Center.Geometry.CoordinateWordLocalCongruence
import ExcitationLowerBound.Center.Geometry.SmoothRieszDensityIdentification
import StrongCoupling.Analysis.Riesz.Kernels
import StrongCoupling.Analysis.Sobolev.Derivatives
import StrongCoupling.Analysis.Sobolev.Scale
import StrongCoupling.Spatial.Analysis.SmoothTestDensity
import StrongCoupling.Spatial.Basic

/-!
# Pekar Near Density Transfer
-/

section

noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff Topology
namespace Spatial.Analysis

def pekarNearDensity (R : ℝ) (x : Spatial.EuclideanSpace3) : ℝ := StrongCoupling.Analysis.Sobolev.spatialCutoff R x*pekarSmoothDensity x
def pekarFarDensity (R : ℝ) (x : Spatial.EuclideanSpace3) : ℝ := (1-StrongCoupling.Analysis.Sobolev.spatialCutoff R x)*pekarSmoothDensity x

theorem pekarNearDensity_contDiff (R : ℝ) : ContDiff ℝ ∞ (pekarNearDensity R) :=
  (StrongCoupling.Analysis.Sobolev.spatialCutoff_contDiff R).mul pekarSmoothDensity_contDiff

theorem pekarFarDensity_contDiff (R : ℝ) : ContDiff ℝ ∞ (pekarFarDensity R) :=
  (contDiff_const.sub (StrongCoupling.Analysis.Sobolev.spatialCutoff_contDiff R)).mul pekarSmoothDensity_contDiff

theorem pekarNearDensity_hasCompactSupport (R : ℝ) (hR : 0 < R) : HasCompactSupport (pekarNearDensity R) :=
  (StrongCoupling.Analysis.Sobolev.spatialCutoff_hasCompactSupport hR).mul_right

theorem pekarNearDensity_nonneg (R : ℝ) (x : Spatial.EuclideanSpace3) : 0 ≤ pekarNearDensity R x :=
  mul_nonneg (StrongCoupling.Analysis.Sobolev.spatialCutoff_nonneg R x) (pekarSmoothDensity_pos x).le

theorem pekarNearDensity_le (R : ℝ) (x : Spatial.EuclideanSpace3) : pekarNearDensity R x ≤ pekarSmoothDensity x :=
  (mul_le_mul_of_nonneg_right (StrongCoupling.Analysis.Sobolev.spatialCutoff_le_one R x) (pekarSmoothDensity_pos x).le).trans_eq (one_mul _)

theorem integrable_pekarNearDensity (R : ℝ) (hR : 0 < R) : Integrable (pekarNearDensity R) volume :=
  (pekarNearDensity_contDiff R).continuous.integrable_of_hasCompactSupport (pekarNearDensity_hasCompactSupport R hR)

theorem integral_pekarNearDensity_le_one (R : ℝ) (hR : 0 < R) : (∫ x, pekarNearDensity R x) ≤ 1 := by
  have h := integral_mono_ae (integrable_pekarNearDensity R hR) integrable_pekarSmoothDensity
    (Eventually.of_forall (pekarNearDensity_le R))
  rw [integral_pekarSmoothDensity] at h
  exact h

theorem pekarNearDensity_support (R : ℝ) (hR : 0 < R) :
    tsupport (pekarNearDensity R) ⊆ Metric.closedBall (0 : Spatial.EuclideanSpace3) (2*R) := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right]
  by_contra hn
  have hz : StrongCoupling.Analysis.Sobolev.spatialCutoff R x=0 := StrongCoupling.Analysis.Sobolev.spatialCutoff_eq_zero hR (le_of_lt (lt_of_not_ge hn))
  exact hx (by rw [pekarNearDensity,hz,zero_mul])

theorem pekarFarDensity_zero_inside (R : ℝ) (hR : 0 < R) (x : Spatial.EuclideanSpace3) (hx : ‖x‖ ≤ R) :
    pekarFarDensity R x=0 := by
  rw [pekarFarDensity,StrongCoupling.Analysis.Sobolev.spatialCutoff_eq_one hR hx,sub_self,zero_mul]

theorem pekarFarDensity_word_zero_inside (R : ℝ) (hR : 0 < R) (w : List (Fin 3))
    (x : Spatial.EuclideanSpace3) (hx : ‖x‖ < R) : StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w (pekarFarDensity R) x=0 := by
  have hx' : x ∈ Metric.ball (0 : Spatial.EuclideanSpace3) R := by simpa only [Metric.mem_ball,dist_zero_right] using hx
  have he : pekarFarDensity R =ᶠ[𝓝 x] (fun _ => (0:ℝ)) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hx'] with z hz
    have hzn : ‖z‖ < R := by simpa only [Metric.mem_ball,dist_zero_right] using hz
    exact pekarFarDensity_zero_inside R hR z hzn.le
  have hd := coordinateWordDerivative_congr_of_eventuallyEq he w
  rw [coordinateWordDerivative_const] at hd
  simpa only [ite_self] using hd

theorem pekarSmoothDensity_word_split (R : ℝ) (w : List (Fin 3)) (x : Spatial.EuclideanSpace3) :
    StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w pekarSmoothDensity x=
      StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w (pekarNearDensity R) x+StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w (pekarFarDensity R) x := by
  have he : pekarFarDensity R=fun y => pekarSmoothDensity y-pekarNearDensity R y := by
    funext y
    dsimp only [pekarFarDensity,pekarNearDensity]
    ring
  rw [he,coordinateWordDerivative_sub pekarSmoothDensity (pekarNearDensity R)
    pekarSmoothDensity_contDiff (pekarNearDensity_contDiff R) w]
  ring

end Spatial.Analysis

end
end

section

noncomputable section
open Set
open scoped ContDiff
namespace Spatial.Analysis

theorem coordinateWordDerivative_contDiffOn_open
    (f : Spatial.EuclideanSpace3 → ℝ) (s : Set Spatial.EuclideanSpace3) (hs : IsOpen s)
    (hf : ContDiffOn ℝ ∞ f s) (w : List (Fin 3)) :
    ContDiffOn ℝ ∞ (StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w f) s := by
  induction w with
  | nil => exact hf
  | cons j w ih =>
    have hd := (contDiffOn_infty_iff_fderiv_of_isOpen hs).mp ih |>.2
    exact hd.clm_apply contDiffOn_const

theorem rieszKernelOne_contDiffOn_punctured :
    ContDiffOn ℝ ∞ StrongCoupling.Analysis.Riesz.rieszKernel ({0}ᶜ : Set Spatial.EuclideanSpace3) := by
  change ContDiffOn ℝ ∞ (fun z : Spatial.EuclideanSpace3 => 1/(2*Real.pi^2*‖z‖^2)) {0}ᶜ
  apply contDiffOn_const.div (contDiffOn_const.mul (contDiff_norm_sq ℝ).contDiffOn)
  intro z hz
  have hne : z ≠ 0 := hz
  exact mul_ne_zero (by positivity) (pow_ne_zero 2 (norm_ne_zero_iff.mpr hne))

theorem rieszKernelOne_word_contDiffOn_punctured (w : List (Fin 3)) :
    ContDiffOn ℝ ∞ (StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w StrongCoupling.Analysis.Riesz.rieszKernel) ({0}ᶜ : Set Spatial.EuclideanSpace3) :=
  coordinateWordDerivative_contDiffOn_open StrongCoupling.Analysis.Riesz.rieszKernel {0}ᶜ isClosed_singleton.isOpen_compl
    rieszKernelOne_contDiffOn_punctured w

end Spatial.Analysis

end
end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace Spatial.Analysis

def rieszRegularizedKernel (δ : ℝ) (x : Spatial.EuclideanSpace3) : ℝ :=
  (1-StrongCoupling.Analysis.Sobolev.spatialCutoff δ x)*StrongCoupling.Analysis.Riesz.rieszKernel x

theorem rieszRegularizedKernel_zero (δ : ℝ) (hδ : 0 < δ) (x : Spatial.EuclideanSpace3)
    (hx : ‖x‖ ≤ δ) : rieszRegularizedKernel δ x=0 := by
  rw [rieszRegularizedKernel,StrongCoupling.Analysis.Sobolev.spatialCutoff_eq_one hδ hx,sub_self,zero_mul]

theorem rieszRegularizedKernel_contDiff (δ : ℝ) (hδ : 0 < δ) :
    ContDiff ℝ ∞ (rieszRegularizedKernel δ) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  change ContDiffAt ℝ ∞ (fun z : Spatial.EuclideanSpace3 => (1-StrongCoupling.Analysis.Sobolev.spatialCutoff δ z)*StrongCoupling.Analysis.Riesz.rieszKernel z) x
  by_cases hx : x=0
  · subst x
    have hc : ContDiffAt ℝ ∞ (fun _ : Spatial.EuclideanSpace3 => (0:ℝ)) 0 := contDiffAt_const
    apply hc.congr_of_eventuallyEq
    filter_upwards [Metric.ball_mem_nhds (0 : Spatial.EuclideanSpace3) hδ] with z hz
    have hzn : ‖z‖ < δ := by simpa only [Metric.mem_ball,dist_zero_right] using hz
    rw [StrongCoupling.Analysis.Sobolev.spatialCutoff_eq_one hδ hzn.le,sub_self,zero_mul]
  · have hs : ({0}ᶜ : Set Spatial.EuclideanSpace3) ∈ 𝓝 x :=
      isClosed_singleton.isOpen_compl.mem_nhds hx
    have hl : ContDiffAt ℝ ∞ (fun z : Spatial.EuclideanSpace3 => 1-StrongCoupling.Analysis.Sobolev.spatialCutoff δ z) x :=
      (contDiff_const.sub (StrongCoupling.Analysis.Sobolev.spatialCutoff_contDiff δ)).contDiffAt
    have hr : ContDiffAt ℝ ∞ StrongCoupling.Analysis.Riesz.rieszKernel x := rieszKernelOne_contDiffOn_punctured.contDiffAt hs
    exact hl.mul hr

end Spatial.Analysis

end
end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace Spatial.Analysis

theorem rieszRegularizedKernel_eventually_eq (δ : ℝ) (hδ : 0 < δ) (x : Spatial.EuclideanSpace3)
    (hx : 2*δ < ‖x‖) : rieszRegularizedKernel δ =ᶠ[𝓝 x] StrongCoupling.Analysis.Riesz.rieszKernel := by
  filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with z hz
  rw [rieszRegularizedKernel,StrongCoupling.Analysis.Sobolev.spatialCutoff_eq_zero hδ hz.le,sub_zero,one_mul]

theorem rieszRegularizedKernel_word_eq (δ : ℝ) (hδ : 0 < δ) (w : List (Fin 3))
    (x : Spatial.EuclideanSpace3) (hx : 2*δ < ‖x‖) :
    StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w (rieszRegularizedKernel δ) x=StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w StrongCoupling.Analysis.Riesz.rieszKernel x :=
  coordinateWordDerivative_congr_of_eventuallyEq (rieszRegularizedKernel_eventually_eq δ hδ x hx) w

end Spatial.Analysis

end
end

section

noncomputable section
open Filter
open scoped Topology
namespace Spatial.Analysis
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem coordinateWordDerivative_append (v w : List (Fin 3)) (f : Spatial.EuclideanSpace3 → F) :
    StrongCoupling.Analysis.Sobolev.coordinateWordDerivative (v++w) f=StrongCoupling.Analysis.Sobolev.coordinateWordDerivative v (StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w f) := by
  induction v with
  | nil => rfl
  | cons j v ih =>
    change (fun x => fderiv ℝ (StrongCoupling.Analysis.Sobolev.coordinateWordDerivative (v++w) f) x (momentumAxis j))=_
    rw [ih]
    rfl

theorem coordinateWordDerivative_tsupport_subset (f : Spatial.EuclideanSpace3 → F) (w : List (Fin 3)) :
    tsupport (StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w f) ⊆ tsupport f := by
  induction w with
  | nil => exact Set.Subset.rfl
  | cons j w ih =>
    change tsupport (fun x => fderiv ℝ (StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w f) x (momentumAxis j)) ⊆ tsupport f
    exact (tsupport_fderiv_apply_subset (f := StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w f) ℝ (momentumAxis j)).trans ih

theorem coordinateWordDerivative_hasCompactSupport (f : Spatial.EuclideanSpace3 → F)
    (hf : HasCompactSupport f) (w : List (Fin 3)) : HasCompactSupport (StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w f) := by
  induction w with
  | nil => exact hf
  | cons j w ih => exact ih.fderiv_apply ℝ (momentumAxis j)

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped ContDiff
namespace Spatial.Analysis

theorem compact_coordinate_ibp_real (f g : Spatial.EuclideanSpace3 → ℝ)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hcf : HasCompactSupport f) (j : Fin 3) :
    (∫ x, g x*fderiv ℝ f x (momentumAxis j))= -(∫ x, fderiv ℝ g x (momentumAxis j)*f x) := by
  have hDf : Continuous (fun x => fderiv ℝ f x (momentumAxis j)) :=
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hDg : Continuous (fun x => fderiv ℝ g x (momentumAxis j)) :=
    (hg.continuous_fderiv (by simp)).clm_apply continuous_const
  have h1 : Integrable (fun x => fderiv ℝ g x (momentumAxis j)*f x) volume :=
    (hDg.mul hf.continuous).integrable_of_hasCompactSupport hcf.mul_left
  have h2 : Integrable (fun x => g x*fderiv ℝ f x (momentumAxis j)) volume :=
    (hg.continuous.mul hDf).integrable_of_hasCompactSupport (hcf.fderiv_apply ℝ (momentumAxis j)).mul_left
  have h0 : Integrable (fun x => g x*f x) volume :=
    (hg.continuous.mul hf.continuous).integrable_of_hasCompactSupport hcf.mul_left
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h1 h2 h0
    (fun x _ => (hg.differentiable (by simp)) x) (fun x _ => (hf.differentiable (by simp)) x)

/-- The reverse word and sign are literal; only the density factor is compact. -/
theorem compact_word_ibp_real (f g : Spatial.EuclideanSpace3 → ℝ)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hcf : HasCompactSupport f) (w : List (Fin 3)) :
    (∫ x, g x*StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w f x)=
      (-1:ℝ)^w.length*(∫ x, StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w.reverse g x*f x) := by
  induction w generalizing g with
  | nil =>
    simp only [StrongCoupling.Analysis.Sobolev.coordinateWordDerivative,List.map_nil,ContDiff.orderedDirectionalDerivative,
      List.length_nil,List.reverse_nil,pow_zero,one_mul]
  | cons j w ih =>
    let g' := StrongCoupling.Analysis.Sobolev.coordinateWordDerivative [j] g
    have hg' : ContDiff ℝ ∞ g' := coordinateWordDerivative_contDiff_infty g hg [j]
    change (∫ x, g x*fderiv ℝ (StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w f) x (momentumAxis j))=_
    calc
      _ = -(∫ x, g' x*StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w f x) :=
        compact_coordinate_ibp_real (StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w f) g
          (coordinateWordDerivative_contDiff_infty f hf w) hg
          (coordinateWordDerivative_hasCompactSupport f hcf w) j
      _ = -((-1:ℝ)^w.length*(∫ x, StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w.reverse g' x*f x)) := congrArg Neg.neg (ih g' hg')
      _ = _ := by
        rw [List.length_cons,List.reverse_cons,coordinateWordDerivative_append,pow_succ]
        dsimp only [g']
        ring

end Spatial.Analysis

end
end

section

noncomputable section
open scoped ContDiff
namespace Spatial.Analysis

theorem coordinateWordDerivative_sub_left
    (f : Spatial.EuclideanSpace3 → ℝ) (hf : ContDiff ℝ ∞ f)
    (y : Spatial.EuclideanSpace3) (w : List (Fin 3)) :
    StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w (fun x => f (y-x))=fun x =>
      (-1:ℝ)^w.length*StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w f (y-x) := by
  induction w with
  | nil =>
    simp only [StrongCoupling.Analysis.Sobolev.coordinateWordDerivative,List.map_nil,ContDiff.orderedDirectionalDerivative,
      List.length_nil,pow_zero,one_mul]
  | cons j w ih =>
    let g := StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w f
    have hg : ContDiff ℝ ∞ g := coordinateWordDerivative_contDiff_infty f hf w
    change (fun x => fderiv ℝ (StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w (fun x => f (y-x))) x (momentumAxis j))=_
    rw [ih]
    funext x
    have hs : HasFDerivAt (fun z : Spatial.EuclideanSpace3 => y-z)
        (-ContinuousLinearMap.id ℝ Spatial.EuclideanSpace3) x := (hasFDerivAt_id x).const_sub y
    have hd := (((hg.differentiable (by simp)) (y-x)).hasFDerivAt.comp x hs).const_smul ((-1:ℝ)^w.length)
    have he : fderiv ℝ (fun z => (-1:ℝ)^w.length*g (y-z)) x=
        ((-1:ℝ)^w.length) • (fderiv ℝ g (y-x)).comp (-ContinuousLinearMap.id ℝ _) := by
      convert hd.fderiv using 1; rfl
    change fderiv ℝ (fun z => (-1:ℝ)^w.length*g (y-z)) x (momentumAxis j)=
      (-1:ℝ)^(j::w).length*fderiv ℝ g (y-x) (momentumAxis j)
    rw [he,smul_apply,ContinuousLinearMap.comp_apply,
      neg_apply,ContinuousLinearMap.id_apply,map_neg,smul_eq_mul,List.length_cons,pow_succ]
    ring

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped ContDiff
namespace Spatial.Analysis

theorem compact_convolution_word_transfer (f g : Spatial.EuclideanSpace3 → ℝ)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hcf : HasCompactSupport f)
    (y : Spatial.EuclideanSpace3) (w : List (Fin 3)) :
    (∫ x, g (y-x)*StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w f x)=
      ∫ x, StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w.reverse g (y-x)*f x := by
  have he := compact_word_ibp_real f (fun x => g (y-x)) hf
    (hg.comp (contDiff_const.sub contDiff_id)) hcf w
  rw [coordinateWordDerivative_sub_left g hg y w.reverse,List.length_reverse] at he
  have hI : (∫ x, ((-1:ℝ)^w.length*StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w.reverse g (y-x))*f x)=
      (-1:ℝ)^w.length*(∫ x, StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w.reverse g (y-x)*f x) := by
    simp_rw [mul_assoc]
    rw [integral_const_mul]
  have hs : (-1:ℝ)^w.length*(-1:ℝ)^w.length=1 := by rw [←mul_pow]; norm_num
  rw [hI,←mul_assoc,hs,one_mul] at he
  exact he

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped ContDiff
namespace Spatial.Analysis

/-- Move derivatives off a compact density whose support stays away from the
kernel pole. The regularization is removed by exact equality on actual support. -/
theorem riesz_compact_word_transfer (δ : ℝ) (hδ : 0 < δ)
    (f : Spatial.EuclideanSpace3 → ℝ) (hf : ContDiff ℝ ∞ f) (hcf : HasCompactSupport f)
    (y : Spatial.EuclideanSpace3)
    (hsep : ∀ x ∈ tsupport f, 2*δ < ‖y-x‖) (w : List (Fin 3)) :
    Integrable (fun x => StrongCoupling.Analysis.Riesz.rieszKernel (y-x)*StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w f x) volume ∧
    Integrable (fun x => StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w.reverse StrongCoupling.Analysis.Riesz.rieszKernel (y-x)*f x) volume ∧
    (∫ x, StrongCoupling.Analysis.Riesz.rieszKernel (y-x)*StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w f x)=
      ∫ x, StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w.reverse StrongCoupling.Analysis.Riesz.rieszKernel (y-x)*f x := by
  let g := rieszRegularizedKernel δ
  have hg : ContDiff ℝ ∞ g := rieszRegularizedKernel_contDiff δ hδ
  have hL : (fun x => StrongCoupling.Analysis.Riesz.rieszKernel (y-x)*StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w f x)=
      (fun x => g (y-x)*StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w f x) := by
    funext x
    by_cases hx : StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w f x=0
    · rw [hx,mul_zero,mul_zero]
    · have hxs : x ∈ tsupport f := (coordinateWordDerivative_tsupport_subset f w) (subset_tsupport _ hx)
      have he := (rieszRegularizedKernel_eventually_eq δ hδ (y-x) (hsep x hxs)).self_of_nhds
      change StrongCoupling.Analysis.Riesz.rieszKernel (y-x)*StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w f x=
        rieszRegularizedKernel δ (y-x)*StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w f x
      rw [he]
  have hR : (fun x => StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w.reverse StrongCoupling.Analysis.Riesz.rieszKernel (y-x)*f x)=
      (fun x => StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w.reverse g (y-x)*f x) := by
    funext x
    by_cases hx : f x=0
    · rw [hx,mul_zero,mul_zero]
    · have hxs : x ∈ tsupport f := subset_tsupport _ hx
      change StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w.reverse StrongCoupling.Analysis.Riesz.rieszKernel (y-x)*f x=
        StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w.reverse (rieszRegularizedKernel δ) (y-x)*f x
      rw [rieszRegularizedKernel_word_eq δ hδ w.reverse (y-x) (hsep x hxs)]
  have hLi : Integrable (fun x => g (y-x)*StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w f x) volume :=
    ((hg.continuous.comp (continuous_const.sub continuous_id)).mul
      (coordinateWordDerivative_contDiff_infty f hf w).continuous).integrable_of_hasCompactSupport
        (coordinateWordDerivative_hasCompactSupport f hcf w).mul_left
  have hRi : Integrable (fun x => StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w.reverse g (y-x)*f x) volume :=
    (((coordinateWordDerivative_contDiff_infty g hg w.reverse).continuous.comp
      (continuous_const.sub continuous_id)).mul hf.continuous).integrable_of_hasCompactSupport hcf.mul_left
  refine ⟨?_,?_,?_⟩
  · rw [hL]
    exact hLi
  · rw [hR]
    exact hRi
  · rw [hL,hR]
    exact compact_convolution_word_transfer f g hf hg hcf y w

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis

theorem pekarNearDensity_kernel_separation (R : ℝ) (hR : 0 < R)
    (y : Spatial.EuclideanSpace3) (hy : 4*R ≤ ‖y‖) :
    ∀ x ∈ tsupport (pekarNearDensity R), 2*(R/2) < ‖y-x‖ := by
  intro x hx
  have hxs := pekarNearDensity_support R hR hx
  have hxn : ‖x‖ ≤ 2*R := by simpa only [Metric.mem_closedBall,dist_zero_right] using hxs
  have ht : ‖y‖ ≤ ‖y-x‖+‖x‖ := by
    calc
      _ = ‖(y-x)+x‖ := congrArg norm (sub_add_cancel y x).symm
      _ ≤ _ := norm_add_le _ _
  linarith only [hR,hy,hxn,ht]

theorem pekarNearDensity_word_transfer (R : ℝ) (hR : 0 < R)
    (y : Spatial.EuclideanSpace3) (hy : 4*R ≤ ‖y‖) (w : List (Fin 3)) :
    Integrable (fun x => StrongCoupling.Analysis.Riesz.rieszKernel (y-x)*StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w (pekarNearDensity R) x) volume ∧
    Integrable (fun x => StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w.reverse StrongCoupling.Analysis.Riesz.rieszKernel (y-x)*pekarNearDensity R x) volume ∧
    (∫ x, StrongCoupling.Analysis.Riesz.rieszKernel (y-x)*StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w (pekarNearDensity R) x)=
      ∫ x, StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w.reverse StrongCoupling.Analysis.Riesz.rieszKernel (y-x)*pekarNearDensity R x :=
  riesz_compact_word_transfer (R/2) (half_pos hR) (pekarNearDensity R)
    (pekarNearDensity_contDiff R) (pekarNearDensity_hasCompactSupport R hR) y
    (pekarNearDensity_kernel_separation R hR y hy) w

end Spatial.Analysis

end
end
