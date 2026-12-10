import ExcitationLowerBound.Center.Geometry.CoordinateWordLocalCongruence
import ExcitationLowerBound.Center.Geometry.PekarDensityWordDifferentiation
import ExcitationLowerBound.Center.Geometry.PekarNearDensityTransfer
import StrongCoupling.Analysis.Riesz.Kernels
import StrongCoupling.Analysis.Sobolev.Derivatives
import StrongCoupling.Classical.Decay.Comparison
import StrongCoupling.Spatial.Analysis.SmoothTestDensity

/-!
# Polynomial Exponential Bound
-/

section

noncomputable section
open scoped InnerProductSpace BigOperators
namespace Spatial.Analysis

def spatialAxisCovector (j : Fin 3) : Spatial.EuclideanSpace3 →L[ℝ] ℝ := innerSL ℝ (momentumAxis j)

theorem spatialAxisCovector_apply (j : Fin 3) (x : Spatial.EuclideanSpace3) : spatialAxisCovector j x=x j := by
  rw [spatialAxisCovector,innerSL_apply_apply,real_inner_comm,inner_momentumAxis]

theorem spatialAxis_real_clm_expansion (L : Spatial.EuclideanSpace3 →L[ℝ] ℝ) :
    L=∑ j : Fin 3, L (momentumAxis j) • spatialAxisCovector j := by
  ext x
  simp only [sum_apply,smul_apply,spatialAxisCovector_apply,smul_eq_mul]
  have h := congrArg L (spatialAxis_expansion x)
  simp only [map_sum,map_smul,smul_eq_mul] at h
  simpa only [mul_comm] using h.symm

end Spatial.Analysis

end
end

section

noncomputable section
open scoped ContDiff BigOperators
namespace Spatial.Analysis

theorem pekarDensityWordConvolution_fderiv_expansion (w : List (Fin 3)) :
    fderiv ℝ (pekarDensityWordConvolution w)=fun x =>
      ∑ j : Fin 3, pekarDensityWordConvolution (j::w) x • spatialAxisCovector j := by
  funext x
  rw [pekarDensityWordConvolution_fderiv]
  calc
    _ = ∑ j : Fin 3, pekarDensityWordDerivativeMap w x (momentumAxis j) • spatialAxisCovector j :=
      spatialAxis_real_clm_expansion _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      rw [pekarDensityWordDerivativeMap_axis]

theorem pekarDensityWordConvolution_contDiff (w : List (Fin 3)) :
    ContDiff ℝ ∞ (pekarDensityWordConvolution w) := by
  have hall : ∀ n : ℕ, ∀ v : List (Fin 3), ContDiff ℝ n (pekarDensityWordConvolution v) := by
    intro n
    induction n with
    | zero =>
      intro v
      exact contDiff_zero.mpr (continuous_pekarDensityWordConvolution v)
    | succ n ih =>
      intro v
      rw [Nat.cast_add,Nat.cast_one]
      apply contDiff_succ_iff_fderiv.mpr
      refine ⟨fun x => (pekarDensityWordDifferentiation v x).2.differentiableAt,by simp,?_⟩
      rw [pekarDensityWordConvolution_fderiv_expansion]
      exact ContDiff.sum (fun j _ => (ih (j::v)).smul contDiff_const)
  exact contDiff_infty.mpr (fun n => hall n w)

theorem pekarFieldConvolutionRepresentative_contDiff : ContDiff ℝ ∞ pekarFieldConvolutionRepresentative := by
  simpa only [pekarDensityWordConvolution_nil] using pekarDensityWordConvolution_contDiff []

theorem pekarFieldConvolutionRepresentative_word (w : List (Fin 3)) :
    StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w pekarFieldConvolutionRepresentative=pekarDensityWordConvolution w := by
  induction w with
  | nil => exact pekarDensityWordConvolution_nil.symm
  | cons j w ih =>
    change (fun x => fderiv ℝ (StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w pekarFieldConvolutionRepresentative) x (momentumAxis j))=_
    rw [ih]
    funext x
    rw [pekarDensityWordConvolution_fderiv,pekarDensityWordDerivativeMap_axis]

theorem pekarFieldConvolutionRepresentative_word_bounded (w : List (Fin 3)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y, |StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w pekarFieldConvolutionRepresentative y| ≤ C := by
  rw [pekarFieldConvolutionRepresentative_word]
  exact pekarDensityWordConvolution_bounded w

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis

theorem pekarField_word_cutoff_split (R : ℝ) (hR : 1 ≤ R)
    (y : Spatial.EuclideanSpace3) (hy : 4*R ≤ ‖y‖) (w : List (Fin 3)) :
    StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w pekarFieldConvolutionRepresentative y =
      (∫ x, StrongCoupling.Analysis.Riesz.rieszKernel (y-x)*StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w (pekarNearDensity R) x)+
      rieszBoundedDensityConvolution (StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w (pekarFarDensity R)) y := by
  rw [pekarFieldConvolutionRepresentative_word]
  change rieszBoundedDensityConvolution (StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w pekarSmoothDensity) y = _
  rw [rieszBoundedDensityConvolution_electronIntegral,rieszBoundedDensityConvolution_electronIntegral]
  have hn := (pekarNearDensity_word_transfer R (lt_of_lt_of_le zero_lt_one hR) y hy w).1
  have hf := integrable_pekarFarDensity_word_electronIntegrand R hR w y
  rw [← integral_add hn hf]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [pekarSmoothDensity_word_split R w x,mul_add]

end Spatial.Analysis

end
end

section

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace Spatial.Analysis

theorem coordinateWordDerivative_homogeneous_punctured
    (f : Spatial.EuclideanSpace3 → ℝ) (hf : ContDiffOn ℝ ∞ f ({0}ᶜ : Set Spatial.EuclideanSpace3))
    (d : ℕ) (hhom : ∀ r : ℝ, 0 < r → ∀ x : Spatial.EuclideanSpace3, x ≠ 0 → r^d*f (r • x)=f x)
    (w : List (Fin 3)) : ∀ r : ℝ, 0 < r → ∀ x : Spatial.EuclideanSpace3, x ≠ 0 →
      r^(d+w.length)*StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w f (r • x)=StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w f x := by
  induction w with
  | nil => simpa only [List.length_nil,Nat.add_zero,StrongCoupling.Analysis.Sobolev.coordinateWordDerivative,List.map_nil,ContDiff.orderedDirectionalDerivative] using hhom
  | cons j w ih =>
    intro r hr x hx
    let g := StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w f
    let N : ℕ := d+w.length
    have hopen : IsOpen ({0}ᶜ : Set Spatial.EuclideanSpace3) := isClosed_singleton.isOpen_compl
    have hg : ContDiffOn ℝ ∞ g ({0}ᶜ : Set Spatial.EuclideanSpace3) :=
      coordinateWordDerivative_contDiffOn_open f {0}ᶜ hopen hf w
    have hrx : r • x ≠ 0 := smul_ne_zero hr.ne' hx
    have hdx := (hg.contDiffAt (hopen.mem_nhds (show x ∈ ({0}ᶜ : Set Spatial.EuclideanSpace3) from hx))).differentiableAt (by simp)
    have hdr := (hg.contDiffAt (hopen.mem_nhds (show r • x ∈ ({0}ᶜ : Set Spatial.EuclideanSpace3) from hrx))).differentiableAt (by simp)
    let S : Spatial.EuclideanSpace3 →L[ℝ] Spatial.EuclideanSpace3 := r • ContinuousLinearMap.id ℝ _
    have hs : HasFDerivAt (fun z : Spatial.EuclideanSpace3 => r • z) S x := S.hasFDerivAt
    have hl := (hdr.hasFDerivAt.comp x hs).const_smul (r^N)
    have hl' : HasFDerivAt (fun z => r^N*g (r • z))
        ((r^N) • (fderiv ℝ g (r • x)).comp S) x := by
      convert hl using 1; rfl
    have heq : g =ᶠ[𝓝 x] (fun z => r^N*g (r • z)) := by
      filter_upwards [hopen.mem_nhds (show x ∈ ({0}ᶜ : Set Spatial.EuclideanSpace3) from hx)] with z hz
      exact (ih r hr z hz).symm
    have he := congrArg (fun L : Spatial.EuclideanSpace3 →L[ℝ] ℝ => L (momentumAxis j))
      ((hl'.congr_of_eventuallyEq heq).unique hdx.hasFDerivAt)
    have he' : r^N*(r*fderiv ℝ g (r • x) (momentumAxis j))=fderiv ℝ g x (momentumAxis j) := by
      simpa only [smul_apply,ContinuousLinearMap.comp_apply,S,
        ContinuousLinearMap.id_apply,map_smul,smul_eq_mul] using he
    change r^(d+(j::w).length)*fderiv ℝ g (r • x) (momentumAxis j)=fderiv ℝ g x (momentumAxis j)
    have hlen : d+(j::w).length=N+1 := by dsimp only [N]; simp only [List.length_cons,Nat.add_assoc]
    rw [hlen,pow_succ]
    simpa only [mul_assoc] using he'

end Spatial.Analysis

end
end

section

noncomputable section
namespace Spatial.Analysis

theorem rieszKernelOne_homogeneous (r : ℝ) (hr : 0 < r)
    (x : Spatial.EuclideanSpace3) (hx : x ≠ 0) : r^2*StrongCoupling.Analysis.Riesz.rieszKernel (r • x)=StrongCoupling.Analysis.Riesz.rieszKernel x := by
  rw [StrongCoupling.Analysis.Riesz.rieszKernel,StrongCoupling.Analysis.Riesz.rieszKernel,norm_smul,Real.norm_of_nonneg hr.le,mul_pow]
  field_simp [hr.ne',norm_ne_zero_iff.mpr hx,Real.pi_ne_zero]

theorem rieszKernelOne_word_homogeneous (w : List (Fin 3)) (r : ℝ) (hr : 0 < r)
    (x : Spatial.EuclideanSpace3) (hx : x ≠ 0) :
    r^(2+w.length)*StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w StrongCoupling.Analysis.Riesz.rieszKernel (r • x)=StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w StrongCoupling.Analysis.Riesz.rieszKernel x :=
  coordinateWordDerivative_homogeneous_punctured StrongCoupling.Analysis.Riesz.rieszKernel rieszKernelOne_contDiffOn_punctured
    2 rieszKernelOne_homogeneous w r hr x hx

end Spatial.Analysis

end
end

section

noncomputable section
open Set
namespace Spatial.Analysis

/-- all ordinary kernel derivatives have the source order of homogeneity.
The constant is derived from the actual derivative on the compact unit sphere. -/
theorem rieszKernelOne_word_decay (w : List (Fin 3)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Spatial.EuclideanSpace3, x ≠ 0 →
      |StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w StrongCoupling.Analysis.Riesz.rieszKernel x| ≤ C/‖x‖^(2+w.length) := by
  have hc : ContinuousOn (StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w StrongCoupling.Analysis.Riesz.rieszKernel)
      (Metric.sphere (0 : Spatial.EuclideanSpace3) 1) := by
    apply (rieszKernelOne_word_contDiffOn_punctured w).continuousOn.mono
    intro z hz
    have hn : ‖z‖=1 := by simpa only [Metric.mem_sphere,dist_zero_right] using hz
    have hne : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hn]; norm_num)
    exact hne
  obtain ⟨B,hB⟩ := (isCompact_sphere (0 : Spatial.EuclideanSpace3) (1:ℝ)).exists_bound_of_continuousOn hc
  refine ⟨max 0 B,le_max_left _ _,?_⟩
  intro x hx
  let r : ℝ := ‖x‖
  let u : Spatial.EuclideanSpace3 := r⁻¹ • x
  have hr : 0 < r := norm_pos_iff.mpr hx
  have hu : ‖u‖=1 := by
    change ‖‖x‖⁻¹ • x‖=1
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; norm_num)
  have hru : r • u=x := by
    dsimp only [u]
    rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
  have hh := rieszKernelOne_word_homogeneous w r hr u hu0
  rw [hru] at hh
  have hb : |StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w StrongCoupling.Analysis.Riesz.rieszKernel u| ≤ B := by
    simpa only [Real.norm_eq_abs] using hB u (by simpa only [Metric.mem_sphere,dist_zero_right] using hu)
  apply (le_div_iff₀ (pow_pos hr (2+w.length))).mpr
  calc
    |StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w StrongCoupling.Analysis.Riesz.rieszKernel x| * r^(2+w.length) =
        |r^(2+w.length)*StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w StrongCoupling.Analysis.Riesz.rieszKernel x| := by
          rw [abs_mul,abs_of_pos (pow_pos hr _)]; ring
    _ = |StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w StrongCoupling.Analysis.Riesz.rieszKernel u| := congrArg abs hh
    _ ≤ B := hb
    _ ≤ max 0 B := le_max_right _ _

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory Filter
namespace Spatial.Analysis

theorem pekarNearDensity_word_bound (w : List (Fin 3)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R → ∀ y : Spatial.EuclideanSpace3, 4*R ≤ ‖y‖ →
      |∫ x, StrongCoupling.Analysis.Riesz.rieszKernel (y-x)*StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w (pekarNearDensity R) x| ≤ C/‖y‖^(2+w.length) := by
  obtain ⟨K,hK,hkernel⟩ := rieszKernelOne_word_decay w.reverse
  let d : ℕ := 2+w.length
  let C : ℝ := (2:ℝ)^d*K
  refine ⟨C,by dsimp only [C]; positivity,?_⟩
  intro R hR y hy
  have hyn : 0 < ‖y‖ := by linarith only [hR,hy]
  rw [(pekarNearDensity_word_transfer R hR y hy w).2.2]
  let M : ℝ := K/(‖y‖/2)^d
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hb (x : Spatial.EuclideanSpace3) :
      ‖StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w.reverse StrongCoupling.Analysis.Riesz.rieszKernel (y-x)*pekarNearDensity R x‖ ≤ M*pekarNearDensity R x := by
    by_cases hx : pekarNearDensity R x=0
    · rw [hx,mul_zero,norm_zero,mul_zero]
    · have hxs := pekarNearDensity_support R hR (subset_tsupport _ hx)
      have hxn : ‖x‖ ≤ 2*R := by simpa only [Metric.mem_closedBall,dist_zero_right] using hxs
      have ht : ‖y‖ ≤ ‖y-x‖+‖x‖ := by
        calc
          _ = ‖(y-x)+x‖ := congrArg norm (sub_add_cancel y x).symm
          _ ≤ _ := norm_add_le _ _
      have hd : ‖y‖/2 ≤ ‖y-x‖ := by linarith only [hy,hxn,ht]
      have hz : y-x ≠ 0 := norm_pos_iff.mp ((half_pos hyn).trans_le hd)
      have hk := hkernel (y-x) hz
      rw [List.length_reverse] at hk
      have hp : (‖y‖/2)^d ≤ ‖y-x‖^d := pow_le_pow_left₀ (half_pos hyn).le hd d
      have hc : K/‖y-x‖^d ≤ M := div_le_div_of_nonneg_left hK (pow_pos (half_pos hyn) d) hp
      rw [norm_mul,Real.norm_eq_abs,Real.norm_of_nonneg (pekarNearDensity_nonneg R x)]
      exact mul_le_mul_of_nonneg_right (hk.trans hc) (pekarNearDensity_nonneg R x)
  have hv := norm_integral_le_of_norm_le ((integrable_pekarNearDensity R hR).const_mul M) (Eventually.of_forall hb)
  rw [integral_const_mul] at hv
  have hv' := hv.trans ((mul_le_mul_of_nonneg_left (integral_pekarNearDensity_le_one R hR) hM).trans_eq (mul_one _))
  have he : M=C/‖y‖^d := by
    dsimp only [M,C]
    rw [div_pow,div_div_eq_mul_div]
    ring
  rw [he] at hv'
  simpa only [Real.norm_eq_abs] using hv'

end Spatial.Analysis

end
end

section

noncomputable section
namespace Spatial.Analysis

theorem pekarFarDensity_word_radius_majorant :
    ∃ a : ℝ, 0 < a ∧ ∀ w : List (Fin 3), ∃ B : ℝ, 0 ≤ B ∧
      ∀ R : ℝ, 1 ≤ R → ∀ x : Spatial.EuclideanSpace3,
        ‖StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w (pekarFarDensity R) x‖ ≤
          B*Real.exp (-a*R)*Real.exp (-a*‖x‖) := by
  obtain ⟨a,ha,hall⟩ := pekarFarDensity_word_uniform_exponential
  refine ⟨a/2,half_pos ha,?_⟩
  intro w
  obtain ⟨B,hB,hbound⟩ := hall w
  refine ⟨B,hB,?_⟩
  intro R hR x
  by_cases hx : ‖x‖ < R
  · rw [pekarFarDensity_word_zero_inside R (lt_of_lt_of_le zero_lt_one hR) w x hx,norm_zero]
    positivity
  · have hm := mul_le_mul_of_nonneg_left (le_of_not_gt hx) ha.le
    have he : Real.exp (-a*‖x‖) ≤ Real.exp (-(a/2)*R)*Real.exp (-(a/2)*‖x‖) := by
      rw [←Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith only [hm]
    exact (hbound R hR x).trans ((mul_le_mul_of_nonneg_left he hB).trans_eq (by ring))

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory Filter
namespace Spatial.Analysis

theorem rieszBoundedDensityConvolution_radius_bound
    (ρ : Spatial.EuclideanSpace3 → ℝ) (hρ : Continuous ρ)
    {a B R : ℝ} (ha : 0 < a) (hB : 0 ≤ B)
    (hmajorant : ∀ x, |ρ x| ≤ B*Real.exp (-a*R)*Real.exp (-a*‖x‖))
    (y : Spatial.EuclideanSpace3) :
    |rieszBoundedDensityConvolution ρ y| ≤
      B*(rieszNearKernelNormMass+(1/(2*Real.pi^2))*(∫ x : Spatial.EuclideanSpace3, Real.exp (-a*‖x‖)))*Real.exp (-a*R) := by
  let A : ℝ := B*Real.exp (-a*R)
  have hA : 0 ≤ A := mul_nonneg hB (Real.exp_pos _).le
  have hpoint (x : Spatial.EuclideanSpace3) : ‖ρ x‖ ≤ A*Real.exp (-a*‖x‖) := by
    simpa only [Real.norm_eq_abs,A] using hmajorant x
  have hiExp : Integrable (fun x : Spatial.EuclideanSpace3 => A*Real.exp (-a*‖x‖)) volume := by
    simpa only [pow_zero,one_mul] using (StrongCoupling.Pekar.integrable_spatial_norm_pow_mul_exp 0 ha).const_mul A
  have hiρ : Integrable ρ volume := hiExp.mono' hρ.aestronglyMeasurable (Eventually.of_forall hpoint)
  have hL1 := integral_mono_ae hiρ.norm hiExp (Eventually.of_forall hpoint)
  rw [integral_const_mul] at hL1
  have hAb : ∀ x, |ρ x| ≤ A := by
    intro x
    have h := (hpoint x).trans ((mul_le_mul_of_nonneg_left
      (spatial_exp_negative_norm_le_one ha.le x) hA).trans_eq (mul_one _))
    simpa only [Real.norm_eq_abs] using h
  have hb := rieszBoundedDensityConvolution_bound ρ hiρ A hAb y
  rw [Real.norm_eq_abs] at hb
  calc
    _ ≤ A*rieszNearKernelNormMass+(1/(2*Real.pi^2))*(∫ x, ‖ρ x‖) := hb
    _ ≤ A*rieszNearKernelNormMass+(1/(2*Real.pi^2))*(A*(∫ x : Spatial.EuclideanSpace3, Real.exp (-a*‖x‖))) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hL1 (by positivity))
    _ = _ := by dsimp only [A]; ring

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis

theorem pekarFarDensity_word_convolution_bound :
    ∃ a : ℝ, 0 < a ∧ ∀ w : List (Fin 3), ∃ C : ℝ, 0 ≤ C ∧
      ∀ R : ℝ, 1 ≤ R → ∀ y : Spatial.EuclideanSpace3,
        |rieszBoundedDensityConvolution (StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w (pekarFarDensity R)) y| ≤ C*Real.exp (-a*R) := by
  obtain ⟨a,ha,hall⟩ := pekarFarDensity_word_radius_majorant
  refine ⟨a,ha,?_⟩
  intro w
  obtain ⟨B,hB,hbound⟩ := hall w
  let C : ℝ := B*(rieszNearKernelNormMass+(1/(2*Real.pi^2))*
    (∫ x : Spatial.EuclideanSpace3, Real.exp (-a*‖x‖)))
  have hnear := rieszNearKernelNormMass_nonneg
  have hint : 0 ≤ ∫ x : Spatial.EuclideanSpace3, Real.exp (-a*‖x‖) := integral_nonneg (fun _ => (Real.exp_pos _).le)
  refine ⟨C,by dsimp only [C]; exact mul_nonneg hB (add_nonneg hnear (mul_nonneg (by positivity) hint)),?_⟩
  intro R hR y
  have hρc := (coordinateWordDerivative_contDiff_infty (pekarFarDensity R) (pekarFarDensity_contDiff R) w).continuous
  apply rieszBoundedDensityConvolution_radius_bound _ hρc ha hB
  intro x
  simpa only [Real.norm_eq_abs] using hbound R hR x

end Spatial.Analysis

end
end

section

noncomputable section
namespace Spatial.Analysis

theorem pekarField_word_large_radius :
    ∃ a : ℝ, 0 < a ∧ ∀ w : List (Fin 3), ∃ P Q : ℝ, 0 ≤ P ∧ 0 ≤ Q ∧
      ∀ y : Spatial.EuclideanSpace3, 4 ≤ ‖y‖ →
        |StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w pekarFieldConvolutionRepresentative y| ≤
          P/‖y‖^(2+w.length)+Q*Real.exp (-a*‖y‖) := by
  obtain ⟨b,hb,hfar⟩ := pekarFarDensity_word_convolution_bound
  refine ⟨b/4,by positivity,?_⟩
  intro w
  obtain ⟨P,hP,hnear⟩ := pekarNearDensity_word_bound w
  obtain ⟨Q,hQ,hQb⟩ := hfar w
  refine ⟨P,Q,hP,hQ,?_⟩
  intro y hy
  have hR : 1 ≤ ‖y‖/4 := by linarith only [hy]
  have hsep : 4*(‖y‖/4) ≤ ‖y‖ := by linarith
  rw [pekarField_word_cutoff_split (‖y‖/4) hR y hsep w]
  have hn := hnear (‖y‖/4) (lt_of_lt_of_le zero_lt_one hR) y hsep
  have hf := hQb (‖y‖/4) hR y
  have he : -b*(‖y‖/4)=-(b/4)*‖y‖ := by ring
  rw [he] at hf
  exact (abs_add_le _ _).trans (add_le_add hn hf)

end Spatial.Analysis

end
end

section

noncomputable section
open Filter
namespace Spatial.Analysis

theorem polynomial_exp_neg_uniform_bound (d : ℕ) (a : ℝ) (ha : 0 < a) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ r : ℝ, 1 ≤ r → r^d*Real.exp (-a*r) ≤ M := by
  have ht : Tendsto (fun r : ℝ => r^d*Real.exp (-a*r)) atTop (nhds 0) := by
    simpa only [Real.rpow_natCast] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (d : ℝ) a ha
  obtain ⟨A,hA⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)))
  have hc : Continuous (fun r : ℝ => r^d*Real.exp (-a*r)) :=
    (continuous_id.pow d).mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (1:ℝ) (max 1 A)) hc.continuousOn
  refine ⟨max 1 B,le_trans zero_le_one (le_max_left _ _),?_⟩
  intro r hr
  by_cases hAr : A ≤ r
  · exact (hA r hAr).le.trans (le_max_left _ _)
  · exact (le_abs_self _).trans ((hB r ⟨hr,(le_of_not_ge hAr).trans (le_max_right _ _)⟩).trans (le_max_right _ _))

end Spatial.Analysis

end
end
