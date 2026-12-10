import ExcitationLowerBound.Center.Measure.CollectiveCenterInsertionAlgebra
import StrongCoupling.Analysis.Riesz.HeatKernel
import StrongCoupling.Spatial.Analysis.L2Quotient
import StrongCoupling.Spatial.Analysis.Shear
import StrongCoupling.Spatial.Analysis.SmoothTestDensity
import StrongCoupling.Spatial.Fock.HilbertValuedSectors
import StrongCoupling.Spatial.Fourier.ConfigurationTranslations
import StrongCoupling.Spatial.Fourier.PhononMomentum

/-!
# Center Lift Sector
-/

section

noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace Spatial.Analysis
open Spatial.Bosons

def configurationProductShear (n : ℕ) :
    Spatial.EuclideanSpace3 × Coordinates n ≃ᵐ Spatial.EuclideanSpace3 × Coordinates n where
  toFun p := (p.1,configurationShift n p.1 p.2)
  invFun p := (p.1,fun i => p.2 i+p.1)
  left_inv p := by
    apply Prod.ext
    · rfl
    · funext i
      change (p.2 i-p.1)+p.1=p.2 i
      abel
  right_inv p := by
    apply Prod.ext
    · rfl
    · funext i
      change (p.2 i+p.1)-p.1=p.2 i
      abel
  measurable_toFun := by
    have hm : Measurable (fun p : Spatial.EuclideanSpace3 × Coordinates n => configurationShift n p.1 p.2) := by
      apply Measurable.of_eval
      intro i
      exact ((measurable_pi_apply i).comp measurable_snd).sub measurable_fst
    exact measurable_fst.prodMk hm
  measurable_invFun := by
    have hm : Measurable (fun p : Spatial.EuclideanSpace3 × Coordinates n => fun i => p.2 i+p.1) := by
      apply Measurable.of_eval
      intro i
      exact ((measurable_pi_apply i).comp measurable_snd).add measurable_fst
    exact measurable_fst.prodMk hm

theorem configurationProductShear_lintegral (n : ℕ)
    (f : Spatial.EuclideanSpace3 × Coordinates n → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ p, f (configurationProductShear n p) ∂(volume.prod (sectorMeasure n)))=
      ∫⁻ p, f p ∂(volume.prod (sectorMeasure n)) := by
  have h₁ := lintegral_prod (μ := (volume : Measure Spatial.EuclideanSpace3)) (ν := sectorMeasure n)
    (fun p => f (configurationProductShear n p)) (hf.comp (configurationProductShear n).measurable).aemeasurable
  have h₂ := lintegral_prod (μ := (volume : Measure Spatial.EuclideanSpace3)) (ν := sectorMeasure n) f hf.aemeasurable
  rw [h₁,h₂]
  apply lintegral_congr
  intro x
  exact (configurationShift_preserving n x).lintegral_comp (hf.comp (measurable_const.prodMk measurable_id))

theorem configurationProductShear_preserving (n : ℕ) :
    MeasurePreserving (configurationProductShear n)
      ((volume : Measure Spatial.EuclideanSpace3).prod (sectorMeasure n))
      ((volume : Measure Spatial.EuclideanSpace3).prod (sectorMeasure n)) where
  measurable := (configurationProductShear n).measurable
  map_eq := by
    let μ := (volume : Measure Spatial.EuclideanSpace3).prod (sectorMeasure n)
    let e := configurationProductShear n
    apply Measure.ext
    intro s hs
    rw [Measure.map_apply e.measurable hs]
    change μ (e ⁻¹' s)=μ s
    calc
      _ = ∫⁻ p, (e ⁻¹' s).indicator (fun _ => (1:ℝ≥0∞)) p ∂μ :=
        (lintegral_indicator_one (hs.preimage e.measurable)).symm
      _ = ∫⁻ p, s.indicator (fun _ => (1:ℝ≥0∞)) (e p) ∂μ := by
        apply lintegral_congr
        intro p
        by_cases hp : e p ∈ s
        · rw [Set.indicator_of_mem (show p ∈ e ⁻¹' s from hp),Set.indicator_of_mem hp]
        · rw [Set.indicator_of_notMem (show p ∉ e ⁻¹' s from hp),Set.indicator_of_notMem hp]
      _ = ∫⁻ p, s.indicator (fun _ => (1:ℝ≥0∞)) p ∂μ :=
        configurationProductShear_lintegral n _ (measurable_const.indicator hs)
      _ = _ := lintegral_indicator_one hs

def configurationProductShearL2 (n : ℕ) :
    Lp ℂ 2 ((volume : Measure Spatial.EuclideanSpace3).prod (sectorMeasure n)) ≃ₗᵢ[ℂ]
      Lp ℂ 2 ((volume : Measure Spatial.EuclideanSpace3).prod (sectorMeasure n)) := by
  let e := configurationProductShear n
  let he := configurationProductShear_preserving n
  refine LinearIsometryEquiv.ofSurjective (Lp.compMeasurePreservingₗᵢ ℂ e he) (fun u => ?_)
  refine ⟨Lp.compMeasurePreserving e.symm (he.symm e) u,?_⟩
  change Lp.compMeasurePreserving e he (Lp.compMeasurePreserving e.symm (he.symm e) u)=u
  rw [←Lp.compMeasurePreserving_comp_apply]
  have h : (e.symm : Spatial.EuclideanSpace3 × Coordinates n → Spatial.EuclideanSpace3 × Coordinates n) ∘ e=id :=
    funext e.symm_apply_apply
  simp only [h,Lp.compMeasurePreserving_id_apply]

theorem configurationProductShearL2_ae (n : ℕ)
    (u : Lp ℂ 2 ((volume : Measure Spatial.EuclideanSpace3).prod (sectorMeasure n))) :
    configurationProductShearL2 n u =ᵐ[volume.prod (sectorMeasure n)] fun p => u (configurationProductShear n p) :=
  Lp.coeFn_compMeasurePreserving _ _

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

def centerLiftCenterShear (n : ℕ) (α δ : ℝ) (hδ : 0 < δ) (hδε : δ ≤ collectiveCenterTubeRadius) :
    Lp ℂ 2 ((volume : Measure Spatial.EuclideanSpace3).prod (sectorMeasure n)) ≃ₗᵢ[ℂ]
      Lp ℂ 2 ((volume : Measure Spatial.EuclideanSpace3).prod (sectorMeasure n)) :=
  productShearL2 (sectorMeasure n) (empiricalCollectiveCenter n (Real.toNNReal ((α^2)⁻¹)) δ)
    (measurable_empiricalCollectiveCenter n _ δ hδ hδε)

theorem configurationProductShearL2_permutation (n : ℕ) (τ : Equiv.Perm (Fin n))
    (u : Lp ℂ 2 ((volume : Measure Spatial.EuclideanSpace3).prod (sectorMeasure n))) :
    configurationProductShearL2 n (productPermutation volume n τ u)=
      productPermutation volume n τ (configurationProductShearL2 n u) := by
  let e := configurationProductShear n
  let he := configurationProductShear_preserving n
  let p := Prod.map (id : Spatial.EuclideanSpace3 → Spatial.EuclideanSpace3) (coordinatePermutation n τ)
  have hp : MeasurePreserving p ((volume : Measure Spatial.EuclideanSpace3).prod (sectorMeasure n))
      ((volume : Measure Spatial.EuclideanSpace3).prod (sectorMeasure n)) :=
    (MeasurePreserving.id _).prod (coordinatePermutation_preserving n τ)
  have hc : p ∘ e=(e : Spatial.EuclideanSpace3 × Coordinates n → Spatial.EuclideanSpace3 × Coordinates n) ∘ p := by
    funext z
    apply Prod.ext
    · rfl
    · funext i
      change coordinatePermutation n τ (configurationShift n z.1 z.2) i=
        configurationShift n z.1 (coordinatePermutation n τ z.2) i
      simp only [coordinatePermutation_apply,configurationShift]
  change Lp.compMeasurePreserving e he (Lp.compMeasurePreserving p hp u)=
    Lp.compMeasurePreserving p hp (Lp.compMeasurePreserving e he u)
  rw [←Lp.compMeasurePreserving_comp_apply,←Lp.compMeasurePreserving_comp_apply]
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving u (hp.comp he),
    Lp.coeFn_compMeasurePreserving u (he.comp hp)] with z hleft hright
  rw [hleft,hright]
  exact congrArg u (congrFun hc z)

theorem centerLiftCenterShear_permutation (n : ℕ) (α δ : ℝ) (hδ : 0 < δ)
    (hδε : δ ≤ collectiveCenterTubeRadius) (τ : Equiv.Perm (Fin n))
    (u : Lp ℂ 2 ((volume : Measure Spatial.EuclideanSpace3).prod (sectorMeasure n))) :
    centerLiftCenterShear n α δ hδ hδε (productPermutation volume n τ u)=
      productPermutation volume n τ (centerLiftCenterShear n α δ hδ hδε u) := by
  let g := empiricalCollectiveCenter n (Real.toNNReal ((α^2)⁻¹)) δ
  let hg := measurable_empiricalCollectiveCenter n (Real.toNNReal ((α^2)⁻¹)) δ hδ hδε
  let e := productShear g hg
  let he := productShear_preserving (sectorMeasure n) g hg
  let p := Prod.map (id : Spatial.EuclideanSpace3 → Spatial.EuclideanSpace3) (coordinatePermutation n τ)
  have hp : MeasurePreserving p ((volume : Measure Spatial.EuclideanSpace3).prod (sectorMeasure n))
      ((volume : Measure Spatial.EuclideanSpace3).prod (sectorMeasure n)) :=
    (MeasurePreserving.id _).prod (coordinatePermutation_preserving n τ)
  have hc : p ∘ e=(e : Spatial.EuclideanSpace3 × Coordinates n → Spatial.EuclideanSpace3 × Coordinates n) ∘ p := by
    funext z
    apply Prod.ext
    · change z.1+g z.2=z.1+g (coordinatePermutation n τ z.2)
      have hB : g (coordinatePermutation n τ z.2)=g z.2 := by
        rw [coordinatePermutation_eq]
        convert empiricalCollectiveCenter_permutation (Real.toNNReal ((α^2)⁻¹)) δ z.2 τ using 1; rfl
      rw [hB]
    · rfl
  change Lp.compMeasurePreserving e he (Lp.compMeasurePreserving p hp u)=
    Lp.compMeasurePreserving p hp (Lp.compMeasurePreserving e he u)
  rw [←Lp.compMeasurePreserving_comp_apply,←Lp.compMeasurePreserving_comp_apply]
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving u (hp.comp he),
    Lp.coeFn_compMeasurePreserving u (he.comp hp)] with z hleft hright
  rw [hleft,hright]
  exact congrArg u (congrFun hc z)

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped ContDiff
namespace Spatial.Analysis

/-- Source Gaussian, with s equal to the squared width. -/
def centerLiftGaussian (s : ℝ) (x : Spatial.EuclideanSpace3) : ℝ :=
  (Real.pi*s)^(-(3:ℝ)/4)*Real.exp (-‖x‖^2/(2*s))

theorem centerLiftGaussian_contDiff (s : ℝ) : ContDiff ℝ ∞ (centerLiftGaussian s) :=
  contDiff_const.mul (((contDiff_norm_sq ℝ).neg.div_const (2*s)).exp)

theorem centerLiftGaussian_pos (s : ℝ) (hs : 0 < s) (x : Spatial.EuclideanSpace3) :
    0 < centerLiftGaussian s x := by
  exact mul_pos (Real.rpow_pos_of_pos (mul_pos Real.pi_pos hs) _) (Real.exp_pos _)

theorem centerLiftGaussian_sq (s : ℝ) (hs : 0 < s) (x : Spatial.EuclideanSpace3) :
    centerLiftGaussian s x^2=StrongCoupling.Analysis.Riesz.heatKernel (s/4) x := by
  have hp : 0 < Real.pi*s := mul_pos Real.pi_pos hs
  unfold centerLiftGaussian StrongCoupling.Analysis.Riesz.heatKernel
  have hbase : 4*Real.pi*(s/4)=Real.pi*s := by ring
  have hden : 4*(s/4)=s := by ring
  rw [hbase,hden,pow_two,mul_mul_mul_comm,←Real.rpow_add hp,←Real.exp_add]
  congr 1
  · congr 1
    norm_num
  · congr 1
    field_simp [ne_of_gt hs]
    ring

theorem centerLiftGaussian_sq_integrable (s : ℝ) (hs : 0 < s) :
    Integrable (fun x => centerLiftGaussian s x^2) (volume : Measure Spatial.EuclideanSpace3) := by
  have he : (fun x => centerLiftGaussian s x^2)=StrongCoupling.Analysis.Riesz.heatKernel (s/4) :=
    funext (centerLiftGaussian_sq s hs)
  rw [he]
  exact StrongCoupling.Analysis.Riesz.integrable_heatKernel (by positivity)

theorem centerLiftGaussian_integral_sq (s : ℝ) (hs : 0 < s) :
    (∫ x : Spatial.EuclideanSpace3, centerLiftGaussian s x^2)=1 := by
  simp_rw [centerLiftGaussian_sq s hs]
  exact StrongCoupling.Analysis.Riesz.integral_heatKernel (by positivity)

theorem centerLiftGaussian_memLp (s : ℝ) (hs : 0 < s) :
    MemLp (centerLiftGaussian s) 2 (volume : Measure Spatial.EuclideanSpace3) :=
  (memLp_two_iff_integrable_sq (centerLiftGaussian_contDiff s).continuous.aestronglyMeasurable).mpr
    (centerLiftGaussian_sq_integrable s hs)

theorem centerLiftGaussian_bound (s : ℝ) (hs : 0 < s) (x : Spatial.EuclideanSpace3) :
    |centerLiftGaussian s x| ≤ (Real.pi*s)^(-(3:ℝ)/4) := by
  rw [abs_of_pos (centerLiftGaussian_pos s hs x)]
  have he : Real.exp (-‖x‖^2/(2*s)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  exact (mul_le_mul_of_nonneg_left he (Real.rpow_pos_of_pos (mul_pos Real.pi_pos hs) _).le).trans_eq (mul_one _)

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis

theorem centerLiftGaussian_complex_memLp (s : ℝ) (hs : 0 < s) :
    MemLp (fun x => (centerLiftGaussian s x:ℂ)) 2 (volume : Measure Spatial.EuclideanSpace3) := by
  have hm : AEStronglyMeasurable (fun x => (centerLiftGaussian s x:ℂ)) volume :=
    (Complex.continuous_ofReal.comp (centerLiftGaussian_contDiff s).continuous).aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  simpa only [Complex.norm_real,Real.norm_eq_abs,sq_abs] using centerLiftGaussian_sq_integrable s hs

def centerLiftGaussianClass (s : ℝ) (hs : 0 < s) : Lp ℂ 2 (volume : Measure Spatial.EuclideanSpace3) :=
  (centerLiftGaussian_complex_memLp s hs).toLp (fun x => (centerLiftGaussian s x:ℂ))

theorem centerLiftGaussianClass_ae (s : ℝ) (hs : 0 < s) :
    centerLiftGaussianClass s hs =ᵐ[volume] fun x => (centerLiftGaussian s x:ℂ) :=
  (centerLiftGaussian_complex_memLp s hs).coeFn_toLp

theorem centerLiftGaussianClass_norm_sq (s : ℝ) (hs : 0 < s) : ‖centerLiftGaussianClass s hs‖^2=1 := by
  rw [l2_norm_sq (𝕜 := ℂ)]
  calc
    _ = ∫ x : Spatial.EuclideanSpace3, centerLiftGaussian s x^2 := by
      apply integral_congr_ae
      filter_upwards [centerLiftGaussianClass_ae s hs] with x hx
      rw [hx,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    _ = 1 := centerLiftGaussian_integral_sq s hs

theorem centerLiftGaussianClass_norm (s : ℝ) (hs : 0 < s) : ‖centerLiftGaussianClass s hs‖=1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  simpa only [one_pow] using centerLiftGaussianClass_norm_sq s hs

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

theorem physicalSector_coordinatePermutation_ae (n : ℕ) (τ : Equiv.Perm (Fin n)) (u : Sector n) :
    ∀ᵐ Y ∂sectorMeasure n,
      SpatialInteraction.physicalSector n u (coordinatePermutation n τ Y)=SpatialInteraction.physicalSector n u Y := by
  have hs := (mem_kernelFixed n _).mp (ordinarySectorKernel n u).property τ
  have hk := kernelPermutation_ae n τ (ordinarySectorKernel n u : AmbientSector n)
  rw [hs] at hk
  filter_upwards [hk] with Y hY
  simpa only [ordinarySectorKernel_physicalSector] using hY.symm

def centerLiftSectorTensor (s : ℝ) (hs : 0 < s) (n : ℕ) :
    Sector n →ₗᵢ[ℂ] Lp ℂ 2 ((volume : Measure Spatial.EuclideanSpace3).prod (sectorMeasure n)) where
  toLinearMap := (productUnitary (E := ℂ) volume (sectorMeasure n)).toLinearMap.comp
    ((tensorEmbedding (E := AmbientSector n) volume (centerLiftGaussianClass s hs)).toLinearMap.comp
      (SpatialInteraction.physicalSector n).toLinearMap)
  norm_map' u := by
    change ‖productUnitary volume (sectorMeasure n)
      (tensorEmbedding volume (centerLiftGaussianClass s hs) (SpatialInteraction.physicalSector n u))‖=‖u‖
    rw [LinearIsometryEquiv.norm_map,tensorEmbedding_apply,simpleTensor_norm,centerLiftGaussianClass_norm,one_mul]
    exact (SpatialInteraction.physicalSector n).norm_map u

theorem centerLiftSectorTensor_productFunction (s : ℝ) (hs : 0 < s) (n : ℕ) (u : Sector n) :
    centerLiftSectorTensor s hs n u=
      productFunction volume (sectorMeasure n) (centerLiftGaussianClass s hs) (SpatialInteraction.physicalSector n u) :=
  productUnitary_tensor volume (sectorMeasure n) _ _

theorem centerLiftSectorTensor_ae (s : ℝ) (hs : 0 < s) (n : ℕ) (u : Sector n) :
    centerLiftSectorTensor s hs n u =ᵐ[volume.prod (sectorMeasure n)] fun p =>
      (centerLiftGaussian s p.1:ℂ) • SpatialInteraction.physicalSector n u p.2 := by
  rw [centerLiftSectorTensor_productFunction]
  filter_upwards [productFunction_ae volume (sectorMeasure n) (centerLiftGaussianClass s hs) (SpatialInteraction.physicalSector n u),
    (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure Spatial.EuclideanSpace3)) (ν := sectorMeasure n)).ae
      (centerLiftGaussianClass_ae s hs)] with p hP hG
  rw [hP,hG]

theorem centerLiftSectorTensor_permutation (s : ℝ) (hs : 0 < s) (n : ℕ) (τ : Equiv.Perm (Fin n)) (u : Sector n) :
    productPermutation volume n τ (centerLiftSectorTensor s hs n u)=centerLiftSectorTensor s hs n u := by
  let f := productFunction volume (sectorMeasure n) (centerLiftGaussianClass s hs) (SpatialInteraction.physicalSector n u)
  have hp := (MeasurePreserving.id (volume : Measure Spatial.EuclideanSpace3)).prod (coordinatePermutation_preserving n τ)
  have hPerm : productPermutation volume n τ f =ᵐ[volume.prod (sectorMeasure n)]
      fun p => f (p.1,coordinatePermutation n τ p.2) :=
    spectatorPullback_ae volume (sectorMeasure n) (coordinatePermutation n τ) (coordinatePermutation_preserving n τ) f
  rw [centerLiftSectorTensor_productFunction]
  apply Lp.ext
  filter_upwards [hPerm,hp.quasiMeasurePreserving.ae
      (productFunction_ae volume (sectorMeasure n) (centerLiftGaussianClass s hs) (SpatialInteraction.physicalSector n u)),
    productFunction_ae volume (sectorMeasure n) (centerLiftGaussianClass s hs) (SpatialInteraction.physicalSector n u),
    (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure Spatial.EuclideanSpace3)) (ν := sectorMeasure n)).ae
      (physicalSector_coordinatePermutation_ae n τ u)] with p hP hPull hBase hSym
  change f (p.1,coordinatePermutation n τ p.2)=
    (centerLiftGaussianClass s hs) p.1 • SpatialInteraction.physicalSector n u (coordinatePermutation n τ p.2) at hPull
  exact hP.trans (hPull.trans ((congrArg (fun v => (centerLiftGaussianClass s hs) p.1 • v) hSym).trans hBase.symm))

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

/-- Native sector lift in original product coordinates, using the one fixed
full center tube. The smaller input tube is imposed on the final Fock domain. -/
def centerLiftSectorProduct (s : ℝ) (hs : 0 < s) (α : ℝ) (n : ℕ) :
    Sector n →ₗᵢ[ℂ] Lp ℂ 2 ((volume : Measure Spatial.EuclideanSpace3).prod (sectorMeasure n)) :=
  (configurationProductShearL2 n).toLinearIsometry.comp
    ((centerLiftCenterShear n α collectiveCenterTubeRadius collectiveCenter_choice_spec.2.2.1 (le_refl _)).toLinearIsometry.comp
      (centerLiftSectorTensor s hs n))

theorem centerLiftSectorProduct_permutation (s : ℝ) (hs : 0 < s) (α : ℝ) (n : ℕ)
    (τ : Equiv.Perm (Fin n)) (u : Sector n) :
    productPermutation volume n τ (centerLiftSectorProduct s hs α n u)=centerLiftSectorProduct s hs α n u := by
  change productPermutation volume n τ (configurationProductShearL2 n
    (centerLiftCenterShear n α collectiveCenterTubeRadius collectiveCenter_choice_spec.2.2.1 (le_refl _)
      (centerLiftSectorTensor s hs n u))) = _
  rw [←configurationProductShearL2_permutation,←centerLiftCenterShear_permutation,centerLiftSectorTensor_permutation]
  rfl

theorem centerLiftSectorProduct_kernelFixed (s : ℝ) (hs : 0 < s) (α : ℝ) (n : ℕ) (u : Sector n) :
    physicalKernelProduct n (centerLiftSectorProduct s hs α n u) ∈ kernelFixed (E := ElectronL2) n := by
  apply (mem_kernelFixed n _).mpr
  intro τ
  rw [←physicalKernelProduct_permutation,centerLiftSectorProduct_permutation]

/-- The output is the original full electron-sector Hilbert space. -/
def centerLiftSector (s : ℝ) (hs : 0 < s) (α : ℝ) (n : ℕ) : Sector n →ₗᵢ[ℂ] ElectronSector n :=
  (physicalSectorKernel n).symm.toLinearIsometry.comp
    (isometryIntoSubmodule
      ((physicalKernelProduct n).toLinearIsometry.comp (centerLiftSectorProduct s hs α n))
      (kernelFixed (E := ElectronL2) n).toSubmodule (fun u => centerLiftSectorProduct_kernelFixed s hs α n u))

theorem centerLiftSector_kernel (s : ℝ) (hs : 0 < s) (α : ℝ) (n : ℕ) (u : Sector n) :
    (physicalSectorKernel n (centerLiftSector s hs α n u) : KernelSector ElectronL2 n)=
      physicalKernelProduct n (centerLiftSectorProduct s hs α n u) := by
  change ((physicalSectorKernel n) ((physicalSectorKernel n).symm
    ⟨physicalKernelProduct n (centerLiftSectorProduct s hs α n u),centerLiftSectorProduct_kernelFixed s hs α n u⟩) :
    KernelSector ElectronL2 n)=_
  rw [LinearIsometryEquiv.apply_symm_apply]

theorem centerLiftSector_joint_kernel (s : ℝ) (hs : 0 < s) (α : ℝ) (n : ℕ) (u : Sector n) :
    (physicalKernelProduct n).symm (physicalSectorKernel n (centerLiftSector s hs α n u) : KernelSector ElectronL2 n)=
      centerLiftSectorProduct s hs α n u := by
  rw [centerLiftSector_kernel,LinearIsometryEquiv.symm_apply_apply]

end Spatial.Analysis

end
end
