import ExcitationLowerBound.Center.Measure.CenterLiftSector
import ExcitationLowerBound.Center.Measure.JointConfigurationIntegrals
import ExcitationLowerBound.Center.Partition.ConfigurationMultiplierOperatorDifference
import ExcitationLowerBound.Gaussian.Energy.GaussianLiftCenterMoment
import ExcitationLowerBound.Tube.Partition.FiberConfigurationLaw
import StrongCoupling.Classical.Hessian.Covariance
import StrongCoupling.Spatial.Fourier.DistinguishedCoordinate
import StrongCoupling.Spatial.Fourier.Weights

/-!
# Center Lift Gaussian Overlap
-/

section

noncomputable section
open MeasureTheory
open scoped BigOperators ENNReal
namespace Spatial.Analysis
open Spatial.Bosons

theorem centerGaussianLift_center_moment (s : ℝ) (hs : 0 < s) (α δ : ℝ)
    (hδ : δ ≤ centerLiftTubeRadius) (u : centerTubeFockSpace α δ) :
    (∀ n, Integrable (centerGaussianLiftCenterMomentDensity s hs α δ u n) (volume.prod (sectorMeasure n))) ∧
      Summable (fun n => ∫ p : Spatial.EuclideanSpace3 × Coordinates n,
        centerGaussianLiftCenterMomentDensity s hs α δ u n p ∂(volume.prod (sectorMeasure n))) ∧
      (∑' n, ∫ p : Spatial.EuclideanSpace3 × Coordinates n,
        centerGaussianLiftCenterMomentDensity s hs α δ u n p ∂(volume.prod (sectorMeasure n))) =
        (3*s/2)*‖u.val‖^2 := by
  let L : ℕ → ℝ≥0∞ := fun n => ∫⁻ p : Spatial.EuclideanSpace3 × Coordinates n,
    ENNReal.ofReal (centerGaussianLiftCenterMomentDensity s hs α δ u n p) ∂(volume.prod (sectorMeasure n))
  have hMoment : (∑' n, L n) = ENNReal.ofReal ((3*s/2)*‖u.val‖^2) :=
    centerGaussianLift_center_moment_lintegral s hs α δ hδ u
  have hsumFinite : (∑' n, L n) ≠ ∞ := by rw [hMoment]; exact ENNReal.ofReal_ne_top
  have hfinite (n : ℕ) : L n ≠ ∞ := ne_top_of_le_ne_top hsumFinite (le_tsum _ n)
  have hInt (n : ℕ) : Integrable (centerGaussianLiftCenterMomentDensity s hs α δ u n)
      (volume.prod (sectorMeasure n)) := by
    refine ⟨(measurable_centerGaussianLiftCenterMomentDensity s hs α δ u n).aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_norm]
    have he : (fun p : Spatial.EuclideanSpace3 × Coordinates n =>
        ENNReal.ofReal (‖centerGaussianLiftCenterMomentDensity s hs α δ u n p‖)) =
        (fun p => ENNReal.ofReal (centerGaussianLiftCenterMomentDensity s hs α δ u n p)) := by
      funext p
      rw [Real.norm_eq_abs,abs_of_nonneg (centerGaussianLiftCenterMomentDensity_nonneg s hs α δ u n p)]
    rw [he]
    exact lt_top_iff_ne_top.mpr (hfinite n)
  have hReal (n : ℕ) : (∫ p : Spatial.EuclideanSpace3 × Coordinates n,
      centerGaussianLiftCenterMomentDensity s hs α δ u n p ∂(volume.prod (sectorMeasure n))) = (L n).toReal := by
    have he := ofReal_integral_eq_lintegral_ofReal (hInt n)
      (ae_of_all _ (centerGaussianLiftCenterMomentDensity_nonneg s hs α δ u n))
    change (∫ p : Spatial.EuclideanSpace3 × Coordinates n,
      centerGaussianLiftCenterMomentDensity s hs α δ u n p ∂(volume.prod (sectorMeasure n))) =
      (∫⁻ p : Spatial.EuclideanSpace3 × Coordinates n,
        ENNReal.ofReal (centerGaussianLiftCenterMomentDensity s hs α δ u n p) ∂(volume.prod (sectorMeasure n))).toReal
    rw [← he,ENNReal.toReal_ofReal (integral_nonneg (centerGaussianLiftCenterMomentDensity_nonneg s hs α δ u n))]
  refine ⟨hInt,(ENNReal.summable_toReal hsumFinite).congr (fun n => (hReal n).symm),?_⟩
  calc
    _ = ∑' n, (L n).toReal := tsum_congr hReal
    _ = (∑' n, L n).toReal := (ENNReal.tsum_toReal_eq hfinite).symm
    _ = _ := by rw [hMoment,ENNReal.toReal_ofReal (by positivity : 0 ≤ (3*s/2)*‖u.val‖^2)]

theorem centerLiftWidthSquared_center_coefficient (α : ℝ) :
    3*centerLiftWidthSquared α/2 = 3/(4*StrongCoupling.Pekar.fieldTranslationGramConstant*α^2) := by
  simp only [centerLiftWidthSquared,div_eq_mul_inv,mul_inv_rev]
  ring

theorem centerGaussianLiftAlpha_center_moment (α δ : ℝ) (hα : 0 < α)
    (hδ : δ ≤ centerLiftTubeRadius) (u : centerTubeFockSpace α δ) :
    (∀ n, Integrable
      (centerGaussianLiftCenterMomentDensity (centerLiftWidthSquared α) (centerLiftWidthSquared_pos α hα) α δ u n)
      (volume.prod (sectorMeasure n))) ∧
      Summable (fun n => ∫ p : Spatial.EuclideanSpace3 × Coordinates n,
        centerGaussianLiftCenterMomentDensity (centerLiftWidthSquared α) (centerLiftWidthSquared_pos α hα) α δ u n p
        ∂(volume.prod (sectorMeasure n))) ∧
      (∑' n, ∫ p : Spatial.EuclideanSpace3 × Coordinates n,
        centerGaussianLiftCenterMomentDensity (centerLiftWidthSquared α) (centerLiftWidthSquared_pos α hα) α δ u n p
        ∂(volume.prod (sectorMeasure n))) = (3/(4*StrongCoupling.Pekar.fieldTranslationGramConstant*α^2))*‖u.val‖^2 := by
  have h := centerGaussianLift_center_moment (centerLiftWidthSquared α) (centerLiftWidthSquared_pos α hα) α δ hδ u
  exact ⟨h.1,h.2.1,by rw [h.2.2,centerLiftWidthSquared_center_coefficient]⟩

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

/-- The original Gaussian lift: isometry, native number and momentum graphs,
full form membership, and the exact source center moment. -/
theorem gaussianLift (α δ : ℝ) (hα : 0 < α) (hδ : δ ≤ centerLiftTubeRadius)
    (u : centerTubeFockSpace α δ) :
    ‖centerGaussianLiftAlpha α hα δ u‖ ^ 2 = ‖u.val‖ ^ 2 ∧
    (∀ v : (phononNumberPower (1 / 2)).domain, v.val = u.val →
      ∃ hJ : centerGaussianLiftAlpha α hα δ u ∈ (physicalNumberPower (1 / 2)).domain,
        ‖physicalNumberPower (1 / 2) ⟨centerGaussianLiftAlpha α hα δ u, hJ⟩‖ ^ 2 =
          ‖phononNumberPower (1 / 2) v‖ ^ 2) ∧
    (∀ {J : Type*} (B : HilbertBasis J ℂ OneBoson)
      (hP : ∀ j, u.val ∈ (phononMomentum B j).domain),
      ∃ hJ : centerGaussianLiftAlpha α hα δ u ∈ freeMomentumModulus.domain,
        ‖freeMomentumModulus ⟨centerGaussianLiftAlpha α hα δ u, hJ⟩‖ ^ 2 =
          ∑ j : Fin 3, ‖phononMomentum B j ⟨u.val, hP j⟩‖ ^ 2) ∧
    (∀ {J : Type*} (B : HilbertBasis J ℂ OneBoson),
      u.val ∈ (jointMomentumNumber B).domain →
        centerGaussianLiftAlpha α hα δ u ∈ freeFormOperator.domain) ∧
    (∀ n, Integrable
      (centerGaussianLiftCenterMomentDensity (centerLiftWidthSquared α) (centerLiftWidthSquared_pos α hα) α δ u n)
      (volume.prod (sectorMeasure n))) ∧
    Summable (fun n => ∫ p : Spatial.EuclideanSpace3 × Coordinates n,
      centerGaussianLiftCenterMomentDensity (centerLiftWidthSquared α) (centerLiftWidthSquared_pos α hα) α δ u n p
      ∂(volume.prod (sectorMeasure n))) ∧
    (∑' n, ∫ p : Spatial.EuclideanSpace3 × Coordinates n,
      centerGaussianLiftCenterMomentDensity (centerLiftWidthSquared α) (centerLiftWidthSquared_pos α hα) α δ u n p
      ∂(volume.prod (sectorMeasure n))) =
      (3 / (4 * StrongCoupling.Pekar.fieldTranslationGramConstant * α ^ 2)) * ‖u.val‖ ^ 2 := by
  have hm := centerGaussianLiftAlpha_center_moment α δ hα hδ u
  refine ⟨?_, ?_, ?_, ?_, hm.1, hm.2.1, hm.2.2⟩
  · exact congrArg (fun r : ℝ => r ^ 2)
      (centerGaussianLift_norm (centerLiftWidthSquared α) (centerLiftWidthSquared_pos α hα) α δ u)
  · intro v hv
    obtain ⟨hJ, hn⟩ := centerLiftExtension_numberPower_norm
      (centerLiftWidthSquared α) (centerLiftWidthSquared_pos α hα) α (1 / 2) v
    have he : centerLiftExtension (centerLiftWidthSquared α) (centerLiftWidthSquared_pos α hα) α v.val =
        centerGaussianLiftAlpha α hα δ u :=
      congrArg (centerLiftExtension (centerLiftWidthSquared α) (centerLiftWidthSquared_pos α hα) α) hv
    have hnew : centerGaussianLiftAlpha α hα δ u ∈ (physicalNumberPower (1 / 2)).domain := he ▸ hJ
    have hout := (physicalNumberPower (1 / 2)).mem_graph_snd_inj
      ((physicalNumberPower (1 / 2)).mem_graph ⟨centerGaussianLiftAlpha α hα δ u, hnew⟩)
      ((physicalNumberPower (1 / 2)).mem_graph
        ⟨centerLiftExtension (centerLiftWidthSquared α) (centerLiftWidthSquared_pos α hα) α v.val, hJ⟩)
      he.symm
    exact ⟨hnew, congrArg (fun r : ℝ => r ^ 2) ((congrArg norm hout).trans hn)⟩
  · intro J B hP
    exact centerLiftExtension_momentum_modulus (centerLiftWidthSquared α)
      (centerLiftWidthSquared_pos α hα) α δ (hδ.trans centerLiftTubeRadius_le_full) B u.val u.property hP
  · intro J B hu
    exact centerGaussianLiftAlpha_fullForm_mem α δ hα hδ B u hu

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

/-- The original vacuum product is the actual constant-in-empty-sector class. -/
theorem vacuumSectorProduct_ae (φ : ElectronL2) :
    productUnitary (volume : Measure Spatial.EuclideanSpace3) (sectorMeasure 0)
      (amplify volume vacuumAdapter.toContinuousLinearMap φ) =ᵐ[volume.prod (sectorMeasure 0)]
      (fun p => φ p.1) := by
  have hlin (c : ℂ) : vacuumAdapter c = c • vacuumAdapter (1 : ℂ) := by
    simpa only [smul_eq_mul, mul_one] using vacuumAdapter.map_smul c (1 : ℂ)
  have he : amplify volume vacuumAdapter.toContinuousLinearMap φ =
      tensorEmbedding volume φ (vacuumAdapter (1 : ℂ)) := by
    apply Lp.ext
    filter_upwards [amplify_ae volume vacuumAdapter.toContinuousLinearMap φ,
      tensorEmbedding_ae volume φ (vacuumAdapter (1 : ℂ))] with x ha ht
    exact ha.trans ((hlin (φ x)).trans ht.symm)
  rw [he, productUnitary_tensor]
  have hv := (Measure.quasiMeasurePreserving_snd
    (μ := (volume : Measure Spatial.EuclideanSpace3)) (ν := sectorMeasure 0)).ae (vacuumAdapter_ae (1 : ℂ))
  filter_upwards [productFunction_ae volume (sectorMeasure 0) φ (vacuumAdapter (1 : ℂ)), hv] with p hp hv
  have hv' : (vacuumAdapter (1 : ℂ)) p.2 = 1 := hv
  rw [hp, hv']
  simp

/-- The actual original Hilbert-valued vacuum/Fubini inverse has the same class. -/
theorem vacuumKernelProduct_inverse_ae (φ : ElectronL2) :
    (physicalKernelProduct 0).symm (kernelVacuum φ) =ᵐ[volume.prod (sectorMeasure 0)]
      (fun p => φ p.1) := by
  let A := (physicalKernelProduct 0).symm (kernelVacuum φ)
  have he : swapProduct (volume : Measure Spatial.EuclideanSpace3) (sectorMeasure 0) A =
      Lp.compMeasurePreserving Prod.snd (measurePreserving_snd (μ := sectorMeasure 0) (ν := volume)) φ := by
    have h := congrArg (productUnitary (sectorMeasure 0) (volume : Measure Spatial.EuclideanSpace3))
      ((physicalKernelProduct 0).apply_symm_apply (kernelVacuum φ))
    change productUnitary (sectorMeasure 0) volume
      ((productUnitary (sectorMeasure 0) volume).symm (swapProduct volume (sectorMeasure 0) A)) =
        productUnitary (sectorMeasure 0) volume (kernelVacuum φ) at h
    rw [LinearIsometryEquiv.apply_symm_apply, kernelVacuum_product] at h
    exact h
  have hp := Lp.coeFn_compMeasurePreserving φ
    (measurePreserving_snd (μ := sectorMeasure 0) (ν := (volume : Measure Spatial.EuclideanSpace3)))
  have hs := swapProduct_ae (volume : Measure Spatial.EuclideanSpace3) (sectorMeasure 0) A
  rw [he] at hs
  have h := (Measure.measurePreserving_swap
    (μ := (volume : Measure Spatial.EuclideanSpace3)) (ν := sectorMeasure 0)).quasiMeasurePreserving.ae
      (hp.symm.trans hs)
  exact Filter.EventuallyEq.symm h

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

/-- The retained physical sector/Fubini unitary agrees with the original
Bochner sector realization, including the scalar vacuum. -/
theorem physicalSectorKernel_product_map (n : ℕ) (u : ElectronSector n) :
    (physicalKernelProduct n).symm (physicalSectorKernel n u : KernelSector ElectronL2 n) =
      productUnitary (volume : Measure Spatial.EuclideanSpace3) (sectorMeasure n)
        (amplify volume (SpatialInteraction.physicalSector n).toContinuousLinearMap u) := by
  cases n with
  | zero =>
    change (physicalKernelProduct 0).symm (kernelVacuum u) =
      productUnitary (volume : Measure Spatial.EuclideanSpace3) (sectorMeasure 0)
        (amplify volume vacuumAdapter.toContinuousLinearMap u)
    apply Lp.ext
    exact (vacuumKernelProduct_inverse_ae u).trans (vacuumSectorProduct_ae u).symm
  | succ n =>
    change (physicalKernelProduct (n + 1)).symm
      (physicalKernelProduct (n + 1) (electronSectorProduct n u)) = _
    rw [LinearIsometryEquiv.symm_apply_apply]
    rfl

/-- Actual original full-space sector sections; the inner null set may
legitimately depend on the electron variable. -/
theorem jointConfigurationKernel_sections (U : ElectronPhononSpace) (n : ℕ) :
    ∀ᵐ x ∂(volume : Measure Spatial.EuclideanSpace3),
      (fun Y => (physicalKernelProduct n).symm (jointConfigurationKernel U n) (x, Y)) =ᵐ[sectorMeasure n]
        SpatialInteraction.physicalSector n (U x n) := by
  rw [jointConfigurationKernel, physicalSectorKernel_product_map]
  have hs := productUnitary_sections (volume : Measure Spatial.EuclideanSpace3) (sectorMeasure n)
    (amplify volume (SpatialInteraction.physicalSector n).toContinuousLinearMap ((electronBosonUnitary.symm U) n))
  have ha := amplify_ae volume (SpatialInteraction.physicalSector n).toContinuousLinearMap ((electronBosonUnitary.symm U) n)
  have hc : ∀ᵐ x ∂(volume : Measure Spatial.EuclideanSpace3), ((electronBosonUnitary.symm U) n) x = U x n :=
    (bochnerCoordinate_ae volume Sector U).mono (fun x hx =>
      (congrArg (fun v : ElectronSector n => v x) (bochnerUnitary_symm_coordinate volume Sector U n)).trans (hx n))
  filter_upwards [hs, ha, hc] with x hsec hamp hcoord
  have he : (amplify volume (SpatialInteraction.physicalSector n).toContinuousLinearMap
      ((electronBosonUnitary.symm U) n)) x = SpatialInteraction.physicalSector n (U x n) :=
    hamp.trans (congrArg (SpatialInteraction.physicalSector n) hcoord)
  exact hsec.trans (ae_of_all _ (fun Y => congrArg (fun v : AmbientSector n => v Y) he))

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

def configurationPairShear (n : ℕ) :
    Spatial.EuclideanSpace3 × (Coordinates n × Spatial.EuclideanSpace3) ≃ᵐ
      Spatial.EuclideanSpace3 × (Coordinates n × Spatial.EuclideanSpace3) where
  toFun p := (p.1, configurationShift n p.1 p.2.1, p.2.2 - p.1)
  invFun p := (p.1, (fun i => p.2.1 i + p.1), p.2.2 + p.1)
  left_inv p := by
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · funext i; change (p.2.1 i - p.1) + p.1 = p.2.1 i; abel
      · change (p.2.2 - p.1) + p.1 = p.2.2; abel
  right_inv p := by
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · funext i; change (p.2.1 i + p.1) - p.1 = p.2.1 i; abel
      · change (p.2.2 + p.1) - p.1 = p.2.2; abel
  measurable_toFun := by
    have hY : Measurable (fun p : Spatial.EuclideanSpace3 × (Coordinates n × Spatial.EuclideanSpace3) =>
        configurationShift n p.1 p.2.1) := by
      apply Measurable.of_eval
      intro i
      exact ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)).sub measurable_fst
    exact measurable_fst.prodMk (hY.prodMk ((measurable_snd.comp measurable_snd).sub measurable_fst))
  measurable_invFun := by
    have hY : Measurable (fun p : Spatial.EuclideanSpace3 × (Coordinates n × Spatial.EuclideanSpace3) =>
        fun i => p.2.1 i + p.1) := by
      apply Measurable.of_eval
      intro i
      exact ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)).add measurable_fst
    exact measurable_fst.prodMk (hY.prodMk ((measurable_snd.comp measurable_snd).add measurable_fst))

/-- Actual simultaneous Y-x,y-x change of variables in the native pair measure. -/
theorem configurationPairShear_preserving (n : ℕ) :
    MeasurePreserving (configurationPairShear n)
      (volume.prod ((sectorMeasure n).prod (volume : Measure Spatial.EuclideanSpace3)))
      (volume.prod ((sectorMeasure n).prod (volume : Measure Spatial.EuclideanSpace3))) := by
  have hm := (configurationPairShear n).measurable.snd
  change MeasurePreserving
    (fun p : Spatial.EuclideanSpace3 × (Coordinates n × Spatial.EuclideanSpace3) =>
      (p.1, (configurationShift n p.1 p.2.1, p.2.2 - p.1))) _ _
  refine (MeasurePreserving.id (volume : Measure Spatial.EuclideanSpace3)).skew_product
    (g := fun x (p : Coordinates n × Spatial.EuclideanSpace3) => (configurationShift n x p.1, p.2 - x))
    hm (ae_of_all _ ?_)
  intro x
  have hp := (configurationShift_preserving n x).prod
    (measurePreserving_add_right (volume : Measure Spatial.EuclideanSpace3) (-x))
  have he : Prod.map (configurationShift n x) (fun y : Spatial.EuclideanSpace3 => y + -x) =
      (fun p : Coordinates n × Spatial.EuclideanSpace3 => (configurationShift n x p.1, p.2 + -x)) := by
    funext p
    cases p
    rfl
  have hmap := hp.map_eq
  rw [he] at hmap
  simpa only [sub_eq_add_neg] using hmap

theorem configurationShift_insert (n : ℕ) (x : Spatial.EuclideanSpace3)
    (p : Coordinates n × Spatial.EuclideanSpace3) :
    configurationShift (n + 1) x (empiricalInsertCoordinates n p) =
      empiricalInsertCoordinates n (configurationShift n x p.1, p.2 - x) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · rfl

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

theorem empiricalInsertCoordinates_preserving (n : ℕ) :
    MeasurePreserving (empiricalInsertCoordinates n)
      ((sectorMeasure n).prod (volume : Measure Spatial.EuclideanSpace3)) (sectorMeasure (n + 1)) := by
  have h := (splitCoordinates_inverse_preserving n 0).comp (Measure.measurePreserving_swap)
  have he : (empiricalInsertCoordinates n) =
      (fun p : Coordinates n × Spatial.EuclideanSpace3 => (splitCoordinates n 0).symm (p.2, p.1)) :=
    funext (fun p => (configurationInsertion_eq_empiricalInsertCoordinates n p).symm)
  rw [he]
  exact h

theorem configurationPair_lower_quasiMeasurePreserving (n : ℕ) :
    QuasiMeasurePreserving
      (fun p : Spatial.EuclideanSpace3 × (Coordinates n × Spatial.EuclideanSpace3) => (p.1, p.2.1))
      (volume.prod ((sectorMeasure n).prod (volume : Measure Spatial.EuclideanSpace3)))
      (volume.prod (sectorMeasure n)) := by
  have he := measurePreserving_prodAssoc (volume : Measure Spatial.EuclideanSpace3) (sectorMeasure n)
    (volume : Measure Spatial.EuclideanSpace3)
  exact (Measure.quasiMeasurePreserving_fst
    (μ := (volume : Measure Spatial.EuclideanSpace3).prod (sectorMeasure n))
    (ν := (volume : Measure Spatial.EuclideanSpace3))).comp
      (he.symm MeasurableEquiv.prodAssoc).quasiMeasurePreserving

theorem configurationPair_upper_preserving (n : ℕ) :
    MeasurePreserving
      (fun p : Spatial.EuclideanSpace3 × (Coordinates n × Spatial.EuclideanSpace3) =>
        (p.1, empiricalInsertCoordinates n p.2))
      (volume.prod ((sectorMeasure n).prod (volume : Measure Spatial.EuclideanSpace3)))
      (volume.prod (sectorMeasure (n + 1))) :=
  (MeasurePreserving.id (volume : Measure Spatial.EuclideanSpace3)).prod
    (empiricalInsertCoordinates_preserving n)

end Spatial.Analysis

end
end

section

noncomputable section
open scoped InnerProductSpace
namespace Spatial.Analysis

theorem gaussian_shift_norm_squares (x a b : Spatial.EuclideanSpace3) :
    ‖x+a‖^2+‖x+b‖^2 = 2*‖x+(1/2:ℝ) • (a+b)‖^2+‖a-b‖^2/2 := by
  simp only [norm_add_sq_real,norm_sub_sq_real,inner_smul_right,inner_add_right,
    norm_smul,mul_pow,Real.norm_eq_abs]
  norm_num
  ring

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis

theorem centerLiftGaussian_overlap_pointwise (s : ℝ) (hs : 0 < s)
    (x a b : Spatial.EuclideanSpace3) :
    centerLiftGaussian s (x+a)*centerLiftGaussian s (x+b) =
      Real.exp (-‖a-b‖^2/(4*s))*centerLiftGaussian s (x+(1/2:ℝ) • (a+b))^2 := by
  have hn := gaussian_shift_norm_squares x a b
  have he : -‖x+a‖^2/(2*s)+ -‖x+b‖^2/(2*s) =
      -‖a-b‖^2/(4*s)+(-‖x+(1/2:ℝ) • (a+b)‖^2/(2*s)+ -‖x+(1/2:ℝ) • (a+b)‖^2/(2*s)) := by
    field_simp [ne_of_gt hs]
    nlinarith only [hn]
  unfold centerLiftGaussian
  calc
    _ = ((Real.pi*s)^(-(3:ℝ)/4))^2 * Real.exp (-‖x+a‖^2/(2*s)+ -‖x+b‖^2/(2*s)) := by
      rw [Real.exp_add]
      ring
    _ = _ := by
      rw [he,Real.exp_add,Real.exp_add]
      ring

theorem centerLiftGaussian_overlap_integrable (s : ℝ) (hs : 0 < s)
    (a b : Spatial.EuclideanSpace3) :
    Integrable (fun x => centerLiftGaussian s (x+a)*centerLiftGaussian s (x+b))
      (volume : Measure Spatial.EuclideanSpace3) := by
  have hshift := (measurePreserving_add_right volume ((1/2:ℝ) • (a+b))).integrable_comp_of_integrable
    (centerLiftGaussian_sq_integrable s hs)
  apply (hshift.const_mul (Real.exp (-‖a-b‖^2/(4*s)))).congr
  exact ae_of_all _ (fun x => (centerLiftGaussian_overlap_pointwise s hs x a b).symm)

theorem centerLiftGaussian_overlap (s : ℝ) (hs : 0 < s) (a b : Spatial.EuclideanSpace3) :
    (∫ x : Spatial.EuclideanSpace3, centerLiftGaussian s (x+a)*centerLiftGaussian s (x+b)) =
      Real.exp (-‖a-b‖^2/(4*s)) := by
  have hmp : MeasurePreserving (MeasurableEquiv.addRight ((1/2:ℝ) • (a+b)))
      (volume : Measure Spatial.EuclideanSpace3) volume :=
    measurePreserving_add_right volume ((1/2:ℝ) • (a+b))
  have hshift := hmp.integral_comp' (fun x => centerLiftGaussian s x^2)
  change (∫ x : Spatial.EuclideanSpace3, centerLiftGaussian s (x+(1/2:ℝ) • (a+b))^2) =
    (∫ x : Spatial.EuclideanSpace3, centerLiftGaussian s x^2) at hshift
  calc
    _ = ∫ x : Spatial.EuclideanSpace3,
        Real.exp (-‖a-b‖^2/(4*s))*centerLiftGaussian s (x+(1/2:ℝ) • (a+b))^2 :=
      integral_congr_ae (ae_of_all _ (fun x => centerLiftGaussian_overlap_pointwise s hs x a b))
    _ = Real.exp (-‖a-b‖^2/(4*s))*(∫ x : Spatial.EuclideanSpace3,
        centerLiftGaussian s (x+(1/2:ℝ) • (a+b))^2) := integral_const_mul _ _
    _ = _ := by rw [hshift,centerLiftGaussian_integral_sq s hs,mul_one]

end Spatial.Analysis

end
end
