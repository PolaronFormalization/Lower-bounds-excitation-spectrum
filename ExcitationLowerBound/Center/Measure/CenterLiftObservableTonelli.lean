import ExcitationLowerBound.Center.Measure.CenterLiftSector
import ExcitationLowerBound.Center.Measure.CenterResponseCovariance
import StrongCoupling.Spatial.Analysis.Shear

/-!
# Center Lift Observable Tonelli
-/

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

theorem centerTubeFockSpace_mono (α δ ε : ℝ) (hδε : δ ≤ ε) (u : BosonicFockSpace)
    (hu : u ∈ centerTubeFockSpace α δ) : u ∈ centerTubeFockSpace α ε := by
  apply (mem_centerTubeFockSpace_iff_supported α ε u).mpr
  have hs := (mem_centerTubeFockSpace_iff_supported α δ u).mp hu
  intro n
  filter_upwards [hs n] with Y hY
  intro hnot
  apply hY
  intro hsmall
  exact hnot (hsmall.trans_le hδε)

theorem empiricalCollectiveCenter_full_tube_eq (n : ℕ) (α : ℝ) (Y : Coordinates n) :
    empiricalCollectiveCenter n (Real.toNNReal ((α^2)⁻¹)) collectiveCenterTubeRadius Y=
      collectiveCenter (empiricalConfigurationMeasure (Real.toNNReal ((α^2)⁻¹)) Y) := by
  classical
  by_cases hY : Y ∈ empiricalCenterTube n (Real.toNNReal ((α^2)⁻¹)) collectiveCenterTubeRadius
  · simp only [empiricalCollectiveCenter,ite_eq_left hY]
  · have hnot : empiricalConfigurationMeasure (Real.toNNReal ((α^2)⁻¹)) Y ∉ collectiveCenterTube := by
      rintro ⟨_,h⟩
      exact hY h
    simp only [empiricalCollectiveCenter,ite_eq_right hY,collectiveCenter,dite_eq_right hnot]

theorem centerLift_shift_center (n : ℕ) (α : ℝ) (Y : Coordinates n) (x : Spatial.EuclideanSpace3)
    (hY : configurationShift n x Y ∈ empiricalCenterTube n (Real.toNNReal ((α^2)⁻¹)) collectiveCenterTubeRadius) :
    x+empiricalCollectiveCenter n (Real.toNNReal ((α^2)⁻¹)) collectiveCenterTubeRadius (configurationShift n x Y)=
      empiricalCollectiveCenter n (Real.toNNReal ((α^2)⁻¹)) collectiveCenterTubeRadius Y := by
  have h := empiricalCollectiveCenter_translation (Real.toNNReal ((α^2)⁻¹)) collectiveCenterTubeRadius
    (le_refl _) (configurationShift n x Y) hY x
  have he : (fun i => configurationShift n x Y i+x)=Y := by
    funext i
    change Y i-x+x=Y i
    abel
  rw [he] at h
  rw [h]
  abel

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped Classical
namespace Spatial.Analysis
open Spatial.Bosons

theorem centerLiftSectorProduct_shift_ae (s : ℝ) (hs : 0 < s) (α : ℝ) (n : ℕ) (u : Sector n) :
    centerLiftSectorProduct s hs α n u =ᵐ[volume.prod (sectorMeasure n)] fun p =>
      (centerLiftGaussian s (p.1+empiricalCollectiveCenter n (Real.toNNReal ((α^2)⁻¹)) collectiveCenterTubeRadius
        (configurationShift n p.1 p.2)):ℂ) • SpatialInteraction.physicalSector n u (configurationShift n p.1 p.2) := by
  let g := empiricalCollectiveCenter n (Real.toNNReal ((α^2)⁻¹)) collectiveCenterTubeRadius
  let hg := measurable_empiricalCollectiveCenter n (Real.toNNReal ((α^2)⁻¹)) collectiveCenterTubeRadius
    collectiveCenter_choice_spec.2.2.1 (le_refl _)
  let w := centerLiftSectorTensor s hs n u
  let v := productShearL2 (E := ℂ) (sectorMeasure n) g hg w
  have h₀ : centerLiftSectorProduct s hs α n u =ᵐ[volume.prod (sectorMeasure n)]
      fun p => v (configurationProductShear n p) := configurationProductShearL2_ae n v
  have h₁ := (configurationProductShear_preserving n).quasiMeasurePreserving.ae
    (productShearL2_ae (E := ℂ) (sectorMeasure n) g hg w)
  have h₂ := ((productShear_preserving (sectorMeasure n) g hg).comp
    (configurationProductShear_preserving n)).quasiMeasurePreserving.ae (centerLiftSectorTensor_ae s hs n u)
  filter_upwards [h₀,h₁,h₂] with p h₀ h₁ h₂
  exact h₀.trans (h₁.trans h₂)

theorem centerLiftSectorProduct_source_ae (s : ℝ) (hs : 0 < s) (α : ℝ) (n : ℕ) (u : Sector n)
    (hsupport : ∀ᵐ Y ∂sectorMeasure n,
      Y ∉ empiricalCenterTube n (Real.toNNReal ((α^2)⁻¹)) collectiveCenterTubeRadius →
        SpatialInteraction.physicalSector n u Y=0) :
    centerLiftSectorProduct s hs α n u =ᵐ[volume.prod (sectorMeasure n)] fun p =>
      if p.2 ∈ empiricalCenterTube n (Real.toNNReal ((α^2)⁻¹)) collectiveCenterTubeRadius then
        (centerLiftGaussian s (collectiveCenter (empiricalConfigurationMeasure (Real.toNNReal ((α^2)⁻¹)) p.2)):ℂ) •
          SpatialInteraction.physicalSector n u (configurationShift n p.1 p.2) else 0 := by
  classical
  have hpull := (configurationProductShear_preserving n).quasiMeasurePreserving.ae
    ((Measure.quasiMeasurePreserving_snd (μ := (volume : Measure Spatial.EuclideanSpace3)) (ν := sectorMeasure n)).ae hsupport)
  filter_upwards [centerLiftSectorProduct_shift_ae s hs α n u,hpull] with p hraw hsup
  by_cases hZ : configurationShift n p.1 p.2 ∈ empiricalCenterTube n (Real.toNNReal ((α^2)⁻¹)) collectiveCenterTubeRadius
  · have hY : p.2 ∈ empiricalCenterTube n (Real.toNNReal ((α^2)⁻¹)) collectiveCenterTubeRadius := by
      have h := (empiricalCenterTube_translation (Real.toNNReal ((α^2)⁻¹)) collectiveCenterTubeRadius
        (configurationShift n p.1 p.2) p.1).mpr hZ
      have he : (fun i => configurationShift n p.1 p.2 i+p.1)=p.2 := by
        funext i
        change p.2 i-p.1+p.1=p.2 i
        abel
      simpa only [he] using h
    have he : p.1+empiricalCollectiveCenter n (Real.toNNReal ((α^2)⁻¹)) collectiveCenterTubeRadius
        (configurationShift n p.1 p.2)=collectiveCenter (empiricalConfigurationMeasure (Real.toNNReal ((α^2)⁻¹)) p.2) :=
      (centerLift_shift_center n α p.2 p.1 hZ).trans (empiricalCollectiveCenter_full_tube_eq n α p.2)
    rw [he] at hraw
    simpa only [ite_eq_left hY] using hraw
  · have hz : SpatialInteraction.physicalSector n u (configurationShift n p.1 p.2)=0 := hsup hZ
    simpa only [hz,smul_zero,ite_self] using hraw

theorem centerLiftSectorProduct_projection_source_ae (s : ℝ) (hs : 0 < s) (α δ : ℝ)
    (hδε : δ ≤ collectiveCenterTubeRadius) (u : BosonicFockSpace) (n : ℕ) :
    centerLiftSectorProduct s hs α n (centerTubeFockProjection α δ u n) =ᵐ[volume.prod (sectorMeasure n)] fun p =>
      if p.2 ∈ empiricalCenterTube n (Real.toNNReal ((α^2)⁻¹)) collectiveCenterTubeRadius then
        (centerLiftGaussian s (collectiveCenter (empiricalConfigurationMeasure (Real.toNNReal ((α^2)⁻¹)) p.2)):ℂ) •
          SpatialInteraction.physicalSector n (centerTubeFockProjection α δ u n) (configurationShift n p.1 p.2) else 0 := by
  have hmem := centerTubeFockSpace_mono α δ collectiveCenterTubeRadius hδε _ (centerTubeFockProjection_mem α δ u)
  have hsupp := (mem_centerTubeFockSpace_iff_supported α collectiveCenterTubeRadius _).mp hmem
  exact centerLiftSectorProduct_source_ae s hs α n _ (hsupp n)

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace Spatial.Analysis

theorem lintegral_weighted_measurableEquiv {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (e : X ≃ᵐ X) (he : MeasurePreserving e μ μ)
    (u v : X → ℂ) (hu : u =ᵐ[μ] fun x => v (e x)) (A : X → ℝ≥0∞) :
    (∫⁻ x, A x * ENNReal.ofReal (‖u x‖^2) ∂μ) =
      ∫⁻ x, A (e.symm x) * ENNReal.ofReal (‖v x‖^2) ∂μ := by
  calc
    _ = ∫⁻ x, A x * ENNReal.ofReal (‖v (e x)‖^2) ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hu] with x hx
      rw [hx]
    _ = ∫⁻ x, A (e.symm (e x)) * ENNReal.ofReal (‖v (e x)‖^2) ∂μ := by
      simp only [e.symm_apply_apply]
    _ = _ := he.lintegral_comp_emb e.measurableEmbedding (fun x => A (e.symm x) * ENNReal.ofReal (‖v x‖^2))

theorem integral_weighted_measurableEquiv {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (e : X ≃ᵐ X) (he : MeasurePreserving e μ μ)
    (u v : X → ℂ) (hu : u =ᵐ[μ] fun x => v (e x)) (A : X → ℂ) :
    (∫ x, A x * (‖u x‖^2:ℝ) ∂μ) =
      ∫ x, A (e.symm x) * (‖v x‖^2:ℝ) ∂μ := by
  calc
    _ = ∫ x, A x * (‖v (e x)‖^2:ℝ) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hu] with x hx
      rw [hx]
    _ = ∫ x, A (e.symm (e x)) * (‖v (e x)‖^2:ℝ) ∂μ := by
      simp only [e.symm_apply_apply]
    _ = _ := he.integral_comp e.measurableEmbedding (fun x => A (e.symm x) * (‖v x‖^2:ℝ))

theorem integrable_weighted_measurableEquiv {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (e : X ≃ᵐ X) (he : MeasurePreserving e μ μ)
    (u v : X → ℂ) (hu : u =ᵐ[μ] fun x => v (e x)) (A : X → ℂ) :
    Integrable (fun x => A x * (‖u x‖^2:ℝ)) μ ↔
      Integrable (fun x => A (e.symm x) * (‖v x‖^2:ℝ)) μ := by
  have hcongr : (fun x => A x * (‖u x‖^2:ℝ)) =ᵐ[μ]
      (fun x => A (e.symm (e x)) * (‖v (e x)‖^2:ℝ)) := by
    filter_upwards [hu] with x hx
    rw [hx,e.symm_apply_apply]
  exact (integrable_congr hcongr).trans (he.integrable_comp_emb e.measurableEmbedding (g := fun x => A (e.symm x) * (‖v x‖^2:ℝ)))

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace Spatial.Analysis
open Spatial.Bosons

/-- The two actual affine shears used in the source lift, in their pullback order. -/
def centerLiftChangeOfVariables (α : ℝ) (n : ℕ) :
    Spatial.EuclideanSpace3 × Coordinates n ≃ᵐ Spatial.EuclideanSpace3 × Coordinates n :=
  (configurationProductShear n).trans
    (productShear (empiricalCollectiveCenter n (Real.toNNReal ((α^2)⁻¹)) collectiveCenterTubeRadius)
      (measurable_empiricalCollectiveCenter n (Real.toNNReal ((α^2)⁻¹)) collectiveCenterTubeRadius
        collectiveCenter_choice_spec.2.2.1 (le_refl _)))

theorem centerLiftChangeOfVariables_preserving (α : ℝ) (n : ℕ) :
    MeasurePreserving (centerLiftChangeOfVariables α n) (volume.prod (sectorMeasure n))
      (volume.prod (sectorMeasure n)) := by
  let g : Coordinates n → Spatial.EuclideanSpace3 :=
    empiricalCollectiveCenter n (Real.toNNReal ((α^2)⁻¹)) collectiveCenterTubeRadius
  let hg : Measurable g := measurable_empiricalCollectiveCenter n (Real.toNNReal ((α^2)⁻¹))
    collectiveCenterTubeRadius collectiveCenter_choice_spec.2.2.1 (le_refl _)
  change MeasurePreserving ((productShear g hg) ∘ configurationProductShear n)
    (volume.prod (sectorMeasure n)) (volume.prod (sectorMeasure n))
  exact (productShear_preserving (sectorMeasure n) g hg).comp (configurationProductShear_preserving n)

/-- Nonnegative observables allow infinite expectations; no integrability premise is imposed. -/
theorem centerLiftSectorProduct_observable_lintegral (s : ℝ) (hs : 0 < s) (α : ℝ)
    (n : ℕ) (u : Sector n) (A : Spatial.EuclideanSpace3 × Coordinates n → ℝ≥0∞) :
    (∫⁻ p, A p * ENNReal.ofReal (‖centerLiftSectorProduct s hs α n u p‖^2)
      ∂(volume.prod (sectorMeasure n))) =
    ∫⁻ p, A ((centerLiftChangeOfVariables α n).symm p) *
      ENNReal.ofReal (‖(centerLiftGaussian s p.1:ℂ) • SpatialInteraction.physicalSector n u p.2‖^2)
      ∂(volume.prod (sectorMeasure n)) := by
  exact lintegral_weighted_measurableEquiv (volume.prod (sectorMeasure n))
    (centerLiftChangeOfVariables α n) (centerLiftChangeOfVariables_preserving α n)
    (centerLiftSectorProduct s hs α n u)
    (fun p => (centerLiftGaussian s p.1:ℂ) • SpatialInteraction.physicalSector n u p.2)
    (centerLiftSectorProduct_shift_ae s hs α n u) A

theorem centerLiftSectorProduct_observable_integral (s : ℝ) (hs : 0 < s) (α : ℝ)
    (n : ℕ) (u : Sector n) (A : Spatial.EuclideanSpace3 × Coordinates n → ℂ) :
    (∫ p, A p * (‖centerLiftSectorProduct s hs α n u p‖^2:ℝ)
      ∂(volume.prod (sectorMeasure n))) =
    ∫ p, A ((centerLiftChangeOfVariables α n).symm p) *
      (‖(centerLiftGaussian s p.1:ℂ) • SpatialInteraction.physicalSector n u p.2‖^2:ℝ)
      ∂(volume.prod (sectorMeasure n)) := by
  exact integral_weighted_measurableEquiv (volume.prod (sectorMeasure n))
    (centerLiftChangeOfVariables α n) (centerLiftChangeOfVariables_preserving α n)
    (centerLiftSectorProduct s hs α n u)
    (fun p => (centerLiftGaussian s p.1:ℂ) • SpatialInteraction.physicalSector n u p.2)
    (centerLiftSectorProduct_shift_ae s hs α n u) A

theorem centerLiftSectorProduct_observable_integrable_iff (s : ℝ) (hs : 0 < s) (α : ℝ)
    (n : ℕ) (u : Sector n) (A : Spatial.EuclideanSpace3 × Coordinates n → ℂ) :
    Integrable (fun p => A p * (‖centerLiftSectorProduct s hs α n u p‖^2:ℝ))
      (volume.prod (sectorMeasure n)) ↔
    Integrable (fun p => A ((centerLiftChangeOfVariables α n).symm p) *
      (‖(centerLiftGaussian s p.1:ℂ) • SpatialInteraction.physicalSector n u p.2‖^2:ℝ))
      (volume.prod (sectorMeasure n)) := by
  exact integrable_weighted_measurableEquiv (volume.prod (sectorMeasure n))
    (centerLiftChangeOfVariables α n) (centerLiftChangeOfVariables_preserving α n)
    (centerLiftSectorProduct s hs α n u)
    (fun p => (centerLiftGaussian s p.1:ℂ) • SpatialInteraction.physicalSector n u p.2)
    (centerLiftSectorProduct_shift_ae s hs α n u) A

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace Spatial.Analysis
open Spatial.Bosons

theorem centerLiftChangeOfVariables_inverse (α : ℝ) (n : ℕ)
    (p : Spatial.EuclideanSpace3 × Coordinates n) :
    (centerLiftChangeOfVariables α n).symm p =
      (p.1-collectiveCenter (empiricalConfigurationMeasure (Real.toNNReal ((α^2)⁻¹)) p.2),
        fun i => p.2 i+(p.1-collectiveCenter
          (empiricalConfigurationMeasure (Real.toNNReal ((α^2)⁻¹)) p.2))) := by
  change (p.1-empiricalCollectiveCenter n (Real.toNNReal ((α^2)⁻¹)) collectiveCenterTubeRadius p.2,
    fun i => p.2 i+(p.1-empiricalCollectiveCenter n (Real.toNNReal ((α^2)⁻¹)) collectiveCenterTubeRadius p.2)) = _
  rw [empiricalCollectiveCenter_full_tube_eq]

theorem centerLiftChangeOfVariables_empirical (α : ℝ) (n : ℕ)
    (p : Spatial.EuclideanSpace3 × Coordinates n) :
    empiricalConfigurationMeasure (Real.toNNReal ((α^2)⁻¹))
      ((centerLiftChangeOfVariables α n).symm p).2 =
      translatedProbabilityMeasure p.1
        (translatedProbabilityMeasure (-collectiveCenter
          (empiricalConfigurationMeasure (Real.toNNReal ((α^2)⁻¹)) p.2))
          (empiricalConfigurationMeasure (Real.toNNReal ((α^2)⁻¹)) p.2)) := by
  rw [centerLiftChangeOfVariables_inverse,empiricalConfigurationMeasure_translation,
    translatedProbabilityMeasure_comp]
  simp only [sub_eq_add_neg]

theorem centerLiftSectorProduct_configuration_lintegral (s : ℝ) (hs : 0 < s) (α : ℝ)
    (n : ℕ) (u : Sector n) (A : Coordinates n → ℝ≥0∞) :
    (∫⁻ p, A p.2 * ENNReal.ofReal (‖centerLiftSectorProduct s hs α n u p‖^2)
      ∂(volume.prod (sectorMeasure n))) =
    ∫⁻ p, A (fun i => p.2 i+(p.1-collectiveCenter
        (empiricalConfigurationMeasure (Real.toNNReal ((α^2)⁻¹)) p.2))) *
      (ENNReal.ofReal ((centerLiftGaussian s p.1)^2) *
        ENNReal.ofReal (‖SpatialInteraction.physicalSector n u p.2‖^2))
      ∂(volume.prod (sectorMeasure n)) := by
  rw [centerLiftSectorProduct_observable_lintegral s hs α n u (fun p => A p.2)]
  apply lintegral_congr
  intro p
  rw [centerLiftChangeOfVariables_inverse]
  have hnorm : ‖(centerLiftGaussian s p.1:ℂ) • SpatialInteraction.physicalSector n u p.2‖^2 =
      (centerLiftGaussian s p.1)^2 * ‖SpatialInteraction.physicalSector n u p.2‖^2 := by
    rw [norm_smul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  rw [hnorm,ENNReal.ofReal_mul (sq_nonneg _)]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace Spatial.Analysis
open Spatial.Bosons

theorem measurable_canonicalEmpiricalCenter (α : ℝ) (n : ℕ) :
    Measurable (fun Y : Coordinates n => collectiveCenter
      (empiricalConfigurationMeasure (Real.toNNReal ((α^2)⁻¹)) Y)) := by
  have hm := measurable_empiricalCollectiveCenter n (Real.toNNReal ((α^2)⁻¹)) collectiveCenterTubeRadius
    collectiveCenter_choice_spec.2.2.1 (le_refl _)
  have he : empiricalCollectiveCenter n (Real.toNNReal ((α^2)⁻¹)) collectiveCenterTubeRadius =
      (fun Y => collectiveCenter (empiricalConfigurationMeasure (Real.toNNReal ((α^2)⁻¹)) Y)) :=
    funext (empiricalCollectiveCenter_full_tube_eq n α)
  rw [he] at hm
  exact hm

theorem centerLiftSectorProduct_configuration_tonelli (s : ℝ) (hs : 0 < s) (α : ℝ)
    (n : ℕ) (u : Sector n) (A : Coordinates n → ℝ≥0∞) (hA : Measurable A) :
    (∫⁻ p : Spatial.EuclideanSpace3 × Coordinates n,
      A p.2 * ENNReal.ofReal (‖centerLiftSectorProduct s hs α n u p‖^2)
      ∂(volume.prod (sectorMeasure n))) =
    ∫⁻ Z : Coordinates n, ∫⁻ q : Spatial.EuclideanSpace3,
      A (fun i => Z i+(q-collectiveCenter
        (empiricalConfigurationMeasure (Real.toNNReal ((α^2)⁻¹)) Z))) *
      (ENNReal.ofReal ((centerLiftGaussian s q)^2) *
        ENNReal.ofReal (‖SpatialInteraction.physicalSector n u Z‖^2)) ∂volume ∂sectorMeasure n := by
  rw [centerLiftSectorProduct_configuration_lintegral]
  apply lintegral_prod_symm'
  have hY : Measurable (fun p : Spatial.EuclideanSpace3 × Coordinates n =>
      fun i => p.2 i+(p.1-collectiveCenter
        (empiricalConfigurationMeasure (Real.toNNReal ((α^2)⁻¹)) p.2))) := by
    apply Measurable.of_eval
    intro i
    exact ((measurable_pi_apply i).comp measurable_snd).add
      (measurable_fst.sub ((measurable_canonicalEmpiricalCenter α n).comp measurable_snd))
  exact (hA.comp hY).mul
    ((((centerLiftGaussian_contDiff s).continuous.measurable.comp measurable_fst).pow_const 2).ennreal_ofReal.mul
      ((((Lp.stronglyMeasurable (SpatialInteraction.physicalSector n u)).norm.measurable).comp measurable_snd).pow_const 2).ennreal_ofReal)

theorem centerLiftSectorProduct_configuration_fubini (s : ℝ) (hs : 0 < s) (α : ℝ)
    (n : ℕ) (u : Sector n) (A : Coordinates n → ℂ)
    (hA : Integrable (fun p : Spatial.EuclideanSpace3 × Coordinates n =>
      A p.2 * (‖centerLiftSectorProduct s hs α n u p‖^2:ℝ)) (volume.prod (sectorMeasure n))) :
    (∫ p : Spatial.EuclideanSpace3 × Coordinates n,
      A p.2 * (‖centerLiftSectorProduct s hs α n u p‖^2:ℝ) ∂(volume.prod (sectorMeasure n))) =
    ∫ Z : Coordinates n, ∫ q : Spatial.EuclideanSpace3,
      A (fun i => Z i+(q-collectiveCenter
        (empiricalConfigurationMeasure (Real.toNNReal ((α^2)⁻¹)) Z))) *
      (‖(centerLiftGaussian s q:ℂ) • SpatialInteraction.physicalSector n u Z‖^2:ℝ) ∂volume ∂sectorMeasure n := by
  have hi := (centerLiftSectorProduct_observable_integrable_iff s hs α n u (fun p => A p.2)).mp hA
  have he : (fun p : Spatial.EuclideanSpace3 × Coordinates n =>
      A (((centerLiftChangeOfVariables α n).symm p).2) *
      (‖(centerLiftGaussian s p.1:ℂ) • SpatialInteraction.physicalSector n u p.2‖^2:ℝ)) =
    (fun p => A (fun i => p.2 i+(p.1-collectiveCenter
      (empiricalConfigurationMeasure (Real.toNNReal ((α^2)⁻¹)) p.2))) *
      (‖(centerLiftGaussian s p.1:ℂ) • SpatialInteraction.physicalSector n u p.2‖^2:ℝ)) := by
    funext p
    rw [centerLiftChangeOfVariables_inverse]
  rw [he] at hi
  calc
    _ = ∫ p : Spatial.EuclideanSpace3 × Coordinates n,
        A (((centerLiftChangeOfVariables α n).symm p).2) *
        (‖(centerLiftGaussian s p.1:ℂ) • SpatialInteraction.physicalSector n u p.2‖^2:ℝ)
        ∂(volume.prod (sectorMeasure n)) :=
      centerLiftSectorProduct_observable_integral s hs α n u (fun p => A p.2)
    _ = _ := by
      rw [he]
      exact integral_prod_symm _ hi

end Spatial.Analysis

end
end
