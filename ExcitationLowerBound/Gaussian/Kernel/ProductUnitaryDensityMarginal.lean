import ExcitationLowerBound.Center.Measure.CenterLiftObservableTonelli
import ExcitationLowerBound.Center.Measure.CenterLiftSector
import ExcitationLowerBound.Center.Measure.CenterResponseCovariance
import ExcitationLowerBound.Center.Measure.JointConfigurationIntegrals
import StrongCoupling.Classical.Hessian.Covariance
import StrongCoupling.Classical.Minimizers.Centered
import StrongCoupling.Spatial.Analysis.SmoothTestDensity
import StrongCoupling.Spatial.Fock.NumberCore
import StrongCoupling.Spatial.Fourier.DistinguishedCoordinate

/-!
# Product Unitary Density Marginal
-/

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis

def centerLiftWidthSquared (α : ℝ) : ℝ := (2*StrongCoupling.Pekar.fieldTranslationGramConstant*α^2)⁻¹

theorem centerLiftWidthSquared_pos (α : ℝ) (hα : 0 < α) : 0 < centerLiftWidthSquared α :=
  inv_pos.mpr (mul_pos (mul_pos (by norm_num) StrongCoupling.Pekar.fieldTranslationGramConstant_pos) (sq_pos_of_pos hα))

def centerLiftGaussianAlpha (α : ℝ) (x : Spatial.EuclideanSpace3) : ℝ :=
  centerLiftGaussian (centerLiftWidthSquared α) x

theorem centerLiftGaussianAlpha_integral_sq (α : ℝ) (hα : 0 < α) :
    (∫ x : Spatial.EuclideanSpace3, centerLiftGaussianAlpha α x^2)=1 :=
  centerLiftGaussian_integral_sq _ (centerLiftWidthSquared_pos α hα)

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

/-- Sectorwise shear construction on the original Fock and electron-sector sums. -/
def centerLiftSectorSum (s : ℝ) (hs : 0 < s) (α : ℝ) : BosonicFockSpace →ₗᵢ[ℂ] ElectronBosonSum where
  toFun u := ⟨(fun n => centerLiftSector s hs α n (u n)),
    (memℓp_two_iff_sq _).mpr (by
      simpa only [LinearIsometry.norm_map] using (memℓp_two_iff_sq _).mp u.property)⟩
  map_add' u v := by
    apply lp.ext
    funext n
    exact (centerLiftSector s hs α n).map_add (u n) (v n)
  map_smul' c u := by
    apply lp.ext
    funext n
    exact (centerLiftSector s hs α n).map_smul c (u n)
  norm_map' u := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg u)).mp
    rw [lp_norm_sq,lp_norm_sq]
    apply tsum_congr
    intro n
    exact congrArg (fun r : ℝ => r^2) ((centerLiftSector s hs α n).norm_map (u n))

theorem centerLiftSectorSum_apply (s : ℝ) (hs : 0 < s) (α : ℝ) (u : BosonicFockSpace) (n : ℕ) :
    centerLiftSectorSum s hs α u n=centerLiftSector s hs α n (u n) := rfl

/-- An isometric extension used to construct the source map on its tube domain.
The source kernel formula is asserted only for supported inputs. -/
def centerLiftExtension (s : ℝ) (hs : 0 < s) (α : ℝ) : BosonicFockSpace →ₗᵢ[ℂ] ElectronPhononSpace :=
  electronBosonUnitary.toLinearIsometry.comp (centerLiftSectorSum s hs α)

def centerGaussianLift (s : ℝ) (hs : 0 < s) (α δ : ℝ) :
    centerTubeFockSpace α δ →ₗᵢ[ℂ] ElectronPhononSpace :=
  (centerLiftExtension s hs α).comp
    { toLinearMap := (centerTubeFockSpace α δ).subtype
      norm_map' := fun _ => rfl }

theorem centerGaussianLift_norm (s : ℝ) (hs : 0 < s) (α δ : ℝ) (u : centerTubeFockSpace α δ) :
    ‖centerGaussianLift s hs α δ u‖=‖u.val‖ := (centerGaussianLift s hs α δ).norm_map u

theorem centerLiftExtension_coordinate (s : ℝ) (hs : 0 < s) (α : ℝ) (u : BosonicFockSpace) (n : ℕ) :
    electronBosonUnitary.symm (centerLiftExtension s hs α u) n=centerLiftSector s hs α n (u n) := by
  change electronBosonUnitary.symm (electronBosonUnitary (centerLiftSectorSum s hs α u)) n=_
  rw [LinearIsometryEquiv.symm_apply_apply]
  rfl

theorem centerGaussianLift_joint_kernel (s : ℝ) (hs : 0 < s) (α δ : ℝ) (u : centerTubeFockSpace α δ) (n : ℕ) :
    (physicalKernelProduct n).symm (jointConfigurationKernel (centerGaussianLift s hs α δ u) n)=
      centerLiftSectorProduct s hs α n (u.val n) := by
  unfold jointConfigurationKernel
  change (physicalKernelProduct n).symm
    (physicalSectorKernel n (electronBosonUnitary.symm (centerLiftExtension s hs α u.val) n) : KernelSector ElectronL2 n)=_
  exact (congrArg (fun v : ElectronSector n => (physicalKernelProduct n).symm
    (physicalSectorKernel n v : KernelSector ElectronL2 n))
      (centerLiftExtension_coordinate s hs α u.val n)).trans
    (centerLiftSector_joint_kernel s hs α n (u.val n))

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

theorem centerTubeFockSpace_finiteSector_mem (α δ : ℝ) (hα : 0 < α)
    (u : BosonicFockSpace) (hu : u ∈ centerTubeFockSpace α δ) :
    u ∈ finiteSectorDomain Sector := by
  apply (finiteSectorDomain_iff Sector u).mpr
  obtain ⟨m,hm⟩ := exists_nat_gt ((‖StrongCoupling.Pekar.centeredField‖^2+δ)*α^2)
  refine ⟨m,fun n hn => ?_⟩
  apply centerTubeFockSpace_coordinate_zero α δ hα u hu n
  intro hwindow
  have hmn : (m:ℝ) < (n:ℝ) := by exact_mod_cast hn
  linarith only [hm,hmn,hwindow.2]

theorem centerTubeFockSpace_numberPower_mem (α δ : ℝ) (hα : 0 < α)
    (u : BosonicFockSpace) (hu : u ∈ centerTubeFockSpace α δ) (r : ℝ) :
    u ∈ (phononNumberPower r).domain :=
  finiteSectorDomain_le Sector (numberPowerCoefficient r)
    (centerTubeFockSpace_finiteSector_mem α δ hα u hu)

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

theorem centerLiftSectorSum_diagonal_graph (s : ℝ) (hs : 0 < s) (α : ℝ) (a : ℕ → ℝ)
    (u : (scalarDiagonal Sector a).domain) :
    ∃ hJu : centerLiftSectorSum s hs α u.val ∈ (scalarDiagonal ElectronSector a).domain,
      scalarDiagonal ElectronSector a ⟨centerLiftSectorSum s hs α u.val,hJu⟩=
        centerLiftSectorSum s hs α (scalarDiagonal Sector a u) := by
  let v := centerLiftSectorSum s hs α (scalarDiagonal Sector a u)
  have hv (n : ℕ) : (a n:ℂ) • centerLiftSectorSum s hs α u.val n=v n := by
    change (a n:ℂ) • centerLiftSector s hs α n (u.val n)=
      centerLiftSector s hs α n ((a n:ℂ) • u.val n)
    exact ((centerLiftSector s hs α n).map_smul _ _).symm
  have hJu : centerLiftSectorSum s hs α u.val ∈ (scalarDiagonal ElectronSector a).domain := by
    change Memℓp (fun n => (a n:ℂ) • centerLiftSectorSum s hs α u.val n) 2
    have he : (fun n => (a n:ℂ) • centerLiftSectorSum s hs α u.val n)=(v : ∀ n, ElectronSector n) := funext hv
    rw [he]
    exact v.property
  refine ⟨hJu,?_⟩
  apply lp.ext
  funext n
  exact hv n

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

theorem centerLiftExtension_numberPower_graph (s : ℝ) (hs : 0 < s) (α r : ℝ)
    (u : (phononNumberPower r).domain) :
    ∃ hJu : centerLiftExtension s hs α u.val ∈ (physicalNumberPower r).domain,
      physicalNumberPower r ⟨centerLiftExtension s hs α u.val,hJu⟩ =
        centerLiftExtension s hs α (phononNumberPower r u) := by
  obtain ⟨hJ,hgraph⟩ := centerLiftSectorSum_diagonal_graph s hs α (numberPowerCoefficient r) u
  let v : (electronNumberPower r).domain := ⟨centerLiftSectorSum s hs α u.val,hJ⟩
  have hv := bochnerNumberPower_unitary_mem (volume : Measure Spatial.EuclideanSpace3) Sector r v
  refine ⟨hv,?_⟩
  change physicalNumberPower r ⟨electronBosonUnitary v.val,hv⟩ = _
  rw [bochnerNumberPower_intertwines]
  change electronBosonUnitary (electronNumberPower r v) = _
  exact congrArg electronBosonUnitary hgraph

theorem centerLiftExtension_numberPower_norm (s : ℝ) (hs : 0 < s) (α r : ℝ)
    (u : (phononNumberPower r).domain) :
    ∃ hJu : centerLiftExtension s hs α u.val ∈ (physicalNumberPower r).domain,
      ‖physicalNumberPower r ⟨centerLiftExtension s hs α u.val,hJu⟩‖ =
        ‖phononNumberPower r u‖ := by
  obtain ⟨hJu,hgraph⟩ := centerLiftExtension_numberPower_graph s hs α r u
  refine ⟨hJu,?_⟩
  rw [hgraph,LinearIsometry.norm_map]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped Classical
namespace Spatial.Analysis
open Spatial.Bosons

/-- The literal physical Gaussian lift at the source width. -/
def centerGaussianLiftAlpha (α : ℝ) (hα : 0 < α) (δ : ℝ) :
    centerTubeFockSpace α δ →ₗᵢ[ℂ] ElectronPhononSpace :=
  centerGaussianLift (centerLiftWidthSquared α) (centerLiftWidthSquared_pos α hα) α δ

theorem centerGaussianLift_source_ae (s : ℝ) (hs : 0 < s) (α δ : ℝ)
    (hδ : δ ≤ collectiveCenterTubeRadius) (u : centerTubeFockSpace α δ) (n : ℕ) :
    (physicalKernelProduct n).symm (jointConfigurationKernel (centerGaussianLift s hs α δ u) n)
      =ᵐ[volume.prod (sectorMeasure n)] fun p =>
      if p.2 ∈ empiricalCenterTube n (Real.toNNReal ((α^2)⁻¹)) collectiveCenterTubeRadius then
        (centerLiftGaussian s (collectiveCenter (empiricalConfigurationMeasure (Real.toNNReal ((α^2)⁻¹)) p.2)):ℂ) •
          SpatialInteraction.physicalSector n (u.val n) (configurationShift n p.1 p.2) else 0 := by
  rw [centerGaussianLift_joint_kernel]
  exact centerLiftSectorProduct_source_ae s hs α n (u.val n)
    ((mem_centerTubeFockSpace_iff_supported α collectiveCenterTubeRadius u.val).mp
      (centerTubeFockSpace_mono α δ collectiveCenterTubeRadius hδ u.val u.property) n)

theorem centerGaussianLift_numberHalf_norm (s : ℝ) (hs : 0 < s) (α δ : ℝ)
    (hα : 0 < α) (u : centerTubeFockSpace α δ) :
    ∃ hJu : centerGaussianLift s hs α δ u ∈ (physicalNumberPower (1/2)).domain,
      ‖physicalNumberPower (1/2) ⟨centerGaussianLift s hs α δ u,hJu⟩‖ =
        ‖phononNumberPower (1/2) ⟨u.val,centerTubeFockSpace_numberPower_mem α δ hα u.val u.property (1/2)⟩‖ :=
  centerLiftExtension_numberPower_norm s hs α (1/2)
    ⟨u.val,centerTubeFockSpace_numberPower_mem α δ hα u.val u.property (1/2)⟩

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace Spatial.Analysis
open Spatial.Bosons

theorem centerGaussianLift_observable_average (s : ℝ) (hs : 0 < s) (α δ : ℝ)
    (u : centerTubeFockSpace α δ) (A : Measure Spatial.EuclideanSpace3 → ℝ≥0∞) :
    (∑' n, ∫⁻ p : Spatial.EuclideanSpace3 × Coordinates n,
      A (empiricalConfigurationMeasure (Real.toNNReal ((α^2)⁻¹)) p.2) *
        ENNReal.ofReal (‖(physicalKernelProduct n).symm
          (jointConfigurationKernel (centerGaussianLift s hs α δ u) n) p‖^2)
      ∂(volume.prod (sectorMeasure n))) =
    ∑' n, ∫⁻ p : Spatial.EuclideanSpace3 × Coordinates n,
      A (translatedProbabilityMeasure p.1
        (translatedProbabilityMeasure (-collectiveCenter
          (empiricalConfigurationMeasure (Real.toNNReal ((α^2)⁻¹)) p.2))
          (empiricalConfigurationMeasure (Real.toNNReal ((α^2)⁻¹)) p.2))) *
      ENNReal.ofReal (‖(centerLiftGaussian s p.1:ℂ) • SpatialInteraction.physicalSector n (u.val n) p.2‖^2)
      ∂(volume.prod (sectorMeasure n)) := by
  apply tsum_congr
  intro n
  rw [centerGaussianLift_joint_kernel]
  rw [centerLiftSectorProduct_observable_lintegral s hs α n (u.val n)
    (fun p => A (empiricalConfigurationMeasure (Real.toNNReal ((α^2)⁻¹)) p.2))]
  apply lintegral_congr
  intro p
  rw [centerLiftChangeOfVariables_empirical]

theorem centerGaussianLift_complex_observable_average (s : ℝ) (hs : 0 < s) (α δ : ℝ)
    (u : centerTubeFockSpace α δ) (A : Measure Spatial.EuclideanSpace3 → ℂ) :
    (∑' n, ∫ p : Spatial.EuclideanSpace3 × Coordinates n,
      A (empiricalConfigurationMeasure (Real.toNNReal ((α^2)⁻¹)) p.2) *
        (‖(physicalKernelProduct n).symm
          (jointConfigurationKernel (centerGaussianLift s hs α δ u) n) p‖^2:ℝ)
      ∂(volume.prod (sectorMeasure n))) =
    ∑' n, ∫ p : Spatial.EuclideanSpace3 × Coordinates n,
      A (translatedProbabilityMeasure p.1
        (translatedProbabilityMeasure (-collectiveCenter
          (empiricalConfigurationMeasure (Real.toNNReal ((α^2)⁻¹)) p.2))
          (empiricalConfigurationMeasure (Real.toNNReal ((α^2)⁻¹)) p.2))) *
      (‖(centerLiftGaussian s p.1:ℂ) • SpatialInteraction.physicalSector n (u.val n) p.2‖^2:ℝ)
      ∂(volume.prod (sectorMeasure n)) := by
  apply tsum_congr
  intro n
  rw [centerGaussianLift_joint_kernel]
  rw [centerLiftSectorProduct_observable_integral s hs α n (u.val n)
    (fun p => A (empiricalConfigurationMeasure (Real.toNNReal ((α^2)⁻¹)) p.2))]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro p
  dsimp only
  rw [centerLiftChangeOfVariables_empirical]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace Spatial.Analysis
open Spatial.Bosons

theorem centerGaussianLift_complex_observable_fubini (s : ℝ) (hs : 0 < s) (α δ : ℝ)
    (u : centerTubeFockSpace α δ) (A : Measure Spatial.EuclideanSpace3 → ℂ)
    (hA : ∀ n, Measurable (fun Y : Coordinates n =>
      A (empiricalConfigurationMeasure (Real.toNNReal ((α^2)⁻¹)) Y)))
    (hfinite : (∑' n, ∫⁻ p : Spatial.EuclideanSpace3 × Coordinates n,
      ENNReal.ofReal (‖A (empiricalConfigurationMeasure (Real.toNNReal ((α^2)⁻¹)) p.2)‖) *
        ENNReal.ofReal (‖(physicalKernelProduct n).symm
          (jointConfigurationKernel (centerGaussianLift s hs α δ u) n) p‖^2)
      ∂(volume.prod (sectorMeasure n))) < ∞) :
    (∑' n, ∫ p : Spatial.EuclideanSpace3 × Coordinates n,
      A (empiricalConfigurationMeasure (Real.toNNReal ((α^2)⁻¹)) p.2) *
        (‖(physicalKernelProduct n).symm
          (jointConfigurationKernel (centerGaussianLift s hs α δ u) n) p‖^2:ℝ)
      ∂(volume.prod (sectorMeasure n))) =
    ∑' n, ∫ Z : Coordinates n, ∫ q : Spatial.EuclideanSpace3,
      A (empiricalConfigurationMeasure (Real.toNNReal ((α^2)⁻¹))
        (fun i => Z i+(q-collectiveCenter
          (empiricalConfigurationMeasure (Real.toNNReal ((α^2)⁻¹)) Z)))) *
      (‖(centerLiftGaussian s q:ℂ) • SpatialInteraction.physicalSector n (u.val n) Z‖^2:ℝ)
      ∂volume ∂sectorMeasure n := by
  apply tsum_congr
  intro n
  have hn := (le_tsum _ n).trans_lt hfinite
  simp only [centerGaussianLift_joint_kernel] at hn
  have hJ : Measurable (fun p : Spatial.EuclideanSpace3 × Coordinates n =>
      ‖centerLiftSectorProduct s hs α n (u.val n) p‖^2) :=
    (Lp.stronglyMeasurable (centerLiftSectorProduct s hs α n (u.val n))).norm.measurable.pow_const 2
  have hmeas : Measurable (fun p : Spatial.EuclideanSpace3 × Coordinates n =>
      A (empiricalConfigurationMeasure (Real.toNNReal ((α^2)⁻¹)) p.2) *
        (‖centerLiftSectorProduct s hs α n (u.val n) p‖^2:ℝ)) :=
    ((hA n).comp measurable_snd).mul (Complex.continuous_ofReal.measurable.comp hJ)
  have hFI : HasFiniteIntegral (fun p : Spatial.EuclideanSpace3 × Coordinates n =>
      A (empiricalConfigurationMeasure (Real.toNNReal ((α^2)⁻¹)) p.2) *
        (‖centerLiftSectorProduct s hs α n (u.val n) p‖^2:ℝ)) (volume.prod (sectorMeasure n)) := by
    rw [hasFiniteIntegral_iff_norm]
    convert hn using 1
    apply lintegral_congr
    intro p
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),
      ENNReal.ofReal_mul (norm_nonneg _)]
  rw [centerGaussianLift_joint_kernel]
  exact centerLiftSectorProduct_configuration_fubini s hs α n (u.val n)
    (fun Y => A (empiricalConfigurationMeasure (Real.toNNReal ((α^2)⁻¹)) Y))
    ⟨hmeas.aestronglyMeasurable,hFI⟩

theorem centerGaussianLift_nonnegative_observable_tonelli (s : ℝ) (hs : 0 < s) (α δ : ℝ)
    (u : centerTubeFockSpace α δ) (A : Measure Spatial.EuclideanSpace3 → ℝ≥0∞)
    (hA : ∀ n, Measurable (fun Y : Coordinates n =>
      A (empiricalConfigurationMeasure (Real.toNNReal ((α^2)⁻¹)) Y))) :
    (∑' n, ∫⁻ p : Spatial.EuclideanSpace3 × Coordinates n,
      A (empiricalConfigurationMeasure (Real.toNNReal ((α^2)⁻¹)) p.2) *
        ENNReal.ofReal (‖(physicalKernelProduct n).symm
          (jointConfigurationKernel (centerGaussianLift s hs α δ u) n) p‖^2)
      ∂(volume.prod (sectorMeasure n))) =
    ∑' n, ∫⁻ Z : Coordinates n, ∫⁻ q : Spatial.EuclideanSpace3,
      A (empiricalConfigurationMeasure (Real.toNNReal ((α^2)⁻¹))
        (fun i => Z i+(q-collectiveCenter
          (empiricalConfigurationMeasure (Real.toNNReal ((α^2)⁻¹)) Z)))) *
      (ENNReal.ofReal ((centerLiftGaussian s q)^2) *
        ENNReal.ofReal (‖SpatialInteraction.physicalSector n (u.val n) Z‖^2))
      ∂volume ∂sectorMeasure n := by
  apply tsum_congr
  intro n
  rw [centerGaussianLift_joint_kernel]
  exact centerLiftSectorProduct_configuration_tonelli s hs α n (u.val n)
    (fun Y => A (empiricalConfigurationMeasure (Real.toNNReal ((α^2)⁻¹)) Y)) (hA n)

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory Filter
open scoped ENNReal
namespace Spatial.Analysis
open Spatial.Bosons
variable {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
  (μ : Measure Y) (ν : Measure Z) [SigmaFinite μ] [SigmaFinite ν]

/-- The retained Fubini unitary has its actual Born-density marginal. -/
theorem productUnitary_density_lintegral
    (u : Lp (Lp ℂ 2 ν) 2 μ) (f : Y → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ y, f y * ENNReal.ofReal (‖u y‖ ^ 2) ∂μ) =
      ∫⁻ p, f p.1 * ENNReal.ofReal (‖productUnitary μ ν u p‖ ^ 2) ∂μ.prod ν := by
  have hm : AEMeasurable (fun p : Y × Z =>
      f p.1 * ENNReal.ofReal (‖productUnitary μ ν u p‖ ^ 2)) (μ.prod ν) :=
    (hf.comp measurable_fst).aemeasurable.mul
      (ENNReal.continuous_ofReal.measurable.comp_aemeasurable
        ((Lp.memLp (productUnitary μ ν u)).aestronglyMeasurable.norm.aemeasurable.pow_const 2))
  rw [lintegral_prod _ hm]
  apply lintegral_congr_ae
  filter_upwards [productUnitary_sections μ ν u] with y hy
  have hi : Integrable (fun z => ‖(u y) z‖ ^ 2) ν :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp (u y)).aestronglyMeasurable).mp (Lp.memLp (u y))
  have hn : ENNReal.ofReal (‖u y‖ ^ 2) = ∫⁻ z, ENNReal.ofReal (‖(u y) z‖ ^ 2) ∂ν := by
    rw [l2_norm_sq (𝕜 := ℂ)]
    exact ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (fun z => sq_nonneg _))
  rw [hn]
  have hnorm : Measurable (fun z => ENNReal.ofReal (‖(u y) z‖ ^ 2)) :=
    ENNReal.continuous_ofReal.measurable.comp ((Lp.stronglyMeasurable (u y)).measurable.norm.pow_const 2)
  rw [← lintegral_const_mul (f y) hnorm]
  exact lintegral_congr_ae (hy.mono (fun z hz => by
    dsimp only at hz ⊢
    rw [hz]))

end Spatial.Analysis

end
end
