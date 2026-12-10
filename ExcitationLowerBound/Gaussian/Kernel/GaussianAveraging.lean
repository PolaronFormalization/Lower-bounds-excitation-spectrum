import ExcitationLowerBound.Center.Measure.JointConfigurationIntegrals
import ExcitationLowerBound.Gaussian.Kernel.ProductUnitaryDensityMarginal
import ExcitationLowerBound.Tube.Support.CenteredDensity
import StrongCoupling.Spatial.Basic

/-!
# Gaussian Averaging
-/

section

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace Spatial.Analysis
open Spatial.Bosons

/-- The original physical sector kernel has its actual configuration marginal. -/
theorem physicalKernelProduct_density_lintegral (n : ℕ)
    (v : KernelSector ElectronL2 n) (f : Coordinates n → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ Y, f Y * ENNReal.ofReal (‖v Y‖^2) ∂sectorMeasure n) =
      ∫⁻ p, f p.2 * ENNReal.ofReal (‖(physicalKernelProduct n).symm v p‖^2)
        ∂((volume : Measure Spatial.EuclideanSpace3).prod (sectorMeasure n)) := by
  let w := (physicalKernelProduct n).symm v
  have he : productUnitary (sectorMeasure n) volume v =
      swapProduct volume (sectorMeasure n) w := by
    apply (productUnitary (sectorMeasure n) volume).symm.injective
    rw [LinearIsometryEquiv.symm_apply_apply]
    change v = physicalKernelProduct n w
    exact ((physicalKernelProduct n).apply_symm_apply v).symm
  rw [productUnitary_density_lintegral (sectorMeasure n) volume v f hf, he]
  have ha := swapProduct_ae (volume : Measure Spatial.EuclideanSpace3) (sectorMeasure n) w
  calc
    _ = ∫⁻ p : Coordinates n × Spatial.EuclideanSpace3,
        f p.1 * ENNReal.ofReal (‖w p.swap‖^2) ∂((sectorMeasure n).prod volume) := by
      apply lintegral_congr_ae
      exact ha.mono (fun p hp => by
        dsimp only at hp ⊢
        rw [hp])
    _ = _ := by
      exact (Measure.measurePreserving_swap (μ := sectorMeasure n)
        (ν := (volume : Measure Spatial.EuclideanSpace3))).lintegral_comp
        ((hf.comp measurable_snd).mul
          (ENNReal.continuous_ofReal.measurable.comp ((Lp.stronglyMeasurable w).measurable.norm.pow_const 2)))

/-- Nonnegative observables of the original full configuration law, in joint coordinates. -/
theorem jointConfigurationMeasure_lintegral_joint (U : ElectronPhononSpace)
    (f : JointConfiguration → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ c, f c ∂jointConfigurationMeasure U) =
      ∑' n, ∫⁻ p : Spatial.EuclideanSpace3 × Coordinates n,
        f ⟨n,p.2⟩ * ENNReal.ofReal (‖(physicalKernelProduct n).symm
          (jointConfigurationKernel U n) p‖^2) ∂(volume.prod (sectorMeasure n)) := by
  rw [jointConfigurationMeasure, lintegral_sum_measure]
  apply tsum_congr
  intro n
  rw [lintegral_map hf (jointConfiguration_sigmaMk_measurable n)]
  change (∫⁻ Y, f ⟨n,Y⟩ ∂l2DensityMeasure (sectorMeasure n)
    (jointConfigurationKernel U n)) = _
  have hd := lintegral_withDensity_eq_lintegral_mul (sectorMeasure n)
    (ENNReal.continuous_ofReal.measurable.comp
      ((Lp.stronglyMeasurable (jointConfigurationKernel U n)).norm.measurable.pow_const 2))
    (hf.comp (jointConfiguration_sigmaMk_measurable n))
  have hd' : (∫⁻ Y, f ⟨n,Y⟩ ∂l2DensityMeasure (sectorMeasure n)
      (jointConfigurationKernel U n)) =
      ∫⁻ Y, f ⟨n,Y⟩ * ENNReal.ofReal (‖jointConfigurationKernel U n Y‖^2) ∂sectorMeasure n := by
    simpa only [l2DensityMeasure, Function.comp_def, Pi.mul_apply, mul_comm] using hd
  exact hd'.trans (physicalKernelProduct_density_lintegral n (jointConfigurationKernel U n) _
    (hf.comp (jointConfiguration_sigmaMk_measurable n)))

end Spatial.Analysis

end
end

section

/-!
# Gaussian averaging over the collective center

Both identities hold for every positive squared width `s`. The variance
of each coordinate is `s/2`. The Fock vector need not have unit norm.
Nonnegative observables may take the value infinity.
-/

noncomputable section
open MeasureTheory
open scoped Classical ENNReal
namespace Spatial.Analysis
open Spatial.Bosons

/-- The joint Born weights sum to the full norm squared. -/
theorem jointBornMass (U : ElectronPhononSpace) :
    (∑' n, ∫⁻ p : Spatial.EuclideanSpace3 × Coordinates n,
        ENNReal.ofReal (‖(physicalKernelProduct n).symm
          (jointConfigurationKernel U n) p‖^2) ∂(volume.prod (sectorMeasure n))) =
      ENNReal.ofReal (‖U‖^2) := by
  simpa only [lintegral_const, one_mul, jointConfigurationMeasure_univ] using
    (jointConfigurationMeasure_lintegral_joint U (fun _ => 1) measurable_const).symm

theorem bounded_tubeObservable_integrable (α : ℝ) (U : ElectronPhononSpace)
    (A : collectiveCenterTube → ℂ) {M : ℝ} (hM : ∀ ν, ‖A ν‖ ≤ M) :
    (∑' n, ∫⁻ p : Spatial.EuclideanSpace3 × Coordinates n,
      ENNReal.ofReal (‖tubeObservable A (scaledEmpiricalConfigurationMeasure α p.2)‖) *
        ENNReal.ofReal (‖(physicalKernelProduct n).symm
          (jointConfigurationKernel U n) p‖^2) ∂(volume.prod (sectorMeasure n))) < ∞ := by
  apply lt_of_le_of_lt _ (ENNReal.mul_lt_top
    (ENNReal.ofReal_lt_top (r := M)) (ENNReal.ofReal_lt_top (r := ‖U‖^2)))
  rw [← jointBornMass U, ← ENNReal.tsum_mul_left]
  apply tsum_le_tsum
  intro n
  dsimp only
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro p
  apply mul_le_mul_left
  unfold tubeObservable
  split
  next h => exact ENNReal.ofReal_le_ofReal (hM _)
  next => simp

/-- Tonelli's version of Gaussian averaging on the center tube. -/
theorem gaussian_averaging_nonnegative (s : ℝ) (hs : 0 < s) (α δ : ℝ)
    (u : centerTubeFockSpace α δ) (A : collectiveCenterTube → ℝ≥0∞) (hA : Measurable A) :
    (∑' n, ∫⁻ p : Spatial.EuclideanSpace3 × Coordinates n,
      tubeObservable A (scaledEmpiricalConfigurationMeasure α p.2) *
        ENNReal.ofReal (‖(physicalKernelProduct n).symm
          (jointConfigurationKernel (centerGaussianLift s hs α δ u) n) p‖^2)
      ∂(volume.prod (sectorMeasure n))) =
    ∑' n, ∫⁻ Z : Coordinates n,
      ENNReal.ofReal (‖SpatialInteraction.physicalSector n (u.val n) Z‖^2) *
        (∫⁻ q : Spatial.EuclideanSpace3,
          ENNReal.ofReal (centerLiftGaussian s q ^ 2) *
            tubeObservable A (translatedProbabilityMeasure q (centeredTubeDensity α δ Z)) ∂volume)
      ∂sectorMeasure n := by
  refine (centerGaussianLift_nonnegative_observable_tonelli s hs α δ u (tubeObservable A)
    (fun n => measurable_tubeObservable_empirical A hA n _)).trans ?_
  apply tsum_congr
  intro n
  apply lintegral_congr_ae
  filter_upwards [(mem_centerTubeFockSpace_iff_supported α δ u.val).mp u.property n] with Z hZ
  by_cases ht : Z ∈ empiricalCenterTube n (Real.toNNReal ((α^2)⁻¹)) δ
  · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_congr
    intro q
    rw [centeredTubeDensity_translate α δ Z ht q]
    ac_rfl
  · simp [hZ ht]

/-- Gaussian averaging for a bounded complex observable on the tube.
The observable is extended by zero before evaluating the empirical measure. -/
theorem gaussian_averaging_complex (s : ℝ) (hs : 0 < s) (α δ : ℝ)
    (u : centerTubeFockSpace α δ) (A : collectiveCenterTube → ℂ)
    (hA : Measurable A) {M : ℝ} (hM : ∀ ν, ‖A ν‖ ≤ M) :
    (∑' n, ∫ p : Spatial.EuclideanSpace3 × Coordinates n,
      tubeObservable A (scaledEmpiricalConfigurationMeasure α p.2) *
        (‖(physicalKernelProduct n).symm
          (jointConfigurationKernel (centerGaussianLift s hs α δ u) n) p‖^2 : ℝ)
      ∂(volume.prod (sectorMeasure n))) =
    ∑' n, ∫ Z : Coordinates n,
      (‖SpatialInteraction.physicalSector n (u.val n) Z‖^2 : ℝ) *
        (∫ q : Spatial.EuclideanSpace3,
          (centerLiftGaussian s q ^ 2 : ℝ) *
            tubeObservable A (translatedProbabilityMeasure q (centeredTubeDensity α δ Z)) ∂volume)
      ∂sectorMeasure n := by
  refine (centerGaussianLift_complex_observable_fubini s hs α δ u (tubeObservable A)
    (fun n => measurable_tubeObservable_empirical A hA n _)
    (bounded_tubeObservable_integrable α _ A hM)).trans ?_
  apply tsum_congr
  intro n
  apply integral_congr_ae
  filter_upwards [(mem_centerTubeFockSpace_iff_supported α δ u.val).mp u.property n] with Z hZ
  by_cases ht : Z ∈ empiricalCenterTube n (Real.toNNReal ((α^2)⁻¹)) δ
  · rw [← integral_const_mul]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro q
    dsimp only
    rw [centeredTubeDensity_translate α δ Z ht q, norm_smul, mul_pow, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, Complex.ofReal_mul]
    simp only [mul_comm, mul_left_comm, mul_assoc]
  · simp [hZ ht]

end Spatial.Analysis

end
end
