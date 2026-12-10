import ExcitationLowerBound.Electron.Localization.ElectronLocalizationProjectedJoint
import StrongCoupling.Spatial.Basic

/-!
# Electron Localization Projected Diagonal Section
-/

section

/-! Joint Borel measurability of the literal Fourier residual packet,
including the localized electron ball indicator. -/
noncomputable section
open MeasureTheory
namespace Spatial.Analysis
private local instance : MeasurableSpace Spatial.OnePhonon := borel _
private local instance : BorelSpace Spatial.OnePhonon := ⟨rfl⟩

theorem measurable_momentumCubeFourierLocalizedResidual_joint
    (Λ h L : ℝ) (hΛ : 0 < Λ) :
    Measurable (fun p : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3 =>
      momentumCubeFourierLocalizedResidual Λ h L hΛ p.1 p.2) := by
  classical
  let f := momentumCubeCutoffPacket Λ hΛ
  have hf : Continuous f :=
    (phaseAt_continuous (SpatialInteraction.Model.cutoffL2 1 Λ (by norm_num) hΛ)).congr
      (fun x => (momentumCubeCutoffPacket_eq_phaseAt Λ hΛ x).symm)
  have hres : Measurable
      (fun p : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3 =>
        momentumCubeFourierResidual Λ h hΛ p.1 p.2) := by
    have hc : Continuous
        (fun p : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3 =>
          f p.2 - momentumCubeFourierProjectedPacket Λ h hΛ p.1 p.2) :=
      (hf.comp continuous_snd).sub
        (continuous_momentumCubeFourierProjectedPacket_joint Λ h hΛ)
    change Measurable (fun p : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3 =>
      f p.2 - momentumCubeFourierProjectedPacket Λ h hΛ p.1 p.2)
    exact hc.measurable
  have hball : MeasurableSet
      {p : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3 |
        p.2 ∈ Metric.closedBall p.1 L} := by
    simpa only [Metric.mem_closedBall] using
      (measurableSet_le (measurable_snd.dist measurable_fst) measurable_const :
        MeasurableSet {p : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3 |
          dist p.2 p.1 ≤ L})
  have hite : Measurable
      (fun p : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3 =>
        if p.2 ∈ Metric.closedBall p.1 L then
          momentumCubeFourierResidual Λ h hΛ p.1 p.2 else 0) :=
    hres.ite hball measurable_const
  have heq : (fun p : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3 =>
      if p.2 ∈ Metric.closedBall p.1 L then
        momentumCubeFourierResidual Λ h hΛ p.1 p.2 else 0) =
      (fun p => momentumCubeFourierLocalizedResidual Λ h L hΛ p.1 p.2) := by
    funext p
    rw [momentumCubeFourierLocalizedResidual_eq_indicator]
    by_cases hp : p.2 ∈ Metric.closedBall p.1 L
    · simp only [Set.indicator_of_mem hp, ite_eq_left hp]
    · simp only [Set.indicator_of_notMem hp, ite_eq_right hp]
  rw [← heq]
  exact hite

end Spatial.Analysis

end
end

section

/-! Jointly measurable original Fock root section under the explicit
electron-localization multiplier. -/
noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons SpatialInteraction.GrossTransform

theorem electronLocalization_rootSection_joint_stronglyMeasurable
    (L : ℝ) (u : FreeFormDomain) :
    StronglyMeasurable
      (fun p : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3 =>
        (electronLocalizationCoefficient L p.1 p.2 : ℂ) •
          fiberRootRepresentative (grossFormRootMap u) p.2) := by
  have hc : Continuous
      (fun p : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3 =>
        (electronLocalizationCoefficient L p.1 p.2 : ℂ)) :=
    Complex.continuous_ofReal.comp (electronLocalizationCoefficient_continuous L)
  have hr : StronglyMeasurable
      (fun p : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3 =>
        fiberRootRepresentative (grossFormRootMap u) p.2) :=
    (Lp.stronglyMeasurable (fiberRootRepresentative (grossFormRootMap u))).comp_measurable
      measurable_snd
  exact hc.stronglyMeasurable.smul hr

end Spatial.Analysis

end
end

section

/-! Jointly measurable original-fiber annihilation section for the literal
localized Fourier residual packet. -/
noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons SpatialInteraction.GrossTransform

theorem momentumCubeFourierLocalizedResidual_joint_stronglyMeasurable
    (Λ h L : ℝ) (hΛ : 0 < Λ) :
    StronglyMeasurable
      (fun p : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3 =>
        momentumCubeFourierLocalizedResidual Λ h L hΛ p.1 p.2) := by
  classical
  have hf : Continuous (momentumCubeCutoffPacket Λ hΛ) :=
    (phaseAt_continuous (SpatialInteraction.Model.cutoffL2 1 Λ (by norm_num) hΛ)).congr
      (fun x => (momentumCubeCutoffPacket_eq_phaseAt Λ hΛ x).symm)
  have hres : StronglyMeasurable
      (fun p : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3 =>
        momentumCubeFourierResidual Λ h hΛ p.1 p.2) := by
    have hc : Continuous
        (fun p : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3 =>
          momentumCubeCutoffPacket Λ hΛ p.2 -
            momentumCubeFourierProjectedPacket Λ h hΛ p.1 p.2) :=
      (hf.comp continuous_snd).sub
        (continuous_momentumCubeFourierProjectedPacket_joint Λ h hΛ)
    change StronglyMeasurable
      (fun p : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3 =>
        momentumCubeCutoffPacket Λ hΛ p.2 -
          momentumCubeFourierProjectedPacket Λ h hΛ p.1 p.2)
    exact hc.stronglyMeasurable
  have hball : MeasurableSet
      {p : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3 |
        p.2 ∈ Metric.closedBall p.1 L} := by
    simpa only [Metric.mem_closedBall] using
      (measurableSet_le (measurable_snd.dist measurable_fst) measurable_const :
        MeasurableSet {p : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3 |
          dist p.2 p.1 ≤ L})
  have hite : StronglyMeasurable
      (fun p : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3 =>
        if p.2 ∈ Metric.closedBall p.1 L then
          momentumCubeFourierResidual Λ h hΛ p.1 p.2 else 0) :=
    hres.ite hball stronglyMeasurable_const
  have heq : (fun p : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3 =>
      if p.2 ∈ Metric.closedBall p.1 L then
        momentumCubeFourierResidual Λ h hΛ p.1 p.2 else 0) =
      (fun p => momentumCubeFourierLocalizedResidual Λ h L hΛ p.1 p.2) := by
    funext p
    rw [momentumCubeFourierLocalizedResidual_eq_indicator]
    by_cases hp : p.2 ∈ Metric.closedBall p.1 L
    · simp only [Set.indicator_of_mem hp, ite_eq_left hp]
    · simp only [Set.indicator_of_notMem hp, ite_eq_right hp]
  rw [← heq]
  exact hite

theorem electronLocalization_residualAnnihilationSection_joint_stronglyMeasurable
    (Λ h L : ℝ) (hΛ : 0 < Λ) (u : FreeFormDomain) :
    StronglyMeasurable
      (fun p : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3 =>
        fiberOrdinaryAnnihilator
          (momentumCubeFourierLocalizedResidual Λ h L hΛ p.1 p.2)
          ((electronLocalizationCoefficient L p.1 p.2 : ℂ) •
            fiberRootRepresentative (grossFormRootMap u) p.2)) := by
  let F : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3 → OneBoson :=
    fun p => momentumCubeFourierLocalizedResidual Λ h L hΛ p.1 p.2
  let V : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3 → FiberRootDomain :=
    fun p => (electronLocalizationCoefficient L p.1 p.2 : ℂ) •
      fiberRootRepresentative (grossFormRootMap u) p.2
  have hF : StronglyMeasurable F :=
    momentumCubeFourierLocalizedResidual_joint_stronglyMeasurable Λ h L hΛ
  have hV : StronglyMeasurable V :=
    electronLocalization_rootSection_joint_stronglyMeasurable L u
  have hpair : StronglyMeasurable (fun p => (F p, V p)) := hF.prodMk hV
  have ha := fiberOrdinaryAnnihilator_continuous.comp_stronglyMeasurable hpair
  change StronglyMeasurable (fun p => fiberOrdinaryAnnihilator (F p) (V p))
  exact ha

end Spatial.Analysis

end
end

section

/-! Joint scalar section for the sharp residual annihilation pairing on
the original Fock carrier. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons SpatialInteraction.GrossTransform

/-- The explicit electron-localized original vector has a jointly strongly
measurable representative in center and electron position. -/
theorem electronLocalization_electronSection_joint_stronglyMeasurable
    (L : ℝ) (u : FreeFormDomain) :
    StronglyMeasurable
      (fun p : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3 =>
        (electronLocalizationCoefficient L p.1 p.2 : ℂ) • u.val p.2) := by
  have hc : Continuous
      (fun p : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3 =>
        (electronLocalizationCoefficient L p.1 p.2 : ℂ)) :=
    Complex.continuous_ofReal.comp (electronLocalizationCoefficient_continuous L)
  have hu : StronglyMeasurable
      (fun p : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3 => u.val p.2) :=
    (Lp.stronglyMeasurable u.val).comp_measurable measurable_snd
  exact hc.stronglyMeasurable.smul hu

/-- The scalar annihilation diagonal has a jointly measurable representative;
its parameter integral is used below to avoid dependent form-domain choices. -/
theorem electronLocalization_residualDiagonalSection_joint_stronglyMeasurable
    (Λ h L : ℝ) (hΛ : 0 < Λ) (u : FreeFormDomain) :
    StronglyMeasurable
      (fun p : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3 =>
        ⟪(electronLocalizationCoefficient L p.1 p.2 : ℂ) • u.val p.2,
          fiberOrdinaryAnnihilator
            (momentumCubeFourierLocalizedResidual Λ h L hΛ p.1 p.2)
            ((electronLocalizationCoefficient L p.1 p.2 : ℂ) •
              fiberRootRepresentative (grossFormRootMap u) p.2)⟫_ℂ) := by
  let U : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3 → BosonicFockSpace :=
    fun p => (electronLocalizationCoefficient L p.1 p.2 : ℂ) • u.val p.2
  let A : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3 → BosonicFockSpace :=
    fun p => fiberOrdinaryAnnihilator
      (momentumCubeFourierLocalizedResidual Λ h L hΛ p.1 p.2)
      ((electronLocalizationCoefficient L p.1 p.2 : ℂ) •
        fiberRootRepresentative (grossFormRootMap u) p.2)
  have hU : StronglyMeasurable U :=
    electronLocalization_electronSection_joint_stronglyMeasurable L u
  have hA : StronglyMeasurable A :=
    electronLocalization_residualAnnihilationSection_joint_stronglyMeasurable Λ h L hΛ u
  have hp : StronglyMeasurable (fun p => (U p, A p)) := hU.prodMk hA
  have hi := (continuous_inner (𝕜 := ℂ)).comp_stronglyMeasurable hp
  change StronglyMeasurable (fun p => ⟪U p, A p⟫_ℂ)
  exact hi

end Spatial.Analysis

end
end
