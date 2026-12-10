import ExcitationLowerBound.Electron.Localization.ElectronLocalizationCutoffInteractionIntegral
import ExcitationLowerBound.Electron.Localization.ElectronLocalizationProjectedField
import StrongCoupling.Spatial.Interaction.Model.FormFactorBounds

/-!
# Electron Localization Projected Pairing
-/

section

/-! Actual physical-number-domain graphs of the projected and residual
fields on the original electron-phonon carrier. -/
noncomputable section
open MeasureTheory Filter
namespace Spatial.Analysis
open Spatial.Bosons

private theorem fiberFieldClasses_graph
    (F : Spatial.EuclideanSpace3 → OneBoson)
    (hF : AEStronglyMeasurable F
      (volume : Measure Spatial.EuclideanSpace3))
    {M : ℝ}
    (hM : ∀ᵐ x ∂(volume : Measure Spatial.EuclideanSpace3), ‖F x‖ ≤ M)
    (R : FiberPhysicalRoot) :
    ((fiberPhysicalRootInput R).val,
      fiberAnnihilatorClass F hF hM R + fiberCreatorClass F hF hM R) ∈
        (generalizedField (fiberKernel F hF hM)).graph := by
  let K := fiberKernel F hF hM
  let uR : (physicalNumberPower (1/2 : ℝ)).domain :=
    ⟨(fiberPhysicalRootInput R).val, by
      rw [physicalRootNumber_domains_eq]
      exact (fiberPhysicalRootInput R).property⟩
  have ha : ((fiberPhysicalRootInput R).val,
      fiberGeneralizedAnnihilatorMap K R) ∈
      (fieldChoice false K).graph := by
    change ((fiberPhysicalRootInput R).val,
      fiberGeneralizedAnnihilatorMap K R) ∈
      (generalizedAnnihilation K).graph
    exact (fiberPhysicalDomainInclusion_root R) ▸
      fiberGeneralizedAnnihilatorMap_graph K R
  have hc : ((fiberPhysicalRootInput R).val,
      fiberGeneralizedCreator K R) ∈
      (fieldChoice true K).graph := by
    change ((fiberPhysicalRootInput R).val,
      fiberGeneralizedCreator K R) ∈
      (generalizedCreation K).graph
    let a := generalizedCreationShiftedInput K (fiberPhysicalRootInput R)
    exact (generalizedCreation K).mem_graph_iff.mpr
      ⟨a, generalizedCreationShiftedInput_val K _, rfl⟩
  have hg := twoFields_generalizedField_graph_sum K uR
    (fiberGeneralizedAnnihilatorMap K R) (fiberGeneralizedCreator K R) ha hc
  change ((fiberPhysicalRootInput R).val,
    fiberAnnihilatorClass F hF hM R + fiberCreatorClass F hF hM R) ∈
      (generalizedField K).graph
  convert hg using 1
  rw [fiberAnnihilationMap_identification_root,
    fiberCreation_identification_root]

/-- The literal finite-rank projected packet field has its actual
generalized-field graph on every physical root input. -/
theorem momentumCube_projectedField_graph
    (Λ h : ℝ) (hΛ : 0 < Λ)
    (y : Spatial.EuclideanSpace3) (R : FiberPhysicalRoot) :
    ((fiberPhysicalRootInput R).val, projectedFieldOutput Λ h hΛ y R) ∈
      (generalizedField (momentumCubeFourierProjectedKernel Λ h hΛ y)).graph := by
  exact fiberFieldClasses_graph
    (momentumCubeFourierProjectedPacket Λ h hΛ y)
    (momentumCubeFourierProjectedPacket_continuous Λ h hΛ y).aestronglyMeasurable
    (Eventually.of_forall (momentumCubeFourierProjectedPacket_norm_le Λ h hΛ y)) R

/-- The representation-correct residual field has its actual
generalized-field graph on every physical root input. -/
theorem momentumCube_residualField_graph
    (Λ h L : ℝ) (hΛ : 0 < Λ) (hh : 0 < h) (hL : 0 ≤ L)
    (y : Spatial.EuclideanSpace3) (R : FiberPhysicalRoot) :
    ((fiberPhysicalRootInput R).val, residualFieldOutput Λ h L hΛ hh hL y R) ∈
      (generalizedField (momentumCubeFourierResidualKernel Λ h L hΛ hh hL y)).graph := by
  exact fiberFieldClasses_graph
    (momentumCubeFourierLocalizedResidual Λ h L hΛ y)
    (physicalFourierUnitary.continuous.comp_aestronglyMeasurable
      (momentumCubeLocalizedResidual_aestronglyMeasurable Λ h L hΛ y))
    (Eventually.of_forall (fun x => by
      change ‖physicalFourierUnitary
        (momentumCubeLocalizedResidual Λ h L hΛ y x)‖ ≤ _
      rw [physicalFourierUnitary.norm_map]
      exact momentumCubeLocalizedResidual_norm_le Λ h L hΛ hh hL y x)) R

end Spatial.Analysis

end
end

section

/-! The model cutoff carries √α on the one-phonon coefficient. This
adapter relates the α=1 weighted-cube packet to the actual Gross cutoff
without changing the phonon carrier or assuming a Fock Fourier transport. -/
noncomputable section
open MeasureTheory Filter
namespace Spatial.Analysis
open Spatial.Bosons

theorem cutoff_alpha_sqrt_smul (α Λ : ℝ)
    (k : Spatial.EuclideanSpace3) :
    SpatialInteraction.Model.cutoff α Λ k =
      Real.sqrt α * SpatialInteraction.Model.cutoff 1 Λ k := by
  by_cases hk : ‖k‖ ≤ Λ
  · simp only [SpatialInteraction.Model.cutoff, ite_eq_left hk, SpatialInteraction.Model.v,
      Real.sqrt_one]
    ring
  · simp only [SpatialInteraction.Model.cutoff, ite_eq_right hk, mul_zero]

/-- The actual L² cutoff at coupling α is √α times the coupling-one
cutoff used to construct the weighted cubes. -/
theorem cutoffL2_alpha_sqrt_smul (α Λ : ℝ)
    (hα : 0 ≤ α) (hΛ : 0 < Λ) :
    SpatialInteraction.Model.cutoffL2 α Λ hα hΛ =
      (Real.sqrt α : ℂ) •
        SpatialInteraction.Model.cutoffL2 1 Λ (by norm_num) hΛ := by
  apply Lp.ext
  filter_upwards [SpatialInteraction.Model.cutoffL2_ae α Λ hα hΛ,
    SpatialInteraction.Model.cutoffL2_ae 1 Λ (by norm_num) hΛ,
    Lp.coeFn_smul (Real.sqrt α : ℂ)
      (SpatialInteraction.Model.cutoffL2 1 Λ (by norm_num) hΛ)] with k ha h1 hs
  rw [ha, hs, Pi.smul_apply, h1, cutoff_alpha_sqrt_smul]
  simp only [smul_eq_mul, Complex.ofReal_mul]

/-- The Gross phase factor has the same √α scalar adapter. -/
theorem phaseAt_cutoffL2_alpha (α Λ : ℝ)
    (hα : 0 ≤ α) (hΛ : 0 < Λ)
    (x : Spatial.EuclideanSpace3) :
    phaseAt (SpatialInteraction.Model.cutoffL2 α Λ hα hΛ) x =
      (Real.sqrt α : ℂ) •
        phaseAt (SpatialInteraction.Model.cutoffL2 1 Λ (by norm_num) hΛ) x := by
  rw [cutoffL2_alpha_sqrt_smul α Λ hα hΛ]
  apply Lp.ext
  filter_upwards [phaseAt_ae
      ((Real.sqrt α : ℂ) • SpatialInteraction.Model.cutoffL2 1 Λ (by norm_num) hΛ) x,
    phaseAt_ae (SpatialInteraction.Model.cutoffL2 1 Λ (by norm_num) hΛ) x,
    Lp.coeFn_smul (Real.sqrt α : ℂ)
      (SpatialInteraction.Model.cutoffL2 1 Λ (by norm_num) hΛ),
    Lp.coeFn_smul (Real.sqrt α : ℂ)
      (phaseAt (SpatialInteraction.Model.cutoffL2 1 Λ (by norm_num) hΛ) x)]
      with k hleft hright hbase houter
  rw [hleft, houter, Pi.smul_apply, hright, hbase, Pi.smul_apply]
  ring

end Spatial.Analysis

end
end

section

/-! The representation-correct Fourier residual field obeys the same
weighted-cube error bound as its one-particle kernel. -/
noncomputable section
open MeasureTheory Filter
namespace Spatial.Analysis
open Spatial.Bosons

theorem residualFieldOutput_norm_le
    (Λ h L : ℝ) (hΛ : 0 < Λ) (hh : 0 < h) (hL : 0 ≤ L)
    (y : Spatial.EuclideanSpace3) (R : FiberPhysicalRoot) :
    ‖residualFieldOutput Λ h L hΛ hh hL y R‖ ≤
      2 * momentumCubeLocalizedErrorBound Λ h L * ‖R‖ := by
  let F := momentumCubeFourierLocalizedResidual Λ h L hΛ y
  let hF := physicalFourierUnitary.continuous.comp_aestronglyMeasurable
    (momentumCubeLocalizedResidual_aestronglyMeasurable Λ h L hΛ y)
  let hM : ∀ᵐ x ∂(volume : Measure Spatial.EuclideanSpace3),
      ‖F x‖ ≤ momentumCubeLocalizedErrorBound Λ h L :=
    Eventually.of_forall (fun x => by
      change ‖physicalFourierUnitary
        (momentumCubeLocalizedResidual Λ h L hΛ y x)‖ ≤ _
      rw [physicalFourierUnitary.norm_map]
      exact momentumCubeLocalizedResidual_norm_le Λ h L hΛ hh hL y x)
  change ‖fiberAnnihilatorClass F hF hM R +
    fiberCreatorClass F hF hM R‖ ≤ _
  exact (norm_add_le _ _).trans
    ((add_le_add (fiberAnnihilatorClass_bound F hF hM R)
      (fiberCreatorClass_bound F hF hM R)).trans_eq (by ring))

end Spatial.Analysis

end
end

section

/-! The finite-cutoff interaction diagonal on a localized original state
splits into the literal Fourier-projected field and its residual. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons SpatialInteraction.GrossTransform

theorem electronLocalization_projectedForm_diagonal
    (Λ h L : ℝ) (hΛ : 0 < Λ) (hh : 0 < h) (hL : 0 < L)
    (y : Spatial.EuclideanSpace3) (u : FreeFormDomain)
    (hy : electronLocalization L y u.val ∈ freeFormOperator.domain) :
    uvCutoffForm 1 Λ (by norm_num) hΛ
      (⟨electronLocalization L y u.val, hy⟩ : FreeFormDomain)
      (⟨electronLocalization L y u.val, hy⟩ : FreeFormDomain) =
      ⟪electronLocalization L y u.val,
        projectedFieldOutput Λ h hΛ y
          (grossFormRootMap (⟨electronLocalization L y u.val, hy⟩ : FreeFormDomain))⟫_ℂ +
      ⟪electronLocalization L y u.val,
        residualFieldOutput Λ h L hΛ hh hL.le y
          (grossFormRootMap (⟨electronLocalization L y u.val, hy⟩ : FreeFormDomain))⟫_ℂ := by
  let uy : FreeFormDomain := ⟨electronLocalization L y u.val, hy⟩
  let f := SpatialInteraction.Model.cutoffL2 1 Λ (by norm_num) hΛ
  have hform : uvFieldForm f uy uy =
      ⟪uy.val, grossFormFieldMap f (grossFormRootMap uy)⟫_ℂ := by
    rw [uvFieldForm_apply, freeFormDomainInclusion_apply]
  have hsplit := electronLocalization_projectedField_split
    Λ h L hΛ hh hL y u hy
  change uvFieldForm f uy uy = _
  rw [hform, hsplit, inner_add_right]

end Spatial.Analysis

end
end

section

/-! Pointwise form error for the representation-correct projected field. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons SpatialInteraction.GrossTransform

theorem electronLocalization_projectedResidual_diagonal_bound
    (Λ h L : ℝ) (hΛ : 0 < Λ) (hh : 0 < h) (hL : 0 < L)
    (y : Spatial.EuclideanSpace3) (u : FreeFormDomain)
    (hy : electronLocalization L y u.val ∈ freeFormOperator.domain) :
    ‖⟪electronLocalization L y u.val,
        residualFieldOutput Λ h L hΛ hh hL.le y
          (grossFormRootMap (⟨electronLocalization L y u.val, hy⟩ : FreeFormDomain))⟫_ℂ‖ ≤
      2 * momentumCubeLocalizedErrorBound Λ h L *
        ‖freeFormOperator (⟨electronLocalization L y u.val, hy⟩ : FreeFormDomain)‖ ^ 2 := by
  let uy : FreeFormDomain := ⟨electronLocalization L y u.val, hy⟩
  let R := grossFormRootMap uy
  let v := residualFieldOutput Λ h L hΛ hh hL.le y R
  have h₁ : ‖⟪uy.val, v⟫_ℂ‖ ≤ ‖uy.val‖ * ‖v‖ := norm_inner_le_norm _ _
  have h₂ : ‖v‖ ≤ 2 * momentumCubeLocalizedErrorBound Λ h L * ‖R‖ :=
    residualFieldOutput_norm_le Λ h L hΛ hh hL.le y R
  have h₃ : ‖R‖ ≤ ‖uy‖ := grossFormRootMap_norm uy
  have h₄ : ‖uy.val‖ ≤ ‖uy‖ := by
    simpa only [freeFormDomainInclusion_apply] using freeFormDomain_embedding uy
  change ‖⟪uy.val, v⟫_ℂ‖ ≤
    2 * momentumCubeLocalizedErrorBound Λ h L * ‖freeFormOperator uy‖ ^ 2
  rw [← freeFormDomain_norm]
  calc
    _ ≤ ‖uy.val‖ * ‖v‖ := h₁
    _ ≤ ‖uy‖ * (2 * momentumCubeLocalizedErrorBound Λ h L * ‖R‖) := by
      exact mul_le_mul h₄ h₂ (norm_nonneg _) (norm_nonneg _)
    _ ≤ ‖uy‖ * (2 * momentumCubeLocalizedErrorBound Λ h L * ‖uy‖) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left h₃
          (mul_nonneg (by norm_num)
            (momentumCubeLocalizedErrorBound_nonneg Λ h L hh.le hL.le)))
        (norm_nonneg _)
    _ = _ := by ring

end Spatial.Analysis

end
end

section

/-! The Gross field is continuous and additive in its one-particle packet,
so it scales by real couplings. The creation term makes this a real-scalar
statement, rather than a complex-linear one. -/
noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons SpatialInteraction.GrossTransform

private def grossFormFieldAddHom (R : FiberPhysicalRoot) :
    OneBoson →+ ElectronPhononSpace where
  toFun f := grossFormFieldMap f R
  map_zero' := grossFormFieldMap_zero R
  map_add' f g := grossFormFieldMap_add f g R

theorem grossFormFieldMap_real_smul (r : ℝ) (f : OneBoson)
    (R : FiberPhysicalRoot) :
    grossFormFieldMap ((r : ℂ) • f) R =
      (r : ℂ) • grossFormFieldMap f R := by
  let G := grossFormFieldAddHom R
  have hG : Continuous G := by
    apply AddMonoidHomClass.continuous_of_bound G (2 * ‖R‖)
    intro g
    change ‖grossFormFieldMap g R‖ ≤ (2 * ‖R‖) * ‖g‖
    exact (grossFormFieldMap_bound g R).trans_eq (by ring)
  have hs := map_real_smul G hG r f
  change grossFormFieldMap (r • f) R =
    r • grossFormFieldMap f R at hs
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ) r f,
    RCLike.real_smul_eq_coe_smul (K := ℂ) r (grossFormFieldMap f R)] at hs
  exact hs

theorem grossFormFieldMap_cutoff_alpha
    (α Λ : ℝ) (hα : 0 ≤ α) (hΛ : 0 < Λ)
    (R : FiberPhysicalRoot) :
    grossFormFieldMap (SpatialInteraction.Model.cutoffL2 α Λ hα hΛ) R =
      (Real.sqrt α : ℂ) •
        grossFormFieldMap (SpatialInteraction.Model.cutoffL2 1 Λ (by norm_num) hΛ) R := by
  rw [cutoffL2_alpha_sqrt_smul α Λ hα hΛ]
  exact grossFormFieldMap_real_smul (Real.sqrt α)
    (SpatialInteraction.Model.cutoffL2 1 Λ (by norm_num) hΛ) R

end Spatial.Analysis

end
end

section

/-! General-coupling diagonal of the literal Fourier-projected field. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons SpatialInteraction.GrossTransform

theorem electronLocalization_projectedForm_alpha
    (α Λ h L : ℝ) (hα : 0 ≤ α) (hΛ : 0 < Λ)
    (hh : 0 < h) (hL : 0 < L)
    (y : Spatial.EuclideanSpace3) (u : FreeFormDomain)
    (hy : electronLocalization L y u.val ∈ freeFormOperator.domain) :
    uvCutoffForm α Λ hα hΛ
      (⟨electronLocalization L y u.val, hy⟩ : FreeFormDomain)
      (⟨electronLocalization L y u.val, hy⟩ : FreeFormDomain) =
      (Real.sqrt α : ℂ) *
        (⟪electronLocalization L y u.val,
          projectedFieldOutput Λ h hΛ y
            (grossFormRootMap (⟨electronLocalization L y u.val, hy⟩ : FreeFormDomain))⟫_ℂ +
         ⟪electronLocalization L y u.val,
          residualFieldOutput Λ h L hΛ hh hL.le y
            (grossFormRootMap (⟨electronLocalization L y u.val, hy⟩ : FreeFormDomain))⟫_ℂ) := by
  let uy : FreeFormDomain := ⟨electronLocalization L y u.val, hy⟩
  let f := SpatialInteraction.Model.cutoffL2 α Λ hα hΛ
  have hform : uvFieldForm f uy uy =
      ⟪uy.val, grossFormFieldMap f (grossFormRootMap uy)⟫_ℂ := by
    rw [uvFieldForm_apply, freeFormDomainInclusion_apply]
  have hscale := grossFormFieldMap_cutoff_alpha α Λ hα hΛ (grossFormRootMap uy)
  have hsplit := electronLocalization_projectedField_split
    Λ h L hΛ hh hL y u hy
  change uvFieldForm f uy uy = _
  rw [hform, hscale, hsplit, inner_smul_right, inner_add_right]

end Spatial.Analysis

end
end

section

/-! The diagonal residual field is twice the real part of its
annihilation pairing on the original Fock carrier. -/
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons

theorem residualFieldOutput_diagonal_pairing_bound
    (Λ h L : ℝ) (hΛ : 0 < Λ) (hh : 0 < h) (hL : 0 ≤ L)
    (y : Spatial.EuclideanSpace3) (R : FiberPhysicalRoot) :
    ‖⟪(fiberPhysicalRootInput R).val,
      residualFieldOutput Λ h L hΛ hh hL y R⟫_ℂ‖ ≤
      2 * ‖⟪(fiberPhysicalRootInput R).val,
        fiberAnnihilatorClass
          (momentumCubeFourierLocalizedResidual Λ h L hΛ y)
          (physicalFourierUnitary.continuous.comp_aestronglyMeasurable
            (momentumCubeLocalizedResidual_aestronglyMeasurable Λ h L hΛ y))
          (Eventually.of_forall (fun x => by
            change ‖physicalFourierUnitary
              (momentumCubeLocalizedResidual Λ h L hΛ y x)‖ ≤ _
            rw [physicalFourierUnitary.norm_map]
            exact momentumCubeLocalizedResidual_norm_le Λ h L hΛ hh hL y x)) R⟫_ℂ‖ := by
  let F := momentumCubeFourierLocalizedResidual Λ h L hΛ y
  let hF := physicalFourierUnitary.continuous.comp_aestronglyMeasurable
    (momentumCubeLocalizedResidual_aestronglyMeasurable Λ h L hΛ y)
  let hM : ∀ᵐ x ∂(volume : Measure Spatial.EuclideanSpace3),
      ‖F x‖ ≤ momentumCubeLocalizedErrorBound Λ h L :=
    Eventually.of_forall (fun x => by
      change ‖physicalFourierUnitary
        (momentumCubeLocalizedResidual Λ h L hΛ y x)‖ ≤ _
      rw [physicalFourierUnitary.norm_map]
      exact momentumCubeLocalizedResidual_norm_le Λ h L hΛ hh hL y x)
  let a := ⟪(fiberPhysicalRootInput R).val, fiberAnnihilatorClass F hF hM R⟫_ℂ
  have hp := fiberPointwise_pairing F hF hM R R
  have hc : ⟪(fiberPhysicalRootInput R).val,
      fiberCreatorClass F hF hM R⟫_ℂ = star a := by
    rw [← inner_conj_symm]
    exact congrArg star hp
  change ‖⟪(fiberPhysicalRootInput R).val,
    fiberAnnihilatorClass F hF hM R + fiberCreatorClass F hF hM R⟫_ℂ‖ ≤ 2 * ‖a‖
  rw [inner_add_right, hc]
  exact (norm_add_le a (star a)).trans_eq (by simp only [norm_star]; ring)

end Spatial.Analysis

end
end
