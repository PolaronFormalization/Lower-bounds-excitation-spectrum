import ExcitationLowerBound.Electron.Localization.ElectronLocalizationProjectedDiagonalSection
import ExcitationLowerBound.Electron.Localization.ElectronLocalizationProjectedJoint
import StrongCoupling.Spatial.Basic

/-!
# Electron Localization Projected Diagonal Integral
-/

section

/-! Parameter-integral realization of the original-carrier residual
annihilation diagonal. The raw representative depends measurably on both
electron position and localization center; on each regular center it is
the actual Fock field pairing. -/
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons SpatialInteraction.GrossTransform

private def residualDiagonalSection
    (Λ h L : ℝ) (hΛ : 0 < Λ) (u : FreeFormDomain)
    (p : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3) : ℂ :=
  ⟪(electronLocalizationCoefficient L p.1 p.2 : ℂ) • u.val p.2,
    fiberOrdinaryAnnihilator
      (momentumCubeFourierLocalizedResidual Λ h L hΛ p.1 p.2)
      ((electronLocalizationCoefficient L p.1 p.2 : ℂ) •
        fiberRootRepresentative (grossFormRootMap u) p.2)⟫_ℂ

/-- The scalar parameter integral has a measurable center representative. -/
def residualAnnihilationDiagonalAt
    (Λ h L : ℝ) (hΛ : 0 < Λ) (u : FreeFormDomain)
    (y : Spatial.EuclideanSpace3) : ℂ :=
  ∫ x : Spatial.EuclideanSpace3,
    residualDiagonalSection Λ h L hΛ u (y,x) ∂volume

theorem residualAnnihilationDiagonalAt_stronglyMeasurable
    (Λ h L : ℝ) (hΛ : 0 < Λ) (u : FreeFormDomain) :
    StronglyMeasurable (residualAnnihilationDiagonalAt Λ h L hΛ u) := by
  have hs : StronglyMeasurable (residualDiagonalSection Λ h L hΛ u) :=
    electronLocalization_residualDiagonalSection_joint_stronglyMeasurable Λ h L hΛ u
  exact hs.integral_prod_right'

/-- At every regular center the measurable parameter integral is exactly
the annihilation half of the Fourier-side residual field diagonal. -/
theorem residualAnnihilationDiagonalAt_eq_field
    (Λ h L : ℝ) (hΛ : 0 < Λ) (hh : 0 < h) (hL : 0 < L)
    (y : Spatial.EuclideanSpace3) (u : FreeFormDomain)
    (hy : electronLocalization L y u.val ∈ freeFormOperator.domain) :
    residualAnnihilationDiagonalAt Λ h L hΛ u y =
      ⟪electronLocalization L y u.val,
        fiberAnnihilatorClass
          (momentumCubeFourierLocalizedResidual Λ h L hΛ y)
          (physicalFourierUnitary.continuous.comp_aestronglyMeasurable
            (momentumCubeLocalizedResidual_aestronglyMeasurable Λ h L hΛ y))
          (Eventually.of_forall (fun x => by
            change ‖physicalFourierUnitary
              (momentumCubeLocalizedResidual Λ h L hΛ y x)‖ ≤ _
            rw [physicalFourierUnitary.norm_map]
            exact momentumCubeLocalizedResidual_norm_le Λ h L hΛ hh hL.le y x))
          (grossFormRootMap (⟨electronLocalization L y u.val, hy⟩ : FreeFormDomain))⟫_ℂ := by
  let uy : FreeFormDomain := ⟨electronLocalization L y u.val, hy⟩
  let F := momentumCubeFourierLocalizedResidual Λ h L hΛ y
  let hF := physicalFourierUnitary.continuous.comp_aestronglyMeasurable
    (momentumCubeLocalizedResidual_aestronglyMeasurable Λ h L hΛ y)
  let hM : ∀ᵐ x ∂(volume : Measure Spatial.EuclideanSpace3),
      ‖F x‖ ≤ momentumCubeLocalizedErrorBound Λ h L :=
    Eventually.of_forall (fun x => by
      change ‖physicalFourierUnitary
        (momentumCubeLocalizedResidual Λ h L hΛ y x)‖ ≤ _
      rw [physicalFourierUnitary.norm_map]
      exact momentumCubeLocalizedResidual_norm_le Λ h L hΛ hh hL.le y x)
  have ha := fiberAnnihilatorClass_ae F hF hM (grossFormRootMap uy)
  have hr := electronLocalization_form_rootRepresentative_ae L y u hy
  have hv := electronLocalization_ae L y u.val
  change (∫ x, residualDiagonalSection Λ h L hΛ u (y,x) ∂volume) =
    ⟪uy.val, fiberAnnihilatorClass F hF hM (grossFormRootMap uy)⟫_ℂ
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ha, hr, hv] with x hax hrx hvx
  rw [hax]
  change residualDiagonalSection Λ h L hΛ u (y,x) =
    ⟪(electronLocalization L y u.val) x,
      fiberOrdinaryAnnihilator (F x)
        (fiberRootRepresentative (grossFormRootMap uy) x)⟫_ℂ
  rw [hrx, hvx]
  rfl

/-- The measurable annihilation diagonal has the sharp unshifted
number-root bound on every regular localization center. -/
theorem residualAnnihilationDiagonalAt_norm_le
    (Λ h L : ℝ) (hΛ : 0 < Λ) (hh : 0 < h) (hL : 0 < L)
    (y : Spatial.EuclideanSpace3) (u : FreeFormDomain)
    (hy : electronLocalization L y u.val ∈ freeFormOperator.domain) :
    ‖residualAnnihilationDiagonalAt Λ h L hΛ u y‖ ≤
      momentumCubeLocalizedErrorBound Λ h L *
        ‖electronLocalization L y u.val‖ *
        ‖physicalNumberPower (1/2 : ℝ)
          ⟨electronLocalization L y u.val,
            electronLocalization_form_rootNumber_domain L y u⟩‖ := by
  let uy : FreeFormDomain := ⟨electronLocalization L y u.val, hy⟩
  let R := grossFormRootMap uy
  let F := momentumCubeFourierLocalizedResidual Λ h L hΛ y
  let hF := physicalFourierUnitary.continuous.comp_aestronglyMeasurable
    (momentumCubeLocalizedResidual_aestronglyMeasurable Λ h L hΛ y)
  let hM : ∀ᵐ x ∂(volume : Measure Spatial.EuclideanSpace3),
      ‖F x‖ ≤ momentumCubeLocalizedErrorBound Λ h L :=
    Eventually.of_forall (fun x => by
      change ‖physicalFourierUnitary
        (momentumCubeLocalizedResidual Λ h L hΛ y x)‖ ≤ _
      rw [physicalFourierUnitary.norm_map]
      exact momentumCubeLocalizedResidual_norm_le Λ h L hΛ hh hL.le y x)
  have hv : (fiberPhysicalRootInput R).val = uy.val :=
    (grossFormRootMap_value uy).trans (freeFormDomainInclusion_apply uy)
  have hN : (⟨(fiberPhysicalRootInput R).val, by
      rw [physicalRootNumber_domains_eq]
      exact (fiberPhysicalRootInput R).property⟩ :
      (physicalNumberPower (1/2 : ℝ)).domain) =
      ⟨electronLocalization L y u.val,
        electronLocalization_form_rootNumber_domain L y u⟩ := by
    apply Subtype.ext
    exact hv
  have hn := fiberAnnihilatorClass_physicalRoot_norm_le F hF hM R
  rw [hN] at hn
  have hk : ‖fiberKernel F hF hM‖ ≤ momentumCubeLocalizedErrorBound Λ h L :=
    momentumCubeFourierResidualKernel_norm_le Λ h L hΛ hh hL.le y
  have ha := residualAnnihilationDiagonalAt_eq_field Λ h L hΛ hh hL y u hy
  rw [ha]
  calc
    _ ≤ ‖electronLocalization L y u.val‖ *
        ‖fiberAnnihilatorClass F hF hM R‖ := norm_inner_le_norm _ _
    _ ≤ ‖electronLocalization L y u.val‖ *
        (momentumCubeLocalizedErrorBound Λ h L *
          ‖physicalNumberPower (1/2 : ℝ)
            ⟨electronLocalization L y u.val,
              electronLocalization_form_rootNumber_domain L y u⟩‖) := by
      exact mul_le_mul_of_nonneg_left
        (hn.trans (mul_le_mul_of_nonneg_right hk (norm_nonneg _)))
        (norm_nonneg _)
    _ = _ := by ring

/-- The measurable residual annihilation diagonal is integrable, and its
source-normalized integral obeys the sharp number-window loss. The model
cutoff is at coupling one; the α⁻¹ coefficient is external. -/
theorem residualAnnihilationDiagonalAt_integral_bound
    (Λ h L α C₀ : ℝ)
    (hΛ : 0 < Λ) (hh : 0 < h) (hL : 0 < L)
    (hα : 0 < α) (hC : 0 ≤ C₀)
    (u : FreeFormDomain)
    (hr : u.val ∈ (physicalNumberPower (1/2 : ℝ)).domain)
    (hN : ‖physicalNumberPower (1/2 : ℝ) ⟨u.val, hr⟩‖ ^ 2 ≤
      C₀ * α ^ 2 * ‖u.val‖ ^ 2) :
    Integrable (residualAnnihilationDiagonalAt Λ h L hΛ u) volume ∧
    2 * α⁻¹ *
      (∫ y : Spatial.EuclideanSpace3,
        ‖residualAnnihilationDiagonalAt Λ h L hΛ u y‖ ∂volume) ≤
      (2 * Real.sqrt C₀ * momentumCubeErrorConstant) * L * h *
        Real.sqrt Λ * ‖u.val‖ ^ 2 := by
  let N := physicalNumberPower (1/2 : ℝ) ⟨u.val, hr⟩
  let M := momentumCubeLocalizedErrorBound Λ h L
  have hmassAE := electronLocalizationCenterMass_ae L hL u.val
  have hnumberAE := electronLocalizationCenterMass_ae L hL N
  have hm : MemLp (fun y : Spatial.EuclideanSpace3 =>
      ‖electronLocalization L y u.val‖) 2 volume :=
    ((memLp_congr_ae hmassAE).mp
      (Lp.memLp (electronLocalizationCenterMass L hL u.val))).norm
  have hn : MemLp (fun y : Spatial.EuclideanSpace3 =>
      ‖electronLocalization L y N‖) 2 volume :=
    ((memLp_congr_ae hnumberAE).mp
      (Lp.memLp (electronLocalizationCenterMass L hL N))).norm
  have hmajorI : Integrable (fun y : Spatial.EuclideanSpace3 =>
      M * ‖electronLocalization L y u.val‖ *
        ‖electronLocalization L y N‖) volume := by
    have hp := hm.integrable_mul hn
    simpa only [Pi.mul_apply, mul_assoc] using hp.const_mul M
  have hbound : ∀ᵐ y ∂(volume : Measure Spatial.EuclideanSpace3),
      ‖residualAnnihilationDiagonalAt Λ h L hΛ u y‖ ≤
        M * ‖electronLocalization L y u.val‖ *
          ‖electronLocalization L y N‖ := by
    filter_upwards [electronLocalization_form_domain_ae L hL u] with y hy
    have hb := residualAnnihilationDiagonalAt_norm_le
      Λ h L hΛ hh hL y u hy
    rw [electronLocalization_form_rootNumber_action L y u hr] at hb
    exact hb
  have hraw : Integrable (residualAnnihilationDiagonalAt Λ h L hΛ u) volume :=
    hmajorI.mono'
      (residualAnnihilationDiagonalAt_stronglyMeasurable Λ h L hΛ u).aestronglyMeasurable
      hbound
  constructor
  · exact hraw
  have hmono :
      (∫ y : Spatial.EuclideanSpace3,
        ‖residualAnnihilationDiagonalAt Λ h L hΛ u y‖ ∂volume) ≤
      ∫ y : Spatial.EuclideanSpace3,
        M * ‖electronLocalization L y u.val‖ *
          ‖electronLocalization L y N‖ ∂volume :=
    integral_mono_ae hraw.norm hmajorI hbound
  have hmaj := electronLocalization_projectedMajorant_integral
    Λ h L α C₀ hΛ hh hL hα hC u hr hN
  have hmajeq :
      (∫ y : Spatial.EuclideanSpace3,
        M * ‖electronLocalization L y u.val‖ *
          ‖physicalNumberPower (1/2 : ℝ)
            ⟨electronLocalization L y u.val,
              electronLocalization_form_rootNumber_domain L y u⟩‖ ∂volume) =
      ∫ y : Spatial.EuclideanSpace3,
        M * ‖electronLocalization L y u.val‖ *
          ‖electronLocalization L y N‖ ∂volume := by
    apply integral_congr_ae
    apply Eventually.of_forall
    intro y
    change M * ‖electronLocalization L y u.val‖ *
      ‖physicalNumberPower (1/2 : ℝ)
        ⟨electronLocalization L y u.val,
          electronLocalization_form_rootNumber_domain L y u⟩‖ =
      M * ‖electronLocalization L y u.val‖ *
        ‖electronLocalization L y N‖
    rw [electronLocalization_form_rootNumber_action L y u hr]
  rw [hmajeq] at hmaj
  exact (mul_le_mul_of_nonneg_left hmono
    (mul_nonneg (by norm_num) (inv_nonneg.mpr hα.le))).trans hmaj

/-- Measurable full-field residual diagonal, expressed by the annihilation
pairing and its creator conjugate. -/
def residualFieldDiagonalAt
    (Λ h L : ℝ) (hΛ : 0 < Λ) (u : FreeFormDomain)
    (y : Spatial.EuclideanSpace3) : ℂ :=
  residualAnnihilationDiagonalAt Λ h L hΛ u y +
    star (residualAnnihilationDiagonalAt Λ h L hΛ u y)

theorem residualFieldDiagonalAt_stronglyMeasurable
    (Λ h L : ℝ) (hΛ : 0 < Λ) (u : FreeFormDomain) :
    StronglyMeasurable (residualFieldDiagonalAt Λ h L hΛ u) := by
  have ha := residualAnnihilationDiagonalAt_stronglyMeasurable Λ h L hΛ u
  exact ha.add ha.star

theorem residualFieldDiagonalAt_eq_field
    (Λ h L : ℝ) (hΛ : 0 < Λ) (hh : 0 < h) (hL : 0 < L)
    (y : Spatial.EuclideanSpace3) (u : FreeFormDomain)
    (hy : electronLocalization L y u.val ∈ freeFormOperator.domain) :
    residualFieldDiagonalAt Λ h L hΛ u y =
      ⟪electronLocalization L y u.val,
        residualFieldOutput Λ h L hΛ hh hL.le y
          (grossFormRootMap (⟨electronLocalization L y u.val, hy⟩ : FreeFormDomain))⟫_ℂ := by
  let uy : FreeFormDomain := ⟨electronLocalization L y u.val, hy⟩
  let R := grossFormRootMap uy
  let F := momentumCubeFourierLocalizedResidual Λ h L hΛ y
  let hF := physicalFourierUnitary.continuous.comp_aestronglyMeasurable
    (momentumCubeLocalizedResidual_aestronglyMeasurable Λ h L hΛ y)
  let hM : ∀ᵐ x ∂(volume : Measure Spatial.EuclideanSpace3),
      ‖F x‖ ≤ momentumCubeLocalizedErrorBound Λ h L :=
    Eventually.of_forall (fun x => by
      change ‖physicalFourierUnitary
        (momentumCubeLocalizedResidual Λ h L hΛ y x)‖ ≤ _
      rw [physicalFourierUnitary.norm_map]
      exact momentumCubeLocalizedResidual_norm_le Λ h L hΛ hh hL.le y x)
  let a := ⟪uy.val, fiberAnnihilatorClass F hF hM R⟫_ℂ
  have hv : (fiberPhysicalRootInput R).val = uy.val :=
    (grossFormRootMap_value uy).trans (freeFormDomainInclusion_apply uy)
  have hp := fiberPointwise_pairing F hF hM R R
  rw [hv] at hp
  have hc : ⟪uy.val, fiberCreatorClass F hF hM R⟫_ℂ = star a := by
    rw [← inner_conj_symm]
    exact congrArg star hp
  have ha := residualAnnihilationDiagonalAt_eq_field Λ h L hΛ hh hL y u hy
  change residualAnnihilationDiagonalAt Λ h L hΛ u y +
      star (residualAnnihilationDiagonalAt Λ h L hΛ u y) =
    ⟪uy.val, fiberAnnihilatorClass F hF hM R + fiberCreatorClass F hF hM R⟫_ℂ
  rw [inner_add_right, ha, hc]

/-- The full residual diagonal is integrable and has exactly the source
α⁻¹ finite-mode loss, with coupling-one Gross packet. -/
theorem residualFieldDiagonalAt_integral_bound
    (Λ h L α C₀ : ℝ)
    (hΛ : 0 < Λ) (hh : 0 < h) (hL : 0 < L)
    (hα : 0 < α) (hC : 0 ≤ C₀)
    (u : FreeFormDomain)
    (hr : u.val ∈ (physicalNumberPower (1/2 : ℝ)).domain)
    (hN : ‖physicalNumberPower (1/2 : ℝ) ⟨u.val, hr⟩‖ ^ 2 ≤
      C₀ * α ^ 2 * ‖u.val‖ ^ 2) :
    Integrable (residualFieldDiagonalAt Λ h L hΛ u) volume ∧
    α⁻¹ * (∫ y : Spatial.EuclideanSpace3,
      ‖residualFieldDiagonalAt Λ h L hΛ u y‖ ∂volume) ≤
      (2 * Real.sqrt C₀ * momentumCubeErrorConstant) * L * h *
        Real.sqrt Λ * ‖u.val‖ ^ 2 := by
  have ha := residualAnnihilationDiagonalAt_integral_bound
    Λ h L α C₀ hΛ hh hL hα hC u hr hN
  have hf : Integrable (residualFieldDiagonalAt Λ h L hΛ u) volume := by
    have hstar : Integrable
        (fun y : Spatial.EuclideanSpace3 =>
          star (residualAnnihilationDiagonalAt Λ h L hΛ u y)) volume :=
      ha.1.norm.mono'
        (residualAnnihilationDiagonalAt_stronglyMeasurable Λ h L hΛ u).star.aestronglyMeasurable
        (Eventually.of_forall (fun y => by simp only [norm_star]; exact le_refl _))
    change Integrable (fun y =>
      residualAnnihilationDiagonalAt Λ h L hΛ u y +
        star (residualAnnihilationDiagonalAt Λ h L hΛ u y)) volume
    exact ha.1.add hstar
  constructor
  · exact hf
  have hpoint (y : Spatial.EuclideanSpace3) :
      ‖residualFieldDiagonalAt Λ h L hΛ u y‖ ≤
        2 * ‖residualAnnihilationDiagonalAt Λ h L hΛ u y‖ := by
    change ‖residualAnnihilationDiagonalAt Λ h L hΛ u y +
      star (residualAnnihilationDiagonalAt Λ h L hΛ u y)‖ ≤ _
    exact (norm_add_le _ _).trans_eq (by simp only [norm_star]; ring)
  have hmono :
      (∫ y : Spatial.EuclideanSpace3,
        ‖residualFieldDiagonalAt Λ h L hΛ u y‖ ∂volume) ≤
      ∫ y : Spatial.EuclideanSpace3,
        2 * ‖residualAnnihilationDiagonalAt Λ h L hΛ u y‖ ∂volume :=
    integral_mono hf.norm (ha.1.norm.const_mul 2) hpoint
  rw [integral_const_mul] at hmono
  have hs := mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hα.le)
  exact hs.trans_eq (by ring) |>.trans ha.2

end Spatial.Analysis

end
end
