import ExcitationLowerBound.Electron.Localization.ElectronLocalizationFormNormIntegral
import ExcitationLowerBound.Electron.Localization.ElectronLocalizationProjectedPairing
import ExcitationLowerBound.Electron.Localization.ElectronLocalizationProjectedSupport
import StrongCoupling.Spatial.Basic

/-!
# Electron Localization Projected Joint
-/

section

/-! Sharp annihilation estimate on a physical root input, measured by the
unshifted number root rather than the shifted graph norm. -/
noncomputable section
open MeasureTheory Filter
namespace Spatial.Analysis
open Spatial.Bosons

theorem fiberAnnihilatorClass_physicalRoot_norm_le
    (F : Spatial.EuclideanSpace3 → OneBoson)
    (hF : AEStronglyMeasurable F
      (volume : Measure Spatial.EuclideanSpace3))
    {M : ℝ}
    (hM : ∀ᵐ x ∂(volume : Measure Spatial.EuclideanSpace3), ‖F x‖ ≤ M)
    (R : FiberPhysicalRoot) :
    ‖fiberAnnihilatorClass F hF hM R‖ ≤
      ‖fiberKernel F hF hM‖ *
        ‖physicalNumberPower (1/2 : ℝ)
          (⟨(fiberPhysicalRootInput R).val, by
            rw [physicalRootNumber_domains_eq]
            exact (fiberPhysicalRootInput R).property⟩ :
            (physicalNumberPower (1/2 : ℝ)).domain)‖ := by
  let K := fiberKernel F hF hM
  let uR : (physicalNumberPower (1/2 : ℝ)).domain :=
    ⟨(fiberPhysicalRootInput R).val, by
      rw [physicalRootNumber_domains_eq]
      exact (fiberPhysicalRootInput R).property⟩
  let a := fiberGeneralizedAnnihilationRootInput K uR
  have hga : (uR.val, generalizedAnnihilation K a) ∈
      (generalizedAnnihilation K).graph :=
    (generalizedAnnihilation K).mem_graph a
  have hgb : (uR.val, fiberGeneralizedAnnihilatorMap K R) ∈
      (generalizedAnnihilation K).graph := by
    exact (fiberPhysicalDomainInclusion_root R) ▸
      fiberGeneralizedAnnihilatorMap_graph K R
  have he : generalizedAnnihilation K a =
      fiberGeneralizedAnnihilatorMap K R :=
    (generalizedAnnihilation K).mem_graph_snd_inj hga hgb rfl
  have hc : fiberGeneralizedAnnihilatorMap K R =
      fiberAnnihilatorClass F hF hM R :=
    fiberAnnihilationMap_identification_root F hF hM R
  change ‖fiberAnnihilatorClass F hF hM R‖ ≤ ‖K‖ *
    ‖physicalNumberPower (1/2 : ℝ) uR‖
  rw [← hc, ← he]
  exact generalizedAnnihilation_root_norm K uR

end Spatial.Analysis

end
end

section

/-! Sharp number-root control of the localized Fourier residual diagonal. -/
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons

theorem residualFieldOutput_diagonal_number_bound
    (Λ h L : ℝ) (hΛ : 0 < Λ) (hh : 0 < h) (hL : 0 ≤ L)
    (y : Spatial.EuclideanSpace3) (R : FiberPhysicalRoot) :
    ‖⟪(fiberPhysicalRootInput R).val,
      residualFieldOutput Λ h L hΛ hh hL y R⟫_ℂ‖ ≤
      2 * momentumCubeLocalizedErrorBound Λ h L *
        ‖(fiberPhysicalRootInput R).val‖ *
        ‖physicalNumberPower (1/2 : ℝ)
          (⟨(fiberPhysicalRootInput R).val, by
            rw [physicalRootNumber_domains_eq]
            exact (fiberPhysicalRootInput R).property⟩ :
            (physicalNumberPower (1/2 : ℝ)).domain)‖ := by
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
  let Rv := (fiberPhysicalRootInput R).val
  let Nv : (physicalNumberPower (1/2 : ℝ)).domain :=
    ⟨Rv, by
      rw [physicalRootNumber_domains_eq]
      exact (fiberPhysicalRootInput R).property⟩
  have hp := residualFieldOutput_diagonal_pairing_bound Λ h L hΛ hh hL y R
  have hi : ‖⟪Rv, fiberAnnihilatorClass F hF hM R⟫_ℂ‖ ≤
      ‖Rv‖ * ‖fiberAnnihilatorClass F hF hM R‖ := norm_inner_le_norm _ _
  have hn := fiberAnnihilatorClass_physicalRoot_norm_le F hF hM R
  have hk : ‖fiberKernel F hF hM‖ ≤ momentumCubeLocalizedErrorBound Λ h L :=
    momentumCubeFourierResidualKernel_norm_le Λ h L hΛ hh hL y
  have hN : ‖fiberAnnihilatorClass F hF hM R‖ ≤
      momentumCubeLocalizedErrorBound Λ h L *
        ‖physicalNumberPower (1/2 : ℝ) Nv‖ :=
    hn.trans (mul_le_mul_of_nonneg_right hk (norm_nonneg _))
  change ‖⟪Rv, residualFieldOutput Λ h L hΛ hh hL y R⟫_ℂ‖ ≤
    2 * momentumCubeLocalizedErrorBound Λ h L * ‖Rv‖ *
      ‖physicalNumberPower (1/2 : ℝ) Nv‖
  calc
    _ ≤ 2 * ‖⟪Rv, fiberAnnihilatorClass F hF hM R⟫_ℂ‖ := hp
    _ ≤ 2 * (‖Rv‖ * ‖fiberAnnihilatorClass F hF hM R‖) :=
      mul_le_mul_of_nonneg_left hi (by norm_num)
    _ ≤ 2 * (‖Rv‖ * (momentumCubeLocalizedErrorBound Λ h L *
        ‖physicalNumberPower (1/2 : ℝ) Nv‖)) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hN (norm_nonneg _)) (by norm_num)
    _ = _ := by ring

end Spatial.Analysis

end
end

section

/-! Sharp residual diagonal on a localized original free-form vector. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons SpatialInteraction.GrossTransform

theorem electronLocalization_projectedResidual_number_bound
    (Λ h L : ℝ) (hΛ : 0 < Λ) (hh : 0 < h) (hL : 0 < L)
    (y : Spatial.EuclideanSpace3) (u : FreeFormDomain)
    (hy : electronLocalization L y u.val ∈ freeFormOperator.domain) :
    ‖⟪electronLocalization L y u.val,
      residualFieldOutput Λ h L hΛ hh hL.le y
        (grossFormRootMap (⟨electronLocalization L y u.val, hy⟩ : FreeFormDomain))⟫_ℂ‖ ≤
      2 * momentumCubeLocalizedErrorBound Λ h L *
        ‖electronLocalization L y u.val‖ *
        ‖physicalNumberPower (1/2 : ℝ)
          ⟨electronLocalization L y u.val,
            electronLocalization_form_rootNumber_domain L y u⟩‖ := by
  let uy : FreeFormDomain := ⟨electronLocalization L y u.val, hy⟩
  let R := grossFormRootMap uy
  have hv : (fiberPhysicalRootInput R).val = uy.val :=
    (grossFormRootMap_value uy).trans (freeFormDomainInclusion_apply uy)
  have hs := residualFieldOutput_diagonal_number_bound
    Λ h L hΛ hh hL.le y R
  have hN : (⟨(fiberPhysicalRootInput R).val, by
      rw [physicalRootNumber_domains_eq]
      exact (fiberPhysicalRootInput R).property⟩ :
      (physicalNumberPower (1/2 : ℝ)).domain) =
      ⟨electronLocalization L y u.val,
        electronLocalization_form_rootNumber_domain L y u⟩ := by
    apply Subtype.ext
    exact hv
  rw [hN] at hs
  rw [hv] at hs
  exact hs

end Spatial.Analysis

end
end

section

/-! Scalar Cauchy inequality for the two exact center-L² localization
maps on the original electron-phonon carrier. -/
noncomputable section
open MeasureTheory Filter
namespace Spatial.Analysis
open Spatial.Bosons

theorem electronLocalization_center_norm_product_le
    (L : ℝ) (hL : 0 < L)
    (u v : ElectronPhononSpace) :
    (∫ y : Spatial.EuclideanSpace3,
      ‖electronLocalization L y u‖ * ‖electronLocalization L y v‖ ∂volume) ≤
      ‖u‖ * ‖v‖ := by
  have hu := electronLocalizationCenterMass_ae L hL u
  have hv := electronLocalizationCenterMass_ae L hL v
  have hfu : MemLp (fun y : Spatial.EuclideanSpace3 =>
      ‖electronLocalization L y u‖) 2 volume := by
    exact ((memLp_congr_ae hu).mp
      (Lp.memLp (electronLocalizationCenterMass L hL u))).norm
  have hfv : MemLp (fun y : Spatial.EuclideanSpace3 =>
      ‖electronLocalization L y v‖) 2 volume := by
    exact ((memLp_congr_ae hv).mp
      (Lp.memLp (electronLocalizationCenterMass L hL v))).norm
  have hc := integral_mul_le_Lp_mul_Lq_of_nonneg
    (μ := volume) Real.HolderConjugate.two_two
    (Eventually.of_forall (fun y => norm_nonneg (electronLocalization L y u)))
    (Eventually.of_forall (fun y => norm_nonneg (electronLocalization L y v)))
    hfu hfv
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at hc
  rw [(electronLocalization_mass_resolution L hL u).2,
    (electronLocalization_mass_resolution L hL v).2,
    Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs,
    abs_of_nonneg (norm_nonneg u), abs_of_nonneg (norm_nonneg v)] at hc
  exact hc

end Spatial.Analysis

end
end

section

/-! The original global number window controls the sharp integrated
mass-number product after electron localization. -/
noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

theorem electronLocalization_numberWindow_product_le
    (L : ℝ) (hL : 0 < L) (α C₀ : ℝ)
    (hα : 0 < α) (hC : 0 ≤ C₀)
    (u : FreeFormDomain)
    (hr : u.val ∈ (physicalNumberPower (1/2 : ℝ)).domain)
    (hN : ‖physicalNumberPower (1/2 : ℝ) ⟨u.val, hr⟩‖ ^ 2 ≤
      C₀ * α ^ 2 * ‖u.val‖ ^ 2) :
    (∫ y : Spatial.EuclideanSpace3,
      ‖electronLocalization L y u.val‖ *
        ‖physicalNumberPower (1/2 : ℝ)
          ⟨electronLocalization L y u.val,
            electronLocalization_form_rootNumber_domain L y u⟩‖ ∂volume) ≤
      α * Real.sqrt C₀ * ‖u.val‖ ^ 2 := by
  let N := physicalNumberPower (1/2 : ℝ) ⟨u.val, hr⟩
  have hroot : ‖N‖ ≤ α * Real.sqrt C₀ * ‖u.val‖ := by
    apply (sq_le_sq₀ (norm_nonneg _)
      (by positivity : 0 ≤ α * Real.sqrt C₀ * ‖u.val‖)).mp
    calc
      _ ≤ C₀ * α ^ 2 * ‖u.val‖ ^ 2 := hN
      _ = _ := by rw [mul_pow, mul_pow, Real.sq_sqrt hC]; ring
  have heq (y : Spatial.EuclideanSpace3) :
      physicalNumberPower (1/2 : ℝ)
        ⟨electronLocalization L y u.val,
          electronLocalization_form_rootNumber_domain L y u⟩ =
        electronLocalization L y N :=
    electronLocalization_form_rootNumber_action L y u hr
  simp_rw [heq]
  calc
    _ ≤ ‖u.val‖ * ‖N‖ := electronLocalization_center_norm_product_le L hL u.val N
    _ ≤ ‖u.val‖ * (α * Real.sqrt C₀ * ‖u.val‖) :=
      mul_le_mul_of_nonneg_left hroot (norm_nonneg _)
    _ = _ := by ring

end Spatial.Analysis

end
end

section

/-! Exact source-normalized finite-mode majorant: the Gross cutoff packet
is taken at coupling one and the manuscript α⁻¹ interaction coefficient
is kept outside the form. -/
noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

theorem electronLocalization_projectedMajorant_integral
    (Λ h L α C₀ : ℝ)
    (hΛ : 0 < Λ) (hh : 0 < h) (hL : 0 < L)
    (hα : 0 < α) (hC : 0 ≤ C₀)
    (u : FreeFormDomain)
    (hr : u.val ∈ (physicalNumberPower (1/2 : ℝ)).domain)
    (hN : ‖physicalNumberPower (1/2 : ℝ) ⟨u.val, hr⟩‖ ^ 2 ≤
      C₀ * α ^ 2 * ‖u.val‖ ^ 2) :
    2 * α⁻¹ * (∫ y : Spatial.EuclideanSpace3,
      momentumCubeLocalizedErrorBound Λ h L *
        ‖electronLocalization L y u.val‖ *
        ‖physicalNumberPower (1/2 : ℝ)
          ⟨electronLocalization L y u.val,
            electronLocalization_form_rootNumber_domain L y u⟩‖ ∂volume) ≤
      (2 * Real.sqrt C₀ * momentumCubeErrorConstant) * L * h *
        Real.sqrt Λ * ‖u.val‖ ^ 2 := by
  have hw := electronLocalization_numberWindow_product_le
    L hL α C₀ hα hC u hr hN
  simp_rw [mul_assoc]
  rw [integral_const_mul]
  have hM : 0 ≤ momentumCubeLocalizedErrorBound Λ h L :=
    momentumCubeLocalizedErrorBound_nonneg Λ h L hh.le hL.le
  have hi := mul_le_mul_of_nonneg_left hw hM
  have hscale := mul_le_mul_of_nonneg_left hi
    (show 0 ≤ (2 * α⁻¹ : ℝ) from
      mul_nonneg (by norm_num) (inv_nonneg.mpr hα.le))
  have hleft : 2 * (α⁻¹ *
      (momentumCubeLocalizedErrorBound Λ h L *
        ∫ y : Spatial.EuclideanSpace3,
          ‖electronLocalization L y u.val‖ *
            ‖physicalNumberPower (1/2 : ℝ)
              ⟨electronLocalization L y u.val,
                electronLocalization_form_rootNumber_domain L y u⟩‖ ∂volume)) =
      (2 * α⁻¹) *
        (momentumCubeLocalizedErrorBound Λ h L *
          ∫ y : Spatial.EuclideanSpace3,
            ‖electronLocalization L y u.val‖ *
              ‖physicalNumberPower (1/2 : ℝ)
                ⟨electronLocalization L y u.val,
                  electronLocalization_form_rootNumber_domain L y u⟩‖ ∂volume) := by
    ring
  rw [hleft]
  refine hscale.trans_eq ?_
  unfold momentumCubeLocalizedErrorBound
  field_simp [hα.ne']

end Spatial.Analysis

end
end

section

/-! The literal Fourier-side finite-rank projection varies strongly
continuously with its center, by the accepted one-particle unitary adapter. -/
noncomputable section
namespace Spatial.Analysis

theorem continuous_momentumCubeProjection
    (Λ h : ℝ) (hΛ : 0 < Λ) (f : Spatial.OnePhonon) :
    Continuous (fun y : Spatial.EuclideanSpace3 =>
      momentumCubeProjection Λ h hΛ y f) := by
  have hc := continuous_momentumCubePhysicalProjection Λ h hΛ
    (physicalFourierUnitary.symm f)
  have ho := physicalFourierUnitary.continuous.comp hc
  exact ho.congr (fun y => by
    change physicalFourierUnitary
      (momentumCubePhysicalProjection Λ h hΛ y (physicalFourierUnitary.symm f)) = _
    rw [momentumCubePhysicalProjection_fourier]
    simp only [physicalFourierUnitary.apply_symm_apply])

end Spatial.Analysis

end
end

section

/-! Joint center-electron continuity of the literal finite-rank
one-particle packet, from contraction and strong center continuity. -/
noncomputable section
open Filter
open scoped Topology
namespace Spatial.Analysis

theorem continuous_momentumCubeFourierProjectedPacket_joint
    (Λ h : ℝ) (hΛ : 0 < Λ) :
    Continuous (fun p : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3 =>
      momentumCubeFourierProjectedPacket Λ h hΛ p.1 p.2) := by
  let f := momentumCubeCutoffPacket Λ hΛ
  have hf : Continuous f :=
    (phaseAt_continuous (SpatialInteraction.Model.cutoffL2 1 Λ (by norm_num) hΛ)).congr
      (fun x => (momentumCubeCutoffPacket_eq_phaseAt Λ hΛ x).symm)
  apply continuous_iff_seqContinuous.mpr
  intro s p hs
  have hsy : Tendsto (fun n => (s n).1) atTop (𝓝 p.1) :=
    continuous_fst.continuousAt.tendsto.comp hs
  have hsx : Tendsto (fun n => (s n).2) atTop (𝓝 p.2) :=
    continuous_snd.continuousAt.tendsto.comp hs
  have hx : Tendsto (fun n => f (s n).2) atTop (𝓝 (f p.2)) :=
    hf.continuousAt.tendsto.comp hsx
  have hy : Tendsto
      (fun n => momentumCubeProjection Λ h hΛ (s n).1 (f p.2))
      atTop (𝓝 (momentumCubeProjection Λ h hΛ p.1 (f p.2))) :=
    (continuous_momentumCubeProjection Λ h hΛ (f p.2)).continuousAt.tendsto.comp hsy
  have hzero := (tendsto_iff_norm_sub_tendsto_zero.mp hx).add
    (tendsto_iff_norm_sub_tendsto_zero.mp hy)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) _ (by
    simpa only [zero_add] using hzero)
  intro n
  let P := momentumCubeProjection Λ h hΛ (s n).1
  let Q := momentumCubeProjection Λ h hΛ p.1
  change ‖P (f (s n).2) - Q (f p.2)‖ ≤
    ‖f (s n).2 - f p.2‖ + ‖P (f p.2) - Q (f p.2)‖
  have hd : P (f (s n).2) - Q (f p.2) =
      P (f (s n).2 - f p.2) + (P (f p.2) - Q (f p.2)) := by
    rw [map_sub]
    abel
  rw [hd]
  exact (norm_add_le _ _).trans (add_le_add
    (by
      change ‖(momentumCubeSpan Λ h hΛ (s n).1).starProjection
        (f (s n).2 - f p.2)‖ ≤ _
      exact (momentumCubeSpan Λ h hΛ (s n).1).norm_starProjection_apply_le _)
    (le_refl _))

end Spatial.Analysis

end
end
