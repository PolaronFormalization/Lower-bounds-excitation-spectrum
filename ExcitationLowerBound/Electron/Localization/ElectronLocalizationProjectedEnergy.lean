import ExcitationLowerBound.Electron.Localization.ElectronLocalizationCutoffInteractionIntegral
import ExcitationLowerBound.Electron.Localization.ElectronLocalizationProjectedDiagonalIntegral
import ExcitationLowerBound.Electron.Localization.MomentumCubeRetained
import StrongCoupling.Spatial.Fock.Bochner
import StrongCoupling.Spatial.Interaction.Model.FormFactorBounds

/-!
# Electron Localization Projected Energy
-/

section

/-! The normalization on the original free-form domain.
The Gross construction at coupling α is not this energy: here the field
has coupling one and the coefficients are α⁻² for N and −α⁻¹ for Φ.
These diagonal definitions only assemble the existing physical operators
and singular form; they introduce no alternate carrier or interaction. -/
noncomputable section
open MeasureTheory Filter
namespace Spatial.Analysis
open Spatial.Bosons SpatialInteraction.GrossTransform

/-- The physical full-space energy with the manuscript scaling. -/
def scaledFullEnergy (α : ℝ) (u : FreeFormDomain) : ℝ :=
  ‖freeMomentumModulus
    ⟨u.val, freeForm_momentum_mem (show freeFormOperator.domain from u)⟩‖ ^ 2 +
  α⁻¹ ^ 2 * ‖physicalNumberPower (1/2 : ℝ) (uniformRootInput u)‖ ^ 2 -
  α⁻¹ * (constructionLimitForm 1 (by norm_num) u u).re

/-- The same component energy after electron localization, with the radial
operator set to zero only on its proved null exceptional set. -/
def localizedScaledFullEnergy (α L : ℝ) (y : Spatial.EuclideanSpace3)
    (u : FreeFormDomain) : ℝ :=
  electronLocalizationRadialEnergy L y u +
  α⁻¹ ^ 2 * ‖physicalNumberPower (1/2 : ℝ)
    ⟨electronLocalization L y u.val,
      electronLocalization_form_rootNumber_domain L y u⟩‖ ^ 2 -
  α⁻¹ * (constructionLimitForm 1 (by norm_num)
    (electronLocalizationFormAt L y u) (electronLocalizationFormAt L y u)).re

/-- Exact IMS for the manuscript coefficients, obtained from the verified
radial, number and singular interaction identities separately. -/
theorem electronLocalization_scaledFullEnergy_integral
    (α L : ℝ) (hL : 0 < L) (u : FreeFormDomain) :
    Integrable (fun y => localizedScaledFullEnergy α L y u) volume ∧
    (∫ y, localizedScaledFullEnergy α L y u ∂volume) =
      scaledFullEnergy α u + electronLocalizationIMSError L u := by
  have hk := electronLocalization_form_radial_integral L hL u
  have hn := electronLocalization_form_rootNumber_integral L hL u
    (uniformRootInput u).property
  rcases hn with ⟨hni, hne⟩
  have hinput : (⟨u.val, (uniformRootInput u).property⟩ :
      (physicalNumberPower (1/2 : ℝ)).domain) = uniformRootInput u := by
    apply Subtype.ext
    rfl
  rw [hinput] at hne
  have hv := electronLocalization_singularInteraction_integrable L hL 1 (by norm_num) u
  have hvr : Integrable (fun y : Spatial.EuclideanSpace3 =>
    (constructionLimitForm 1 (by norm_num) (electronLocalizationFormAt L y u)
      (electronLocalizationFormAt L y u)).re) volume := hv.re
  have hve := congrArg Complex.re
    (electronLocalization_singularInteraction_integral L hL 1 (by norm_num) u)
  have hre := integral_re hv
  change (∫ y : Spatial.EuclideanSpace3,
    (constructionLimitForm 1 (by norm_num) (electronLocalizationFormAt L y u)
      (electronLocalizationFormAt L y u)).re ∂volume) =
    (∫ y : Spatial.EuclideanSpace3,
      constructionLimitForm 1 (by norm_num) (electronLocalizationFormAt L y u)
        (electronLocalizationFormAt L y u) ∂volume).re at hre
  have hs : (∫ y : Spatial.EuclideanSpace3,
    (constructionLimitForm 1 (by norm_num) (electronLocalizationFormAt L y u)
      (electronLocalizationFormAt L y u)).re ∂volume) =
      (constructionLimitForm 1 (by norm_num) u u).re := hre.trans hve
  constructor
  · exact (hk.1.add (hni.const_mul (α⁻¹ ^ 2))).sub (hvr.const_mul α⁻¹)
  · unfold localizedScaledFullEnergy
    have hadd := integral_add hk.1 (hni.const_mul (α⁻¹ ^ 2))
    have hsub := integral_sub (hk.1.add (hni.const_mul (α⁻¹ ^ 2)))
      (hvr.const_mul α⁻¹)
    simp only [Pi.add_apply] at hsub
    rw [hsub, hadd, integral_const_mul, integral_const_mul, hk.2, hne, hs]
    unfold scaledFullEnergy electronLocalizationIMSError
    ring

/-- At regular centers the component expression is exactly the energy of
 the original localized free-form state. -/
theorem localizedScaledFullEnergy_eq (α L : ℝ) (y : Spatial.EuclideanSpace3)
    (u : FreeFormDomain)
    (hy : electronLocalization L y u.val ∈ freeFormOperator.domain)
    (hr : electronLocalization L y u.val ∈ freeMomentumModulus.domain) :
    localizedScaledFullEnergy α L y u =
      scaledFullEnergy α (electronLocalizationFormAt L y u) := by
  classical
  let uy := electronLocalizationFormAt L y u
  have hv : uy.val = electronLocalization L y u.val := by
    change (if h : electronLocalization L y u.val ∈ freeFormOperator.domain then
      (⟨electronLocalization L y u.val, h⟩ : FreeFormDomain) else 0).val = _
    rw [dite_eq_left hy]
  have hk : (⟨uy.val, freeForm_momentum_mem
      (show freeFormOperator.domain from uy)⟩ : freeMomentumModulus.domain) =
      ⟨electronLocalization L y u.val, hr⟩ := Subtype.ext hv
  have hn : uniformRootInput uy =
      ⟨electronLocalization L y u.val,
        electronLocalization_form_rootNumber_domain L y u⟩ := by
    apply Subtype.ext
    exact hv
  change localizedScaledFullEnergy α L y u = scaledFullEnergy α uy
  unfold localizedScaledFullEnergy scaledFullEnergy
  rw [hk, hn, electronLocalizationRadialEnergy, dite_eq_left hr]

/-- Exact normalized IMS on the actual localized states, including
 integrability and the null exceptional-set identification. -/
theorem electronLocalization_scaledFullEnergy_at_integral
    (α L : ℝ) (hL : 0 < L) (u : FreeFormDomain) :
    Integrable (fun y => scaledFullEnergy α (electronLocalizationFormAt L y u)) volume ∧
    (∫ y, scaledFullEnergy α (electronLocalizationFormAt L y u) ∂volume) =
      scaledFullEnergy α u + electronLocalizationIMSError L u := by
  have he : (fun y => localizedScaledFullEnergy α L y u) =ᵐ[volume]
      (fun y => scaledFullEnergy α (electronLocalizationFormAt L y u)) := by
    filter_upwards [electronLocalization_form_domain_ae L hL u,
      electronLocalization_form_radial_domain_ae L hL u] with y hy hr
    exact localizedScaledFullEnergy_eq α L y u hy hr
  have hi := electronLocalization_scaledFullEnergy_integral α L hL u
  exact ⟨hi.1.congr he, (integral_congr_ae he).symm.trans hi.2⟩

end Spatial.Analysis

end
end

section

/-! Exact preservation of finite phonon-number support under electron
localization on the original electron-phonon space. -/
noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

/-- Electron localization commutes with the actual physical finite-sector
cutoff, at every center and on every original-space state. -/
theorem electronLocalization_numberCutoff_commute (L : ℝ)
    (y : Spatial.EuclideanSpace3) (m : ℕ)
    (u : ElectronPhononSpace) :
    (cutoff Sector m).compLp (electronLocalization L y u) =
      electronLocalization L y ((cutoff Sector m).compLp u) := by
  apply Lp.ext
  filter_upwards [(cutoff Sector m).coeFn_compLp (electronLocalization L y u),
    electronLocalization_ae L y u,
    electronLocalization_ae L y ((cutoff Sector m).compLp u),
    (cutoff Sector m).coeFn_compLp u] with x hleft hu hright hbase
  rw [hleft, hright, hbase, hu]
  exact (cutoff Sector m).map_smul (electronLocalizationCoefficient L y x : ℂ)
    (u x)

/-- Any original state supported in sectors through m remains supported in
those same sectors after localization at every center. -/
theorem electronLocalization_numberSupport (L : ℝ)
    (y : Spatial.EuclideanSpace3) (m : ℕ)
    (u : ElectronPhononSpace)
    (h : (cutoff Sector m).compLp u = u) :
    (cutoff Sector m).compLp (electronLocalization L y u) =
      electronLocalization L y u := by
  rw [electronLocalization_numberCutoff_commute, h]

/-- The chosen localized free-form branch preserves the finite-sector
support for almost every center. -/
theorem electronLocalization_form_numberSupport_ae (L : ℝ) (hL : 0 < L)
    (m : ℕ) (u : FreeFormDomain)
    (h : (cutoff Sector m).compLp u.val = u.val) :
    ∀ᵐ y ∂(volume : Measure Spatial.EuclideanSpace3),
      (cutoff Sector m).compLp (electronLocalizationFormAt L y u).val =
        (electronLocalizationFormAt L y u).val := by
  filter_upwards [electronLocalizationFormAt_ae L hL u] with y hy
  rw [hy]
  exact electronLocalization_numberSupport L y m u.val h

end Spatial.Analysis

end
end

section

/-! Quantitative ultraviolet-tail control from the already constructed
bounded-form limit on the actual original free-form domain. -/
noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons SpatialInteraction.GrossTransform SpatialInteraction.Model

/-- Accepted operator-norm cutoff-to-singular error, specialized to the
diagonal of the actual original free-form domain. -/
theorem electronLocalization_uvTail_diagonal
    (α Λ : ℝ) (hα : 0 ≤ α) (hΛ : 0 < Λ) (u : FreeFormDomain) :
    ‖uvCutoffForm α Λ hα hΛ u u - constructionLimitForm α hα u u‖ ≤
      constructionError α Λ * ‖u‖ ^ 2 := by
  let d := constructionUniformData α hα
  let ℓ : Spatial.Operators.PositiveCutoff := ⟨Λ,hΛ⟩
  have hnorm : ‖uvCutoffBoundedForm α Λ hα hΛ -
      constructionLimitForm α hα‖ ≤ constructionError α Λ := by
    have h := Spatial.Operators.uniformLimitForm_error d Λ hΛ ℓ (le_refl Λ)
    rw [constructionBoundedCutoff_source α hα ℓ] at h
    exact h
  have hp := form_bound
    (uvCutoffBoundedForm α Λ hα hΛ - constructionLimitForm α hα) u u
  have hpoint : ‖uvCutoffForm α Λ hα hΛ u u -
      constructionLimitForm α hα u u‖ ≤
      ‖uvCutoffBoundedForm α Λ hα hΛ -
        constructionLimitForm α hα‖ * ‖u‖ * ‖u‖ := by
    simpa only [sub_apply, uvCutoffBoundedForm_apply] using hp
  exact hpoint.trans (by
    have hh := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hnorm (norm_nonneg u)) (norm_nonneg u)
    simpa only [pow_two, mul_assoc] using hh)

/-- The accepted coefficient tail gives the explicit Λ^(-1/2) rate. -/
theorem electronLocalization_uvTail_rate
    (α Λ : ℝ) (hα : 0 ≤ α) (hΛ : 0 < Λ) :
    constructionError α Λ ≤
      2 * Real.sqrt (14 * unitBallVolume * α / Λ) := by
  unfold constructionError
  have h := Real.sqrt_le_sqrt (coefficientDTail_bound α Λ hα hΛ)
  exact mul_le_mul_of_nonneg_left h (by norm_num)

/-- Integrating the UV difference costs exactly the center-integrated
free-form graph norm, whose IMS error is already known. -/
theorem electronLocalization_uvTail_integral
    (L : ℝ) (hL : 0 < L) (α Λ : ℝ)
    (hα : 0 ≤ α) (hΛ : 0 < Λ) (u : FreeFormDomain) :
    ‖(∫ y : Spatial.EuclideanSpace3,
      uvCutoffForm α Λ hα hΛ (electronLocalizationFormAt L y u)
        (electronLocalizationFormAt L y u) ∂volume) -
      (∫ y : Spatial.EuclideanSpace3,
      constructionLimitForm α hα (electronLocalizationFormAt L y u)
        (electronLocalizationFormAt L y u) ∂volume)‖ ≤
      constructionError α Λ *
        (‖u‖ ^ 2 + electronLocalizationIMSError L u) := by
  let U : Spatial.EuclideanSpace3 → FreeFormDomain :=
    fun y => electronLocalizationFormAt L y u
  let F : Spatial.EuclideanSpace3 → ℂ :=
    fun y => uvCutoffForm α Λ hα hΛ (U y) (U y)
  let G : Spatial.EuclideanSpace3 → ℂ :=
    fun y => constructionLimitForm α hα (U y) (U y)
  have hFi := (electronLocalization_uvCutoff_integral L hL α Λ hα hΛ u).1
  have hGi := electronLocalization_singularInteraction_integrable L hL α hα u
  have hUi := (electronLocalization_form_norm_sq_integral L hL u).1
  have hdiff : Integrable (fun y => F y - G y) volume := hFi.sub hGi
  have hpoint (y : Spatial.EuclideanSpace3) :
      ‖F y - G y‖ ≤ constructionError α Λ * ‖U y‖ ^ 2 :=
    electronLocalization_uvTail_diagonal α Λ hα hΛ (U y)
  have hboundI : Integrable
      (fun y : Spatial.EuclideanSpace3 =>
        constructionError α Λ * ‖U y‖ ^ 2) volume :=
    hUi.const_mul (constructionError α Λ)
  have hmono :
      (∫ y : Spatial.EuclideanSpace3, ‖F y - G y‖ ∂volume) ≤
      ∫ y : Spatial.EuclideanSpace3,
        constructionError α Λ * ‖U y‖ ^ 2 ∂volume :=
    integral_mono hdiff.norm hboundI hpoint
  calc
    _ = ‖∫ y : Spatial.EuclideanSpace3, F y - G y ∂volume‖ := by
      rw [integral_sub hFi hGi]
    _ ≤ ∫ y : Spatial.EuclideanSpace3, ‖F y - G y‖ ∂volume :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ y : Spatial.EuclideanSpace3,
        constructionError α Λ * ‖U y‖ ^ 2 ∂volume := hmono
    _ = constructionError α Λ *
        (‖u‖ ^ 2 + electronLocalizationIMSError L u) := by
      rw [integral_const_mul, electronLocalization_form_norm_sq_ims L hL u]

end Spatial.Analysis

end
end

section

/-! Projected finite-mode energy with the manuscript normalization on the
original free-form carrier. The singular interaction uses the coupling-one
field and an external α⁻¹ coefficient. Its finite-cutoff projected field is
the actual Fourier-side weighted-cell projection; the residual diagonal is
the measurable original-Fock field pairing proved above. -/
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons SpatialInteraction.GrossTransform

/-- The literal projected finite-cutoff interaction diagonal, totalized on
the already-defined null exceptional set of center-domain choices. -/
def projectedInteractionAt
    (Λ h L : ℝ) (hΛ : 0 < Λ)
    (y : Spatial.EuclideanSpace3) (u : FreeFormDomain) : ℂ :=
  uvCutoffForm 1 Λ (by norm_num) hΛ
    (electronLocalizationFormAt L y u) (electronLocalizationFormAt L y u) -
    residualFieldDiagonalAt Λ h L hΛ u y

/-- At a regular center this is exactly the quadratic form of the literal
Fourier-side projected field, with the complete number term untouched. -/
theorem projectedInteractionAt_eq_field
    (Λ h L : ℝ) (hΛ : 0 < Λ) (hh : 0 < h) (hL : 0 < L)
    (y : Spatial.EuclideanSpace3) (u : FreeFormDomain)
    (hy : electronLocalization L y u.val ∈ freeFormOperator.domain) :
    projectedInteractionAt Λ h L hΛ y u =
      ⟪electronLocalization L y u.val,
        projectedFieldOutput Λ h hΛ y
          (grossFormRootMap (⟨electronLocalization L y u.val, hy⟩ : FreeFormDomain))⟫_ℂ := by
  classical
  let uy : FreeFormDomain := ⟨electronLocalization L y u.val, hy⟩
  have hat : electronLocalizationFormAt L y u = uy := by
    apply Subtype.ext
    change (if h : electronLocalization L y u.val ∈ freeFormOperator.domain then
      (⟨electronLocalization L y u.val, h⟩ : FreeFormDomain) else 0).val = _
    rw [dite_eq_left hy]
  have hf := electronLocalization_projectedForm_diagonal Λ h L hΛ hh hL y u hy
  have hr := residualFieldDiagonalAt_eq_field Λ h L hΛ hh hL y u hy
  change uvCutoffForm 1 Λ (by norm_num) hΛ
    (electronLocalizationFormAt L y u) (electronLocalizationFormAt L y u) -
    residualFieldDiagonalAt Λ h L hΛ u y = _
  rw [hat, hf, hr]
  abel

/-- The normalized projected energy is the original localized kinetic and
complete number energy minus α⁻¹ times the projected cutoff interaction.
The displayed correction form exposes the accepted singular IMS and UV tail. -/
def projectedScaledEnergyAt
    (α Λ h L : ℝ) (hΛ : 0 < Λ)
    (y : Spatial.EuclideanSpace3) (u : FreeFormDomain) : ℝ :=
  localizedScaledFullEnergy α L y u +
  α⁻¹ * ((constructionLimitForm 1 (by norm_num)
      (electronLocalizationFormAt L y u) (electronLocalizationFormAt L y u) -
    projectedInteractionAt Λ h L hΛ y u).re)

/-- The same energy in components, showing explicitly that the projected
interaction replaces the coupling-one singular field at this center. -/
theorem projectedScaledEnergyAt_components
    (α Λ h L : ℝ) (hΛ : 0 < Λ)
    (y : Spatial.EuclideanSpace3) (u : FreeFormDomain) :
    projectedScaledEnergyAt α Λ h L hΛ y u =
      electronLocalizationRadialEnergy L y u +
      α⁻¹ ^ 2 * ‖physicalNumberPower (1/2 : ℝ)
        ⟨electronLocalization L y u.val,
          electronLocalization_form_rootNumber_domain L y u⟩‖ ^ 2 -
      α⁻¹ * (projectedInteractionAt Λ h L hΛ y u).re := by
  unfold projectedScaledEnergyAt localizedScaledFullEnergy
  simp only [Complex.sub_re]
  ring

/-- Averaged projected energy on the actual original form domain. The
ultraviolet term is the accepted cutoff-to-singular error at coupling one;
the finite-mode term is the sharp number-window loss. No ground-state
existence or Pekar comparison is assumed in this estimate. -/
theorem electronLocalization_projectedScaledEnergy_integral_bound
    (α Λ h L C₀ : ℝ)
    (hα : 0 < α) (hΛ : 0 < Λ) (hh : 0 < h) (hL : 0 < L)
    (hC : 0 ≤ C₀) (u : FreeFormDomain)
    (hr : u.val ∈ (physicalNumberPower (1/2 : ℝ)).domain)
    (hN : ‖physicalNumberPower (1/2 : ℝ) ⟨u.val, hr⟩‖ ^ 2 ≤
      C₀ * α ^ 2 * ‖u.val‖ ^ 2) :
    Integrable (fun y : Spatial.EuclideanSpace3 =>
      projectedScaledEnergyAt α Λ h L hΛ y u) volume ∧
    (∫ y : Spatial.EuclideanSpace3,
      projectedScaledEnergyAt α Λ h L hΛ y u ∂volume) ≤
      scaledFullEnergy α u + electronLocalizationIMSError L u +
      α⁻¹ * constructionError 1 Λ *
        (‖u‖ ^ 2 + electronLocalizationIMSError L u) +
      (2 * Real.sqrt C₀ * momentumCubeErrorConstant) * L * h *
        Real.sqrt Λ * ‖u.val‖ ^ 2 := by
  let F : Spatial.EuclideanSpace3 → ℂ := fun y =>
    uvCutoffForm 1 Λ (by norm_num) hΛ
      (electronLocalizationFormAt L y u) (electronLocalizationFormAt L y u)
  let S : Spatial.EuclideanSpace3 → ℂ := fun y =>
    constructionLimitForm 1 (by norm_num)
      (electronLocalizationFormAt L y u) (electronLocalizationFormAt L y u)
  let R : Spatial.EuclideanSpace3 → ℂ :=
    residualFieldDiagonalAt Λ h L hΛ u
  let P : Spatial.EuclideanSpace3 → ℂ :=
    fun y => projectedInteractionAt Λ h L hΛ y u
  have hPeq : P = fun y => F y - R y := by
    funext y
    rfl
  have hEeq : (fun y : Spatial.EuclideanSpace3 =>
      projectedScaledEnergyAt α Λ h L hΛ y u) =
      (fun y => localizedScaledFullEnergy α L y u +
        α⁻¹ * (S y - P y).re) := by
    funext y
    rfl
  have hFi : Integrable F volume :=
    (electronLocalization_uvCutoff_integral L hL 1 Λ (by norm_num) hΛ u).1
  have hSi : Integrable S volume :=
    electronLocalization_singularInteraction_integrable L hL 1 (by norm_num) u
  have hRi : Integrable R volume :=
    (residualFieldDiagonalAt_integral_bound Λ h L α C₀ hΛ hh hL hα hC u hr hN).1
  have hPi : Integrable P volume := by
    rw [hPeq]
    exact hFi.sub hRi
  have hQi : Integrable (fun y : Spatial.EuclideanSpace3 =>
      scaledFullEnergy α (electronLocalizationFormAt L y u)) volume :=
    (electronLocalization_scaledFullEnergy_at_integral α L hL u).1
  have hLi : Integrable (fun y : Spatial.EuclideanSpace3 =>
      localizedScaledFullEnergy α L y u) volume :=
    (electronLocalization_scaledFullEnergy_integral α L hL u).1
  have hCi : Integrable (fun y : Spatial.EuclideanSpace3 =>
      (S y - P y).re) volume := (hSi.sub hPi).re
  have hEi : Integrable (fun y : Spatial.EuclideanSpace3 =>
      projectedScaledEnergyAt α Λ h L hΛ y u) volume := by
    rw [hEeq]
    exact hLi.add (hCi.const_mul α⁻¹)
  constructor
  · exact hEi
  let JF : ℂ := ∫ y : Spatial.EuclideanSpace3, F y ∂volume
  let JS : ℂ := ∫ y : Spatial.EuclideanSpace3, S y ∂volume
  let JR : ℂ := ∫ y : Spatial.EuclideanSpace3, R y ∂volume
  have hPint : (∫ y : Spatial.EuclideanSpace3, P y ∂volume) = JF - JR := by
    rw [hPeq]
    rw [integral_sub hFi hRi]
  have hCint : (∫ y : Spatial.EuclideanSpace3, (S y - P y).re ∂volume) =
      (JS - (JF - JR)).re := by
    have hre := integral_re (hSi.sub hPi)
    change (∫ y, (S y - P y).re ∂volume) =
      (∫ y, S y - P y ∂volume).re at hre
    rw [hre, integral_sub hSi hPi, hPint]
  have hEint : (∫ y : Spatial.EuclideanSpace3,
      projectedScaledEnergyAt α Λ h L hΛ y u ∂volume) =
      scaledFullEnergy α u + electronLocalizationIMSError L u +
        α⁻¹ * (JS - (JF - JR)).re := by
    have hadd := integral_add hLi (hCi.const_mul α⁻¹)
    rw [hEeq]
    rw [hadd, integral_const_mul,
      (electronLocalization_scaledFullEnergy_integral α L hL u).2, hCint]
  have hUV : ‖JS - JF‖ ≤
      constructionError 1 Λ *
        (‖u‖ ^ 2 + electronLocalizationIMSError L u) := by
    have h := electronLocalization_uvTail_integral L hL 1 Λ
      (by norm_num) hΛ u
    have h' : ‖JF - JS‖ ≤
        constructionError 1 Λ *
          (‖u‖ ^ 2 + electronLocalizationIMSError L u) := h
    rw [norm_sub_rev]
    exact h'
  have hRnorm : ‖JR‖ ≤ ∫ y : Spatial.EuclideanSpace3, ‖R y‖ ∂volume :=
    norm_integral_le_integral_norm R
  have hCorr : (JS - (JF - JR)).re ≤
      constructionError 1 Λ *
        (‖u‖ ^ 2 + electronLocalizationIMSError L u) +
      (∫ y : Spatial.EuclideanSpace3, ‖R y‖ ∂volume) := by
    have he : JS - (JF - JR) = (JS - JF) + JR := by ring
    rw [he]
    calc
      _ ≤ ‖(JS - JF) + JR‖ := Complex.re_le_norm _
      _ ≤ ‖JS - JF‖ + ‖JR‖ := norm_add_le _ _
      _ ≤ _ := add_le_add hUV hRnorm
  have hRbound := (residualFieldDiagonalAt_integral_bound
    Λ h L α C₀ hΛ hh hL hα hC u hr hN).2
  rw [hEint]
  have hscale := mul_le_mul_of_nonneg_left hCorr (inv_nonneg.mpr hα.le)
  calc
    _ ≤ scaledFullEnergy α u + electronLocalizationIMSError L u +
        α⁻¹ * (constructionError 1 Λ *
          (‖u‖ ^ 2 + electronLocalizationIMSError L u) +
          ∫ y : Spatial.EuclideanSpace3, ‖R y‖ ∂volume) := by
      exact add_le_add (le_refl _) hscale
    _ ≤ _ := by
      rw [mul_add]
      have hh := add_le_add_left hRbound
        (scaledFullEnergy α u + electronLocalizationIMSError L u +
          α⁻¹ * constructionError 1 Λ *
            (‖u‖ ^ 2 + electronLocalizationIMSError L u))
      convert hh using 1 <;> ring

end Spatial.Analysis

end
end
