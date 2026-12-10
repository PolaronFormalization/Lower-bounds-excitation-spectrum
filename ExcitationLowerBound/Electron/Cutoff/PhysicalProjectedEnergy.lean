import ExcitationLowerBound.Electron.Cutoff.HilbertSquareSums
import ExcitationLowerBound.Electron.Localization.ElectronLocalizationProjectedEnergy
import ExcitationLowerBound.Electron.Localization.PhysicalEnergySublevels
import StrongCoupling.Analysis.Sobolev.Test
import StrongCoupling.Spatial.Analysis.SmoothTestDensity

/-!
# Physical Projected Energy
-/

section

/-! Real-linear field evaluation for the basis-independent quadratic sums. -/
noncomputable section
open scoped InnerProductSpace
namespace Spatial.Bosons

local instance : InnerProductSpace ℝ BosonicFockSpace :=
  InnerProductSpace.rclikeToReal ℂ BosonicFockSpace

/-- Additivity in the field parameter, extended from the existing coherent graph core. -/
theorem ordinaryFieldHalfMap_add (f g : OneBoson) :
    ordinaryFieldHalfMap (f+g) = ordinaryFieldHalfMap f + ordinaryFieldHalfMap g := by
  apply ContinuousLinearMap.ext_on numberHalfCore_dense
  rintro u ⟨h,rfl⟩
  simp only [add_apply, ordinaryFieldHalfMap_coherent,
    coherentField_action, inner_add_left, add_smul, coherentCreatorOne_add]
  module

/-- Field evaluation is real-linear in its field parameter. -/
theorem ordinaryFieldHalfMap_real_smul (c : ℝ) (f : OneBoson) :
    ordinaryFieldHalfMap (c • f) = c • ordinaryFieldHalfMap f := by
  apply ContinuousLinearMap.ext_on numberHalfCore_dense
  rintro u ⟨h,rfl⟩
  simp only [smul_apply, ordinaryFieldHalfMap_coherent,
    coherentField_action, RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_left,
    coherentCreatorOne_smul, RCLike.conj_ofReal, smul_add, smul_smul]

/-- The bounded real-linear map h ↦ Φ(h)u on the original number graph.
The codomain is the realification of the original Fock space. -/
def ordinaryFieldParameterLinear (u : PhononNumberFormGraph) : OneBoson →ₗ[ℝ] BosonicFockSpace where
  toFun f := ordinaryFieldHalfMap f u
  map_add' f g := by rw [ordinaryFieldHalfMap_add]; rfl
  map_smul' c f := by rw [ordinaryFieldHalfMap_real_smul]; rfl

theorem ordinaryFieldParameterLinear_norm (u : PhononNumberFormGraph) (f : OneBoson) :
    ‖ordinaryFieldParameterLinear u f‖ ≤ (2 * ‖u‖) * ‖f‖ := by
  have h := ordinaryFieldHalfLinear_norm f u
  change ‖ordinaryFieldHalfLinear f u‖ ≤ _
  nlinarith

def ordinaryFieldParameterMap (u : PhononNumberFormGraph) : OneBoson →L[ℝ] BosonicFockSpace :=
  (ordinaryFieldParameterLinear u).mkContinuous (2 * ‖u‖) (ordinaryFieldParameterLinear_norm u)

@[simp] theorem ordinaryFieldParameterMap_apply (u : PhononNumberFormGraph) (f : OneBoson) :
    ordinaryFieldParameterMap u f = ordinaryFieldHalfMap f u := rfl

/-- The precise Parseval--Tonelli conclusion used for quadratic fields:
for a fixed real square-root operator S, the quadratic sum of Φ(ι S e_j)u
is independent of the real field basis; summability of the second sum follows. -/
theorem quadraticField_basis_hasSum {H I J : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (ι : H →L[ℝ] OneBoson)
    (S : H →L[ℝ] H) (e : HilbertBasis I ℝ H) (g : HilbertBasis J ℝ H)
    (u : PhononNumberFormGraph)
    (he : Summable (fun i => ‖ordinaryFieldHalfMap (ι (S (e i))) u‖ ^ 2)) :
    HasSum (fun j => ‖ordinaryFieldHalfMap (ι (S (g j))) u‖ ^ 2)
      (∑' i, ‖ordinaryFieldHalfMap (ι (S (e i))) u‖ ^ 2) := by
  let A := (ordinaryFieldParameterMap u).comp (ι.comp S)
  have hAval (v : H) : A v = ordinaryFieldHalfMap (ι (S v)) u := rfl
  have hA : Summable (fun i => ‖A (e i)‖ ^ 2) := by
    simpa only [hAval] using he
  have h := Spatial.Analysis.hilbertBasis_norm_square_hasSum (E := H) (F := BosonicFockSpace) A e g hA
  change HasSum (fun j => ‖ordinaryFieldHalfMap (ι (S (g j))) u‖ ^ 2)
    (∑' i, ‖ordinaryFieldHalfMap (ι (S (e i))) u‖ ^ 2) at h
  exact h

/-- The source's quadratic eigenbasis sum is basis independent. The common
operator S is the positive square root; its two displayed diagonal actions
are precisely what is used in the Parseval argument. -/
theorem quadraticField_eigenbasis_hasSum {H I J : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (ι : H →ₗᵢ[ℝ] OneBoson)
    (S : H →L[ℝ] H) (e : HilbertBasis I ℝ H) (g : HilbertBasis J ℝ H)
    (t : I → ℝ) (s : J → ℝ) (ht : ∀ i, 0 ≤ t i) (hs : ∀ j, 0 ≤ s j)
    (htsum : Summable t) (heig : ∀ i, S (e i) = Real.sqrt (t i) • e i)
    (hgig : ∀ j, S (g j) = Real.sqrt (s j) • g j) (u : PhononNumberFormGraph) :
    HasSum (fun j => s j * ‖ordinaryFieldHalfMap (ι (g j)) u‖ ^ 2)
      (∑' i, t i * ‖ordinaryFieldHalfMap (ι (e i)) u‖ ^ 2) := by
  have hscale (a : ℝ) (ha : 0 ≤ a) (h : H) :
      ‖ordinaryFieldHalfMap (ι (Real.sqrt a • h)) u‖ ^ 2 =
        a * ‖ordinaryFieldHalfMap (ι h) u‖ ^ 2 := by
    rw [map_smul, ordinaryFieldHalfMap_real_smul, smul_apply,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, Real.sq_sqrt ha]
  have hbound (i : I) : t i * ‖ordinaryFieldHalfMap (ι (e i)) u‖ ^ 2 ≤
      (4 * ‖u‖ ^ 2) * t i := by
    have hf := ordinaryFieldHalfLinear_norm (ι (e i)) u
    rw [ι.norm_map, e.orthonormal.norm_eq_one, mul_one] at hf
    change ‖ordinaryFieldHalfMap (ι (e i)) u‖ ≤ 2 * ‖u‖ at hf
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hf 2
    have hm := mul_le_mul_of_nonneg_left hsq (ht i)
    nlinarith
  have hsum : Summable (fun i => t i * ‖ordinaryFieldHalfMap (ι (e i)) u‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun i => mul_nonneg (ht i) (sq_nonneg _)) hbound
      (htsum.mul_left (4 * ‖u‖ ^ 2))
  have hfirst (i : I) : ‖ordinaryFieldHalfMap (ι (S (e i))) u‖ ^ 2 =
      t i * ‖ordinaryFieldHalfMap (ι (e i)) u‖ ^ 2 := by
    rw [heig i]
    exact hscale _ (ht i) _
  have hsecond (j : J) : ‖ordinaryFieldHalfMap (ι (S (g j))) u‖ ^ 2 =
      s j * ‖ordinaryFieldHalfMap (ι (g j)) u‖ ^ 2 := by
    rw [hgig j]
    exact hscale _ (hs j) _
  have hsum' : Summable (fun i => ‖ordinaryFieldHalfMap (ι.toContinuousLinearMap (S (e i))) u‖ ^ 2) := by
    change Summable (fun i => ‖ordinaryFieldHalfMap (ι (S (e i))) u‖ ^ 2)
    simpa only [hfirst] using hsum
  have h := quadraticField_basis_hasSum ι.toContinuousLinearMap S e g u hsum'
  change HasSum (fun j => ‖ordinaryFieldHalfMap (ι (S (g j))) u‖ ^ 2)
    (∑' i, ‖ordinaryFieldHalfMap (ι (S (e i))) u‖ ^ 2) at h
  simpa only [hfirst, hsecond] using h

end Spatial.Bosons

end
end

section

/-! The projected energy in proved Fourier Fock coordinates.
The interaction has the explicit physical amplitude c_v. Signed ultraviolet
averaging reduces exactly to the global difference of the two actual forms. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace ENNReal Classical
namespace Spatial.Analysis
open Spatial.Bosons Spatial.Operators SpatialInteraction.GrossTransform
variable {J : Type*}
local notation "cv" => dilationAmplitude (2*Real.pi)

/-- Fock Fourier commutes with the actual electron localization multiplier. -/
theorem fullSpaceFockFourier_electronLocalization (b : HilbertBasis J ℂ OneBoson)
    (L : ℝ) (y : Spatial.EuclideanSpace3) (u : ElectronPhononSpace) :
    fullSpaceFockFourier b (electronLocalization L y u) =
      electronLocalization L y (fullSpaceFockFourier b u) := by
  apply Lp.ext
  filter_upwards [fullSpaceFockFourier_ae b (electronLocalization L y u),
    electronLocalization_ae L y u,electronLocalization_ae L y (fullSpaceFockFourier b u),
    fullSpaceFockFourier_ae b u] with x hf hu hl hb
  rw [hf,hu,hl,hb,map_smul]

/-- The totalized domain choices agree at almost every center in both frames. -/
theorem fullSpaceFockFourierFormInput_localization_ae (b : HilbertBasis J ℂ OneBoson)
    (L : ℝ) (hL : 0 < L) (u : FreeFormDomain) :
    ∀ᵐ y ∂(volume : Measure Spatial.EuclideanSpace3),
      fullSpaceFockFourierFormInput b (electronLocalizationFormAt L y u) =
        electronLocalizationFormAt L y (fullSpaceFockFourierFormInput b u) := by
  filter_upwards [electronLocalizationFormAt_ae L hL u,
    electronLocalizationFormAt_ae L hL (fullSpaceFockFourierFormInput b u)] with y hu hv
  apply Subtype.ext
  change fullSpaceFockFourier b (electronLocalizationFormAt L y u).val = _
  rw [hu,hv,fullSpaceFockFourier_electronLocalization]
  rfl

/-- The existing projected cutoff field with its physical real amplitude.
The coefficient correction leaves the complete original number term intact. -/
def physicalProjectedEnergyAt (b : HilbertBasis J ℂ OneBoson)
    (α Λ h L : ℝ) (hΛ : 0 < Λ) (y : Spatial.EuclideanSpace3) (u : FreeFormDomain) : ℝ :=
  let v := fullSpaceFockFourierFormInput b u
  projectedScaledEnergyAt α Λ h L hΛ y v +
    ((1-cv)*α⁻¹)*(projectedInteractionAt Λ h L hΛ y v).re

theorem physicalProjectedEnergyAt_components (b : HilbertBasis J ℂ OneBoson)
    (α Λ h L : ℝ) (hΛ : 0 < Λ) (y : Spatial.EuclideanSpace3) (u : FreeFormDomain) :
    let v := fullSpaceFockFourierFormInput b u
    physicalProjectedEnergyAt b α Λ h L hΛ y u =
      electronLocalizationRadialEnergy L y v +
        α⁻¹^2*‖physicalNumberPower (1/2)
          ⟨electronLocalization L y v.val,electronLocalization_form_rootNumber_domain L y v⟩‖^2 -
        (α⁻¹*cv)*(projectedInteractionAt Λ h L hΛ y v).re := by
  dsimp only [physicalProjectedEnergyAt]
  rw [projectedScaledEnergyAt_components]
  ring

/-- Exact averaged projected energy before estimates. In particular the
signed ultraviolet difference is global, so no alpha-dependent coarse
free-graph norm is needed to control it. -/
theorem physicalProjectedEnergyAt_integral (b : HilbertBasis J ℂ OneBoson)
    (α : ℝ) (hα : 1 ≤ α) (Λ h L C₀ : ℝ)
    (hΛ : 0 < Λ) (hh : 0 < h) (hL : 0 < L) (hC : 0 ≤ C₀) (u : FreeFormDomain)
    (hN : ‖physicalNumberPower (1/2) (uniformRootInput u)‖^2 ≤ C₀*α^2*‖u.val‖^2) :
    let v := fullSpaceFockFourierFormInput b u
    Integrable (fun y : Spatial.EuclideanSpace3 => physicalProjectedEnergyAt b α Λ h L hΛ y u) volume ∧
    (∫ y : Spatial.EuclideanSpace3, physicalProjectedEnergyAt b α Λ h L hΛ y u ∂volume) =
      (fullSpacePhysicalForm α hα (show freeFormOperator.domain from u)
        (show freeFormOperator.domain from u)).re + electronLocalizationIMSError L u +
        (α⁻¹*cv)*(constructionLimitForm 1 (by norm_num) v v - uvCutoffForm 1 Λ (by norm_num) hΛ v v).re +
        (α⁻¹*cv)*(∫ y : Spatial.EuclideanSpace3, residualFieldDiagonalAt Λ h L hΛ v y ∂volume).re := by
  let v := fullSpaceFockFourierFormInput b u
  let S := fun y : Spatial.EuclideanSpace3 => constructionLimitForm 1 (by norm_num)
    (electronLocalizationFormAt L y v) (electronLocalizationFormAt L y v)
  let F := fun y : Spatial.EuclideanSpace3 => uvCutoffForm 1 Λ (by norm_num) hΛ
    (electronLocalizationFormAt L y v) (electronLocalizationFormAt L y v)
  let P := fun y : Spatial.EuclideanSpace3 => projectedInteractionAt Λ h L hΛ y v
  let R := residualFieldDiagonalAt Λ h L hΛ v
  have hn : ‖physicalNumberPower (1/2) (uniformRootInput v)‖ =
      ‖physicalNumberPower (1/2) (uniformRootInput u)‖ :=
    (congrArg norm (fullSpaceFockFourierFormInput_number b u)).trans ((fullSpaceFockFourier b).norm_map _)
  have hm : ‖v.val‖ = ‖u.val‖ := (fullSpaceFockFourier b).norm_map _
  have hNv : ‖physicalNumberPower (1/2) (uniformRootInput v)‖^2 ≤ C₀*α^2*‖v.val‖^2 := by
    rw [hn,hm]
    exact hN
  have hinput : (⟨v.val,(uniformRootInput v).property⟩ : (physicalNumberPower (1/2 : ℝ)).domain) =
      uniformRootInput v := Subtype.ext rfl
  have hR := residualFieldDiagonalAt_integral_bound Λ h L α C₀ hΛ hh hL (by linarith) hC
    v (uniformRootInput v).property (by rw [hinput]; exact hNv)
  have hF := electronLocalization_uvCutoff_integral L hL 1 Λ (by norm_num) hΛ v
  have hSi := electronLocalization_singularInteraction_integrable L hL 1 (by norm_num) v
  have hSe := electronLocalization_singularInteraction_integral L hL 1 (by norm_num) v
  have hP : Integrable P volume := hF.1.sub hR.1
  have hPe : (∫ y, P y ∂volume) = uvCutoffForm 1 Λ (by norm_num) hΛ v v - ∫ y, R y ∂volume := by
    calc
      _ = (∫ y, F y ∂volume) - ∫ y, R y ∂volume := integral_sub hF.1 hR.1
      _ = _ := by rw [hF.2]
  have hSr : (∫ y, (S y).re ∂volume) = (constructionLimitForm 1 (by norm_num) v v).re :=
    (integral_re hSi).trans (congrArg Complex.re hSe)
  have hPr : (∫ y, (P y).re ∂volume) =
      (uvCutoffForm 1 Λ (by norm_num) hΛ v v).re - (∫ y, R y ∂volume).re := by
    have he : (∫ y, (P y).re ∂volume) = (∫ y, P y ∂volume).re := integral_re hP
    rw [hPe,Complex.sub_re] at he
    exact he
  have hSir : Integrable (fun y => (S y).re) volume := hSi.re
  have hPir : Integrable (fun y => (P y).re) volume := hP.re
  have hloc := electronLocalization_scaledFullEnergy_integral α L hL v
  have hp (y : Spatial.EuclideanSpace3) : physicalProjectedEnergyAt b α Λ h L hΛ y u =
      localizedScaledFullEnergy α L y v + α⁻¹*(S y).re - (α⁻¹*cv)*(P y).re := by
    change localizedScaledFullEnergy α L y v + α⁻¹*(S y-P y).re +
      ((1-cv)*α⁻¹)*(P y).re = _
    simp only [Complex.sub_re]
    ring
  have hi := (hloc.1.add (hSir.const_mul α⁻¹)).sub (hPir.const_mul (α⁻¹*cv))
  have herror : electronLocalizationIMSError L v = electronLocalizationIMSError L u := by
    unfold electronLocalizationIMSError
    rw [hm]
  constructor
  · exact hi.congr (Eventually.of_forall fun y => (hp y).symm)
  · calc
      _ = ∫ y : Spatial.EuclideanSpace3,
          localizedScaledFullEnergy α L y v + α⁻¹*(S y).re - (α⁻¹*cv)*(P y).re ∂volume :=
        integral_congr_ae (Eventually.of_forall hp)
      _ = _ := by
        have hadd := integral_add hloc.1 (hSir.const_mul α⁻¹)
        have hsub := integral_sub (hloc.1.add (hSir.const_mul α⁻¹)) (hPir.const_mul (α⁻¹*cv))
        simp only [Pi.add_apply] at hadd hsub
        rw [hsub,hadd,integral_const_mul,integral_const_mul,hloc.2,hSr,hPr,herror,
          fullSpacePhysicalForm_fourier b α hα u]
        unfold scaledFullEnergy
        simp only [Complex.sub_re]
        ring

/-- The physical cutoff packet with coefficient c projects to exactly c
times the existing Fourier projected packet, with the same actual projection. -/
theorem physicalProjectedPacket_fourier (c Λ h : ℝ) (hΛ : 0 < Λ)
    (y x : Spatial.EuclideanSpace3) :
    physicalFourierUnitary (momentumCubePhysicalProjection Λ h hΛ y
      (StrongCoupling.Analysis.Sobolev.lpTranslation 2 x (physicalInverseNormCutoffSmearing c Λ hΛ))) =
      (c : ℂ) • momentumCubeFourierProjectedPacket Λ h hΛ y x := by
  have hf : physicalFourierUnitary (StrongCoupling.Analysis.Sobolev.lpTranslation 2 x (physicalInverseNormCutoffSmearing c Λ hΛ)) =
      (c : ℂ) • momentumCubeCutoffPacket Λ hΛ x := by
    rw [physicalFourier_lpTranslation_phaseAt,physicalInverseNormCutoffSmearing,
      LinearIsometryEquiv.apply_symm_apply,cutoffFormFactorL2_eq_real_smul_model,
      momentumCubeCutoffPacket_eq_phaseAt]
    unfold phaseAt
    rw [map_smul]
  rw [momentumCubePhysicalProjection_fourier,hf,map_smul]
  rfl

private theorem scaledProjectedFieldOutput_ae (Λ h : ℝ) (hΛ : 0 < Λ)
    (y : Spatial.EuclideanSpace3) (R : FiberPhysicalRoot) :
    (cv : ℂ) • projectedFieldOutput Λ h hΛ y R =ᵐ[volume]
      fun x => ordinaryFieldHalfMap ((cv : ℂ) • momentumCubeFourierProjectedPacket Λ h hΛ y x)
        (fiberRootRepresentative R x) := by
  let F := momentumCubeFourierProjectedPacket Λ h hΛ y
  let hF : AEStronglyMeasurable F volume :=
    (momentumCubeFourierProjectedPacket_continuous Λ h hΛ y).aestronglyMeasurable
  let hM : ∀ᵐ x ∂(volume : Measure Spatial.EuclideanSpace3),
      ‖F x‖ ≤ ‖SpatialInteraction.Model.cutoffL2 1 Λ (by norm_num) hΛ‖ :=
    Eventually.of_forall (momentumCubeFourierProjectedPacket_norm_le Λ h hΛ y)
  have ho : projectedFieldOutput Λ h hΛ y R =ᵐ[volume]
      fun x => ordinaryFieldHalfMap (F x) (fiberRootRepresentative R x) := by
    unfold projectedFieldOutput
    filter_upwards [fiberAnnihilatorClass_ae F hF hM R,fiberCreatorClass_ae F hF hM R,
      Lp.coeFn_add (fiberAnnihilatorClass F hF hM R) (fiberCreatorClass F hF hM R)] with x ha hc hs
    simp only [Pi.add_apply] at hs
    rw [hs,ha,hc]
    exact fiberOrdinaryField_eq (F x) (fiberRootRepresentative R x)
  filter_upwards [ho,Lp.coeFn_smul (cv : ℂ) (projectedFieldOutput Λ h hΛ y R)] with x ho hs
  simp only [Pi.smul_apply] at hs
  rw [hs,ho]
  change (cv : ℂ) • ordinaryFieldHalfMap (F x) (fiberRootRepresentative R x) =
    ordinaryFieldHalfMap ((cv : ℂ) • F x) (fiberRootRepresentative R x)
  let f : OneBoson := F x
  let U : PhononNumberFormGraph := fiberRootRepresentative R x
  have hI : cv • f = (cv : ℂ) • f := RCLike.real_smul_eq_coe_smul (K := ℂ) cv f
  have hO : cv • ordinaryFieldHalfMap f U = (cv : ℂ) • ordinaryFieldHalfMap f U :=
    RCLike.real_smul_eq_coe_smul (K := ℂ) cv _
  have hreal := congrArg (fun T : PhononNumberFormGraph →L[ℂ] BosonicFockSpace => T U)
    (ordinaryFieldHalfMap_real_smul cv f)
  change ordinaryFieldHalfMap (cv • f) U = cv • ordinaryFieldHalfMap f U at hreal
  calc
    (cv : ℂ) • ordinaryFieldHalfMap f U = cv • ordinaryFieldHalfMap f U := hO.symm
    _ = ordinaryFieldHalfMap (cv • f) U := hreal.symm
    _ = ordinaryFieldHalfMap ((cv : ℂ) • f) U :=
      congrArg (fun g : OneBoson => ordinaryFieldHalfMap g U) hI

/-- The scaled projected output is the Fourier image of the actual physical
field with smearing P_y v_(<=Lambda,x), on every original number-domain input. -/
theorem physicalProjectedFieldOutput_ae (b : HilbertBasis J ℂ OneBoson)
    (Λ h : ℝ) (hΛ : 0 < Λ) (y : Spatial.EuclideanSpace3) (R : FiberPhysicalRoot) :
    (cv : ℂ) • projectedFieldOutput Λ h hΛ y (fullSpaceFockFourierNumberMap b R) =ᵐ[volume]
      fun x => fockPhysicalFourier b
        (ordinaryFieldHalfMap (momentumCubePhysicalProjection Λ h hΛ y
          (StrongCoupling.Analysis.Sobolev.lpTranslation 2 x (physicalInverseNormCutoffSmearing cv Λ hΛ)))
          (fiberRootRepresentative R x)) := by
  have hs := scaledProjectedFieldOutput_ae Λ h hΛ y (fullSpaceFockFourierNumberMap b R)
  have hr : fiberRootRepresentative (fullSpaceFockFourierNumberMap b R) =ᵐ[volume]
      fun x => secondQuantizationNumberGraph b physicalFourierUnitary (fiberRootRepresentative R x) := by
    rw [fullSpaceFockFourierNumberMap_representative]
    exact amplify_ae volume _ _
  filter_upwards [hs,hr] with x hs hr
  rw [hs,hr]
  have he := secondQuantization_field b physicalFourierUnitary
    (momentumCubePhysicalProjection Λ h hΛ y
      (StrongCoupling.Analysis.Sobolev.lpTranslation 2 x (physicalInverseNormCutoffSmearing cv Λ hΛ))) (fiberRootRepresentative R x)
  rw [physicalProjectedPacket_fourier] at he
  exact he.symm

/-- At every regular center the energy contains precisely the projected
physical field above, while retaining the complete original number energy. -/
theorem physicalProjectedEnergyAt_eq_field (b : HilbertBasis J ℂ OneBoson)
    (α Λ h L : ℝ) (hΛ : 0 < Λ) (hh : 0 < h) (hL : 0 < L)
    (y : Spatial.EuclideanSpace3) (u : FreeFormDomain)
    (hy : electronLocalization L y (fullSpaceFockFourierFormInput b u).val ∈ freeFormOperator.domain) :
    let v := fullSpaceFockFourierFormInput b u
    physicalProjectedEnergyAt b α Λ h L hΛ y u =
      electronLocalizationRadialEnergy L y v +
        α⁻¹^2*‖physicalNumberPower (1/2)
          ⟨electronLocalization L y v.val,electronLocalization_form_rootNumber_domain L y v⟩‖^2 -
        α⁻¹*(⟪electronLocalization L y v.val,(cv : ℂ) • projectedFieldOutput Λ h hΛ y
          (grossFormRootMap (⟨electronLocalization L y v.val,hy⟩ : FreeFormDomain))⟫_ℂ).re := by
  dsimp only
  rw [physicalProjectedEnergyAt_components,projectedInteractionAt_eq_field Λ h L hΛ hh hL y _ hy,
    inner_smul_right]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  ring

end Spatial.Analysis

end
end
