import ExcitationLowerBound.Electron.Localization.ElectronLocalizationCutoffInteractionIntegral
import ExcitationLowerBound.Electron.Localization.ElectronLocalizationFormNormIntegral
import ExcitationLowerBound.Electron.Localization.MomentumCubeRetained
import StrongCoupling.Analysis.Sobolev.Test
import StrongCoupling.Spatial.Analysis.SmoothTestDensity
import StrongCoupling.Spatial.Energy.BoundedFormEvaluation
import StrongCoupling.Spatial.Energy.PhysicalVariationalInputs
import StrongCoupling.Spatial.Energy.UltravioletCutoffNorms

/-!
# Physical Full Space Localization
-/

section

/-! Electron localization of the actual unit-weight spatially translated
annihilator. The argument uses pointwise linearity and the existing integrated
pairing resolution; it does not identify spatial translation with phase
multiplication. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace ENNReal Classical
namespace Spatial.Analysis
open Spatial.Bosons SpatialInteraction.GrossTransform

local notation "A" => configurationWeightedTranslatedAnnihilation unitConfigurationWeight
  unitConfigurationWeight_measurable (by norm_num : (0:ℝ) ≤ 1)
  unitConfigurationWeight_bound unitConfigurationWeight_permutation
local notation "a" => configurationWeightedAnnihilationHalfMap unitConfigurationWeight
  unitConfigurationWeight_measurable (by norm_num : (0:ℝ) ≤ 1)
  unitConfigurationWeight_bound unitConfigurationWeight_permutation

private theorem freeFormNumberMap_eq_grossFormRootMap (u : FreeFormDomain) :
    freeFormNumberMap u = grossFormRootMap u := by
  apply Subtype.ext
  rfl

private theorem unitTranslatedAnnihilation_ae (g : OneBoson) (u : FreeFormDomain) :
    A g (freeFormNumberMap u) =ᵐ[volume]
      fun x => a (StrongCoupling.Analysis.Sobolev.lpTranslation 2 x g) (fiberRootRepresentative (grossFormRootMap u) x) := by
  have h : A g (freeFormNumberMap u) =ᵐ[volume]
      fun x => a (StrongCoupling.Analysis.Sobolev.lpTranslation 2 x g)
        ((numberGraphBochnerUnitary (volume : Measure Spatial.EuclideanSpace3)
          Sector (1/2) (by norm_num)).symm (freeFormNumberMap u) x) := by
    unfold configurationWeightedTranslatedAnnihilation
    exact configurationWeightedFullAnnihilation_ae _ _ _ _ _ _ _ _ _
  simpa only [configurationWeightedTranslatedAnnihilation,
    freeFormNumberMap_eq_grossFormRootMap, fiberRootRepresentative,
    physicalNumberGraphBochnerUnitary] using h

/-- Every regular localized state has exactly the localized annihilation
output, for the spatial smearing used in the new singular forms. -/
theorem electronLocalization_unitTranslatedAnnihilation_action
    (L : ℝ) (y : Spatial.EuclideanSpace3) (g : OneBoson) (u : FreeFormDomain)
    (hy : electronLocalization L y u.val ∈ freeFormOperator.domain) :
    A g (freeFormNumberMap (⟨electronLocalization L y u.val,hy⟩ : FreeFormDomain)) =
      electronLocalization L y (A g (freeFormNumberMap u)) := by
  let uy : FreeFormDomain := ⟨electronLocalization L y u.val,hy⟩
  apply Lp.ext
  filter_upwards [unitTranslatedAnnihilation_ae g uy,
    unitTranslatedAnnihilation_ae g u,
    electronLocalization_form_rootRepresentative_ae L y u hy,
    electronLocalization_ae L y (A g (freeFormNumberMap u))]
    with x hloc hbase hroot he
  rw [hloc,he,hbase,hroot,map_smul]

/-- The actual finite-cutoff annihilation pairing is preserved upon averaging
all localization centers. No Fourier-side field identification is needed. -/
theorem electronLocalization_unitTranslatedAnnihilation_integral
    (L : ℝ) (hL : 0 < L) (g : OneBoson) (u : FreeFormDomain) :
    Integrable (fun y : Spatial.EuclideanSpace3 =>
      ⟪(electronLocalizationFormAt L y u).val,
        A g (freeFormNumberMap (electronLocalizationFormAt L y u))⟫_ℂ) volume ∧
    (∫ y : Spatial.EuclideanSpace3,
      ⟪(electronLocalizationFormAt L y u).val,
        A g (freeFormNumberMap (electronLocalizationFormAt L y u))⟫_ℂ ∂volume) =
      ⟪u.val,A g (freeFormNumberMap u)⟫_ℂ := by
  let field := A g (freeFormNumberMap u)
  have hpoint : (fun y : Spatial.EuclideanSpace3 =>
      ⟪(electronLocalizationFormAt L y u).val,
        A g (freeFormNumberMap (electronLocalizationFormAt L y u))⟫_ℂ) =ᵐ[volume]
      fun y => ⟪electronLocalization L y u.val,electronLocalization L y field⟫_ℂ := by
    filter_upwards [electronLocalization_form_domain_ae L hL u,
      electronLocalizationFormAt_ae L hL u] with y hy hat
    have hu : electronLocalizationFormAt L y u =
        (⟨electronLocalization L y u.val,hy⟩ : FreeFormDomain) := Subtype.ext hat
    rw [hu, electronLocalization_unitTranslatedAnnihilation_action L y g u hy]
  have hc := electronLocalizationCenterMass_ae L hL u.val
  have hf := electronLocalizationCenterMass_ae L hL field
  have hi : Integrable (fun y : Spatial.EuclideanSpace3 =>
      ⟪electronLocalization L y u.val,electronLocalization L y field⟫_ℂ) volume := by
    apply (L2.integrable_inner (𝕜 := ℂ)
      (electronLocalizationCenterMass L hL u.val)
      (electronLocalizationCenterMass L hL field)).congr
    exact (hc.and hf).mono (fun y hy => by
      change ⟪electronLocalizationCenterMass L hL u.val y,
        electronLocalizationCenterMass L hL field y⟫_ℂ = _
      rw [hy.1,hy.2])
  exact ⟨hi.congr hpoint.symm,
    (integral_congr_ae hpoint).trans (electronLocalization_inner_resolution L hL u.val field)⟩

end Spatial.Analysis

end
end

section

/-! Passage of actual spatial-field localization through its verified
ultraviolet limit on the exact alpha form graph. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ENNReal Classical
namespace Spatial.Analysis
open Spatial.Bosons Spatial.Operators

local notation "q" => weightedFullAlphaAnnihilationForm unitConfigurationWeight
  unitConfigurationWeight_measurable (by norm_num : (0:ℝ) ≤ 1)
  unitConfigurationWeight_bound unitConfigurationWeight_permutation
local notation "S" => weightedFullAlphaSingularAnnihilationForm unitConfigurationWeight
  unitConfigurationWeight_measurable (by norm_num : (0:ℝ) ≤ 1)
  unitConfigurationWeight_bound unitConfigurationWeight_permutation
local notation "Q" => weightedFullAlphaCutoffOperator unitConfigurationWeight
  unitConfigurationWeight_measurable (by norm_num : (0:ℝ) ≤ 1)
  unitConfigurationWeight_bound unitConfigurationWeight_permutation

private theorem alphaFullToFreeForm_graphMap (α : ℝ) (hα : 1 ≤ α) (u : FreeFormDomain) :
    alphaFullToFreeForm α hα (alphaFullFormGraphMap α (by linarith) u) = u :=
  (alphaFullFormGraphEquiv α (by linarith)).symm_apply_apply u

/-- Averaging is exact at each finite spatial smearing and alpha. -/
theorem electronLocalization_alphaAnnihilation_integral
    (α : ℝ) (hα : 1 ≤ α) (L : ℝ) (hL : 0 < L) (g : OneBoson) (u : FreeFormDomain) :
    let T := alphaFullFormGraphMap α (by linarith)
    Integrable (fun y : Spatial.EuclideanSpace3 =>
      q α hα g (T (electronLocalizationFormAt L y u)) (T (electronLocalizationFormAt L y u))) volume ∧
    (∫ y : Spatial.EuclideanSpace3,
      q α hα g (T (electronLocalizationFormAt L y u)) (T (electronLocalizationFormAt L y u)) ∂volume) =
      q α hα g (T u) (T u) := by
  let T := alphaFullFormGraphMap α (by linarith)
  have hp (v : FreeFormDomain) : q α hα g (T v) (T v) =
      ((α⁻¹ : ℝ) : ℂ) * ⟪v.val,
        configurationWeightedTranslatedAnnihilation unitConfigurationWeight
          unitConfigurationWeight_measurable (by norm_num : (0:ℝ) ≤ 1)
          unitConfigurationWeight_bound unitConfigurationWeight_permutation g (freeFormNumberMap v)⟫_ℂ := by
    rw [weightedFullAlphaAnnihilationForm_transport, alphaFullToFreeForm_graphMap,
      weightedFullAnnihilationForm_apply, freeFormDomainInclusion_apply]
  have hi := electronLocalization_unitTranslatedAnnihilation_integral L hL g u
  change Integrable _ volume ∧ _ = _
  constructor
  · exact (hi.1.const_mul ((α⁻¹ : ℝ) : ℂ)).congr
      (Eventually.of_forall fun y => (hp (electronLocalizationFormAt L y u)).symm)
  · calc
      _ = ∫ y : Spatial.EuclideanSpace3, ((α⁻¹ : ℝ) : ℂ) *
          ⟪(electronLocalizationFormAt L y u).val,
            configurationWeightedTranslatedAnnihilation unitConfigurationWeight
              unitConfigurationWeight_measurable (by norm_num : (0:ℝ) ≤ 1)
              unitConfigurationWeight_bound unitConfigurationWeight_permutation g
              (freeFormNumberMap (electronLocalizationFormAt L y u))⟫_ℂ ∂volume :=
        integral_congr_ae (Eventually.of_forall fun y => hp (electronLocalizationFormAt L y u))
      _ = _ := by rw [integral_const_mul, hi.2]; exact (hp u).symm

theorem electronLocalization_operator_limit_integral
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T : FreeFormDomain →L[ℂ] E) (Qn : ℕ → E →L[ℂ] E) (Qlim : E →L[ℂ] E)
    (hop : Tendsto Qn atTop (𝓝 Qlim)) (L : ℝ) (hL : 0 < L) (u : FreeFormDomain)
    (hfinite : ∀ n, Integrable (fun y : Spatial.EuclideanSpace3 =>
      ⟪T (electronLocalizationFormAt L y u),Qn n (T (electronLocalizationFormAt L y u))⟫_ℂ) volume ∧
      (∫ y : Spatial.EuclideanSpace3,
        ⟪T (electronLocalizationFormAt L y u),Qn n (T (electronLocalizationFormAt L y u))⟫_ℂ ∂volume) =
        ⟪T u,Qn n (T u)⟫_ℂ) :
    Integrable (fun y : Spatial.EuclideanSpace3 =>
      ⟪T (electronLocalizationFormAt L y u),Qlim (T (electronLocalizationFormAt L y u))⟫_ℂ) volume ∧
    (∫ y : Spatial.EuclideanSpace3,
      ⟪T (electronLocalizationFormAt L y u),Qlim (T (electronLocalizationFormAt L y u))⟫_ℂ ∂volume) =
      ⟪T u,Qlim (T u)⟫_ℂ := by
  let F : ℕ → Spatial.EuclideanSpace3 → ℂ := fun n y =>
    ⟪T (electronLocalizationFormAt L y u),Qn n (T (electronLocalizationFormAt L y u))⟫_ℂ
  let f : Spatial.EuclideanSpace3 → ℂ := fun y =>
    ⟪T (electronLocalizationFormAt L y u),Qlim (T (electronLocalizationFormAt L y u))⟫_ℂ
  obtain ⟨B,hB,hbound⟩ := (Metric.isBounded_range_of_tendsto Qn hop).exists_pos_norm_le
  have hBn (n : ℕ) : ‖Qn n‖ ≤ B := hbound _ ⟨n,rfl⟩
  have hpoint (v : FreeFormDomain) :
      Tendsto (fun n => ⟪T v,Qn n (T v)⟫_ℂ) atTop (𝓝 ⟪T v,Qlim (T v)⟫_ℂ) := by
    have hc : Continuous (fun A : E →L[ℂ] E => ⟪T v,A (T v)⟫_ℂ) :=
      continuous_const.inner (𝕜 := ℂ) (ContinuousLinearMap.apply ℂ E (T v)).continuous
    exact (hc.tendsto Qlim).comp hop
  have hlim (y : Spatial.EuclideanSpace3) : Tendsto (fun n => F n y) atTop (𝓝 (f y)) :=
    hpoint (electronLocalizationFormAt L y u)
  have hFi (n : ℕ) : Integrable (F n) volume := (hfinite n).1
  let D := B * ‖T‖^2
  have hdom (n : ℕ) (y : Spatial.EuclideanSpace3) :
      ‖F n y‖ ≤ D * ‖electronLocalizationFormAt L y u‖^2 := by
    let v := electronLocalizationFormAt L y u
    calc
      ‖F n y‖ ≤ ‖T v‖ * ‖Qn n (T v)‖ := norm_inner_le_norm _ _
      _ ≤ ‖T v‖ * (B * ‖T v‖) := mul_le_mul_of_nonneg_left
        (((Qn n).le_opNorm (T v)).trans
          (mul_le_mul_of_nonneg_right (hBn n) (norm_nonneg _))) (norm_nonneg _)
      _ = B * ‖T v‖^2 := by ring
      _ ≤ B * (‖T‖ * ‖v‖)^2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm v) 2) hB.le
      _ = D * ‖v‖^2 := by dsimp [D]; ring
  have hDi := (electronLocalization_form_norm_sq_integral L hL u).1.const_mul D
  have hmeas : AEStronglyMeasurable f volume :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hFi n).1) (Eventually.of_forall hlim)
  have hfi : Integrable f volume := hDi.mono' hmeas (Eventually.of_forall fun y =>
    le_of_tendsto (hlim y).norm (Eventually.of_forall fun n => hdom n y))
  have hint := tendsto_integral_filter_of_dominated_convergence
    (fun y => D * ‖electronLocalizationFormAt L y u‖^2)
    (Eventually.of_forall fun n => (hFi n).1)
    (Eventually.of_forall fun n => Eventually.of_forall fun y => hdom n y)
    hDi (Eventually.of_forall hlim)
  exact ⟨hfi,tendsto_nhds_unique
    (hint.congr' (Eventually.of_forall fun n => (hfinite n).2)) (hpoint u)⟩

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ENNReal Classical
namespace Spatial.Analysis
open Spatial.Bosons Spatial.Operators

local notation "q" => weightedFullAlphaAnnihilationForm unitConfigurationWeight
  unitConfigurationWeight_measurable (by norm_num : (0:ℝ) ≤ 1)
  unitConfigurationWeight_bound unitConfigurationWeight_permutation
local notation "S" => weightedFullAlphaSingularAnnihilationForm unitConfigurationWeight
  unitConfigurationWeight_measurable (by norm_num : (0:ℝ) ≤ 1)
  unitConfigurationWeight_bound unitConfigurationWeight_permutation
local notation "Q" => weightedFullAlphaCutoffOperator unitConfigurationWeight
  unitConfigurationWeight_measurable (by norm_num : (0:ℝ) ≤ 1)
  unitConfigurationWeight_bound unitConfigurationWeight_permutation

/-- Exact integrability and averaged identity for the actual singular
annihilation form, by the finite-cutoff passage. -/
theorem electronLocalization_singularAnnihilation_integral
    (α : ℝ) (hα : 1 ≤ α) (c L : ℝ) (hL : 0 < L) (u : FreeFormDomain) :
    let T := alphaFullFormGraphMap α (by linarith)
    Integrable (fun y : Spatial.EuclideanSpace3 =>
      S α hα c (T (electronLocalizationFormAt L y u)) (T (electronLocalizationFormAt L y u))) volume ∧
    (∫ y : Spatial.EuclideanSpace3,
      S α hα c (T (electronLocalizationFormAt L y u)) (T (electronLocalizationFormAt L y u)) ∂volume) =
      S α hα c (T u) (T u) := by
  let T := alphaFullFormGraphMap α (by linarith)
  let Qn : ℕ → AlphaFullFormDomain α →L[ℂ] AlphaFullFormDomain α :=
    fun n => Q α hα c (positiveNatCutoff n)
  let Qlim : AlphaFullFormDomain α →L[ℂ] AlphaFullFormDomain α :=
    weightedFullAlphaSingularAnnihilationOperator unitConfigurationWeight
      unitConfigurationWeight_measurable (by norm_num : (0:ℝ) ≤ 1)
      unitConfigurationWeight_bound unitConfigurationWeight_permutation α hα c
  have hop : Tendsto Qn atTop (𝓝 Qlim) :=
    weightedFullAlphaSingularAnnihilationOperator_nat_tendsto unitConfigurationWeight
      unitConfigurationWeight_measurable (by norm_num : (0:ℝ) ≤ 1)
      unitConfigurationWeight_bound unitConfigurationWeight_permutation α hα c
  have hfinite (n : ℕ) :
      Integrable (fun y : Spatial.EuclideanSpace3 =>
        ⟪T (electronLocalizationFormAt L y u),
          Qn n (T (electronLocalizationFormAt L y u))⟫_ℂ) volume ∧
      (∫ y : Spatial.EuclideanSpace3,
        ⟪T (electronLocalizationFormAt L y u),
          Qn n (T (electronLocalizationFormAt L y u))⟫_ℂ ∂volume) =
        ⟪T u,Qn n (T u)⟫_ℂ := by
    have hi := electronLocalization_alphaAnnihilation_integral α hα L hL
      (physicalInverseNormCutoffSmearing c (positiveNatCutoff n).val (positiveNatCutoff n).property) u
    simp only [weightedFullAlphaAnnihilationForm,operatorBoundedForm_apply] at hi
    exact hi
  simp only [weightedFullAlphaSingularAnnihilationForm,operatorBoundedForm_apply]
  have hpartial := electronLocalization_operator_limit_integral
    (E := AlphaFullFormDomain α) T Qn Qlim hop L hL u
  have hh := hpartial hfinite
  exact hh

end Spatial.Analysis

end
end

section

/-! Physical full-form IMS ingredients on the original ambient-norm domain.
The free graph norm is used only as an algebraic energy coordinate. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace ENNReal Classical
namespace Spatial.Analysis
open Spatial.Bosons Spatial.Operators SpatialInteraction.GrossTransform

/-- The exact free kinetic plus alpha-weighted original number energy,
expressed using the already verified original graph identity. -/
theorem alphaFullGraphAction_norm_sq (α : ℝ) (hα : 1 ≤ α) (u : FreeFormDomain) :
    ‖graphAction (alphaFullFormOperator α) (alphaFullFormOperator_closed α)
      (alphaFullFormGraphMap α (by linarith) u)‖^2 =
      ‖u‖^2 - ‖u.val‖^2 + (α⁻¹^2-1)*‖physicalNumberPower (1/2) (uniformRootInput u)‖^2 := by
  have ha := alphaFullFormGraphInput_norm_sq α (by linarith) u
  have hg := graphDomain_norm_sq (alphaFullFormOperator α) (alphaFullFormOperator_closed α)
    (alphaFullFormGraphMap α (by linarith) u)
  rw [alphaFullFormGraphMap_inclusion,freeFormDomainInclusion_apply] at hg
  have hf := freeForm_norm_identity u
  rw [uniformRootInput_action]
  change ‖alphaFullFormGraphMap α (by linarith) u‖^2 = _ at ha
  nlinarith only [ha,hg,hf]

/-- This is the actual negative-c_v Hamiltonian, including the exact singular
annihilation limit; the ambient norm of its physical domain is unchanged. -/
theorem fullSpacePhysicalForm_diagonal_graph (α : ℝ) (hα : 1 ≤ α) (u : FreeFormDomain) :
    (fullSpacePhysicalForm α hα (show freeFormOperator.domain from u)
      (show freeFormOperator.domain from u)).re =
      ‖u‖^2 - ‖u.val‖^2 + (α⁻¹^2-1)*‖physicalNumberPower (1/2) (uniformRootInput u)‖^2 -
        2*(weightedFullAlphaSingularAnnihilationForm unitConfigurationWeight
          unitConfigurationWeight_measurable (by norm_num : (0:ℝ) ≤ 1)
          unitConfigurationWeight_bound unitConfigurationWeight_permutation α hα (dilationAmplitude (2*Real.pi))
          (alphaFullFormGraphMap α (by linarith) u) (alphaFullFormGraphMap α (by linarith) u)).re := by
  have h := weightedFullAlphaHamiltonianForm_negative_coupling unitConfigurationWeight
    unitConfigurationWeight_measurable (by norm_num : (0:ℝ) ≤ 1)
    unitConfigurationWeight_bound unitConfigurationWeight_permutation α hα
    (dilationAmplitude (2*Real.pi)) (alphaFullFormGraphMap α (by linarith) u)
  rw [alphaFullGraphAction_norm_sq α hα u] at h
  exact h

/-- Exact averaged kinetic plus alpha-scaled number energy on the physical
states, obtained from the original graph, mass and number identities. -/
theorem electronLocalization_alphaFullGraphAction_integral
    (α : ℝ) (hα : 1 ≤ α) (L : ℝ) (hL : 0 < L) (u : FreeFormDomain) :
    let T := alphaFullFormGraphMap α (by linarith)
    let K := graphAction (alphaFullFormOperator α) (alphaFullFormOperator_closed α)
    Integrable (fun y : Spatial.EuclideanSpace3 =>
      ‖K (T (electronLocalizationFormAt L y u))‖^2) volume ∧
    (∫ y : Spatial.EuclideanSpace3, ‖K (T (electronLocalizationFormAt L y u))‖^2 ∂volume) =
      ‖K (T u)‖^2 + electronLocalizationIMSError L u := by
  let U := fun y : Spatial.EuclideanSpace3 => electronLocalizationFormAt L y u
  have hm := electronLocalization_mass_resolution L hL u.val
  have hma : (fun y : Spatial.EuclideanSpace3 => ‖(U y).val‖^2) =ᵐ[volume]
      fun y => ‖electronLocalization L y u.val‖^2 :=
    (electronLocalizationFormAt_ae L hL u).mono
      (fun y hy => congrArg (fun v : ElectronPhononSpace => ‖v‖^2) hy)
  have hmi := hm.1.congr hma.symm
  have hme := (integral_congr_ae hma).trans hm.2
  have hn := electronLocalization_form_rootNumber_integral L hL u (uniformRootInput u).property
  have hinput : (⟨u.val,(uniformRootInput u).property⟩ :
      (physicalNumberPower (1/2 : ℝ)).domain) = uniformRootInput u := Subtype.ext rfl
  rw [hinput] at hn
  have hna : (fun y : Spatial.EuclideanSpace3 =>
      ‖physicalNumberPower (1/2) (uniformRootInput (U y))‖^2) =ᵐ[volume]
      fun y => ‖physicalNumberPower (1/2)
        ⟨electronLocalization L y u.val,electronLocalization_form_rootNumber_domain L y u⟩‖^2 := by
    filter_upwards [electronLocalizationFormAt_ae L hL u] with y hy
    have he : uniformRootInput (U y) =
        ⟨electronLocalization L y u.val,electronLocalization_form_rootNumber_domain L y u⟩ :=
      Subtype.ext hy
    rw [he]
  have hni := hn.1.congr hna.symm
  have hne := (integral_congr_ae hna).trans hn.2
  have hgi : Integrable (fun y => ‖U y‖^2) volume :=
    (electronLocalization_form_norm_sq_integral L hL u).1
  have hge : (∫ y, ‖U y‖^2 ∂volume) = ‖u‖^2 + electronLocalizationIMSError L u :=
    electronLocalization_form_norm_sq_ims L hL u
  have hi := (hgi.sub hmi).add (hni.const_mul (α⁻¹^2-1))
  constructor
  · exact hi.congr (Eventually.of_forall fun y =>
      (alphaFullGraphAction_norm_sq α hα (U y)).symm)
  · calc
      _ = ∫ y : Spatial.EuclideanSpace3,
          (‖U y‖^2-‖(U y).val‖^2) +
            (α⁻¹^2-1)*‖physicalNumberPower (1/2) (uniformRootInput (U y))‖^2 ∂volume :=
        integral_congr_ae (Eventually.of_forall fun y => alphaFullGraphAction_norm_sq α hα (U y))
      _ = _ := by
        have hadd := integral_add (hgi.sub hmi) (hni.const_mul (α⁻¹^2-1))
        have hsub := integral_sub hgi hmi
        simp only [Pi.sub_apply] at hadd hsub
        rw [hadd, hsub, integral_const_mul, hge, hme, hne,
          alphaFullGraphAction_norm_sq α hα u]
        ring

/-- Electron-localization identity for the actual physical singular
Hamiltonian: every term is center-integrable and only the kinetic IMS error
survives. The error contains the physical ambient norm squared. -/
theorem electronLocalization_fullSpacePhysicalForm_integral
    (α : ℝ) (hα : 1 ≤ α) (L : ℝ) (hL : 0 < L) (u : FreeFormDomain) :
    Integrable (fun y : Spatial.EuclideanSpace3 =>
      (fullSpacePhysicalForm α hα
        (show freeFormOperator.domain from electronLocalizationFormAt L y u)
        (show freeFormOperator.domain from electronLocalizationFormAt L y u)).re) volume ∧
    (∫ y : Spatial.EuclideanSpace3,
      (fullSpacePhysicalForm α hα
        (show freeFormOperator.domain from electronLocalizationFormAt L y u)
        (show freeFormOperator.domain from electronLocalizationFormAt L y u)).re ∂volume) =
      (fullSpacePhysicalForm α hα (show freeFormOperator.domain from u)
        (show freeFormOperator.domain from u)).re + electronLocalizationIMSError L u := by
  let T := alphaFullFormGraphMap α (by linarith)
  let K := graphAction (alphaFullFormOperator α) (alphaFullFormOperator_closed α)
  let U := fun y : Spatial.EuclideanSpace3 => electronLocalizationFormAt L y u
  let s : FreeFormDomain → ℂ := fun v =>
    weightedFullAlphaSingularAnnihilationForm unitConfigurationWeight
      unitConfigurationWeight_measurable (by norm_num : (0:ℝ) ≤ 1)
      unitConfigurationWeight_bound unitConfigurationWeight_permutation α hα
      (dilationAmplitude (2*Real.pi)) (T v) (T v)
  have hp (v : FreeFormDomain) :
      (fullSpacePhysicalForm α hα (show freeFormOperator.domain from v)
        (show freeFormOperator.domain from v)).re = ‖K (T v)‖^2 - 2*(s v).re :=
    weightedFullAlphaHamiltonianForm_negative_coupling unitConfigurationWeight
      unitConfigurationWeight_measurable (by norm_num : (0:ℝ) ≤ 1)
      unitConfigurationWeight_bound unitConfigurationWeight_permutation α hα
      (dilationAmplitude (2*Real.pi)) (T v)
  have hk := electronLocalization_alphaFullGraphAction_integral α hα L hL u
  have hs := electronLocalization_singularAnnihilation_integral α hα
    (dilationAmplitude (2*Real.pi)) L hL u
  have hsr : Integrable (fun y : Spatial.EuclideanSpace3 => (s (U y)).re) volume := hs.1.re
  have hse : (∫ y : Spatial.EuclideanSpace3, (s (U y)).re ∂volume) = (s u).re :=
    (integral_re hs.1).trans (congrArg Complex.re hs.2)
  have hi := hk.1.sub (hsr.const_mul 2)
  constructor
  · exact hi.congr (Eventually.of_forall fun y => (hp (U y)).symm)
  · calc
      _ = ∫ y : Spatial.EuclideanSpace3, ‖K (T (U y))‖^2 - 2*(s (U y)).re ∂volume :=
        integral_congr_ae (Eventually.of_forall fun y => hp (U y))
      _ = _ := by
        have hsub := integral_sub hk.1 (hsr.const_mul 2)
        rw [hsub,integral_const_mul,hk.2,hse,hp u]
        ring

end Spatial.Analysis

end
end
