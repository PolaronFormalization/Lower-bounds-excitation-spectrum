import ExcitationLowerBound.Electron.Localization.ElectronLocalizationKineticCoreL2
import StrongCoupling.Spatial.Analysis.SmoothTestDensity

/-!
# Electron Localization Kinetic Center Limit
-/

section

/-! Exact graph-output norm for the compact center-L² derivative, with
operator outputs identified by uniqueness in the original momentum graph. -/
noncomputable section
open MeasureTheory Filter
namespace Spatial.Analysis

/-- The center-L² derivative has the same fiber norm as the literal compact
localized derivative at almost every center. -/
theorem electronLocalizationCoreCenterDerivative_norm_ae (L : ℝ) (hL : 0 < L)
    (j : Fin 3) {f : Spatial.EuclideanSpace3 → Spatial.Bosons.BosonicFockSpace}
    (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f) :
    ∀ᵐ y ∂(volume : Measure Spatial.EuclideanSpace3),
      ‖electronLocalizationCoreCenterDerivative L hL j hf hs y‖ =
      ‖compactFunctionL2 (smoothTestAxisDerivative (electronLocalizationCoreValue L y f) j)
        (smoothTestAxisDerivative_continuous _ j (electronLocalizationCoreValue_contDiff L y hf))
        (strongPartial_hasCompactSupport
          (electronLocalizationCoreValue_hasCompactSupport L y hs)
          (smoothTest_hasStrongPartial _ j (electronLocalizationCoreValue_contDiff L y hf)))‖ := by
  filter_upwards [electronLocalizationCoreCenterDerivative_graph_ae L hL j hf hs] with y hcenter
  let g := electronLocalizationCoreValue L y f
  have hg : ContDiff ℝ 1 g := electronLocalizationCoreValue_contDiff L y hf
  have hgs : HasCompactSupport g := electronLocalizationCoreValue_hasCompactSupport L y hs
  let D := compactFunctionL2 (smoothTestAxisDerivative g j)
    (smoothTestAxisDerivative_continuous g j hg)
    (strongPartial_hasCompactSupport hgs (smoothTest_hasStrongPartial g j hg))
  have hgraphD : (electronLocalization L y (compactFunctionL2 f hf.continuous hs),
      (-Complex.I) • D) ∈
      (momentumOperator (H := Spatial.Bosons.BosonicFockSpace) j).graph := by
    rw [electronLocalization_compactCore_eq L y hf hs]
    exact Spatial.Bosons.weylDerivative_compact_momentum_graph hg.continuous hgs
      (smoothTest_hasStrongPartial g j hg) (smoothTestAxisDerivative_continuous g j hg)
  have heq := (momentumOperator (H := Spatial.Bosons.BosonicFockSpace) j).mem_graph_snd_inj
    hcenter hgraphD rfl
  have hnorm := congrArg norm heq
  simpa only [D, g, norm_smul, norm_neg, Complex.norm_I, one_mul] using hnorm

/-- The center-L² kinetic identity expressed with the actual original
coordinate momentum action on the compact Fock-valued input. -/
theorem electronLocalizationCoreCenterDerivative_momentum_norm_sq (L : ℝ) (hL : 0 < L)
    (j : Fin 3) {f : Spatial.EuclideanSpace3 → Spatial.Bosons.BosonicFockSpace}
    (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f) :
    ∃ hj : compactFunctionL2 f hf.continuous hs ∈
      (momentumOperator (H := Spatial.Bosons.BosonicFockSpace) j).domain,
      ‖electronLocalizationCoreCenterDerivative L hL j hf hs‖ ^ 2 =
        ‖momentumOperator (H := Spatial.Bosons.BosonicFockSpace) j
          ⟨compactFunctionL2 f hf.continuous hs, hj⟩‖ ^ 2 +
        (L⁻¹ ^ 2 * ∫ z, electronLocalizationProfileDerivative j z ^ 2 ∂volume) *
          ‖compactFunctionL2 f hf.continuous hs‖ ^ 2 := by
  let D := compactFunctionL2 (smoothTestAxisDerivative f j)
    (smoothTestAxisDerivative_continuous f j hf)
    (strongPartial_hasCompactSupport hs (smoothTest_hasStrongPartial f j hf))
  have hg : (compactFunctionL2 f hf.continuous hs, (-Complex.I) • D) ∈
      (momentumOperator (H := Spatial.Bosons.BosonicFockSpace) j).graph :=
    Spatial.Bosons.weylDerivative_compact_momentum_graph hf.continuous hs
      (smoothTest_hasStrongPartial f j hf) (smoothTestAxisDerivative_continuous f j hf)
  have hm := (momentumOperator (H := Spatial.Bosons.BosonicFockSpace) j).mem_domain_of_mem_graph hg
  refine ⟨hm, ?_⟩
  have heq := (momentumOperator (H := Spatial.Bosons.BosonicFockSpace) j).mem_graph_snd_inj
    ((momentumOperator (H := Spatial.Bosons.BosonicFockSpace) j).mem_graph
      ⟨compactFunctionL2 f hf.continuous hs, hm⟩) hg rfl
  have hnorm : ‖momentumOperator (H := Spatial.Bosons.BosonicFockSpace) j
      ⟨compactFunctionL2 f hf.continuous hs, hm⟩‖ = ‖D‖ := by
    have h := congrArg norm heq
    simpa only [norm_smul, norm_neg, Complex.norm_I, one_mul] using h
  rw [hnorm]
  rw [l2_norm_sq (𝕜 := ℂ)]
  have hnormAE := electronLocalizationCoreCenterDerivative_norm_ae L hL j hf hs
  rw [integral_congr_ae (hnormAE.mono (fun y hy => congrArg (fun t : ℝ => t ^ 2) hy))]
  exact electronLocalization_compactCore_kinetic_IMS L hL j hf hs

end Spatial.Analysis

end
end

section

/-! Uniqueness of center-indexed derivatives in the actual original
coordinate momentum graph. -/
noncomputable section
open MeasureTheory
namespace Spatial.Analysis

/-- Two L² center derivatives for the same localized input and coordinate
momentum graph agree as actual L² classes. -/
theorem electronLocalization_center_graph_output_unique (L : ℝ) (j : Fin 3)
    (u : Spatial.Bosons.ElectronPhononSpace)
    (a b : Lp Spatial.Bosons.ElectronPhononSpace 2
      (volume : Measure Spatial.EuclideanSpace3))
    (ha : ∀ᵐ y ∂(volume : Measure Spatial.EuclideanSpace3),
      (electronLocalization L y u, (-Complex.I) • a y) ∈
        (momentumOperator (H := Spatial.Bosons.BosonicFockSpace) j).graph)
    (hb : ∀ᵐ y ∂(volume : Measure Spatial.EuclideanSpace3),
      (electronLocalization L y u, (-Complex.I) • b y) ∈
        (momentumOperator (H := Spatial.Bosons.BosonicFockSpace) j).graph) :
    a = b := by
  apply Lp.ext
  filter_upwards [ha, hb] with y hgy hhy
  have heq := (momentumOperator (H := Spatial.Bosons.BosonicFockSpace) j).mem_graph_snd_inj
    hgy hhy rfl
  have h := congrArg (fun v : Spatial.Bosons.ElectronPhononSpace => Complex.I • v) heq
  have hI : (Complex.I : ℂ) * (-Complex.I) = 1 := by
    simp only [mul_neg, Complex.I_mul_I, neg_neg]
  simpa only [smul_smul, hI, one_smul] using h

end Spatial.Analysis

end
end

section

/-! The unique center-indexed L² kinetic derivative on the accepted finite-form
core, transported from its literal compact Fock representative. -/
noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

private def finiteFormMomentumInput (j : Fin 3) (u : FreeFormDomain) :
    (momentumOperator (H := BosonicFockSpace) j).domain :=
  ⟨u.val, (electronLocalization_form_momentum_domination j u).choose⟩

private theorem finiteFormCenterDerivative_exists (L : ℝ) (hL : 0 < L) (j : Fin 3)
    (u : FreeFormDomain) (hu : u ∈ smoothFiniteFormCore) :
    ∃ d : Lp ElectronPhononSpace 2 (volume : Measure Spatial.EuclideanSpace3),
      (∀ᵐ y ∂(volume : Measure Spatial.EuclideanSpace3),
        (electronLocalization L y u.val, (-Complex.I) • d y) ∈
          (momentumOperator (H := BosonicFockSpace) j).graph) ∧
      ‖d‖ ^ 2 =
        ‖momentumOperator (H := BosonicFockSpace) j
          (finiteFormMomentumInput j u)‖ ^ 2 +
        (L⁻¹ ^ 2 * ∫ z, electronLocalizationProfileDerivative j z ^ 2 ∂volume) * ‖u.val‖ ^ 2 := by
  obtain ⟨f, hf, hs, he⟩ := electronLocalization_finiteFormCore_representative u hu
  let d := electronLocalizationCoreCenterDerivative L hL j hf hs
  refine ⟨d, ?_, ?_⟩
  · rw [he]
    exact electronLocalizationCoreCenterDerivative_graph_ae L hL j hf hs
  · obtain ⟨hj, hnorm⟩ := electronLocalizationCoreCenterDerivative_momentum_norm_sq L hL j hf hs
    have hgraph : (u.val, momentumOperator (H := BosonicFockSpace) j
        (finiteFormMomentumInput j u)) ∈
        (momentumOperator (H := BosonicFockSpace) j).graph := by
      exact (momentumOperator (H := BosonicFockSpace) j).mem_graph
        (finiteFormMomentumInput j u)
    have hgraph' : (u.val, momentumOperator (H := BosonicFockSpace) j
        ⟨compactFunctionL2 f hf.continuous hs, hj⟩) ∈
        (momentumOperator (H := BosonicFockSpace) j).graph := by
      rw [he]
      exact (momentumOperator (H := BosonicFockSpace) j).mem_graph
        ⟨compactFunctionL2 f hf.continuous hs, hj⟩
    have hact := (momentumOperator (H := BosonicFockSpace) j).mem_graph_snd_inj
      hgraph hgraph' rfl
    rw [he]
    exact hnorm.trans (by rw [hact])

/-- The actual finite-form core derivative, as a center-indexed L² vector. -/
def electronLocalizationFiniteFormCenterDerivative (L : ℝ) (hL : 0 < L) (j : Fin 3)
    (u : FreeFormDomain) (hu : u ∈ smoothFiniteFormCore) :
    Lp ElectronPhononSpace 2 (volume : Measure Spatial.EuclideanSpace3) :=
  (finiteFormCenterDerivative_exists L hL j u hu).choose

theorem electronLocalizationFiniteFormCenterDerivative_graph_ae (L : ℝ) (hL : 0 < L)
    (j : Fin 3) (u : FreeFormDomain) (hu : u ∈ smoothFiniteFormCore) :
    ∀ᵐ y ∂(volume : Measure Spatial.EuclideanSpace3),
      (electronLocalization L y u.val,
        (-Complex.I) • electronLocalizationFiniteFormCenterDerivative L hL j u hu y) ∈
        (momentumOperator (H := BosonicFockSpace) j).graph :=
  (finiteFormCenterDerivative_exists L hL j u hu).choose_spec.1

theorem electronLocalizationFiniteFormCenterDerivative_norm_sq (L : ℝ) (hL : 0 < L)
    (j : Fin 3) (u : FreeFormDomain) (hu : u ∈ smoothFiniteFormCore) :
    ‖electronLocalizationFiniteFormCenterDerivative L hL j u hu‖ ^ 2 =
      ‖momentumOperator (H := BosonicFockSpace) j (finiteFormMomentumInput j u)‖ ^ 2 +
      (L⁻¹ ^ 2 * ∫ z, electronLocalizationProfileDerivative j z ^ 2 ∂volume) * ‖u.val‖ ^ 2 :=
  (finiteFormCenterDerivative_exists L hL j u hu).choose_spec.2

/-- The chosen finite-form center derivative respects subtraction because the
actual momentum graph has a unique output at almost every center. -/
theorem electronLocalizationFiniteFormCenterDerivative_sub (L : ℝ) (hL : 0 < L)
    (j : Fin 3) (u v : FreeFormDomain)
    (hu : u ∈ smoothFiniteFormCore) (hv : v ∈ smoothFiniteFormCore) :
    electronLocalizationFiniteFormCenterDerivative L hL j (u-v)
      (smoothFiniteFormCore.sub_mem hu hv) =
      electronLocalizationFiniteFormCenterDerivative L hL j u hu -
        electronLocalizationFiniteFormCenterDerivative L hL j v hv := by
  let A := momentumOperator (H := BosonicFockSpace) j
  let du := electronLocalizationFiniteFormCenterDerivative L hL j u hu
  let dv := electronLocalizationFiniteFormCenterDerivative L hL j v hv
  have hdiff : ∀ᵐ y ∂(volume : Measure Spatial.EuclideanSpace3),
      (electronLocalization L y (u-v).val, (-Complex.I) • (du-dv) y) ∈ A.graph := by
    filter_upwards [electronLocalizationFiniteFormCenterDerivative_graph_ae L hL j u hu,
      electronLocalizationFiniteFormCenterDerivative_graph_ae L hL j v hv,
      Lp.coeFn_sub du dv] with y hgu hgv hsub
    have h := A.graph.sub_mem hgu hgv
    have hvsub : (u-v).val = u.val-v.val := rfl
    simpa only [hvsub, ContinuousLinearMap.map_sub, hsub, Pi.sub_apply,
      smul_sub, Prod.mk_sub_mk, du, dv] using h
  exact electronLocalization_center_graph_output_unique L j (u-v).val
    _ _ (electronLocalizationFiniteFormCenterDerivative_graph_ae L hL j (u-v)
      (smoothFiniteFormCore.sub_mem hu hv)) hdiff

private lemma finiteFormMomentumInput_action_sub (j : Fin 3) (u v : FreeFormDomain) :
    momentumOperator (H := BosonicFockSpace) j (finiteFormMomentumInput j (u-v)) =
      momentumOperator (H := BosonicFockSpace) j (finiteFormMomentumInput j u) -
        momentumOperator (H := BosonicFockSpace) j (finiteFormMomentumInput j v) := by
  let A := momentumOperator (H := BosonicFockSpace) j
  have h : finiteFormMomentumInput j (u-v) =
      finiteFormMomentumInput j u - finiteFormMomentumInput j v := by
    apply Subtype.ext
    rfl
  rw [h]
  exact A.toFun.map_sub _ _

/-- Exact center-L² difference norm on the finite-form core. -/
theorem electronLocalizationFiniteFormCenterDerivative_sub_norm_sq (L : ℝ) (hL : 0 < L)
    (j : Fin 3) (u v : FreeFormDomain)
    (hu : u ∈ smoothFiniteFormCore) (hv : v ∈ smoothFiniteFormCore) :
    ‖electronLocalizationFiniteFormCenterDerivative L hL j u hu -
      electronLocalizationFiniteFormCenterDerivative L hL j v hv‖ ^ 2 =
      ‖momentumOperator (H := BosonicFockSpace) j (finiteFormMomentumInput j u) -
        momentumOperator (H := BosonicFockSpace) j (finiteFormMomentumInput j v)‖ ^ 2 +
      (L⁻¹ ^ 2 * ∫ z, electronLocalizationProfileDerivative j z ^ 2 ∂volume) *
        ‖u.val-v.val‖ ^ 2 := by
  rw [← electronLocalizationFiniteFormCenterDerivative_sub L hL j u v hu hv]
  rw [electronLocalizationFiniteFormCenterDerivative_norm_sq L hL j (u-v)
    (smoothFiniteFormCore.sub_mem hu hv)]
  rw [finiteFormMomentumInput_action_sub]
  rfl

/-- A fixed finite center constant controls the derivative in the actual
free-form norm, giving the Cauchy estimate needed for closure. -/
theorem electronLocalizationFiniteFormCenterDerivative_sub_bound (L : ℝ) (hL : 0 < L)
    (j : Fin 3) (u v : FreeFormDomain)
    (hu : u ∈ smoothFiniteFormCore) (hv : v ∈ smoothFiniteFormCore) :
    ‖electronLocalizationFiniteFormCenterDerivative L hL j u hu -
      electronLocalizationFiniteFormCenterDerivative L hL j v hv‖ ≤
      (1 + L⁻¹ ^ 2 * ∫ z, electronLocalizationProfileDerivative j z ^ 2 ∂volume) * ‖u-v‖ := by
  let C : ℝ := L⁻¹ ^ 2 * ∫ z, electronLocalizationProfileDerivative j z ^ 2 ∂volume
  let w : FreeFormDomain := u-v
  have hC : 0 ≤ C := mul_nonneg (sq_nonneg _)
    (integral_nonneg (fun z => sq_nonneg _))
  have hM : ‖momentumOperator (H := BosonicFockSpace) j (finiteFormMomentumInput j w)‖ ≤ ‖w‖ := by
    have h₁ := (electronLocalization_form_momentum_domination j w).choose_spec
    have h₂ := freeForm_norm_identity w
    have h₂' : ‖freeMomentumModulus
        ⟨w.val, freeForm_momentum_mem (show freeFormOperator.domain from w)⟩‖ ^ 2 ≤ ‖w‖ ^ 2 := by
      dsimp only at h₂
      nlinarith [sq_nonneg ‖w.val‖,
        sq_nonneg ‖freeRootNumber
          ⟨w.val, freeForm_rootNumber_mem (show freeFormOperator.domain from w)⟩‖]
    have hnorm : ‖freeMomentumModulus
        ⟨w.val, freeForm_momentum_mem (show freeFormOperator.domain from w)⟩‖ ≤ ‖w‖ :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h₂'
    exact h₁.trans hnorm
  have hU : ‖w.val‖ ≤ ‖w‖ := by
    simpa only [freeFormDomainInclusion_apply] using freeFormDomain_embedding w
  have hsq := electronLocalizationFiniteFormCenterDerivative_sub_norm_sq L hL j u v hu hv
  have hK : 0 ≤ 1 + C := by linarith
  have hKsq : 1 + C ≤ (1 + C) ^ 2 := by nlinarith [sq_nonneg C]
  have hboundSq :
      ‖electronLocalizationFiniteFormCenterDerivative L hL j u hu -
        electronLocalizationFiniteFormCenterDerivative L hL j v hv‖ ^ 2 ≤
        ((1+C) * ‖w‖) ^ 2 := by
    have hM' : ‖momentumOperator (H := BosonicFockSpace) j
        (finiteFormMomentumInput j u) - momentumOperator (H := BosonicFockSpace) j
        (finiteFormMomentumInput j v)‖ ≤ ‖w‖ := by
      rw [← finiteFormMomentumInput_action_sub]
      exact hM
    have hU' : ‖u.val-v.val‖ ≤ ‖w‖ := by
      have hv : w.val = u.val-v.val := rfl
      rw [hv] at hU
      exact hU
    have hM2 := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hM'
    have hU2 := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hU'
    have hC2 := mul_le_mul_of_nonneg_left hU2 hC
    have hK2 := mul_le_mul_of_nonneg_right hKsq (sq_nonneg ‖w‖)
    rw [hsq]
    nlinarith [hM2, hC2, hK2]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hK (norm_nonneg _))).mp
    (by simpa only [w, C] using hboundSq)

/-- The finite-form center norm formula is independent of the chosen proof of
coordinate momentum domain membership. -/
theorem electronLocalizationFiniteFormCenterDerivative_norm_sq_any (L : ℝ) (hL : 0 < L)
    (j : Fin 3) (u : FreeFormDomain) (hu : u ∈ smoothFiniteFormCore)
    (hj : u.val ∈ (momentumOperator (H := BosonicFockSpace) j).domain) :
    ‖electronLocalizationFiniteFormCenterDerivative L hL j u hu‖ ^ 2 =
      ‖momentumOperator (H := BosonicFockSpace) j ⟨u.val, hj⟩‖ ^ 2 +
      (L⁻¹ ^ 2 * ∫ z, electronLocalizationProfileDerivative j z ^ 2 ∂volume) * ‖u.val‖ ^ 2 := by
  have h := electronLocalizationFiniteFormCenterDerivative_norm_sq L hL j u hu
  have heq := (momentumOperator (H := BosonicFockSpace) j).mem_graph_snd_inj
    ((momentumOperator (H := BosonicFockSpace) j).mem_graph
      (finiteFormMomentumInput j u))
    ((momentumOperator (H := BosonicFockSpace) j).mem_graph ⟨u.val, hj⟩) rfl
  rw [heq] at h
  exact h

end Spatial.Analysis

end
end

section

/-! Cauchy completion of the exact finite-form center derivative in the
original center-indexed L² space. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace Spatial.Analysis
open Spatial.Bosons

/-- Any convergent finite-form core approximation has a center-L² derivative
limit. The proof uses the exact finite-form IMS difference estimate. -/
theorem electronLocalizationFiniteFormCenterDerivative_limit (L : ℝ) (hL : 0 < L)
    (j : Fin 3) (v : ℕ → FreeFormDomain) (u : FreeFormDomain)
    (hv : ∀ n, v n ∈ smoothFiniteFormCore)
    (hlim : Tendsto v atTop (𝓝 u)) :
    ∃ d : Lp ElectronPhononSpace 2 (volume : Measure Spatial.EuclideanSpace3),
      Tendsto (fun n => electronLocalizationFiniteFormCenterDerivative L hL j (v n) (hv n))
        atTop (𝓝 d) := by
  let C : ℝ := L⁻¹ ^ 2 * ∫ z, electronLocalizationProfileDerivative j z ^ 2 ∂volume
  let K : ℝ := 1+C
  have hK : 0 ≤ K := by
    have hC : 0 ≤ C := mul_nonneg (sq_nonneg _)
      (integral_nonneg (fun z => sq_nonneg _))
    dsimp only [K]
    linarith
  obtain ⟨b, hb0, hb, hbt⟩ := cauchySeq_iff_le_tendsto_0.mp hlim.cauchySeq
  have hdc : CauchySeq (fun n =>
      electronLocalizationFiniteFormCenterDerivative L hL j (v n) (hv n)) := by
    apply cauchySeq_iff_le_tendsto_0.mpr
    refine ⟨fun n => K * b n, ?_, ?_, ?_⟩
    · intro n
      exact mul_nonneg hK (hb0 n)
    · intro n m N hn hm
      have hd := electronLocalizationFiniteFormCenterDerivative_sub_bound
        L hL j (v n) (v m) (hv n) (hv m)
      have hdist : dist (electronLocalizationFiniteFormCenterDerivative L hL j (v n) (hv n))
          (electronLocalizationFiniteFormCenterDerivative L hL j (v m) (hv m)) ≤
          K * dist (v n) (v m) := by
        simpa only [K, C, dist_eq_norm] using hd
      exact hdist.trans (mul_le_mul_of_nonneg_left (hb n m N hn hm) hK)
    · simpa only [mul_zero] using hbt.const_mul K
  exact cauchySeq_tendsto_of_complete hdc

end Spatial.Analysis

end
end
