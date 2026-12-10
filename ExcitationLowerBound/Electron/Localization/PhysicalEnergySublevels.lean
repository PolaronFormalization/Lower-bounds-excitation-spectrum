import ExcitationLowerBound.Electron.Localization.ElectronLocalizationCrudeTail
import ExcitationLowerBound.Electron.Localization.ElectronLocalizationProjectedEnergy

/-!
# Physical Energy Sublevels
-/

section

/-! Mixed singular tail and weighted coercivity with the manuscript normalization.
The expensive original graph commutator proof remains in CrudeTail. -/
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace BigOperators Topology
namespace Spatial.Analysis
open Spatial.Bosons SpatialInteraction.GrossTransform SpatialInteraction.Model

/-- The original mixed high-tail estimate survives the actual singular
cutoff limit without weakening either physical graph factor. -/
theorem electronLocalization_singular_tail_mixed
    (K : ℝ) (hK : 0 < K) (u : FreeFormDomain) :
    ‖constructionLimitForm 1 (by norm_num) u u -
      uvCutoffForm 1 K (by norm_num) hK u u‖ ≤
      4 * Real.sqrt (coefficientDTail 1 K) *
        ‖freeMomentumModulus
          ⟨u.val, freeForm_momentum_mem (show freeFormOperator.domain from u)⟩‖ *
        ‖grossFormRootMap u‖ := by
  let P := ‖freeMomentumModulus
    ⟨u.val, freeForm_momentum_mem (show freeFormOperator.domain from u)⟩‖
  have hval : Tendsto (fun R : ℝ => (constructionRealCutoff R).val) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    exact eventually_atTop.mpr ⟨b, fun R hR =>
      show b ≤ max 1 R from hR.trans (le_max_right _ _)⟩
  have htail := (coefficientDTail_tendsto 1 (by norm_num)).comp
    hval
  have hrho : Tendsto (fun R : ℝ =>
      Real.sqrt |coefficientDTail 1 (constructionRealCutoff R).val -
        coefficientDTail 1 K|) atTop (𝓝 (Real.sqrt (coefficientDTail 1 K))) := by
    have ht := Real.continuous_sqrt.continuousAt.tendsto.comp
      (continuous_abs.continuousAt.tendsto.comp (htail.sub_const (coefficientDTail 1 K)))
    change Tendsto (fun R : ℝ =>
      Real.sqrt |coefficientDTail 1 (constructionRealCutoff R).val - coefficientDTail 1 K|)
      atTop (𝓝 (Real.sqrt |0 - coefficientDTail 1 K|)) at ht
    simpa only [zero_sub, abs_neg, abs_of_nonneg (coefficientDTail_nonneg 1 K)] using ht
  have hl := ((constructionReal_pairing_tendsto 1 (by norm_num) u u).sub_const
    (uvCutoffForm 1 K (by norm_num) hK u u)).norm
  have hr := (((tendsto_const_nhds : Tendsto (fun _ : ℝ => (4 : ℝ))
    atTop (𝓝 4)).mul hrho).mul_const P).mul_const ‖grossFormRootMap u‖
  have hb (R : ℝ) :
      ‖uvCutoffForm 1 (constructionRealCutoff R).val (by norm_num)
          (constructionRealCutoff R).property u u -
        uvCutoffForm 1 K (by norm_num) hK u u‖ ≤
      4 * Real.sqrt |coefficientDTail 1 (constructionRealCutoff R).val -
        coefficientDTail 1 K| * P * ‖grossFormRootMap u‖ := by
    have h := electronLocalization_uvShell_form_mixed
      (constructionRealCutoff R).val K (constructionRealCutoff R).property hK u
    unfold uvShellCoefficient at h
    rw [uvFieldForm_sub] at h
    exact h
  exact le_of_tendsto_of_tendsto hl hr (Eventually.of_forall hb)

private lemma normalized_field_weighted_young
    (t b m p n r rho : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hb : 0 ≤ b) (hm : 0 ≤ m) (hp : 0 ≤ p) (hn : 0 ≤ n)
    (hr : 0 ≤ r) (hrho : 0 ≤ rho) (hrho1 : rho ≤ 1/8)
    (hroot : r ^ 2 = m ^ 2 + n ^ 2) :
    t * (2 * b * m * n + 4 * rho * p * r) ≤
      (1/2 : ℝ) * (p ^ 2 + t ^ 2 * n ^ 2) +
        (4 * b ^ 2 + 1/4) * m ^ 2 := by
  have hlo : t * (2 * b * m * n) ≤
      t ^ 2 * n ^ 2 / 4 + 4 * b ^ 2 * m ^ 2 := by
    nlinarith [sq_nonneg (t * n / 2 - 2 * b * m)]
  have hprod : 2 * p * (t * r) ≤ p ^ 2 + (t * r) ^ 2 := by
    nlinarith [sq_nonneg (p - t * r)]
  have hcoef : 4 * rho * p * (t * r) ≤ (1/2 : ℝ) * p * (t * r) := by
    have he := mul_nonneg (show 0 ≤ (1/2 : ℝ) - 4 * rho by linarith)
      (mul_nonneg hp (mul_nonneg ht hr))
    nlinarith
  have hhi : t * (4 * rho * p * r) ≤ (p ^ 2 + t ^ 2 * r ^ 2) / 4 := by
    nlinarith
  have ht2 : t ^ 2 ≤ 1 := by nlinarith [mul_nonneg ht (sub_nonneg.mpr ht1)]
  have htm := mul_le_mul_of_nonneg_right ht2 (sq_nonneg m)
  have hrt := congrArg (fun x : ℝ => t ^ 2 * x) hroot
  have hrt' : t ^ 2 * r ^ 2 ≤ m ^ 2 + t ^ 2 * n ^ 2 := by
    nlinarith
  nlinarith [sq_nonneg p]

/-- Uniform coercivity for the manuscript-normalized original full-space
energy. The cutoff is fixed independently of α and the state. -/
theorem scaledFullEnergy_uniform_coercivity :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (α : ℝ), 1 ≤ α → ∀ u : FreeFormDomain,
      (1/2 : ℝ) *
        (‖freeMomentumModulus
          ⟨u.val, freeForm_momentum_mem (show freeFormOperator.domain from u)⟩‖ ^ 2 +
          α⁻¹ ^ 2 * ‖physicalNumberPower (1/2 : ℝ) (uniformRootInput u)‖ ^ 2) -
        C * ‖u.val‖ ^ 2 ≤ scaledFullEnergy α u := by
  let K : ℝ := 896 * unitBallVolume + 1
  have hK : 0 < K := by dsimp only [K]; nlinarith [unitBallVolume_pos]
  let b := ‖cutoffL2 1 K (by norm_num) hK‖
  let rho := Real.sqrt (coefficientDTail 1 K)
  have hrho : 0 ≤ rho := Real.sqrt_nonneg _
  have hrho1 : rho ≤ 1/8 := by
    have hd := coefficientDTail_bound 1 K (by norm_num) hK
    have hd' : coefficientDTail 1 K ≤ 1/64 := by
      apply hd.trans
      apply (div_le_iff₀ hK).mpr
      dsimp only [K]
      nlinarith [unitBallVolume_pos]
    have hs := Real.sq_sqrt (coefficientDTail_nonneg 1 K)
    change Real.sqrt (coefficientDTail 1 K) ≤ 1/8
    nlinarith [Real.sqrt_nonneg (coefficientDTail 1 K)]
  refine ⟨4 * b ^ 2 + 1/4, by positivity, ?_⟩
  intro α hα u
  let P := ‖freeMomentumModulus
    ⟨u.val, freeForm_momentum_mem (show freeFormOperator.domain from u)⟩‖
  let N := ‖physicalNumberPower (1/2 : ℝ) (uniformRootInput u)‖
  let R := ‖grossFormRootMap u‖
  let S := constructionLimitForm 1 (by norm_num) u u
  let F := uvCutoffForm 1 K (by norm_num) hK u u
  have htail : ‖S - F‖ ≤ 4 * rho * P * R :=
    electronLocalization_singular_tail_mixed K hK u
  have hlo : ‖F‖ ≤ 2 * b * ‖u.val‖ * N := by
    have he := uniformField_diagonal_bound (cutoffL2 1 K (by norm_num) hK) u
    rw [freeFormDomainInclusion_apply] at he
    exact he
  have hsum : ‖S‖ ≤ 2 * b * ‖u.val‖ * N + 4 * rho * P * R := by
    have he := norm_add_le (S - F) F
    have hz : S - F + F = S := sub_add_cancel S F
    rw [hz] at he
    exact he.trans ((add_le_add htail hlo).trans_eq (by ring))
  have hpos : 0 < α := lt_of_lt_of_le zero_lt_one hα
  have hroot : R ^ 2 = ‖u.val‖ ^ 2 + N ^ 2 :=
    electronLocalization_shiftedRoot_norm_sq u
  have hy := normalized_field_weighted_young α⁻¹ b ‖u.val‖ P N R rho
    (inv_nonneg.mpr hpos.le) ((inv_le_one₀ hpos).mpr hα)
    (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
    (norm_nonneg _) hrho hrho1 hroot
  have hfield : α⁻¹ * S.re ≤
      (1/2 : ℝ) * (P ^ 2 + α⁻¹ ^ 2 * N ^ 2) +
        (4 * b ^ 2 + 1/4) * ‖u.val‖ ^ 2 :=
    (mul_le_mul_of_nonneg_left (Complex.re_le_norm S)
      (inv_nonneg.mpr hpos.le)).trans
      ((mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hpos.le)).trans hy)
  change (1/2 : ℝ) * (P ^ 2 + α⁻¹ ^ 2 * N ^ 2) -
    (4 * b ^ 2 + 1/4) * ‖u.val‖ ^ 2 ≤ P ^ 2 + α⁻¹ ^ 2 * N ^ 2 - α⁻¹ * S.re
  linarith

end Spatial.Analysis

end
end

section

/-! Uniform ultraviolet removal for states with bounded energy.
The weighted graph product is controlled directly by normalized coercivity;
no unscaled graph-norm bound or extra number-window hypothesis is used. -/
noncomputable section
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons SpatialInteraction.GrossTransform SpatialInteraction.Model

/-- The two-cutoff graph factor is uniformly bounded on an energy sublevel.
This is the crude-coercivity step in the singular-limit argument. -/
theorem scaledFullEnergy_sublevel_graph_product (E : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (α : ℝ), 1 ≤ α → ∀ u : FreeFormDomain,
      scaledFullEnergy α u ≤ E * ‖u.val‖ ^ 2 →
      α⁻¹ * ‖freeMomentumModulus
        ⟨u.val, freeForm_momentum_mem (show freeFormOperator.domain from u)⟩‖ *
        ‖grossFormRootMap u‖ ≤ C * ‖u.val‖ ^ 2 := by
  obtain ⟨B, hB, hco⟩ := scaledFullEnergy_uniform_coercivity
  refine ⟨max 0 (E + B + 1/2), le_max_left _ _, ?_⟩
  intro α hα u hE
  let p := ‖freeMomentumModulus
    ⟨u.val, freeForm_momentum_mem (show freeFormOperator.domain from u)⟩‖
  let n := ‖physicalNumberPower (1/2 : ℝ) (uniformRootInput u)‖
  let m := ‖u.val‖
  let r := ‖grossFormRootMap u‖
  have hc := hco α hα u
  have hr := electronLocalization_shiftedRoot_norm_sq u
  change r ^ 2 = m ^ 2 + n ^ 2 at hr
  change (1/2 : ℝ) * (p ^ 2 + α⁻¹ ^ 2 * n ^ 2) - B * m ^ 2 ≤ _ at hc
  have ht : 0 ≤ α⁻¹ := inv_nonneg.mpr (by linarith)
  have ht1 : α⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hα
  have ht2 : α⁻¹ ^ 2 ≤ 1 := by nlinarith
  have hm := mul_le_mul_of_nonneg_right ht2 (sq_nonneg m)
  have hrt := congrArg (fun x : ℝ => α⁻¹ ^ 2 * x) hr
  have hy := sq_nonneg (p - α⁻¹ * r)
  have hcoef := mul_le_mul_of_nonneg_right (le_max_right 0 (E + B + 1/2))
    (sq_nonneg m)
  change scaledFullEnergy α u ≤ E * m ^ 2 at hE
  change α⁻¹ * p * r ≤ max 0 (E + B + 1/2) * m ^ 2
  nlinarith

/-- Uniform singular-to-cutoff error on the actual full form domain. -/
theorem electronLocalization_uniform_singular_tail (E : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (α K : ℝ), 1 ≤ α → ∀ hK : 0 < K,
      ∀ u : FreeFormDomain, scaledFullEnergy α u ≤ E * ‖u.val‖ ^ 2 →
      α⁻¹ * ‖constructionLimitForm 1 (by norm_num) u u -
        uvCutoffForm 1 K (by norm_num) hK u u‖ ≤
        C * Real.sqrt (coefficientDTail 1 K) * ‖u.val‖ ^ 2 := by
  obtain ⟨B, hB, hgraph⟩ := scaledFullEnergy_sublevel_graph_product E
  refine ⟨4 * B, by positivity, ?_⟩
  intro α K hα hK u hE
  have ht : 0 ≤ α⁻¹ := inv_nonneg.mpr (by linarith)
  have htail := mul_le_mul_of_nonneg_left
    (electronLocalization_singular_tail_mixed K hK u) ht
  have hg := mul_le_mul_of_nonneg_left (hgraph α hα u hE)
    (show 0 ≤ 4 * Real.sqrt (coefficientDTail 1 K) by positivity)
  calc
    _ ≤ α⁻¹ * (4 * Real.sqrt (coefficientDTail 1 K) *
        ‖freeMomentumModulus
          ⟨u.val, freeForm_momentum_mem (show freeFormOperator.domain from u)⟩‖ *
        ‖grossFormRootMap u‖) := htail
    _ = (4 * Real.sqrt (coefficientDTail 1 K)) * (α⁻¹ *
        ‖freeMomentumModulus
          ⟨u.val, freeForm_momentum_mem (show freeFormOperator.domain from u)⟩‖ *
        ‖grossFormRootMap u‖) := by ring
    _ ≤ (4 * Real.sqrt (coefficientDTail 1 K)) * (B * ‖u.val‖ ^ 2) := hg
    _ = _ := by ring

/-- The explicit cutoff decay required to remove the ultraviolet cutoff. -/
theorem electronLocalization_uniform_singular_tail_rate (E : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (α K : ℝ), 1 ≤ α → ∀ hK : 0 < K,
      ∀ u : FreeFormDomain, scaledFullEnergy α u ≤ E * ‖u.val‖ ^ 2 →
      α⁻¹ * ‖constructionLimitForm 1 (by norm_num) u u -
        uvCutoffForm 1 K (by norm_num) hK u u‖ ≤
        (C / Real.sqrt K) * ‖u.val‖ ^ 2 := by
  obtain ⟨B, hB, htail⟩ := electronLocalization_uniform_singular_tail E
  refine ⟨B * Real.sqrt (14 * unitBallVolume), by positivity, ?_⟩
  intro α K hα hK u hE
  have hs := Real.sqrt_le_sqrt (show coefficientDTail 1 K ≤ 14 * unitBallVolume / K by
    simpa only [mul_one] using coefficientDTail_bound 1 K (by norm_num) hK)
  rw [Real.sqrt_div (mul_nonneg (by norm_num) unitBallVolume_pos.le)] at hs
  have hm := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hs hB) (sq_nonneg ‖u.val‖)
  calc
    _ ≤ B * Real.sqrt (coefficientDTail 1 K) * ‖u.val‖ ^ 2 := htail α K hα hK u hE
    _ ≤ B * (Real.sqrt (14 * unitBallVolume) / Real.sqrt K) * ‖u.val‖ ^ 2 := hm
    _ = _ := by ring

end Spatial.Analysis

end
end

section

/-! Uniform physical energy sublevels, retaining the exact Fourier amplitude.
The existing mixed ultraviolet estimate is reused after the proved actual
Fock Fourier form comparison. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace ENNReal Classical
namespace Spatial.Analysis
open Spatial.Bosons Spatial.Operators SpatialInteraction.GrossTransform SpatialInteraction.Model
variable {J : Type*}

/-- Coercivity of the actual physical form on its original fixed domain. -/
theorem fullSpacePhysicalForm_uniform_coercivity (b : HilbertBasis J ℂ OneBoson) :
    ∃ C : ℝ, 0 < C ∧ ∀ (α : ℝ) (hα : 1 ≤ α) (u : FreeFormDomain),
      (1/2)*(‖freeMomentumModulus ⟨u.val,freeForm_momentum_mem (show freeFormOperator.domain from u)⟩‖^2 +
        α⁻¹^2*‖physicalNumberPower (1/2) (uniformRootInput u)‖^2) - C*‖u.val‖^2 ≤
        (fullSpacePhysicalForm α hα (show freeFormOperator.domain from u)
          (show freeFormOperator.domain from u)).re := by
  obtain ⟨C,hC,hco⟩ := physical_energy_window_bounds b
  refine ⟨C,hC,?_⟩
  intro α hα u
  let T := alphaFullFormGraphMap α (by linarith)
  have h := (hco α hα).1 (T u)
  have he : alphaFullToFreeForm α hα (T u) = u :=
    (alphaFullFormGraphEquiv α (by linarith)).symm_apply_apply u
  dsimp only at h
  rw [he] at h
  have ha : alphaFullPhysicalInclusion α (T u) = u.val :=
    (alphaFullFormGraphMap_inclusion α (by linarith) u).trans (freeFormDomainInclusion_apply u)
  rw [ha] at h
  rw [uniformRootInput_action]
  exact h

private theorem fourierForm_momentum_norm (b : HilbertBasis J ℂ OneBoson) (u : FreeFormDomain) :
    ‖freeMomentumModulus ⟨(fullSpaceFockFourierFormInput b u).val,
      freeForm_momentum_mem (show freeFormOperator.domain from fullSpaceFockFourierFormInput b u)⟩‖ =
      ‖freeMomentumModulus ⟨u.val,freeForm_momentum_mem (show freeFormOperator.domain from u)⟩‖ :=
  (congrArg norm (fullSpaceFockFourierFormInput_momentum b u)).trans ((fullSpaceFockFourier b).norm_map _)

private theorem fourierForm_number_norm (b : HilbertBasis J ℂ OneBoson) (u : FreeFormDomain) :
    ‖physicalNumberPower (1/2) (uniformRootInput (fullSpaceFockFourierFormInput b u))‖ =
      ‖physicalNumberPower (1/2) (uniformRootInput u)‖ :=
  (congrArg norm (fullSpaceFockFourierFormInput_number b u)).trans ((fullSpaceFockFourier b).norm_map _)

private theorem fourierForm_shiftedRoot_norm (b : HilbertBasis J ℂ OneBoson) (u : FreeFormDomain) :
    ‖grossFormRootMap (fullSpaceFockFourierFormInput b u)‖ = ‖grossFormRootMap u‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have hv := electronLocalization_shiftedRoot_norm_sq (fullSpaceFockFourierFormInput b u)
  have hu := electronLocalization_shiftedRoot_norm_sq u
  have hm : ‖(fullSpaceFockFourierFormInput b u).val‖ = ‖u.val‖ := (fullSpaceFockFourier b).norm_map _
  rw [hm,fourierForm_number_norm] at hv
  exact hv.trans hu.symm

/-- The graph factor in the existing sharp ultraviolet estimate is uniformly
controlled by the actual physical energy window, before all alpha and cutoffs. -/
theorem physical_energy_sublevel_fourier_graph_product (b : HilbertBasis J ℂ OneBoson) (E : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (α : ℝ) (hα : 1 ≤ α) (u : FreeFormDomain),
      (fullSpacePhysicalForm α hα (show freeFormOperator.domain from u)
        (show freeFormOperator.domain from u)).re ≤ E*‖u.val‖^2 →
      let v := fullSpaceFockFourierFormInput b u
      α⁻¹*‖freeMomentumModulus ⟨v.val,freeForm_momentum_mem (show freeFormOperator.domain from v)⟩‖*
        ‖grossFormRootMap v‖ ≤ B*‖u.val‖^2 := by
  obtain ⟨C,hC,hco⟩ := fullSpacePhysicalForm_uniform_coercivity b
  refine ⟨max 0 (E+C+1/2),le_max_left _ _,?_⟩
  intro α hα u hE
  dsimp only
  rw [fourierForm_momentum_norm,fourierForm_shiftedRoot_norm]
  let p := ‖freeMomentumModulus ⟨u.val,freeForm_momentum_mem (show freeFormOperator.domain from u)⟩‖
  let n := ‖physicalNumberPower (1/2) (uniformRootInput u)‖
  let m := ‖u.val‖
  let r := ‖grossFormRootMap u‖
  have hc := hco α hα u
  have hr := electronLocalization_shiftedRoot_norm_sq u
  change r^2 = m^2+n^2 at hr
  change (1/2)*(p^2+α⁻¹^2*n^2)-C*m^2 ≤ _ at hc
  have ht : 0 ≤ α⁻¹ := inv_nonneg.mpr (by linarith)
  have ht1 : α⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hα
  have ht2 : α⁻¹^2 ≤ 1 := by nlinarith
  have hm := mul_le_mul_of_nonneg_right ht2 (sq_nonneg m)
  have hrt := congrArg (fun x : ℝ => α⁻¹^2*x) hr
  have hy := sq_nonneg (p-α⁻¹*r)
  have hcoef := mul_le_mul_of_nonneg_right (le_max_right 0 (E+C+1/2)) (sq_nonneg m)
  change _ ≤ E*m^2 at hE
  change α⁻¹*p*r ≤ max 0 (E+C+1/2)*m^2
  nlinarith

/-- Uniform ultraviolet rate for the unit-amplitude packet evaluated in the proved
Fourier coordinates of a physical-energy state. -/
theorem physical_energy_sublevel_fourier_uv_tail (b : HilbertBasis J ℂ OneBoson) (E : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (α K : ℝ) (hα : 1 ≤ α) (hK : 0 < K) (u : FreeFormDomain),
      (fullSpacePhysicalForm α hα (show freeFormOperator.domain from u)
        (show freeFormOperator.domain from u)).re ≤ E*‖u.val‖^2 →
      let v := fullSpaceFockFourierFormInput b u
      α⁻¹*‖constructionLimitForm 1 (by norm_num) v v - uvCutoffForm 1 K (by norm_num) hK v v‖ ≤
        (C/Real.sqrt K)*‖u.val‖^2 := by
  obtain ⟨B,hB,hprod⟩ := physical_energy_sublevel_fourier_graph_product b E
  refine ⟨4*B*Real.sqrt (14*unitBallVolume),by positivity,?_⟩
  intro α K hα hK u hE
  let v := fullSpaceFockFourierFormInput b u
  have htail := electronLocalization_singular_tail_mixed K hK v
  have hp := hprod α hα u hE
  have hi : 0 ≤ α⁻¹ := inv_nonneg.mpr (by linarith)
  have hs := Real.sqrt_le_sqrt (show coefficientDTail 1 K ≤ 14*unitBallVolume/K by
    simpa only [mul_one] using coefficientDTail_bound 1 K (by norm_num) hK)
  rw [Real.sqrt_div (mul_nonneg (by norm_num : (0:ℝ) ≤ 14) unitBallVolume_pos.le)] at hs
  have hfirst := mul_le_mul_of_nonneg_left htail hi
  have hsecond := mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ 4*Real.sqrt (coefficientDTail 1 K))
  have hthird := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 4*B))
    (sq_nonneg ‖u.val‖)
  calc
    α⁻¹*‖constructionLimitForm 1 (by norm_num) v v - uvCutoffForm 1 K (by norm_num) hK v v‖
        ≤ α⁻¹*(4*Real.sqrt (coefficientDTail 1 K)*
          ‖freeMomentumModulus ⟨v.val,freeForm_momentum_mem (show freeFormOperator.domain from v)⟩‖*
          ‖grossFormRootMap v‖) := hfirst
    _ = 4*Real.sqrt (coefficientDTail 1 K)*
        (α⁻¹*‖freeMomentumModulus ⟨v.val,freeForm_momentum_mem (show freeFormOperator.domain from v)⟩‖*
          ‖grossFormRootMap v‖) := by ring
    _ ≤ 4*Real.sqrt (coefficientDTail 1 K)*(B*‖u.val‖^2) := hsecond
    _ = 4*B*Real.sqrt (coefficientDTail 1 K)*‖u.val‖^2 := by ring
    _ ≤ 4*B*(Real.sqrt (14*unitBallVolume)/Real.sqrt K)*‖u.val‖^2 := hthird
    _ = (4*B*Real.sqrt (14*unitBallVolume)/Real.sqrt K)*‖u.val‖^2 := by ring

end Spatial.Analysis

end
end
