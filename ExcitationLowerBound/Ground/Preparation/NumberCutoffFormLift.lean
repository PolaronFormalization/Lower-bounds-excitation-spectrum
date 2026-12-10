import ExcitationLowerBound.Center.Measure.BochnerDiagonalGraphs
import ExcitationLowerBound.Center.Measure.JointConfigurationIntegrals
import ExcitationLowerBound.Ground.Preparation.BoundedDensityCoherentAction
import ExcitationLowerBound.Ground.Preparation.NumberHalfGraphNorm
import StrongCoupling.Spatial.Analysis.SmoothTestDensity
import StrongCoupling.Spatial.Fock.Amplification
import StrongCoupling.Spatial.Fock.NumberConjugation
import StrongCoupling.Spatial.Occupation.OccupationActions
import StrongCoupling.Spatial.Probability.FiniteBoundedLipschitzDistance

/-!
# Number Cutoff Form Lift
-/

section

noncomputable section
open MeasureTheory
namespace Spatial.Bosons
variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

theorem bochnerNumberHalfGraph (G : Lp PhononNumberFormGraph 2 μ) :
    ((numberDomainEmbedding (1 / 2) (by norm_num)).compLpL 2 μ G,
      numberHalfMap.compLpL 2 μ G) ∈ (bochnerNumberPower μ Sector (1 / 2)).graph := by
  apply (bochnerDiagonal_graph_iff_ae μ Sector (numberPowerCoefficient (1 / 2)) _ _).mpr
  filter_upwards [(numberDomainEmbedding (1 / 2) (by norm_num)).coeFn_compLp G,
    numberHalfMap.coeFn_compLp G] with x he hn
  change ((numberDomainEmbedding (1 / 2) (by norm_num)).compLpL 2 μ G) x = _ at he
  change (numberHalfMap.compLpL 2 μ G) x = _ at hn
  rw [he, hn]
  exact (numberPower Sector (1 / 2)).mem_graph_iff.mpr ⟨numberHalfWeightedInput (G x), rfl, rfl⟩

theorem bochnerNumberHalfGraph_norm_sq (G : Lp PhononNumberFormGraph 2 μ) :
    ‖G‖ ^ 2 = ‖(numberDomainEmbedding (1 / 2) (by norm_num)).compLpL 2 μ G‖ ^ 2 +
      ‖numberHalfMap.compLpL 2 μ G‖ ^ 2 := by
  let U := (numberDomainEmbedding (1 / 2) (by norm_num)).compLpL 2 μ G
  let V := numberHalfMap.compLpL 2 μ G
  have hU : Integrable (fun x => ‖U x‖ ^ 2) μ :=
    (Lp.memLp U).integrable_norm_pow (p := 2) (by norm_num)
  have hV : Integrable (fun x => ‖V x‖ ^ 2) μ :=
    (Lp.memLp V).integrable_norm_pow (p := 2) (by norm_num)
  change ‖G‖ ^ 2 = ‖U‖ ^ 2 + ‖V‖ ^ 2
  rw [Spatial.Analysis.l2_norm_sq (𝕜 := ℂ), Spatial.Analysis.l2_norm_sq (𝕜 := ℂ) U,
    Spatial.Analysis.l2_norm_sq (𝕜 := ℂ) V, ← integral_add hU hV]
  apply integral_congr_ae
  filter_upwards [(numberDomainEmbedding (1 / 2) (by norm_num)).coeFn_compLp G,
    numberHalfMap.coeFn_compLp G] with x he hn
  change U x = numberDomainEmbedding (1 / 2) (by norm_num) (G x) at he
  change V x = numberHalfMap (G x) at hn
  rw [he, hn]
  exact numberHalfGraph_norm_sq (G x)

end Spatial.Bosons

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

theorem constantPhysicalField_norm_sq (f : OneBoson) (R : (physicalNumberPower (1 / 2)).domain) :
    ‖generalizedField (constantPhysicalFieldKernel f) R‖ ^ 2 ≤
      4 * ‖f‖ ^ 2 * (‖R.val‖ ^ 2 + ‖physicalNumberPower (1 / 2) R‖ ^ 2) := by
  let G := fiberRootRepresentative (fiberPhysicalFromUnshifted R)
  let E := numberDomainEmbedding (1 / 2) (by norm_num)
  have ha := fiberRootRepresentative_original_ae R
  have hE : E.compLpL 2 volume G = R.val := by
    apply Lp.ext
    filter_upwards [E.coeFn_compLp G, ha] with x he hx
    change (E.compLpL 2 volume G) x = E (G x) at he
    exact he.trans hx
  have hN : numberHalfMap.compLpL 2 volume G = physicalNumberPower (1 / 2) R :=
    (physicalNumberPower (1 / 2)).mem_graph_snd_inj (bochnerNumberHalfGraph volume G)
      ((physicalNumberPower (1 / 2)).mem_graph R) hE
  have hG := bochnerNumberHalfGraph_norm_sq volume G
  change ‖G‖ ^ 2 = ‖E.compLpL 2 volume G‖ ^ 2 + ‖numberHalfMap.compLpL 2 volume G‖ ^ 2 at hG
  rw [hE, hN] at hG
  have hF := fiberGeneralizedField_ae (fun _ : Spatial.EuclideanSpace3 => f)
    stronglyMeasurable_const ‖f‖ (Filter.Eventually.of_forall (fun _ => le_rfl)) R G ha
  have hb : ‖generalizedField (constantPhysicalFieldKernel f) R‖ ≤ 2 * ‖f‖ * ‖G‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hF] with x hx
    change generalizedField (constantPhysicalFieldKernel f) R x = ordinaryFieldHalfMap f (G x) at hx
    rw [hx]
    exact ordinaryFieldHalfLinear_norm f (G x)
  calc
    _ ≤ (2 * ‖f‖ * ‖G‖) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hb
    _ = _ := by rw [mul_pow, mul_pow, hG]; ring

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons

theorem physicalBoundedDensityOnNumber_value_congr (g : Spatial.EuclideanSpace3 → ℝ)
    (hg : Measurable g) (C : ℝ) (hC : 0 ≤ C) (hb : ∀ y, |g y| ≤ C)
    (U V : physicalNumberOperator.domain) (he : U.val = V.val) :
    physicalBoundedDensityOnNumber g hg C hC hb U = physicalBoundedDensityOnNumber g hg C hC hb V :=
  congrArg (amplify volume (boundedDensityMean g hg C hC hb))
    (physicalNumberOperator.mem_graph_snd_inj (physicalNumberOperator.mem_graph U)
      (physicalNumberOperator.mem_graph V) he)

/-- Quantitative centered-density bound on the actual original physical
space, with the exact source factors 2 and 8. No energy assumption is used. -/
theorem physicalDensity_centered_variance (g : Spatial.EuclideanSpace3 → ℝ)
    (hg : Measurable g) (C : ℝ) (hC : 0 ≤ C) (hb : ∀ y, |g y| ≤ C)
    (f : OneBoson) (U : physicalNumberOperator.domain) :
    ‖physicalBoundedDensityOnNumber g hg C hC hb (constantWeylNumberInput f U) -
        ⟪f, boundedDensityTest g hg C hb f⟫_ℂ • (constantWeylNumberInput f U).val‖ ^ 2 ≤
      C ^ 2 * (2 * ‖physicalNumberOperator U‖ ^ 2 + 8 * ‖f‖ ^ 2 *
        (‖U.val‖ ^ 2 + ‖physicalNumberPower (1 / 2) (fiberPhysicalNumberRootInput U)‖ ^ 2)) := by
  let W := fiberWeylUnitary (fun _ => f) stronglyMeasurable_const
  let c := ⟪f, boundedDensityTest g hg C hb f⟫_ℂ
  let D := physicalBoundedDensityOnNumber g hg C hC hb U
  let F := generalizedField (constantPhysicalFieldKernel (boundedDensityTest g hg C hb f))
    (fiberPhysicalNumberRootInput U)
  let R := fiberPhysicalNumberRootInput U
  let Z := ‖U.val‖ ^ 2 + ‖physicalNumberPower (1 / 2) R‖ ^ 2
  have hV : (constantWeylNumberInput f U).val = W U.val := rfl
  have hW := physicalBoundedDensityWeyl g hg C hC hb f U
  change W.symm (physicalBoundedDensityOnNumber g hg C hC hb (constantWeylNumberInput f U)) =
    D + F + c • U.val at hW
  have he : W.symm (physicalBoundedDensityOnNumber g hg C hC hb (constantWeylNumberInput f U) -
      c • (constantWeylNumberInput f U).val) = D + F := by
    rw [map_sub, map_smul, hV, LinearIsometryEquiv.symm_apply_apply]
    change W.symm (physicalBoundedDensityOnNumber g hg C hC hb (constantWeylNumberInput f U)) - c • U.val = _
    rw [hW]
    exact add_sub_cancel_right (D + F) (c • U.val)
  have hn := congrArg (fun v : ElectronPhononSpace => ‖v‖ ^ 2) he
  simp only [LinearIsometryEquiv.norm_map] at hn
  have hD : ‖D‖ ^ 2 ≤ C ^ 2 * ‖physicalNumberOperator U‖ ^ 2 := by
    have h := physicalBoundedDensityOnNumber_bound g hg C hC hb U
    have hs := (sq_le_sq₀ (norm_nonneg D) (mul_nonneg hC (norm_nonneg _))).mpr h
    simpa only [mul_pow] using hs
  have ht : ‖boundedDensityTest g hg C hb f‖ ^ 2 ≤ C ^ 2 * ‖f‖ ^ 2 := by
    have h := boundedDensityTest_bound g hg C hC hb f
    have hs := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg f))).mpr h
    simpa only [mul_pow] using hs
  have hF : ‖F‖ ^ 2 ≤ 4 * C ^ 2 * ‖f‖ ^ 2 * Z := by
    have h := constantPhysicalField_norm_sq (boundedDensityTest g hg C hb f) R
    have hv : R.val = U.val := fiberPhysicalNumberRootInput_value U
    rw [hv] at h
    exact h.trans (by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ht (by norm_num : (0 : ℝ) ≤ 4))
        (add_nonneg (sq_nonneg ‖U.val‖) (sq_nonneg ‖physicalNumberPower (1 / 2) R‖)))
  have hAdd : ‖D + F‖ ^ 2 ≤ 2 * ‖D‖ ^ 2 + 2 * ‖F‖ ^ 2 := by
    have hs := (sq_le_sq₀ (norm_nonneg (D + F)) (add_nonneg (norm_nonneg D) (norm_nonneg F))).mpr
      (norm_add_le D F)
    nlinarith [sq_nonneg (‖D‖ - ‖F‖)]
  calc
    _ = ‖D + F‖ ^ 2 := hn
    _ ≤ 2 * ‖D‖ ^ 2 + 2 * ‖F‖ ^ 2 := hAdd
    _ ≤ 2 * (C ^ 2 * ‖physicalNumberOperator U‖ ^ 2) +
        2 * (4 * C ^ 2 * ‖f‖ ^ 2 * Z) :=
      add_le_add (mul_le_mul_of_nonneg_left hD (by norm_num))
        (mul_le_mul_of_nonneg_left hF (by norm_num))
    _ = _ := by dsimp only [Z]; ring

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons

/-- The Weyl scalar is the integral against the original unnormalized field
density. No probability normalization is introduced. -/
theorem boundedDensityTest_pairing_reference (g : Spatial.EuclideanSpace3 → ℝ)
    (hg : Measurable g) (C : ℝ) (hb : ∀ y, |g y| ≤ C) (φ : OneBoson) :
    ⟪φ, boundedDensityTest g hg C hb φ⟫_ℂ =
      ((∫ y, g y ∂fieldDensityMeasure φ : ℝ) : ℂ) := by
  rw [L2.inner_def]
  calc
    _ = ∫ y, ((‖φ y‖ ^ 2 * g y : ℝ) : ℂ) := by
      apply integral_congr_ae
      filter_upwards [boundedDensityTest_ae g hg C hb φ] with y hy
      have hi : inner ℂ (φ y) (φ y) = ((‖φ y‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.ofReal_pow]
        exact inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (φ y)
      rw [hy, inner_smul_right, hi, Complex.ofReal_mul, mul_comm]
    _ = ((∫ y, ‖φ y‖ ^ 2 * g y : ℝ) : ℂ) := integral_ofReal
    _ = _ := congrArg Complex.ofReal (integral_l2DensityMeasure volume φ g).symm

theorem boundedDensityTest_scaled_pairing_reference (g : Spatial.EuclideanSpace3 → ℝ)
    (hg : Measurable g) (C : ℝ) (hb : ∀ y, |g y| ≤ C) (α : ℝ) (φ : OneBoson) :
    ⟪(α : ℂ) • φ, boundedDensityTest g hg C hb ((α : ℂ) • φ)⟫_ℂ =
      ((α ^ 2 : ℝ) : ℂ) * ((∫ y, g y ∂fieldDensityMeasure φ : ℝ) : ℂ) := by
  rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    boundedDensityTest_pairing_reference]
  push_cast
  ring

theorem real_smul_oneBoson_norm_sq (α : ℝ) (φ : OneBoson) :
    ‖(α : ℂ) • φ‖ ^ 2 = α ^ 2 * ‖φ‖ ^ 2 := by
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons

/-- Exact source coupling-scaled centered density bound, on the original
physical strong number domain and original unnormalized field density. -/
theorem physicalDensity_scaled_variance (g : Spatial.EuclideanSpace3 → ℝ)
    (hg : Measurable g) (C : ℝ) (hC : 0 ≤ C) (hb : ∀ y, |g y| ≤ C)
    (α : ℝ) (hα : α ≠ 0) (φ : OneBoson) (U : physicalNumberOperator.domain) :
    ‖((α⁻¹ ^ 2 : ℝ) : ℂ) •
          physicalBoundedDensityOnNumber g hg C hC hb (constantWeylNumberInput ((α : ℂ) • φ) U) -
        ((∫ y, g y ∂fieldDensityMeasure φ : ℝ) : ℂ) •
          (constantWeylNumberInput ((α : ℂ) • φ) U).val‖ ^ 2 ≤
      C ^ 2 * (2 * α⁻¹ ^ 4 * ‖physicalNumberOperator U‖ ^ 2 +
        8 * ‖φ‖ ^ 2 * α⁻¹ ^ 2 * (‖U.val‖ ^ 2 +
          ‖physicalNumberPower (1 / 2) (fiberPhysicalNumberRootInput U)‖ ^ 2)) := by
  let V := constantWeylNumberInput ((α : ℂ) • φ) U
  let c := ((∫ y, g y ∂fieldDensityMeasure φ : ℝ) : ℂ)
  let d := ⟪(α : ℂ) • φ, boundedDensityTest g hg C hb ((α : ℂ) • φ)⟫_ℂ
  let D := physicalBoundedDensityOnNumber g hg C hC hb V
  let Z := ‖U.val‖ ^ 2 + ‖physicalNumberPower (1 / 2) (fiberPhysicalNumberRootInput U)‖ ^ 2
  have hr : α⁻¹ ^ 2 * α ^ 2 = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hα, one_pow]
  have hc : ((α⁻¹ ^ 2 : ℝ) : ℂ) * d = c := by
    have hd := boundedDensityTest_scaled_pairing_reference g hg C hb α φ
    change d = ((α ^ 2 : ℝ) : ℂ) * c at hd
    rw [hd, ← mul_assoc, ← Complex.ofReal_mul, hr, Complex.ofReal_one, one_mul]
  have hv : ((α⁻¹ ^ 2 : ℝ) : ℂ) • (D - d • V.val) =
      ((α⁻¹ ^ 2 : ℝ) : ℂ) • D - c • V.val := by
    rw [smul_sub, smul_smul, hc]
  have hn : ‖((α⁻¹ ^ 2 : ℝ) : ℂ) • D - c • V.val‖ ^ 2 =
      α⁻¹ ^ 4 * ‖D - d • V.val‖ ^ 2 := by
    rw [← hv, norm_smul, mul_pow, Complex.norm_real,
      Real.norm_of_nonneg (sq_nonneg α⁻¹)]
    ring
  have h := physicalDensity_centered_variance g hg C hC hb ((α : ℂ) • φ) U
  have hs := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ α⁻¹ ^ 4)
  have hcancel : α⁻¹ ^ 4 * α ^ 2 = α⁻¹ ^ 2 := by
    calc
      _ = α⁻¹ ^ 2 * (α⁻¹ ^ 2 * α ^ 2) := by ring
      _ = _ := by rw [hr, mul_one]
  calc
    _ = α⁻¹ ^ 4 * ‖D - d • V.val‖ ^ 2 := hn
    _ ≤ α⁻¹ ^ 4 * (C ^ 2 * (2 * ‖physicalNumberOperator U‖ ^ 2 +
        8 * ‖(α : ℂ) • φ‖ ^ 2 * Z)) := hs
    _ = C ^ 2 * (2 * α⁻¹ ^ 4 * ‖physicalNumberOperator U‖ ^ 2 +
        8 * ‖φ‖ ^ 2 * (α⁻¹ ^ 4 * α ^ 2) * Z) := by
      rw [real_smul_oneBoson_norm_sq]
      ring
    _ = _ := by rw [hcancel]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

/-- Original empirical density variance as the norm of the actual physical
density vector, with its original cutoff domain derived. -/
theorem empiricalDensity_variance_norm (g : Spatial.EuclideanSpace3 → ℝ)
    (hg : Measurable g) (C : ℝ) (hC : 0 ≤ C) (hb : ∀ y, |g y| ≤ C)
    (α r : ℝ) (N : ℕ) (U : physicalNumberOperator.domain)
    (hu : (cutoff Sector N).compLp U.val = U.val) :
    Integrable (fun cfg : JointConfiguration =>
      |(∫ y, g y ∂scaledEmpiricalConfigurationMeasure α cfg.2) - r| ^ 2) (jointConfigurationMeasure U.val) ∧
    (∫ cfg : JointConfiguration,
      |(∫ y, g y ∂scaledEmpiricalConfigurationMeasure α cfg.2) - r| ^ 2 ∂jointConfigurationMeasure U.val) =
      ‖((α⁻¹ ^ 2 : ℝ) : ℂ) • physicalBoundedDensityOnNumber g hg C hC hb U - (r : ℂ) • U.val‖ ^ 2 := by
  obtain ⟨hi, he⟩ := empiricalDensity_variance_cutoff_norm g hg C hC hb α r N U.val hu
  exact ⟨hi, he.trans (congrArg (fun v : ElectronPhononSpace => ‖v‖ ^ 2)
    (physicalCenteredDensityCutoff_eq g hg C hC hb α r N U hu))⟩

/-- Exact source variance estimate against the original physical Born law,
including every collision/repeated index, on the same input number window. -/
theorem empiricalDensity_weyl_variance_bound (g : Spatial.EuclideanSpace3 → ℝ)
    (hg : Measurable g) (C : ℝ) (hC : 0 ≤ C) (hb : ∀ y, |g y| ≤ C)
    (α : ℝ) (hα : α ≠ 0) (φ : OneBoson) (U : physicalNumberOperator.domain) (N : ℕ)
    (hu : (cutoff Sector N).compLp (constantWeylNumberInput ((α : ℂ) • φ) U).val =
      (constantWeylNumberInput ((α : ℂ) • φ) U).val) :
    Integrable (fun cfg : JointConfiguration =>
      |(∫ y, g y ∂scaledEmpiricalConfigurationMeasure α cfg.2) -
        (∫ y, g y ∂fieldDensityMeasure φ)| ^ 2)
      (jointConfigurationMeasure (constantWeylNumberInput ((α : ℂ) • φ) U).val) ∧
    (∫ cfg : JointConfiguration,
      |(∫ y, g y ∂scaledEmpiricalConfigurationMeasure α cfg.2) -
        (∫ y, g y ∂fieldDensityMeasure φ)| ^ 2
      ∂jointConfigurationMeasure (constantWeylNumberInput ((α : ℂ) • φ) U).val) ≤
      C ^ 2 * (2 * α⁻¹ ^ 4 * ‖physicalNumberOperator U‖ ^ 2 +
        8 * ‖φ‖ ^ 2 * α⁻¹ ^ 2 * (‖U.val‖ ^ 2 +
          ‖physicalNumberPower (1 / 2) (fiberPhysicalNumberRootInput U)‖ ^ 2)) := by
  obtain ⟨hi, he⟩ := empiricalDensity_variance_norm g hg C hC hb α
    (∫ y, g y ∂fieldDensityMeasure φ) N (constantWeylNumberInput ((α : ℂ) • φ) U) hu
  exact ⟨hi, he.trans_le (physicalDensity_scaled_variance g hg C hC hb α hα φ U)⟩

end Spatial.Analysis

end
end

section

noncomputable section
open scoped ENNReal
namespace Spatial.Analysis
open Spatial.Bosons

private def numberCutoffFormLinear (N : ℕ) : BosonicFockSpace →ₗ[ℂ] PhononNumberFormGraph where
  toFun u := show PhononNumberFormGraph from
    (⟨cutoff Sector N u,scalarDiagonal_cutoff_mem Sector (fun n => ((n:ℝ)+1)^(1/2:ℝ)) N u⟩ :
      (shiftedNumberPower Sector (1/2)).domain)
  map_add' u v := Subtype.ext ((cutoff Sector N).map_add u v)
  map_smul' c u := Subtype.ext ((cutoff Sector N).map_smul c u)

private theorem numberCutoffFormLinear_bound (N : ℕ) (u : BosonicFockSpace) :
    ‖numberCutoffFormLinear N u‖ ≤ Real.sqrt (N+1 : ℕ)*‖u‖ := by
  rw [Spatial.HilbertSpace.weightedDomain_norm]
  change ‖shiftedNumberPower Sector (1/2)
    ⟨cutoff Sector N u,scalarDiagonal_cutoff_mem Sector (fun n => ((n:ℝ)+1)^(1/2:ℝ)) N u⟩‖ ≤ _
  have h : ‖shiftedNumberPower Sector (1/2)
      ⟨cutoff Sector N u,scalarDiagonal_cutoff_mem Sector (fun n => ((n:ℝ)+1)^(1/2:ℝ)) N u⟩‖ ≤
      ‖(Real.sqrt (N+1 : ℕ):ℂ) • u‖ := by
    apply lp.norm_mono (by norm_num : (2:ℝ≥0∞) ≠ 0)
    intro n
    rw [shiftedNumberPower_apply]
    change ‖((((n:ℝ)+1)^(1/2:ℝ):ℝ):ℂ) • cutoff Sector N u n‖ ≤ ‖(Real.sqrt (N+1 : ℕ):ℂ) • u n‖
    rw [cutoff_apply]
    by_cases hn : n ≤ N
    · rw [ite_eq_left hn]
      simp only [norm_smul,Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (by positivity : 0 ≤ (n:ℝ)+1) (1/2:ℝ)),
        Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg (u n))
      rw [←Real.sqrt_eq_rpow,Nat.cast_add,Nat.cast_one]
      have hn' : (n:ℝ) ≤ (N:ℝ) := Nat.cast_le.mpr hn
      exact Real.sqrt_le_sqrt (by linarith)
    · rw [ite_eq_right hn,smul_zero,norm_zero]
      exact norm_nonneg _
  simpa only [norm_smul,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _)] using h

def numberCutoffFormLift (N : ℕ) : BosonicFockSpace →L[ℂ] PhononNumberFormGraph :=
  (numberCutoffFormLinear N).mkContinuous (Real.sqrt (N+1 : ℕ)) (numberCutoffFormLinear_bound N)

theorem numberCutoffFormLift_embedding (N : ℕ) (u : BosonicFockSpace) :
    numberDomainEmbedding (1/2) (by norm_num) (numberCutoffFormLift N u)=cutoff Sector N u := by
  rw [numberDomainEmbedding_apply]
  rfl

theorem numberCutoffFormLift_bound (N : ℕ) (u : BosonicFockSpace) :
    ‖numberCutoffFormLift N u‖ ≤ Real.sqrt (N+1 : ℕ)*‖u‖ := numberCutoffFormLinear_bound N u

theorem numberCutoffFormLift_of_cutoff (N : ℕ) (u : PhononNumberFormGraph)
    (hcut : cutoff Sector N (numberDomainEmbedding (1/2) (by norm_num) u)=numberDomainEmbedding (1/2) (by norm_num) u) :
    numberCutoffFormLift N (numberDomainEmbedding (1/2) (by norm_num) u)=u := by
  apply Subtype.ext
  change cutoff Sector N (numberDomainEmbedding (1/2) (by norm_num) u)=u.val
  exact hcut.trans (numberDomainEmbedding_apply (1/2) (by norm_num) u)

end Spatial.Analysis

end
end
