module

public import StrongCoupling.Analysis.Riesz.Duality
public import StrongCoupling.Analysis.Riesz.PowerBounds
public import StrongCoupling.Analysis.Riesz.Representation
public import StrongCoupling.Analysis.Sobolev.Motions
public import StrongCoupling.Classical.Functional

/-!
# Annular test vectors and the inverse-radius domain
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2 StrongCoupling.Analysis.Sobolev StrongCoupling.Analysis.Riesz

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open MeasureTheory Filter Set
open scoped Topology
namespace StrongCoupling.Pekar
local notation "E" => ℝ³

/-- A smooth cutoff removes a neighborhood of the frequency origin. -/
def hessianAnnularTest (φ : Test) (ε : ℝ) (hε : 0 < ε) : Test :=
  Test.add φ (Test.smul (-1)
    (Test.mul (compactScaledCutoff ε hε) φ))

lemma hessianAnnularTest_apply (φ : Test) (ε : ℝ) (hε : 0 < ε) (x : E) :
    (hessianAnnularTest φ ε hε).val x = (1 - spatialCutoff ε x) • φ.val x := by
  change φ.val x + (-1 : ℂ) * ((compactScaledCutoff ε hε).val x * φ.val x) = _
  rw [compactScaledCutoff_apply, Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]
  ring

lemma hessianAnnularTest_zero (φ : Test) (ε : ℝ) (hε : 0 < ε)
    (x : E) (hx : ‖x‖ < ε) : (hessianAnnularTest φ ε hε).val x = 0 := by
  rw [hessianAnnularTest_apply, spatialCutoff_eq_one hε hx.le, sub_self, zero_smul]

private lemma annularTest_norm_le (φ : Test) (ε : ℝ) (hε : 0 < ε) (x : E) :
    ‖(hessianAnnularTest φ ε hε).val x‖ ≤ ‖φ.val x‖ := by
  rw [hessianAnnularTest_apply, norm_smul,
    Real.norm_of_nonneg (sub_nonneg.mpr (spatialCutoff_le_one ε x))]
  exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [spatialCutoff_nonneg ε x])

/-- The cutoff is removed in the canonical L² norm. -/
theorem hessianAnnularTest_tendsto (φ : Test) :
    Tendsto (fun n : ℕ => Test.toLp 2
      (hessianAnnularTest φ (1 / (n + 1 : ℝ)) (by positivity))) atTop
        (𝓝 (Test.toLp 2 φ)) := by
  let ε : ℕ → ℝ := fun n => 1 / (n + 1 : ℝ)
  have hε (n : ℕ) : 0 < ε n := by positivity
  let v : ℕ → Test := fun n => hessianAnnularTest φ (ε n) (hε n)
  have htε : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hm (n : ℕ) : AEStronglyMeasurable (v n).val (volume : Measure E) :=
    (v n).val.continuous.aestronglyMeasurable
  have hl : ∀ᵐ x : E ∂volume, Tendsto (fun n => (v n).val x) atTop (𝓝 (φ.val x)) := by
    have hn : ∀ᵐ x : E ∂volume, x ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [hn] with x hx
    have hpos : 0 < ‖x‖ / 2 := half_pos (norm_pos_iff.mpr hx)
    have he := htε.eventually (gt_mem_nhds hpos)
    apply tendsto_const_nhds.congr'
    filter_upwards [he] with n hn
    change φ.val x = (hessianAnnularTest φ (ε n) (hε n)).val x
    rw [hessianAnnularTest_apply, spatialCutoff_eq_zero (hε n) (by linarith), sub_zero, one_smul]
  have hi : Integrable (fun x : E => ‖φ.val x‖ ^ 2) (volume : Measure E) :=
    (memLp_two_iff_integrable_sq_norm φ.val.continuous.aestronglyMeasurable).mp (φ.val.memLp 2)
  have hb (n : ℕ) : ∀ᵐ x : E ∂volume, ‖(v n).val x‖ ≤ ‖φ.val x‖ :=
    Eventually.of_forall (annularTest_norm_le φ (ε n) (hε n))
  obtain ⟨hs, hf, hconv⟩ := tendsto_toLp_of_dominated (𝕜 := ℂ) hm hl
    φ.val.continuous.norm.measurable hi hb
  have hclass (n : ℕ) : (hs n).toLp (v n).val = Test.toLp 2 (v n) :=
    Lp.ext ((hs n).coeFn_toLp.trans (Test.toLp_ae 2 (v n)).symm)
  have hlimit : hf.toLp φ.val = Test.toLp 2 φ :=
    Lp.ext (hf.coeFn_toLp.trans (Test.toLp_ae 2 φ).symm)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [hclass, hlimit] using hconv

/-- Classes of compact Fourier tests vanishing in a neighborhood of zero. -/
def annularFourierCore : Set L²₃ :=
  {f | ∃ φ : Test, ∃ δ : ℝ, 0 < δ ∧
    (∀ k : E, ‖k‖ < δ → φ.val k = 0) ∧ Test.toLp 2 φ = f}

theorem dense_annularFourierCore : Dense annularFourierCore := by
  intro f
  refine (Test.denseRange_toLp 2 (by norm_num)).induction_on f isClosed_closure ?_
  intro φ
  apply mem_closure_of_tendsto (hessianAnnularTest_tendsto φ)
  apply Eventually.of_forall
  intro n
  refine ⟨hessianAnnularTest φ (1 / (n + 1 : ℝ)) (by positivity),
    1 / (n + 1 : ℝ), by positivity, ?_, rfl⟩
  exact fun x hx => hessianAnnularTest_zero φ _ _ x hx

/-- Plancherel transfers density from frequency space to position space. -/
theorem dense_hessianAnnularInputCore :
    Dense (((physicalFourier ℝ³ ℂ)) ⁻¹' annularFourierCore) :=
  dense_annularFourierCore.preimage ((physicalFourier ℝ³ ℂ)).toHomeomorph.isOpenMap

end StrongCoupling.Pekar

end

section

open MeasureTheory Filter
open scoped ENNReal InnerProductSpace
namespace StrongCoupling.Pekar
local notation "E" => ℝ³
local instance instHessianFourierKernelRieszDomain1 : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩

def hessianRieszInverseSymbol (η : L²₃) (k : E) : ℂ :=
  (‖k‖⁻¹ : ℝ) • (physicalFourier ℝ³ ℂ) η k

def hessianRieszL2Value (η : L²₃)
    (hη : MemLp (hessianRieszInverseSymbol η) 2 (volume : Measure E)) : L²₃ :=
  (physicalFourier ℝ³ ℂ).symm (hη.toLp (hessianRieszInverseSymbol η))

lemma physicalFourier_hessianRieszL2Value_ae (η : L²₃)
    (hη : MemLp (hessianRieszInverseSymbol η) 2 (volume : Measure E)) :
    (physicalFourier ℝ³ ℂ) (hessianRieszL2Value η hη) =ᵐ[volume]
      hessianRieszInverseSymbol η := by
  rw [hessianRieszL2Value, LinearIsometryEquiv.apply_symm_apply]
  exact hη.coeFn_toLp

lemma hessianRieszL2Value_weak (η : L²₃)
    (hη : MemLp (hessianRieszInverseSymbol η) 2 (volume : Measure E)) (j : Fin 3) :
    ∀ φ : Test, ⟪Test.toLp 2 φ, gradientComponent j η⟫_ℂ =
      -⟪Test.toLp 2 (Test.coordinateDerivative j φ), hessianRieszL2Value η hη⟫_ℂ := by
  apply (weak_coordinate_identity_iff_fourier j _ _).mpr
  filter_upwards [physicalFourier_hessianRieszL2Value_ae η hη,
    physicalFourier_gradientComponent_ae j η] with k hk hd
  rw [hk, hd]
  simp only [hessianRieszInverseSymbol, gradientSymbol, Complex.real_smul,
    Complex.ofReal_inv, mul_assoc]

/-- The inverse Fourier symbol defines an H¹ function on the admissible domain. -/
def hessianRieszAdmissibleSobolev (η : L²₃)
    (hη : MemLp (hessianRieszInverseSymbol η) 2 (volume : Measure E)) : WeakSpace 1 :=
  firstOrderOfWeakDerivatives (hessianRieszL2Value η hη) (gradientComponent · η)
    (hessianRieszL2Value_weak η hη)

lemma hessianRieszAdmissibleSobolev_zero (η : L²₃)
    (hη : MemLp (hessianRieszInverseSymbol η) 2 (volume : Measure E)) :
    (hessianRieszAdmissibleSobolev η hη).val (MultiIndex.zero 1) = hessianRieszL2Value η hη :=
  firstOrderCoordinates_zero _ _

lemma hessianRieszAdmissibleSobolev_gradient (η : L²₃)
    (hη : MemLp (hessianRieszInverseSymbol η) 2 (volume : Measure E)) :
    gradientMap (hessianRieszAdmissibleSobolev η hη) = gradientOperator η := by
  apply WithLp.ofLp_injective 2
  funext j
  change (hessianRieszAdmissibleSobolev η hη).val (firstIndex j) = gradientComponent j η
  exact firstOrderCoordinates_first _ _ _

/-- The L² → L⁶ potential agrees with the admissible Fourier multiplier. -/
theorem sobolevOperator_eq_admissible (η : L²₃)
    (hη : MemLp (hessianRieszInverseSymbol η) 2 (volume : Measure E)) :
    sobolevOperator η = toLpSix (hessianRieszAdmissibleSobolev η hη) := by
  let v := hessianRieszAdmissibleSobolev η hη
  let q : gradientRange := ⟨gradientMap v, ⟨v, rfl⟩⟩
  have hq : homogeneousGradient η = homogeneousGradientInclusion q := by
    apply Subtype.ext
    exact (hessianRieszAdmissibleSobolev_gradient η hη).symm
  change homogeneousSobolevValue (homogeneousGradient η) = _
  rw [hq, homogeneousSobolevValue_inclusion]
  exact gradientRangeValueLinear_apply v

/-- Removing a neighborhood of zero gives an L² inverse-radius symbol. -/
theorem hessianRieszInverseSymbol_memLp_of_annular (η : L²₃)
    (φ : Test) (δ : ℝ) (hδ : 0 < δ)
    (hφ : ∀ k : E, ‖k‖ < δ → φ.val k = 0)
    (hF : (physicalFourier ℝ³ ℂ) η =ᵐ[volume] (φ.val : E → ℂ)) :
    MemLp (hessianRieszInverseSymbol η) 2 (volume : Measure E) := by
  have hm : AEStronglyMeasurable (hessianRieszInverseSymbol η) (volume : Measure E) := by
    change AEStronglyMeasurable (fun k : E =>
      (‖k‖⁻¹ : ℝ) • (physicalFourier ℝ³ ℂ) η k) (volume : Measure E)
    exact measurable_norm.fun_inv.aestronglyMeasurable.smul
        (Lp.aestronglyMeasurable ((physicalFourier ℝ³ ℂ) η))
  have hmajor : MemLp (fun k : E => δ⁻¹ * ‖φ.val k‖) 2 (volume : Measure E) :=
    (φ.val.memLp 2).norm.const_mul _
  apply hmajor.of_le hm
  filter_upwards [hF] with k hk
  change ‖(‖k‖⁻¹ : ℝ) • (physicalFourier ℝ³ ℂ) η k‖ ≤ ‖δ⁻¹ * ‖φ.val k‖‖
  rw [hk, Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hδ.le) (norm_nonneg _)),
    norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg k))]
  by_cases hsmall : ‖k‖ < δ
  · rw [hφ k hsmall, norm_zero, mul_zero, mul_zero]
  · exact mul_le_mul_of_nonneg_right (inv_anti₀ hδ (le_of_not_gt hsmall)) (norm_nonneg _)

end StrongCoupling.Pekar

end

section

open MeasureTheory Filter
namespace StrongCoupling.Pekar
local notation "E" => ℝ³

/-- On annular tests the inverse-radius symbol is also in L¹. -/
theorem integrable_hessianRieszInverseSymbol_of_annular (η : L²₃)
    (φ : Test) (δ : ℝ) (hδ : 0 < δ)
    (hφ : ∀ k : E, ‖k‖ < δ → φ.val k = 0)
    (hF : (physicalFourier ℝ³ ℂ) η =ᵐ[volume] (φ.val : E → ℂ)) :
    Integrable (hessianRieszInverseSymbol η) (volume : Measure E) := by
  have hm : AEStronglyMeasurable (hessianRieszInverseSymbol η) (volume : Measure E) := by
    change AEStronglyMeasurable (fun k : E =>
      (‖k‖⁻¹ : ℝ) • (physicalFourier ℝ³ ℂ) η k) (volume : Measure E)
    exact measurable_norm.fun_inv.aestronglyMeasurable.smul
      (Lp.aestronglyMeasurable ((physicalFourier ℝ³ ℂ) η))
  have hmajor : MemLp (fun k : E => δ⁻¹ * ‖φ.val k‖) 1 (volume : Measure E) :=
    (φ.val.memLp 1).norm.const_mul _
  apply memLp_one_iff_integrable.mp
  apply hmajor.of_le hm
  filter_upwards [hF] with k hk
  change ‖(‖k‖⁻¹ : ℝ) • (physicalFourier ℝ³ ℂ) η k‖ ≤ ‖δ⁻¹ * ‖φ.val k‖‖
  rw [hk, Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hδ.le) (norm_nonneg _)),
    norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg k))]
  by_cases hsmall : ‖k‖ < δ
  · rw [hφ k hsmall, norm_zero, mul_zero, mul_zero]
  · exact mul_le_mul_of_nonneg_right (inv_anti₀ hδ (le_of_not_gt hsmall)) (norm_nonneg _)

/-- The L²→L⁶ extension has the ordinary inverse-integral representative
on annular compact Fourier tests. -/
theorem sobolevOperator_annular_ae (η : L²₃)
    (φ : Test) (δ : ℝ) (hδ : 0 < δ)
    (hφ : ∀ k : E, ‖k‖ < δ → φ.val k = 0)
    (hF : (physicalFourier ℝ³ ℂ) η =ᵐ[volume] (φ.val : E → ℂ)) :
    sobolevOperator η =ᵐ[volume] inverseFourierIntegral (hessianRieszInverseSymbol η) := by
  let h2 := hessianRieszInverseSymbol_memLp_of_annular η φ δ hδ hφ hF
  have h1 := integrable_hessianRieszInverseSymbol_of_annular η φ δ hδ hφ hF
  rw [sobolevOperator_eq_admissible η h2]
  have hv := toLpSix_ae (hessianRieszAdmissibleSobolev η h2)
  rw [hessianRieszAdmissibleSobolev_zero] at hv
  exact hv.trans (inverseFourierIntegral_compat (hessianRieszInverseSymbol η) h1 h2).symm

end StrongCoupling.Pekar

end
