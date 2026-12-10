module

public import StrongCoupling.Analysis.Sobolev.DerivativeMaps
public import StrongCoupling.Classical.Electron.Potential

/-!
# Local estimates for the quotient by the ground state
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2 StrongCoupling.Analysis.Sobolev StrongCoupling.Analysis.Riesz

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open MeasureTheory Filter Metric
open scoped ContDiff Topology
namespace StrongCoupling.Pekar
namespace Test
open StrongCoupling.Analysis.Sobolev.Test

def groundStateQuotient (r : ℝ³ → ℝ) (hr : ContDiff ℝ ∞ r)
    (hpos : ∀ x, 0 < r x) (φ : Test) : Test :=
  mulSmooth (fun x => ((r x)⁻¹ : ℂ))
    (by simpa only [Function.comp_def, Pi.inv_apply, Complex.ofRealCLM_apply, Complex.ofReal_inv] using
      (Complex.ofRealCLM.contDiff.comp (hr.inv (fun x => (hpos x).ne')))) φ

@[simp] lemma groundStateQuotient_apply (r : ℝ³ → ℝ)
    (hr : ContDiff ℝ ∞ r) (hpos : ∀ x, 0 < r x) (φ : Test)
    (x : ℝ³) :
    (groundStateQuotient r hr hpos φ).val x = φ.val x / (r x : ℂ) := by
  change ((r x)⁻¹ : ℂ) * φ.val x = φ.val x / (r x : ℂ)
  rw [div_eq_mul_inv, mul_comm]

lemma groundStateProduct_quotient (r : ℝ³ → ℝ)
    (hr : ContDiff ℝ ∞ r) (hpos : ∀ x, 0 < r x) (φ : Test) :
    groundStateProduct r hr (groundStateQuotient r hr hpos φ) = φ := by
  apply Subtype.ext
  apply SchwartzMap.ext
  intro x
  rw [groundStateProduct_apply, groundStateQuotient_apply, Complex.real_smul]
  have hrne : (r x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hpos x).ne'
  field_simp [hrne]

/-- The compact coefficient χ_R / ψ agrees with 1 / ψ in the ball of radius R. -/
def groundStateLocalCutoff (r : ℝ³ → ℝ) (hr : ContDiff ℝ ∞ r)
    (hpos : ∀ x, 0 < r x) (R : ℝ) (hR : 0 < R) : Test :=
  groundStateQuotient r hr hpos (compactScaledCutoff R hR)

@[simp] lemma groundStateLocalCutoff_apply (r : ℝ³ → ℝ)
    (hr : ContDiff ℝ ∞ r) (hpos : ∀ x, 0 < r x) (R : ℝ) (hR : 0 < R)
    (x : ℝ³) :
    (groundStateLocalCutoff r hr hpos R hR).val x = ((spatialCutoff R x / r x : ℝ) : ℂ) := by
  rw [groundStateLocalCutoff, groundStateQuotient_apply, compactScaledCutoff_apply, Complex.ofReal_div]

lemma groundStateLocalCutoff_mul_apply (r : ℝ³ → ℝ)
    (hr : ContDiff ℝ ∞ r) (hpos : ∀ x, 0 < r x) (R : ℝ) (hR : 0 < R)
    (φ : Test) (x : ℝ³) :
    (mulSmooth (groundStateLocalCutoff r hr hpos R hR).val
      ((groundStateLocalCutoff r hr hpos R hR).val.smooth (⊤ : ℕ∞)) φ).val x =
      spatialCutoff R x • (groundStateQuotient r hr hpos φ).val x := by
  rw [mulSmooth_apply, groundStateLocalCutoff_apply, groundStateQuotient_apply,
    Complex.real_smul, Complex.ofReal_div, div_eq_mul_inv, div_eq_mul_inv]
  ring

/-- In the interior of the ball the coefficient has the same derivative as 1 / ψ. -/
lemma groundStateLocalCutoff_derivative (r : ℝ³ → ℝ)
    (hr : ContDiff ℝ ∞ r) (hpos : ∀ x, 0 < r x) (R : ℝ) (hR : 0 < R)
    (φ : Test) (j : Fin 3) {x : ℝ³}
    (hx : ‖x‖ < R) :
    (coordinateDerivative j (mulSmooth (groundStateLocalCutoff r hr hpos R hR).val
      ((groundStateLocalCutoff r hr hpos R hR).val.smooth (⊤ : ℕ∞)) φ)).val x =
      (coordinateDerivative j (groundStateQuotient r hr hpos φ)).val x := by
  let b := groundStateLocalCutoff r hr hpos R hR
  have happly (y : ℝ³) :
      (mulSmooth b.val (b.val.smooth (⊤ : ℕ∞)) φ).val y =
        spatialCutoff R y • (groundStateQuotient r hr hpos φ).val y :=
    groundStateLocalCutoff_mul_apply r hr hpos R hR φ y
  have he : ((mulSmooth b.val (b.val.smooth (⊤ : ℕ∞)) φ).val : ℝ³ → ℂ) =ᶠ[𝓝 x]
      ((groundStateQuotient r hr hpos φ).val : ℝ³ → ℂ) := by
    filter_upwards [(continuous_norm.tendsto x).eventually (gt_mem_nhds hx)] with y hy

    rw [happly y, spatialCutoff_eq_one hR hy.le, one_smul]
  rw [coordinateDerivative_apply, coordinateDerivative_apply]
  exact congrArg (fun L : ℝ³ →L[ℝ] ℂ => L (axis j)) he.fderiv_eq

end Test

private lemma compact_coefficient_bounded {m : ℕ} (φ : Test) (β : MultiIndex m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖coefficientDerivative β φ.val x‖ ≤ C := by
  let d := Test.coordinateWordDerivative β.word φ
  obtain ⟨C, hC⟩ := d.property.exists_bound_of_continuous d.val.continuous
  have heq : (d.val : ℝ³ → ℂ) = coefficientDerivative β φ.val :=
    Test.coordinateWordDerivative_coe β.word φ
  refine ⟨C, (norm_nonneg (d.val 0)).trans (hC 0), ?_⟩
  intro x
  rw [← heq]
  exact hC x

/-- Genuine finite coefficient bounds, sufficient to apply the existing
order-one multiplier and its verified continuity to a core sequence. -/
theorem exists_groundStateLocalCutoff_bounds (r : ℝ³ → ℝ)
    (hr : ContDiff ℝ ∞ r) (hpos : ∀ x, 0 < r x) (R : ℝ) (hR : 0 < R) :
    ∃ C : MultiIndex 1 → ℝ, (∀ β, 0 ≤ C β) ∧ ∀ β x,
      ‖coefficientDerivative β (Test.groundStateLocalCutoff r hr hpos R hR).val x‖ ≤ C β := by
  choose C hC hb using fun β : MultiIndex 1 =>
    compact_coefficient_bounded (Test.groundStateLocalCutoff r hr hpos R hR) β
  exact ⟨C, hC, hb⟩

/-- Apply the ground state transform to the product of ψ with the quotient by ψ. -/
theorem compact_quotient_groundState_transform (u : WeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy u = massEnergy 1)
    (r : ℝ³ → ℝ) (hr : ContDiff ℝ ∞ r) (hpos : ∀ x, 0 < r x)
    (hu : u.val (MultiIndex.zero 1) =ᵐ[volume] (fun x => (r x : ℂ)))
    (φ : Test) :
    Integrable (fun x => (r x) ^ 2 * ∑ j : Fin 3,
      ‖(Test.coordinateDerivative j (Test.groundStateQuotient r hr hpos φ)).val x‖ ^ 2) volume ∧
    electronForm u (ofTest 1 φ) =
      ∫ x, (r x) ^ 2 * ∑ j : Fin 3,
        ‖(Test.coordinateDerivative j (Test.groundStateQuotient r hr hpos φ)).val x‖ ^ 2 := by
  have h := compact_groundState_transform u hmass henergy r hr hu
    (Test.groundStateQuotient r hr hpos φ)
  rw [Test.groundStateProduct_quotient] at h
  exact h

end StrongCoupling.Pekar

end

section

open MeasureTheory Set Metric
open scoped ContDiff
namespace StrongCoupling.Pekar

/-- A continuous positive profile has a positive minimum on each closed ball. -/
lemma exists_groundState_ball_lower_bound (r : ℝ³ → ℝ)
    (hr : Continuous r) (hpos : ∀ x, 0 < r x) (R : ℝ) (hR : 0 ≤ R) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ closedBall (0 : ℝ³) R, c ≤ r x := by
  obtain ⟨x, hx, hmin⟩ := (isCompact_closedBall (0 : ℝ³) R).exists_isMinOn
    ⟨0, mem_closedBall_self hR⟩ hr.continuousOn
  exact ⟨r x, hpos x, fun y hy => hmin hy⟩

private lemma compact_derivative_sq_integrable (q : Test) (j : Fin 3) :
    Integrable (fun x => ‖(Test.coordinateDerivative j q).val x‖ ^ 2)
      (volume : Measure ℝ³) := by
  let d := Test.coordinateDerivative j q
  have hd : MemLp (d.val : ℝ³ → ℂ) 2 volume := d.val.memLp 2
  exact (memLp_two_iff_integrable_sq_norm hd.aestronglyMeasurable).mp hd

/-- The form controls the kinetic energy of the quotient on every ball. -/
theorem compact_local_quotient_energy (u : WeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy u = massEnergy 1)
    (r : ℝ³ → ℝ) (hr : ContDiff ℝ ∞ r)
    (hpos : ∀ x, 0 < r x)
    (hu : u.val (MultiIndex.zero 1) =ᵐ[volume] (fun x => (r x : ℂ)))
    (R c : ℝ) (hc : 0 ≤ c)
    (hbound : ∀ x ∈ ball (0 : ℝ³) R, c ≤ r x)
    (φ : Test) (j : Fin 3) :
    c ^ 2 * (∫ x in ball (0 : ℝ³) R,
      ‖(Test.coordinateDerivative j
        (Test.groundStateQuotient r hr hpos φ)).val x‖ ^ 2) ≤
      electronForm u (ofTest 1 φ) := by
  classical
  let q := Test.groundStateQuotient r hr hpos φ
  let W : ℝ³ → ℝ := fun x =>
    r x ^ 2 * ∑ k : Fin 3, ‖(Test.coordinateDerivative k q).val x‖ ^ 2
  obtain ⟨hWi, heq⟩ := compact_quotient_groundState_transform
    u hmass henergy r hr hpos hu φ
  have hWi' : Integrable W volume := hWi
  have hnonneg : ∀ x, 0 ≤ W x := fun x =>
    mul_nonneg (sq_nonneg _) (Finset.sum_nonneg (fun k _ => sq_nonneg _))
  have hdi := compact_derivative_sq_integrable q j
  have hpoint : ∀ x ∈ ball (0 : ℝ³) R,
      c ^ 2 * ‖(Test.coordinateDerivative j q).val x‖ ^ 2 ≤ W x := by
    intro x hx
    have hs : ‖(Test.coordinateDerivative j q).val x‖ ^ 2 ≤
        ∑ k : Fin 3, ‖(Test.coordinateDerivative k q).val x‖ ^ 2 :=
      Finset.single_le_sum (f := fun k : Fin 3 =>
        ‖(Test.coordinateDerivative k q).val x‖ ^ 2)
        (fun k _ => sq_nonneg ‖(Test.coordinateDerivative k q).val x‖)
        (Finset.mem_univ j)
    have hc2 : c ^ 2 ≤ r x ^ 2 := by nlinarith [hbound x hx, hpos x]
    exact (mul_le_mul_of_nonneg_right hc2 (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hs (sq_nonneg _))
  calc
    c ^ 2 * (∫ x in ball (0 : ℝ³) R,
        ‖(Test.coordinateDerivative j q).val x‖ ^ 2) =
        ∫ x in ball (0 : ℝ³) R,
          c ^ 2 * ‖(Test.coordinateDerivative j q).val x‖ ^ 2 :=
      (integral_const_mul _ _).symm
    _ ≤ ∫ x in ball (0 : ℝ³) R, W x := by
      apply integral_mono_ae ((hdi.const_mul _).restrict) hWi'.restrict
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      exact hpoint x hx
    _ ≤ ∫ x, W x := setIntegral_le_integral hWi' (Filter.Eventually.of_forall hnonneg)
    _ = electronForm u (ofTest 1 φ) := heq.symm

end StrongCoupling.Pekar

end

section

open MeasureTheory Filter Set Metric
open scoped ContDiff Topology
namespace StrongCoupling.Pekar

private lemma localized_compact_first_norm (r : ℝ³ → ℝ)
    (hr : ContDiff ℝ ∞ r) (hpos : ∀ x, 0 < r x) (R : ℝ) (hR : 0 < R)
    (φ : Test) (j : Fin 3) :
    ‖LpToLpRestrictCLM ℝ³ ℂ ℂ volume 2 (ball 0 R)
      ((ofTest 1 (Test.mulSmooth
        (Test.groundStateLocalCutoff r hr hpos R hR).val
        ((Test.groundStateLocalCutoff r hr hpos R hR).val.smooth (⊤ : ℕ∞)) φ)).val
          (firstIndex j))‖ ^ 2 =
    ∫ x in ball (0 : ℝ³) R,
      ‖(Test.coordinateDerivative j
        (Test.groundStateQuotient r hr hpos φ)).val x‖ ^ 2 := by
  let p := Test.mulSmooth
    (Test.groundStateLocalCutoff r hr hpos R hR).val
    ((Test.groundStateLocalCutoff r hr hpos R hR).val.smooth (⊤ : ℕ∞)) φ
  rw [MathPhys.L2.norm_sq (𝕜 := ℂ)]
  apply integral_congr_ae
  have ht : ∀ᵐ x ∂(volume.restrict (ball (0 : ℝ³) R)),
      (ofTest 1 p).val (firstIndex j) x =
        (Test.coordinateDerivative j p).val x := by
    rw [ofTest_first_coordinate]
    exact ae_restrict_of_ae (Test.toLp_ae 2 _)
  filter_upwards [LpToLpRestrictCLM_coeFn ℂ (ball (0 : ℝ³) R)
    ((ofTest 1 p).val (firstIndex j)), ht,
    ae_restrict_mem measurableSet_ball] with x hx ht hxball
  rw [hx, ht, Test.groundStateLocalCutoff_derivative r hr hpos R hR φ j
    (by simpa only [mem_ball_zero_iff] using hxball)]

/-- A null vector divided by the positive ground state has zero weak gradient locally. -/
theorem exists_local_quotient_zero_gradient (u h : WeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy u = massEnergy 1)
    (r : ℝ³ → ℝ) (hr : ContDiff ℝ ∞ r)
    (hpos : ∀ x, 0 < r x)
    (hu : u.val (MultiIndex.zero 1) =ᵐ[volume] (fun x => (r x : ℂ)))
    (hnull : electronForm u h = 0) (R : ℝ) (hR : 0 < R) :
    ∃ v : WeakSpace 1,
      v.val (MultiIndex.zero 1) =ᵐ[volume]
        (fun x => ((spatialCutoff R x / r x : ℝ) : ℂ) * h.val (MultiIndex.zero 1) x) ∧
      ∀ j : Fin 3, LpToLpRestrictCLM ℝ³ ℂ ℂ volume 2
        (ball (0 : ℝ³) R) (v.val (firstIndex j)) = 0 := by
  let b := Test.groundStateLocalCutoff r hr hpos R hR
  let hb : ContDiff ℝ ∞ (b.val : ℝ³ → ℂ) := b.val.smooth (⊤ : ℕ∞)
  obtain ⟨C, hCpos, hCb⟩ := exists_groundStateLocalCutoff_bounds r hr hpos R hR
  have hC : ∀ γ : MultiIndex 1, ∀ᵐ x ∂(volume : Measure ℝ³),
      ‖coefficientDerivative γ b.val x‖ ≤ C γ :=
    fun γ => Eventually.of_forall (hCb γ)
  let v := multiply b.val hb C hC h
  refine ⟨v, ?_, ?_⟩
  · have hC0 : ∀ᵐ x ∂(volume : Measure ℝ³),
        ‖b.val x‖ ≤ C (MultiIndex.zero 1) := by
      simpa only [coefficientDerivative_zero] using hC (MultiIndex.zero 1)
    change (multiply b.val hb C hC h).val _ =ᵐ[volume] _
    rw [multiply_zeroth]
    filter_upwards [(boundedMultiplier_ae b.val hb.continuous.measurable hC0
      (h.val (MultiIndex.zero 1))).symm] with x hx
    rw [hx, smul_eq_mul, Test.groundStateLocalCutoff_apply]
  · obtain ⟨c, hc, hcr⟩ := exists_groundState_ball_lower_bound r hr.continuous hpos R hR.le
    obtain ⟨_, _, φ, _, _, _, hφ⟩ := exists_test_approximation 1 h
    have hv := sobolevMultiplication_tendsto b.val hb C hC h
      (fun n => ofTest 1 (φ n)) hφ
    have he := electronForm_tendsto_of_sobolev_tendsto u h hmass henergy
      (fun n => ofTest 1 (φ n)) hφ
    rw [hnull] at he
    intro j
    let A := LpToLpRestrictCLM ℝ³ ℂ ℂ volume 2
      (ball (0 : ℝ³) R)
    have hnorm := ((A.continuous.comp (coordinate 1 (firstIndex j)).continuous).tendsto v).comp hv
    have hlim := (hnorm.norm.pow 2).const_mul (c ^ 2)
    have hle : c ^ 2 * ‖A (v.val (firstIndex j))‖ ^ 2 ≤ (0 : ℝ) := by
      apply le_of_tendsto_of_tendsto hlim he
      apply Eventually.of_forall
      intro n
      change c ^ 2 * ‖A ((multiply b.val hb C hC
        (ofTest 1 (φ n))).val (firstIndex j))‖ ^ 2 ≤
          electronForm u (ofTest 1 (φ n))
      rw [sobolevMultiplication_compactTest]
      rw [localized_compact_first_norm r hr hpos R hR (φ n) j]
      exact compact_local_quotient_energy u hmass henergy r hr hpos hu R c hc.le
        (fun x hx => hcr x (mem_closedBall_zero_iff.mpr (mem_ball_zero_iff.mp hx).le)) (φ n) j
    have hz : ‖A (v.val (firstIndex j))‖ = 0 := by
      have hn2 : ‖A (v.val (firstIndex j))‖ ^ 2 ≤ 0 :=
        (mul_le_mul_iff_right₀ (sq_pos_of_pos hc)).mp (by
          simpa only [mul_zero] using hle)
      nlinarith [sq_nonneg ‖A (v.val (firstIndex j))‖,
        norm_nonneg (A (v.val (firstIndex j)))]
    exact norm_eq_zero.mp hz

end StrongCoupling.Pekar

end
