module

public import StrongCoupling.Analysis.Sobolev.Profiles
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import StrongCoupling.Analysis.Sobolev.Derivatives
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import MathPhys.Analysis.Measure.Dilation

/-!
# Scaled cutoffs and mollifiers

Scaling preserves the mass of the mollifier. Each derivative of the cutoff gains one
inverse power of its radius.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

open MeasureTheory Set
open scoped Topology ContDiff
namespace StrongCoupling.Analysis.Sobolev

def spatialCutoff (R : ℝ) (x : ℝ³) : ℝ :=
  unitSpatialCutoff (R⁻¹ • x)

def spatialMollifier (ε : ℝ) (x : ℝ³) : ℝ :=
  (ε ^ 3)⁻¹ * unitRadialMollifier (ε⁻¹ • x)

theorem spatialCutoff_contDiff (R : ℝ) : ContDiff ℝ ∞ (spatialCutoff R) :=
  unitSpatialCutoff_contDiff.comp (contDiff_id.const_smul R⁻¹)

theorem spatialMollifier_contDiff (ε : ℝ) : ContDiff ℝ ∞ (spatialMollifier ε) :=
  contDiff_const.mul (unitRadialMollifier_contDiff.comp (contDiff_id.const_smul ε⁻¹))

theorem spatialCutoff_nonneg (R : ℝ) (x : ℝ³) :
    0 ≤ spatialCutoff R x := unitSpatialCutoff_nonneg _

theorem spatialCutoff_le_one (R : ℝ) (x : ℝ³) :
    spatialCutoff R x ≤ 1 := unitSpatialCutoff_le_one _

theorem spatialCutoff_eq_one {R : ℝ} (hR : 0 < R)
    {x : ℝ³} (hx : ‖x‖ ≤ R) : spatialCutoff R x = 1 := by
  apply unitSpatialCutoff_eq_one
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), inv_mul_eq_div]
  exact (div_le_one hR).mpr hx

theorem spatialCutoff_eq_zero {R : ℝ} (hR : 0 < R)
    {x : ℝ³} (hx : 2 * R ≤ ‖x‖) : spatialCutoff R x = 0 := by
  apply unitSpatialCutoff_eq_zero
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), inv_mul_eq_div]
  exact (le_div_iff₀ hR).mpr hx

theorem spatialCutoff_support {R : ℝ} (hR : 0 < R) :
    tsupport (spatialCutoff R) ⊆ Metric.closedBall (0 : ℝ³) (2 * R) := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  change unitSpatialCutoff (R⁻¹ • x) ≠ 0 at hx
  have hb := unitSpatialCutoff_support (subset_tsupport _ hx)
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hR.le), inv_mul_eq_div] at hb
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (div_le_iff₀ hR).mp hb

theorem spatialCutoff_hasCompactSupport {R : ℝ} (hR : 0 < R) :
    HasCompactSupport (spatialCutoff R) :=
  (isCompact_closedBall (0 : ℝ³) (2 * R)).of_isClosed_subset
    (isClosed_tsupport _) (spatialCutoff_support hR)

theorem spatialMollifier_nonneg {ε : ℝ} (hε : 0 < ε) (x : ℝ³) :
    0 ≤ spatialMollifier ε x :=
  mul_nonneg (inv_nonneg.mpr (pow_nonneg hε.le _)) (unitRadialMollifier_nonneg _)

theorem spatialMollifier_support {ε : ℝ} (hε : 0 < ε) :
    tsupport (spatialMollifier ε) ⊆ Metric.closedBall (0 : ℝ³) ε := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  have hu : unitRadialMollifier (ε⁻¹ • x) ≠ 0 := by
    intro hz
    exact hx (by simp only [spatialMollifier, hz, mul_zero])
  have hb := unitRadialMollifier_support (subset_tsupport _ hu)
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hε.le), inv_mul_eq_div] at hb
  rw [Metric.mem_closedBall, dist_zero_right]
  simpa only [one_mul] using (div_le_iff₀ hε).mp hb

theorem spatialMollifier_hasCompactSupport {ε : ℝ} (hε : 0 < ε) :
    HasCompactSupport (spatialMollifier ε) :=
  (isCompact_closedBall (0 : ℝ³) ε).of_isClosed_subset
    (isClosed_tsupport _) (spatialMollifier_support hε)

theorem spatialMollifier_integral {ε : ℝ} (hε : 0 < ε) :
    (∫ x, spatialMollifier ε x ∂volume) = 1 := by
  unfold spatialMollifier
  rw [integral_const_mul, MathPhys.L2.integral_smul ε⁻¹ (inv_ne_zero hε.ne') unitRadialMollifier
    unitRadialMollifier_contDiff.continuous.stronglyMeasurable, unitRadialMollifier_integral]
  rw [show Module.finrank ℝ ℝ³ = 3 by simp, mul_one, abs_of_nonneg (inv_nonneg.mpr (pow_nonneg (inv_nonneg.mpr hε.le) _))]
  rw [inv_pow]
  exact mul_inv_cancel₀ (inv_ne_zero (pow_ne_zero _ hε.ne'))

/-- Every derivative slot receives exactly one dilation factor. -/
theorem iteratedFDeriv_spatial_dilation {f : ℝ³ → ℝ}
    (hf : ContDiff ℝ ∞ f) (n : ℕ) (a : ℝ) (x : ℝ³) :
    iteratedFDeriv ℝ n (fun y => f (a • y)) x =
      a ^ n • iteratedFDeriv ℝ n f (a • x) :=
  congrFun (iteratedFDeriv_comp_const_smul a (hf.of_le (by simp) : ContDiff ℝ n f)) x

theorem iteratedFDeriv_spatialCutoff (n : ℕ) (R : ℝ) (x : ℝ³) :
    iteratedFDeriv ℝ n (spatialCutoff R) x =
      (R⁻¹) ^ n • iteratedFDeriv ℝ n unitSpatialCutoff (R⁻¹ • x) :=
  iteratedFDeriv_spatial_dilation unitSpatialCutoff_contDiff n R⁻¹ x

theorem iteratedFDeriv_spatialMollifier (n : ℕ) (ε : ℝ) (x : ℝ³) :
    iteratedFDeriv ℝ n (spatialMollifier ε) x =
      (ε⁻¹) ^ (3 + n) • iteratedFDeriv ℝ n unitRadialMollifier (ε⁻¹ • x) := by
  change iteratedFDeriv ℝ n
    (fun y => (ε ^ 3)⁻¹ • unitRadialMollifier (ε⁻¹ • y)) x = _
  have hf : ContDiff ℝ ∞ (fun y : ℝ³ =>
      unitRadialMollifier (ε⁻¹ • y)) :=
    unitRadialMollifier_contDiff.comp (contDiff_id.const_smul ε⁻¹)
  rw [iteratedFDeriv_const_smul_apply' (hf.of_le (by simp) :
      ContDiff ℝ n (fun y => unitRadialMollifier (ε⁻¹ • y))).contDiffAt,
    iteratedFDeriv_spatial_dilation unitRadialMollifier_contDiff, smul_smul]
  simp only [pow_add, inv_pow]

/-- Constants are chosen from the fixed cutoff before the dilation or point. -/
theorem spatialCutoff_derivative_bound (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R > 0, ∀ x : ℝ³,
      ‖iteratedFDeriv ℝ n (spatialCutoff R) x‖ ≤ C * (R⁻¹) ^ n := by
  obtain ⟨C, hC, hb⟩ := unitSpatialCutoff_hasCompactSupport.exists_bound_iteratedFDeriv
    unitSpatialCutoff_contDiff n
  refine ⟨C, hC, ?_⟩
  intro R hR x
  rw [iteratedFDeriv_spatialCutoff, norm_smul,
    Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr hR.le) n)]
  exact (mul_le_mul_of_nonneg_left (hb n le_rfl _)
    (pow_nonneg (inv_nonneg.mpr hR.le) n)).trans_eq (mul_comm _ _)

/-- The extra inverse cube is the spatial normalization in dimension three. -/
theorem spatialMollifier_derivative_bound (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε > 0, ∀ x : ℝ³,
      ‖iteratedFDeriv ℝ n (spatialMollifier ε) x‖ ≤ C * (ε⁻¹) ^ (3 + n) := by
  obtain ⟨C, hC, hb⟩ := unitRadialMollifier_hasCompactSupport.exists_bound_iteratedFDeriv
    unitRadialMollifier_contDiff n
  refine ⟨C, hC, ?_⟩
  intro ε hε x
  rw [iteratedFDeriv_spatialMollifier, norm_smul,
    Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr hε.le) (3 + n))]
  exact (mul_le_mul_of_nonneg_left (hb n le_rfl _)
    (pow_nonneg (inv_nonneg.mpr hε.le) (3 + n))).trans_eq (mul_comm _ _)

/-- Ordered coordinate derivatives obey the same uniform cutoff bound. -/
theorem spatialCutoff_coordinate_bound (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R > 0, ∀ x : ℝ³,
      ∀ j : Fin n → Fin 3,
      ‖iteratedFDeriv ℝ n (spatialCutoff R) x (fun i => axis (j i))‖ ≤
        C * (R⁻¹) ^ n := by
  obtain ⟨C, hC, hb⟩ := spatialCutoff_derivative_bound n
  refine ⟨C, hC, ?_⟩
  intro R hR x j
  have h := ContinuousMultilinearMap.le_mul_prod_of_opNorm_le_of_le
    (hb R hR x) (fun i => (axis_norm (j i)).le)
  simpa only [Finset.prod_const_one, mul_one] using h

theorem spatialMollifier_coordinate_bound (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε > 0, ∀ x : ℝ³,
      ∀ j : Fin n → Fin 3,
      ‖iteratedFDeriv ℝ n (spatialMollifier ε) x (fun i => axis (j i))‖ ≤
        C * (ε⁻¹) ^ (3 + n) := by
  obtain ⟨C, hC, hb⟩ := spatialMollifier_derivative_bound n
  refine ⟨C, hC, ?_⟩
  intro ε hε x j
  have h := ContinuousMultilinearMap.le_mul_prod_of_opNorm_le_of_le
    (hb ε hε x) (fun i => (axis_norm (j i)).le)
  simpa only [Finset.prod_const_one, mul_one] using h

theorem spatialCutoff_radial (R : ℝ) {x y : ℝ³}
    (h : ‖x‖ = ‖y‖) : spatialCutoff R x = spatialCutoff R y := by
  apply unitSpatialCutoff_radial
  simp only [norm_smul, h]

theorem spatialMollifier_radial (ε : ℝ) {x y : ℝ³}
    (h : ‖x‖ = ‖y‖) : spatialMollifier ε x = spatialMollifier ε y := by
  unfold spatialMollifier
  rw [unitRadialMollifier_radial (show ‖ε⁻¹ • x‖ = ‖ε⁻¹ • y‖ by simp only [norm_smul, h])]

end StrongCoupling.Analysis.Sobolev

open MeasureTheory
namespace StrongCoupling.Analysis.Sobolev

/-- The cutoff at positive spatial scale `R`. -/
def compactScaledCutoff (R : ℝ) (hR : 0 < R) : Test :=
  Test.ofRealFunction (spatialCutoff R)
    (spatialCutoff_contDiff R) (spatialCutoff_hasCompactSupport hR)

/-- The unit-mass mollifier at positive spatial scale `ε`. -/
def compactScaledMollifier (ε : ℝ) (hε : 0 < ε) : Test :=
  Test.ofRealFunction (spatialMollifier ε)
    (spatialMollifier_contDiff ε) (spatialMollifier_hasCompactSupport hε)

@[simp] theorem compactScaledCutoff_apply (R : ℝ) (hR : 0 < R)
    (x : ℝ³) :
    (compactScaledCutoff R hR).val x = (spatialCutoff R x : ℂ) := rfl

@[simp] theorem compactScaledMollifier_apply (ε : ℝ) (hε : 0 < ε)
    (x : ℝ³) :
    (compactScaledMollifier ε hε).val x = (spatialMollifier ε x : ℂ) := rfl

theorem compactScaledMollifier_integral (ε : ℝ) (hε : 0 < ε) :
    (∫ x, (compactScaledMollifier ε hε).val x ∂volume) = 1 := by
  change (∫ x, (spatialMollifier ε x : ℂ) ∂volume) = 1
  rw [integral_complex_ofReal, spatialMollifier_integral hε]
  rfl

end StrongCoupling.Analysis.Sobolev

open scoped ContDiff
namespace StrongCoupling.Analysis.Sobolev

lemma coordinateWordDerivative_spatialCutoff (w : List (Fin 3)) (R : ℝ) (hR : 0 < R)
    (x : ℝ³) :
    coordinateWordDerivative w (fun y => (spatialCutoff R y : ℂ)) x =
      (iteratedFDeriv ℝ w.length (spatialCutoff R) x
        (fun i => axis (w.get i)) : ℂ) := by
  change coordinateWordDerivative w (compactScaledCutoff R hR).val x = _
  rw [← Test.coordinateWordDerivative_coe,
    Test.coordinateWordDerivative_eq_iterated,
    Test.iteratedCoordinateDerivative_apply]
  change iteratedFDeriv ℝ w.length (Complex.ofRealCLM ∘ spatialCutoff R) x
    (fun i => axis (w.get i)) = _
  rw [Complex.ofRealCLM.iteratedFDeriv_comp_left
    ((spatialCutoff_contDiff R).contDiffAt (x := x)) (by simp)]
  rfl

/-- One bound per derivative order works for every coordinate word of that order
and every positive cutoff radius. -/
theorem spatialCutoff_complex_word_bound (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R > 0, ∀ w : List (Fin 3), w.length = n →
      ∀ x : ℝ³,
      ‖coordinateWordDerivative w (fun y => (spatialCutoff R y : ℂ)) x‖ ≤
        C * (R⁻¹) ^ n := by
  obtain ⟨C, hC, hb⟩ := spatialCutoff_coordinate_bound n
  refine ⟨C, hC, ?_⟩
  intro R hR w hw x
  subst n
  rw [coordinateWordDerivative_spatialCutoff w R hR x, Complex.norm_real]
  exact hb R hR x w.get

end StrongCoupling.Analysis.Sobolev
