module

public import StrongCoupling.Analysis.Oscillator.Domain

/-!
# Lowering and raising on the maximal oscillator domain
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory
open scoped ENNReal
noncomputable section

namespace StrongCoupling.Oscillator
open SchwartzMap

private theorem position_sub_deriv_eq_raising (f : SchwartzMap ℝ ℝ) :
    schwartzPosition f - derivCLM ℝ ℝ f = Real.sqrt 2 • schwartzRaising f := by
  rw [schwartzRaising, smul_apply, smul_smul,
    mul_inv_cancel₀ (by positivity), one_smul]
  rfl

private theorem position_add_deriv_eq_lowering (f : SchwartzMap ℝ ℝ) :
    schwartzPosition f + derivCLM ℝ ℝ f = Real.sqrt 2 • schwartzLowering f := by
  rw [schwartzLowering, smul_apply, smul_smul,
    mul_inv_cancel₀ (by positivity), one_smul]
  rfl

theorem complexHermite_raising_difference (n : ℕ) :
    positionSchwartz (complexHermiteFunction n) -
      derivCLM ℂ ℂ (complexHermiteFunction n) =
      (Real.sqrt 2 * Real.sqrt (n + 1 : ℝ)) • complexHermiteFunction (n + 1) := by
  change positionSchwartz (postcompCLM Complex.ofRealCLM (hermiteFunction n)) -
    derivCLM ℂ ℂ (postcompCLM Complex.ofRealCLM (hermiteFunction n)) = _
  rw [position_postcomp_ofReal, derivCLM_postcomp_ofReal, ← map_sub,
    position_sub_deriv_eq_raising, schwartzRaising_hermiteFunction,
    map_smul, map_smul, smul_smul]
  rfl

theorem complexHermite_lowering_sum_succ (n : ℕ) :
    positionSchwartz (complexHermiteFunction (n + 1)) +
      derivCLM ℂ ℂ (complexHermiteFunction (n + 1)) =
      (Real.sqrt 2 * Real.sqrt (n + 1 : ℝ)) • complexHermiteFunction n := by
  change positionSchwartz (postcompCLM Complex.ofRealCLM (hermiteFunction (n + 1))) +
    derivCLM ℂ ℂ (postcompCLM Complex.ofRealCLM (hermiteFunction (n + 1))) = _
  rw [position_postcomp_ofReal, derivCLM_postcomp_ofReal, ← map_add,
    position_add_deriv_eq_lowering, schwartzLowering_hermiteFunction_succ,
    map_smul, map_smul, smul_smul]
  rfl

theorem complexHermite_lowering_sum_zero :
    positionSchwartz (complexHermiteFunction 0) +
      derivCLM ℂ ℂ (complexHermiteFunction 0) = 0 := by
  change positionSchwartz (postcompCLM Complex.ofRealCLM (hermiteFunction 0)) +
    derivCLM ℂ ℂ (postcompCLM Complex.ofRealCLM (hermiteFunction 0)) = _
  rw [position_postcomp_ofReal, derivCLM_postcomp_ofReal, ← map_add,
    position_add_deriv_eq_lowering, schwartzLowering_hermiteFunction_zero,
    smul_zero, map_zero]

end StrongCoupling.Oscillator

namespace StrongCoupling.Oscillator

/-- Annihilation via (x + ∂)/√2 on the oscillator graph. -/
def loweringState (u : graph) : State :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (u.val 2 + u.val 1)

/-- Creation via (x − ∂)/√2 on the oscillator graph. -/
def raisingState (u : graph) : State :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (u.val 2 - u.val 1)

theorem loweringState_test (φ : SchwartzMap ℝ ℂ) (u : graph) :
    inner ℂ (φ.toLp 2 volume) (loweringState u) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        inner ℂ ((positionSchwartz φ - SchwartzMap.derivCLM ℂ ℂ φ).toLp 2 volume) (u.val 0) := by
  have hu := (mem_graph u.val).mp u.property
  let T : SchwartzMap ℝ ℂ →L[ℂ] State := SchwartzMap.toLpCLM ℂ ℂ 2 volume
  have he : (positionSchwartz φ - SchwartzMap.derivCLM ℂ ℂ φ).toLp 2 volume =
      (positionSchwartz φ).toLp 2 volume - (SchwartzMap.derivCLM ℂ ℂ φ).toLp 2 volume :=
    T.map_sub _ _
  rw [loweringState, inner_smul_right, inner_add_right,
    position_test_pairing hu.2, hu.1.test_schwartz φ, he, inner_sub_left]
  ring

theorem raisingState_test (φ : SchwartzMap ℝ ℂ) (u : graph) :
    inner ℂ (φ.toLp 2 volume) (raisingState u) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        inner ℂ ((positionSchwartz φ + SchwartzMap.derivCLM ℂ ℂ φ).toLp 2 volume) (u.val 0) := by
  have hu := (mem_graph u.val).mp u.property
  let T : SchwartzMap ℝ ℂ →L[ℂ] State := SchwartzMap.toLpCLM ℂ ℂ 2 volume
  have he : (positionSchwartz φ + SchwartzMap.derivCLM ℂ ℂ φ).toLp 2 volume =
      (positionSchwartz φ).toLp 2 volume + (SchwartzMap.derivCLM ℂ ℂ φ).toLp 2 volume :=
    T.map_add _ _
  rw [raisingState, inner_smul_right, inner_sub_right,
    position_test_pairing hu.2, hu.1.test_schwartz φ, he, inner_add_left]
  ring

private theorem toLp_real_smul (r : ℝ) (φ : SchwartzMap ℝ ℂ) :
    (r • φ).toLp 2 volume = (r : ℂ) • φ.toLp 2 volume := by
  have he := (SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure ℝ)).map_smul r φ
  change (r • φ).toLp 2 volume = r • φ.toLp 2 volume at he
  rw [he, RCLike.real_smul_eq_coe_smul (K := ℂ)]
  rfl

/-- The n-th coefficient of the lowered state is √(n + 1) times coefficient n + 1. -/
theorem loweringState_coefficient (u : graph) (n : ℕ) :
    hermiteHilbertBasis.repr (loweringState u) n =
      ((Real.sqrt (n + 1 : ℝ) : ℝ) : ℂ) *
        hermiteHilbertBasis.repr (u.val 0) (n + 1) := by
  rw [hermiteHilbertBasis.repr_apply_apply,
    hermiteHilbertBasis_apply]
  conv_rhs => rw [hermiteHilbertBasis.repr_apply_apply,
    hermiteHilbertBasis_apply]
  change inner ℂ ((complexHermiteFunction n).toLp 2 volume) (loweringState u) = _
  rw [loweringState_test, complexHermite_raising_difference,
    toLp_real_smul, inner_smul_left, Complex.conj_ofReal]
  have hn : (((Real.sqrt 2 : ℝ) : ℂ)) ≠ 0 := by exact_mod_cast (show Real.sqrt 2 ≠ 0 by positivity)
  push_cast
  field_simp
  rfl

/-- The raising coefficient at the vacuum level is zero. -/
theorem raisingState_coefficient_zero (u : graph) :
    hermiteHilbertBasis.repr (raisingState u) 0 = 0 := by
  rw [hermiteHilbertBasis.repr_apply_apply,
    hermiteHilbertBasis_apply]
  change inner ℂ ((complexHermiteFunction 0).toLp 2 volume) (raisingState u) = _
  rw [raisingState_test, complexHermite_lowering_sum_zero]
  have hz : (0 : SchwartzMap ℝ ℂ).toLp 2 volume = (0 : State) :=
    (SchwartzMap.toLpCLM ℂ ℂ 2 volume).map_zero
  rw [hz, inner_zero_left, mul_zero]

/-- The coefficient at level n + 1 of the raised state is √(n + 1) times coefficient n. -/
theorem raisingState_coefficient_succ (u : graph) (n : ℕ) :
    hermiteHilbertBasis.repr (raisingState u) (n + 1) =
      ((Real.sqrt (n + 1 : ℝ) : ℝ) : ℂ) *
        hermiteHilbertBasis.repr (u.val 0) n := by
  rw [hermiteHilbertBasis.repr_apply_apply,
    hermiteHilbertBasis_apply]
  conv_rhs => rw [hermiteHilbertBasis.repr_apply_apply,
    hermiteHilbertBasis_apply]
  change inner ℂ ((complexHermiteFunction (n + 1)).toLp 2 volume) (raisingState u) = _
  rw [raisingState_test, complexHermite_lowering_sum_succ,
    toLp_real_smul, inner_smul_left, Complex.conj_ofReal]
  have hn : (((Real.sqrt 2 : ℝ) : ℂ)) ≠ 0 := by exact_mod_cast (show Real.sqrt 2 ≠ 0 by positivity)
  push_cast
  field_simp
  rfl

private theorem sqrt_mul_norm_sq (n : ℕ) (z : ℂ) :
    ‖((Real.sqrt (n + 1 : ℝ) : ℝ) : ℂ) * z‖ ^ 2 = (n + 1 : ℝ) * ‖z‖ ^ 2 := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (by positivity)]

/-- Parseval for the lowered state gives the number form. -/
theorem loweringState_number_hasSum (u : graph) :
    HasSum (fun n : ℕ => (n : ℝ) *
      ‖hermiteHilbertBasis.repr (u.val 0) n‖ ^ 2)
      (‖loweringState u‖ ^ 2) := by
  have h := lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    (hermiteHilbertBasis.repr (loweringState u))
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map,
    loweringState_coefficient, sqrt_mul_norm_sq] at h
  have hs : HasSum (fun n : ℕ => ((n + 1 : ℕ) : ℝ) *
      ‖hermiteHilbertBasis.repr (u.val 0) (n + 1)‖ ^ 2)
      (‖loweringState u‖ ^ 2) := by simpa only [Nat.cast_add, Nat.cast_one] using h
  have hh := hs.sum_range_add (f := fun n : ℕ => (n : ℝ) *
    ‖hermiteHilbertBasis.repr (u.val 0) n‖ ^ 2) (k := 1)
  simpa only [Finset.sum_range_one, Nat.cast_zero, zero_mul, zero_add] using hh

theorem loweringState_norm_sq (u : graph) :
    ‖loweringState u‖ ^ 2 = ∑' n : ℕ, (n : ℝ) *
      ‖hermiteHilbertBasis.repr (u.val 0) n‖ ^ 2 :=
  (loweringState_number_hasSum u).tsum_eq.symm

/-- The number form equals half the oscillator energy minus half the squared state norm. -/
theorem loweringState_norm_energy (u : graph) :
    ‖loweringState u‖ ^ 2 =
      (‖u.val 1‖ ^ 2 + ‖u.val 2‖ ^ 2 - ‖u.val 0‖ ^ 2) / 2 := by
  have hs := lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    (hermiteHilbertBasis.repr (u.val 0))
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map] at hs
  have hd : HasSum (fun n : ℕ => 2 * ((n : ℝ) *
      ‖hermiteHilbertBasis.repr (u.val 0) n‖ ^ 2))
      (‖u.val 1‖ ^ 2 + ‖u.val 2‖ ^ 2 - ‖u.val 0‖ ^ 2) := by
    convert (energy_hasSum u).sub hs using 1
    funext n
    ring
  have he := ((loweringState_number_hasSum u).mul_left 2).unique hd
  linarith

end StrongCoupling.Oscillator
