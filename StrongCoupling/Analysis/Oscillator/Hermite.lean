module

public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import StrongCoupling.Analysis.Oscillator.Gaussian

/-!
# The normalized Hermite sequence and its orthonormality
-/

@[expose] public section

set_option autoImplicit false

namespace StrongCoupling.Oscillator
open SchwartzMap

noncomputable section

/-- The normalized Gaussian and its iterated creation ladder. -/
def hermiteFunction : ℕ → SchwartzMap ℝ ℝ
  | 0 => (Real.pi ^ (-(1 : ℝ) / 4)) • gaussian
  | n + 1 => (Real.sqrt (n + 1 : ℝ))⁻¹ • schwartzRaising (hermiteFunction n)

@[simp] theorem hermiteFunction_zero :
    hermiteFunction 0 = (Real.pi ^ (-(1 : ℝ) / 4)) • gaussian := rfl

@[simp] theorem schwartzLowering_hermiteFunction_zero :
    schwartzLowering (hermiteFunction 0) = 0 := by
  simp only [hermiteFunction_zero, map_smul, schwartzLowering_gaussian, smul_zero]

/-- The raising coefficient from level n to level n + 1 is √(n + 1). -/
theorem schwartzRaising_hermiteFunction (n : ℕ) :
    schwartzRaising (hermiteFunction n) =
      Real.sqrt (n + 1 : ℝ) • hermiteFunction (n + 1) := by
  rw [hermiteFunction, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]

/-- Lowering a positive level multiplies the preceding Hermite function by √(n + 1). -/
theorem schwartzLowering_hermiteFunction_succ (n : ℕ) :
    schwartzLowering (hermiteFunction (n + 1)) =
      Real.sqrt (n + 1 : ℝ) • hermiteFunction n := by
  induction n with
  | zero =>
    have h := ladder_commutator (hermiteFunction 0)
    rw [schwartzLowering_hermiteFunction_zero, map_zero, sub_zero] at h
    simp only [hermiteFunction, Nat.cast_zero, zero_add, Real.sqrt_one, inv_one,
      one_smul] at ⊢
    exact h
  | succ n ih =>
    have hc := ladder_commutator (hermiteFunction (n + 1))
    rw [ih, map_smul, schwartzRaising_hermiteFunction n, smul_smul,
      ← pow_two, Real.sq_sqrt (by positivity)] at hc
    have hd : schwartzLowering (schwartzRaising (hermiteFunction (n + 1))) =
        (n + 2 : ℝ) • hermiteFunction (n + 1) := by
      have he := sub_eq_iff_eq_add.mp hc
      rw [he]
      ext x
      simp only [add_apply, smul_apply, smul_eq_mul]
      ring
    rw [hermiteFunction, map_smul, hd, smul_smul]
    have hs : Real.sqrt (n + 2 : ℝ) ^ 2 = n + 2 := Real.sq_sqrt (by positivity)
    have hn : Real.sqrt (n + 2 : ℝ) ≠ 0 := by positivity
    congr 1
    push_cast
    rw [show (n : ℝ) + 1 + 1 = n + 2 by ring]
    apply (inv_mul_eq_iff_eq_mul₀ hn).mpr
    nlinarith [hs]

/-- The real L² pairing on the oscillator's Schwartz core. -/
def integralPairing : SchwartzMap ℝ ℝ →ₗ[ℝ] SchwartzMap ℝ ℝ →ₗ[ℝ] ℝ :=
  ((ContinuousLinearMap.coeLM ℝ).comp
    (pairing (ContinuousLinearMap.mul ℝ ℝ))).compr₂
    (integralCLM ℝ MeasureTheory.volume).toLinearMap

@[simp] theorem integralPairing_apply (f g : SchwartzMap ℝ ℝ) :
    integralPairing f g = ∫ x : ℝ, f x * g x := rfl

theorem integralPairing_comm (f g : SchwartzMap ℝ ℝ) :
    integralPairing f g = integralPairing g f := by
  simp only [integralPairing_apply, mul_comm]

theorem integralPairing_position (f g : SchwartzMap ℝ ℝ) :
    integralPairing (schwartzPosition f) g =
      integralPairing f (schwartzPosition g) := by
  simp only [integralPairing_apply, schwartzPosition_apply]
  congr 1
  funext x
  ring

theorem integralPairing_deriv (f g : SchwartzMap ℝ ℝ) :
    integralPairing f (derivCLM ℝ ℝ g) =
      -integralPairing (derivCLM ℝ ℝ f) g :=
  integral_mul_deriv_eq_neg_deriv_mul f g

/-- Integration by parts makes the two ladders adjoint on the Schwartz core. -/
theorem integralPairing_lowering (f g : SchwartzMap ℝ ℝ) :
    integralPairing (schwartzLowering f) g =
      integralPairing f (schwartzRaising g) := by
  change integralPairing ((Real.sqrt 2)⁻¹ •
    (schwartzPosition f + derivCLM ℝ ℝ f)) g =
    integralPairing f ((Real.sqrt 2)⁻¹ •
      (schwartzPosition g - derivCLM ℝ ℝ g))
  simp only [map_smul, map_add, map_sub, LinearMap.smul_apply,
    LinearMap.add_apply, smul_eq_mul]
  rw [integralPairing_position, integralPairing_deriv]
  ring

theorem integralPairing_raising (f g : SchwartzMap ℝ ℝ) :
    integralPairing (schwartzRaising f) g =
      integralPairing f (schwartzLowering g) := by
  rw [integralPairing_comm, ← integralPairing_lowering, integralPairing_comm]

theorem integralPairing_gaussian :
    integralPairing gaussian gaussian = Real.sqrt Real.pi := by
  rw [integralPairing_apply]
  have hf : (fun x : ℝ => gaussian x * gaussian x) =
      (fun x : ℝ => Real.exp (-1 * x ^ 2)) := by
    funext x
    simp only [gaussian_apply, ← Real.exp_add]
    congr 1
    ring
  rw [hf, integral_gaussian]
  simp

/-- The ground state has unit L² norm. -/
theorem integralPairing_hermiteFunction_zero :
    integralPairing (hermiteFunction 0) (hermiteFunction 0) = 1 := by
  simp only [hermiteFunction_zero, map_smul, LinearMap.smul_apply, smul_eq_mul,
    integralPairing_gaussian]
  rw [← mul_assoc, ← pow_two, ← Real.rpow_natCast _ 2,
    ← Real.rpow_mul Real.pi_pos.le, Real.sqrt_eq_rpow, ← Real.rpow_add Real.pi_pos]
  norm_num

/-- The Hermite function at level n has number eigenvalue n. -/
theorem schwartzNumber_hermiteFunction (n : ℕ) :
    schwartzRaising (schwartzLowering (hermiteFunction n)) =
      (n : ℝ) • hermiteFunction n := by
  cases n with
  | zero => simp only [schwartzLowering_hermiteFunction_zero, map_zero,
      Nat.cast_zero, zero_smul]
  | succ n =>
    rw [schwartzLowering_hermiteFunction_succ, map_smul,
      schwartzRaising_hermiteFunction n, smul_smul, ← pow_two,
      Real.sq_sqrt (by positivity), Nat.cast_add, Nat.cast_one]

/-- Symmetry of the number operator, obtained from the two core adjoint identities. -/
theorem integralPairing_number (f g : SchwartzMap ℝ ℝ) :
    integralPairing (schwartzRaising (schwartzLowering f)) g =
      integralPairing f (schwartzRaising (schwartzLowering g)) := by
  rw [integralPairing_raising, integralPairing_lowering]

/-- Eigenfunctions at distinct levels are orthogonal. -/
theorem integralPairing_hermiteFunction_ne {n m : ℕ} (hnm : n ≠ m) :
    integralPairing (hermiteFunction n) (hermiteFunction m) = 0 := by
  have h := integralPairing_number (hermiteFunction n) (hermiteFunction m)
  rw [schwartzNumber_hermiteFunction, schwartzNumber_hermiteFunction] at h
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at h
  have hnm' : (n : ℝ) ≠ (m : ℝ) := by exact_mod_cast hnm
  have hz : ((n : ℝ) - m) * integralPairing (hermiteFunction n) (hermiteFunction m) = 0 := by
    linarith
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hnm')

/-- The ladder recursion preserves unit norm. -/
theorem integralPairing_hermiteFunction_self (n : ℕ) :
    integralPairing (hermiteFunction n) (hermiteFunction n) = 1 := by
  induction n with
  | zero => exact integralPairing_hermiteFunction_zero
  | succ n ih =>
    have h := integralPairing_raising (hermiteFunction n)
      (schwartzRaising (hermiteFunction n))
    rw [schwartzRaising_hermiteFunction n] at h
    simp only [map_smul, schwartzLowering_hermiteFunction_succ,
      LinearMap.smul_apply, smul_eq_mul, ih, mul_one] at h
    have hs : Real.sqrt (n + 1 : ℝ) ^ 2 = n + 1 := Real.sq_sqrt (by positivity)
    have hn : (n + 1 : ℝ) ≠ 0 := by positivity
    have he : (n + 1 : ℝ) *
        integralPairing (hermiteFunction (n + 1)) (hermiteFunction (n + 1)) = n + 1 := by
      nlinarith [h]
    exact (mul_left_cancel₀ hn) (he.trans (mul_one _).symm)

/-- The real Hermite functions embedded in complex Schwartz space. -/
def complexHermiteFunction (n : ℕ) : SchwartzMap ℝ ℂ :=
  postcompCLM Complex.ofRealCLM (hermiteFunction n)

@[simp] theorem complexHermiteFunction_apply (n : ℕ) (x : ℝ) :
    complexHermiteFunction n x = (hermiteFunction n x : ℂ) := rfl

/-- The Hermite functions as vectors in complex L². -/
def hermiteL2 (n : ℕ) : MeasureTheory.Lp ℂ 2 (MeasureTheory.volume : MeasureTheory.Measure ℝ) :=
  (complexHermiteFunction n).toLp 2

theorem inner_hermiteL2 (n m : ℕ) :
    inner ℂ (hermiteL2 n) (hermiteL2 m) =
      (integralPairing (hermiteFunction n) (hermiteFunction m) : ℂ) := by
  rw [hermiteL2, hermiteL2]
  rw [inner_toL2_toL2_eq (complexHermiteFunction n) (complexHermiteFunction m)
    MeasureTheory.volume]
  simp only [complexHermiteFunction_apply, RCLike.inner_apply', Complex.conj_ofReal,
    ← Complex.ofReal_mul, integralPairing_apply]
  exact integral_complex_ofReal

/-- The Hermite functions form an orthonormal family. -/
theorem orthonormal_hermiteL2 : Orthonormal ℂ hermiteL2 := by
  rw [orthonormal_iff_ite]
  intro n m
  rw [inner_hermiteL2]
  split_ifs with h
  · subst m
    rw [integralPairing_hermiteFunction_self, Complex.ofReal_one]
  · rw [integralPairing_hermiteFunction_ne h, Complex.ofReal_zero]

end
end StrongCoupling.Oscillator
