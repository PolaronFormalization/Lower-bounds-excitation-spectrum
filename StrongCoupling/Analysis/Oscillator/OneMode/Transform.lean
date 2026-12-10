module

public import Mathlib.Tactic.Module
public import StrongCoupling.Analysis.Oscillator.OneMode.Canonical

/-!
# One-mode Bogoliubov transformation

The convention Dₜ f(x) = √t f(tx) gives the factors t on the derivative
and t⁻¹ on position. Their half-sum and half-difference are the coefficients
of the annihilation and creation operators in Dₜ⁻¹ a Dₜ.
-/

@[expose] public section

set_option autoImplicit false

namespace StrongCoupling.Oscillator

/-- Squeezing mixes annihilation with creation on the full oscillator graph. -/
theorem loweringState_spatialGraphDilation (t : ℝ) (ht : 0 < t) (u : graph) :
    loweringState (spatialGraphDilation t ht u) =
      (((t⁻¹ + t) / 2 : ℝ) : ℂ) • spatialDilation t ht (loweringState u) +
      (((t⁻¹ - t) / 2 : ℝ) : ℂ) • spatialDilation t ht (raisingState u) := by
  simp only [loweringState, raisingState, spatialGraphDilation_position,
    spatialGraphDilation_derivative, map_smul, map_add, map_sub]
  push_cast
  module

/-- The conjugate ladder transformation on the same domain. -/
theorem raisingState_spatialGraphDilation (t : ℝ) (ht : 0 < t) (u : graph) :
    raisingState (spatialGraphDilation t ht u) =
      (((t⁻¹ - t) / 2 : ℝ) : ℂ) • spatialDilation t ht (loweringState u) +
      (((t⁻¹ + t) / 2 : ℝ) : ℂ) • spatialDilation t ht (raisingState u) := by
  simp only [loweringState, raisingState, spatialGraphDilation_position,
    spatialGraphDilation_derivative, map_smul, map_add, map_sub]
  push_cast
  module

/-- Intertwining identity for annihilation on the complete number form domain. -/
theorem oneModeAnnihilationCoordinates_dilation (κ : ℝ) (hκ : κ < 1) (c : oneModeNumberDomain) :
    let t := Real.sqrt (Real.sqrt (1 - κ))
    let D := oneModeDilationUnitary κ hκ
    oneModeAnnihilationCoordinates (oneModeDilationInput κ hκ c) =
      (((t⁻¹ + t) / 2 : ℝ) : ℂ) • D (oneModeAnnihilationCoordinates c) +
      (((t⁻¹ - t) / 2 : ℝ) : ℂ) • D (oneModeCreationCoordinates c) := by
  simp only [oneModeAnnihilationCoordinates, oneModeCreationCoordinates,
    oneModeCoordinateGraph_dilation, loweringState_spatialGraphDilation, map_add, map_smul,
    oneModeDilationUnitary, oneModeCoordinateUnitary, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.symm_symm]

/-- Intertwining identity for creation on the complete number form domain. -/
theorem oneModeCreationCoordinates_dilation (κ : ℝ) (hκ : κ < 1) (c : oneModeNumberDomain) :
    let t := Real.sqrt (Real.sqrt (1 - κ))
    let D := oneModeDilationUnitary κ hκ
    oneModeCreationCoordinates (oneModeDilationInput κ hκ c) =
      (((t⁻¹ - t) / 2 : ℝ) : ℂ) • D (oneModeAnnihilationCoordinates c) +
      (((t⁻¹ + t) / 2 : ℝ) : ℂ) • D (oneModeCreationCoordinates c) := by
  simp only [oneModeAnnihilationCoordinates, oneModeCreationCoordinates,
    oneModeCoordinateGraph_dilation, raisingState_spatialGraphDilation, map_add, map_smul,
    oneModeDilationUnitary, oneModeCoordinateUnitary, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.symm_symm]

/-- Annihilation lowers a single occupation, with zero output on the vacuum. -/
theorem oneModeAnnihilationCoordinates_single (n : ℕ) :
    oneModeAnnihilationCoordinates ⟨lp.single 2 n (1 : ℂ), oneModeNumberDomain_single n⟩ =
      (Real.sqrt (n : ℝ) : ℂ) • lp.single 2 (n - 1) (1 : ℂ) := by
  ext j
  rw [oneModeAnnihilationCoordinates_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  cases n with
  | zero => simp [lp.single_apply]
  | succ n =>
    by_cases hj : j = n
    · subst j
      simp
    · simp [lp.single_apply, hj]

/-- Creation raises a single occupation. -/
theorem oneModeCreationCoordinates_single (n : ℕ) :
    oneModeCreationCoordinates ⟨lp.single 2 n (1 : ℂ), oneModeNumberDomain_single n⟩ =
      (Real.sqrt (n + 1 : ℝ) : ℂ) • lp.single 2 (n + 1) (1 : ℂ) := by
  ext j
  rw [oneModeCreationCoordinates_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  cases j with
  | zero => simp [lp.single_apply]
  | succ j =>
    by_cases hj : j = n
    · subst j
      simp
    · simp [lp.single_apply, hj]

/-- Three-term recurrence for the matrix of the squeezing unitary.
At the vacuum the coefficient √n vanishes, so the formula also holds for n = 0. -/
theorem oneModeDilation_recurrence (κ : ℝ) (hκ : κ < 1) (n j : ℕ) :
    let t := Real.sqrt (Real.sqrt (1 - κ))
    let D := oneModeDilationUnitary κ hκ
    (Real.sqrt (j + 1 : ℝ) : ℂ) * D (lp.single 2 n (1 : ℂ)) (j + 1) =
      (((t⁻¹ + t) / 2 : ℝ) : ℂ) * (Real.sqrt (n : ℝ) : ℂ) * D (lp.single 2 (n - 1) (1 : ℂ)) j +
      (((t⁻¹ - t) / 2 : ℝ) : ℂ) * (Real.sqrt (n + 1 : ℝ) : ℂ) * D (lp.single 2 (n + 1) (1 : ℂ)) j := by
  have h := oneModeAnnihilationCoordinates_dilation κ hκ
    ⟨lp.single 2 n (1 : ℂ), oneModeNumberDomain_single n⟩
  dsimp only at h
  rw [oneModeAnnihilationCoordinates_single, oneModeCreationCoordinates_single, map_smul,
    map_smul, smul_smul, smul_smul] at h
  simpa only [oneModeAnnihilationCoordinates_apply, oneModeDilationInput, lp.coeFn_add,
    Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] using
    congrArg (fun f : OneModeCoordinates => f j) h

end StrongCoupling.Oscillator
