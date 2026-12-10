module

public import StrongCoupling.Localization.Number

/-!
# Number-exterior coercivity

Above C₀ α² particles the number term alone costs at least C₀ per unit
mass in the rescaled free form. The relative bound controls the remaining
interaction. This provides an exterior gap at any fixed reference energy.
-/

@[expose] public section

noncomputable section

open Froehlich.Fiber StrongCoupling.Hamiltonian

namespace StrongCoupling.Localization

theorem numberRoot_exterior (M : ℝ) (u : Fock.NumberRoot)
    (hs : ∀ n : ℕ, (n : ℝ) < M → u.val n = 0) :
    M * ‖u.val‖ ^ 2 ≤ ‖Fock.numberPower (1 / 2) u‖ ^ 2 := by
  rw [Fock.numberRoot_norm_sq, Fock.norm_sq_eq_tsum, ← tsum_mul_left]
  have hu : Summable (fun n => ‖u.val n‖ ^ 2) := (lp.memℓp_two_iff_sq _).mp u.val.property
  apply (hu.mul_left M).tsum_le_tsum _ ((Fock.numberRoot_domain_iff u.val).mp u.property)
  intro n
  by_cases hn : M ≤ (n : ℝ)
  · exact mul_le_mul_of_nonneg_right hn (sq_nonneg _)
  · simp [hs n (lt_of_not_ge hn)]

theorem scaled_number_exterior (P : Fock.Momentum) {α : ℝ} (hα : 0 < α) (C₀ : ℝ)
    (u : EnergySpace P) (hs : ∀ n : ℕ, (n : ℝ) < C₀ * α ^ 2 → energyEmbedding P u n = 0) :
    C₀ * ‖energyEmbedding P u‖ ^ 2 ≤ α⁻¹ ^ 2 * ‖numberAction P u‖ ^ 2 := by
  have h := numberRoot_exterior _ (numberInput P u) hs
  rw [numberInput_coe, numberInput_action] at h
  apply le_trans _ (mul_le_mul_of_nonneg_left h (sq_nonneg α⁻¹))
  apply le_of_eq
  rw [← mul_assoc, show α⁻¹ ^ 2 * (C₀ * α ^ 2) = C₀ by field_simp]

theorem exterior_bound (P : Fock.Momentum) {α : ℝ} (hα : 1 ≤ α) (C₀ : ℝ)
    (u : energyDomain P) (hs : ∀ n : ℕ, (n : ℝ) < C₀ * α ^ 2 → u.val n = 0) :
    (C₀ / 2 - relativeConstant) * ‖u‖ ^ 2 ≤ (momentumDomainForm α P).diagonal u := by
  obtain ⟨v,rfl⟩ := (coordinates P).surjective u
  rw [coordinates_norm, coordinates_diagonal]
  have h := (scaled_number_exterior P (zero_lt_one.trans_le hα) C₀ v hs).trans
    (numberEnergy_le hα P v)
  linarith only [h]

/-- A fixed number gap, uniformly in the total momentum. -/
theorem exists_number_exterior_gap (E : ℝ) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (P : Fock.Momentum) (α : ℝ), 1 ≤ α → ∀ u : energyDomain P,
      (∀ n : ℕ, (n : ℝ) < C₀ * α ^ 2 → u.val n = 0) →
      (E + 1) * ‖u‖ ^ 2 ≤ (momentumDomainForm α P).diagonal u := by
  have hR := relativeConstant_nonneg
  refine ⟨2 * (|E| + 1 + relativeConstant), by positivity, ?_⟩
  intro P α hα u hs
  apply le_trans _ (exterior_bound P hα _ u hs)
  exact mul_le_mul_of_nonneg_right (by linarith only [le_abs_self E]) (sq_nonneg _)

/-- A bound on the mass removed by the smooth cutoff in terms of the input
energy. This estimate does not require proximity to the global minimum. -/
theorem numberOuter_mass (P : Fock.Momentum) {α C₀ : ℝ} (hα : 1 ≤ α) (hC₀ : 0 < C₀)
    (u : energyDomain P) :
    C₀ * ‖numberOuter P C₀ α u‖ ^ 2 ≤
      2 * ((momentumDomainForm α P).diagonal u + relativeConstant * ‖u‖ ^ 2) := by
  have hpos := zero_lt_one.trans_le hα
  have hs (n : ℕ) (hn : (n : ℝ) < C₀ * α ^ 2) :=
    numberOuter_support P C₀ α hC₀ hpos u n hn.le
  obtain ⟨v,rfl⟩ := (coordinates P).surjective u
  rw [numberOuter, NumberWeight.onDomain_coordinates, coordinates_apply] at hs
  rw [numberOuter, NumberWeight.onDomain_coordinates, coordinates_norm,
    coordinates_norm, coordinates_diagonal]
  apply (scaled_number_exterior P hpos _ _ hs).trans
  apply le_trans _ (numberEnergy_le hα P v)
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [← (numberPartition C₀ α).number_norm_sq P v]
  exact le_add_of_nonneg_left (sq_nonneg _)

end StrongCoupling.Localization
