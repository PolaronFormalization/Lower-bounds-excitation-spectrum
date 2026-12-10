module

public import StrongCoupling.Localization.Exterior
public import StrongCoupling.Localization.Gap

/-!
# Retaining low-energy trial vectors in a hard number window

The cutoff radius can be chosen from any fixed upper bound on the input
energy. The number bound then guarantees that at least half the mass
survives. Because the discarded part costs at least the input energy per
unit mass, normalization costs only twice the IMS error. The constants
can be chosen before fixing either the trial dimension or the momentum.
-/

@[expose] public section

noncomputable section

open Froehlich.Fiber StrongCoupling.Hamiltonian

namespace StrongCoupling.Localization

/-- A single smooth profile and a common error bound for every fiber and
every normalized vector of energy at most B. -/
theorem uniform_number_cutoff (B : ℝ) :
    ∃ C₀ C : ℝ, 0 < C₀ ∧ 0 < C ∧ ∀ (P : Fock.Momentum) (α : ℝ), 1 ≤ α →
      ∀ u : energyDomain P, ‖u‖ = 1 → (momentumDomainForm α P).diagonal u ≤ B →
      1 / 2 ≤ ‖numberInner P C₀ α u‖ ^ 2 ∧
      (momentumDomainForm α P).diagonal (numberInner P C₀ α u) /
          ‖numberInner P C₀ α u‖ ^ 2 ≤ (momentumDomainForm α P).diagonal u + C * α⁻¹ ^ 4 ∧
      (∀ n : ℕ, 2 * C₀ * α ^ 2 < (n : ℝ) → (numberInner P C₀ α u).val n = 0) := by
  let C₀ := 4 * (|B| + relativeConstant + 1)
  have hR := relativeConstant_nonneg
  have hC₀ : 0 < C₀ := by dsimp only [C₀]; positivity
  obtain ⟨Ci,hCi,hims⟩ := number_ims C₀ hC₀ B
  refine ⟨C₀,2 * Ci,hC₀,by positivity,?_⟩
  intro P α hα u hu he
  have hpos := zero_lt_one.trans_le hα
  let x := numberInner P C₀ α u
  let y := numberOuter P C₀ α u
  have hpart : ‖x‖ ^ 2 + ‖y‖ ^ 2 = 1 := by
    simpa only [hu, one_pow] using number_partition_norm P C₀ α u
  have hy : ‖y‖ ^ 2 ≤ 1 / 2 := by
    apply (mul_le_mul_iff_right₀ hC₀).mp
    apply (numberOuter_mass P hα hC₀ u).trans
    rw [hu, one_pow, mul_one]
    dsimp only [C₀]
    linarith only [he, le_abs_self B]
  have hx : 1 / 2 ≤ ‖x‖ ^ 2 := by linarith only [hpart,hy]
  have hout : (momentumDomainForm α P).diagonal u * ‖y‖ ^ 2 ≤
      (momentumDomainForm α P).diagonal y := by
    apply le_trans _ (exterior_bound P hα C₀ y
      (fun n hn => numberOuter_support P C₀ α hC₀ hpos u n hn.le))
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    dsimp only [C₀]
    linarith only [he, le_abs_self B, abs_nonneg B, hR]
  refine ⟨hx, ?_, fun n hn => numberInner_support P C₀ α hC₀ hpos u n hn.le⟩
  have hi : (momentumDomainForm α P).diagonal x +
      (momentumDomainForm α P).diagonal y - (momentumDomainForm α P).diagonal u ≤ Ci * α⁻¹ ^ 4 :=
    (abs_le.mp (hims P α hα u hu he)).2
  change (momentumDomainForm α P).diagonal x / ‖x‖ ^ 2 ≤ _
  apply (div_le_iff₀ (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) hx)).mpr
  have hcost := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 2 * Ci * α⁻¹ ^ 4)
  linarith only [hi,hout,hcost,congrArg ((momentumDomainForm α P).diagonal u * ·) hpart]

/-- The number localization on a fixed physical form domain. -/
theorem number_cutoff (P : Fock.Momentum) (B : ℝ) :
    ∃ C₀ C : ℝ, 0 < C₀ ∧ 0 < C ∧ ∀ α : ℝ, 1 ≤ α →
      ∀ u : energyDomain P, ‖u‖ = 1 → (momentumDomainForm α P).diagonal u ≤ B →
      1 / 2 ≤ ‖numberInner P C₀ α u‖ ^ 2 ∧
      (momentumDomainForm α P).diagonal (numberInner P C₀ α u) /
          ‖numberInner P C₀ α u‖ ^ 2 ≤ (momentumDomainForm α P).diagonal u + C * α⁻¹ ^ 4 ∧
      (∀ n : ℕ, 2 * C₀ * α ^ 2 < (n : ℝ) → (numberInner P C₀ α u).val n = 0) := by
  obtain ⟨C₀,C,hC₀,hC,h⟩ := uniform_number_cutoff B
  exact ⟨C₀,C,hC₀,hC,h P⟩

end StrongCoupling.Localization
