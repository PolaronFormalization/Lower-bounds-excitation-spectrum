module

public import StrongCoupling.Localization.Cutoff
public import StrongCoupling.Analysis.MinMax.Injectivity

/-!
# Number localization on low-energy trial spaces

The cutoff preserves dimension on any subspace whose unit sphere lies
in a fixed energy window. If a lower bound of order α⁻² at the reference
energy is available, the discarded mass is itself of order α⁻².
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Froehlich.Fiber StrongCoupling.Hamiltonian

namespace StrongCoupling.Localization

private theorem injective_on_submodule {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T : E →ₗ[ℂ] E) (S : Submodule ℂ E)
    (h : ∀ u : S, ‖u‖ = 1 → 1 / 2 ≤ ‖T u.val‖ ^ 2) :
    Function.Injective (T.comp S.subtype) :=
  MinMax.injective_of_unit_sq_norm_lower_bound (T.comp S.subtype)
    (by norm_num : (0 : ℝ) < 1 / 2) h

/-- Every trial subspace in the given window admits the same injective
number cutoff. No bound on the dimension of the subspace is needed. -/
theorem exists_injective_number_cutoff (B : ℝ) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (P : Fock.Momentum) (α : ℝ), 1 ≤ α →
      ∀ S : Submodule ℂ (energyDomain P),
      (∀ u : S, ‖u‖ = 1 → (momentumDomainForm α P).diagonal u.val ≤ B) →
      Function.Injective ((numberInner P C₀ α).comp S.subtype) := by
  obtain ⟨C₀, _, hC₀, _, h⟩ := uniform_number_cutoff B
  refine ⟨C₀, hC₀, ?_⟩
  intro P α hα S hS
  refine injective_on_submodule (numberInner P C₀ α) S ?_
  intro u hu
  exact (h P α hα u.val hu (hS u hu)).1

/-- In a shrinking window at a reference energy E, an order α⁻² lower
bound suffices to estimate the mass discarded in number localization.
The inner energy still only increases by order α⁻⁴. -/
theorem number_cutoff_of_lower_bound (P : Fock.Momentum) (E D : ℝ) (hD : 0 < D)
    (hlower : ∃ Cg : ℝ, 0 < Cg ∧ ∀ α : ℝ, 1 ≤ α → ∀ u : energyDomain P,
      (E - Cg * α⁻¹ ^ 2) * ‖u‖ ^ 2 ≤ (momentumDomainForm α P).diagonal u) :
    ∃ C₀ C A : ℝ, 0 < C₀ ∧ 0 < C ∧ 1 ≤ A ∧ ∀ α : ℝ, A ≤ α →
      ∀ u : energyDomain P, ‖u‖ = 1 → (momentumDomainForm α P).diagonal u ≤ E + D * α⁻¹ ^ 2 →
      ‖numberOuter P C₀ α u‖ ^ 2 ≤ C * α⁻¹ ^ 2 ∧
      1 / 2 ≤ ‖numberInner P C₀ α u‖ ^ 2 ∧
      (momentumDomainForm α P).diagonal (numberInner P C₀ α u) /
          ‖numberInner P C₀ α u‖ ^ 2 ≤ (momentumDomainForm α P).diagonal u + C * α⁻¹ ^ 4 ∧
      Fock.cutoff ⌊2 * C₀ * α ^ 2⌋₊ (numberInner P C₀ α u).val =
        (numberInner P C₀ α u).val := by
  obtain ⟨Cg, hCg, hglobal⟩ := hlower
  obtain ⟨C₀, hC₀, hgap⟩ := exists_number_exterior_gap E
  obtain ⟨Ci, hCi, hims⟩ := number_ims C₀ hC₀ (E + D)
  obtain ⟨C, A, hC, hA, hrates⟩ := gap_localization_rates Cg Ci D 1 hCg hCi hD zero_lt_one
  refine ⟨C₀, C, A, hC₀, hC, hA, ?_⟩
  intro α hlarge u hu he
  have hα := hA.trans hlarge
  have hpos := zero_lt_one.trans_le hα
  let v := numberInner P C₀ α u
  let w := numberOuter P C₀ α u
  have hpart : ‖v‖ ^ 2 + ‖w‖ ^ 2 = 1 := by
    simpa only [hu, one_pow] using number_partition_norm P C₀ α u
  have hx : ‖v‖ ^ 2 = 1 - ‖w‖ ^ 2 := by linarith only [hpart]
  have hX := hglobal α hα v
  rw [hx] at hX
  have hY := hgap P α hα w (fun n hn => numberOuter_support P C₀ α hC₀ hpos u n hn.le)
  have hi : α⁻¹ ^ 2 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hα)
  have hB := he.trans (add_le_add le_rfl (mul_le_of_le_one_right hD.le hi))
  have hupper := (abs_le.mp (hims P α hα u hu hB)).2
  have hloc : (momentumDomainForm α P).diagonal v + (momentumDomainForm α P).diagonal w ≤
      (momentumDomainForm α P).diagonal u + Ci * α⁻¹ ^ 4 := by
    exact (sub_le_iff_le_add'.mp hupper)
  obtain ⟨hm, hv, hq⟩ := hrates α hlarge E _ _ _ _ (sq_nonneg _) hX hY he hloc
  rw [← hx] at hv hq
  exact ⟨hm, hv, hq, cutoff_numberInner P C₀ α hC₀ hpos u⟩

end StrongCoupling.Localization
