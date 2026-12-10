module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic.Linarith

/-!
# Localization with a gap above the energy window
-/

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace StrongCoupling.Localization

/-- The exterior mass bound, allowing a defect in the global lower bound.
Only positivity of the exterior gap is needed for this part. -/
theorem exterior_mass_le_of_localization
    {E a d g ε β q qX qY : ℝ}
    (ha : 0 ≤ a) (hg : 0 < g)
    (hX : (E - a) * (1 - β) ≤ qX)
    (hY : (E + g) * β ≤ qY)
    (hq : q ≤ E + d) (hloc : qX + qY ≤ q + ε) :
    β ≤ (a + d + ε) / (a + g) := by
  apply (le_div_iff₀ (show 0 < a + g by linarith)).2
  nlinarith

/-- The normalized retained energy when the exterior energy is above the
energy of the original vector. -/
theorem retained_energy_le_of_localization
    {E g ε β q qX qY : ℝ}
    (hβ : 0 ≤ β) (hβlt : β < 1)
    (hq : q ≤ E + g) (hY : (E + g) * β ≤ qY)
    (hloc : qX + qY ≤ q + ε) :
    qX / (1 - β) ≤ q + ε / (1 - β) := by
  have hden : 0 < 1 - β := sub_pos.mpr hβlt
  apply (div_le_iff₀ hden).2
  have hcancel : ε / (1 - β) * (1 - β) = ε :=
    div_mul_cancel₀ ε (ne_of_gt hden)
  nlinarith [mul_nonneg (sub_nonneg.mpr hq) hβ]

/-- The exact-bottom exterior mass estimate needs no comparison of the
energy excess `d` with the gap `g`. -/
theorem exterior_mass_le_of_exact_bottom
    {E d g ε β q qX qY : ℝ}
    (hg : 0 < g) (hX : E * (1 - β) ≤ qX)
    (hY : (E + g) * β ≤ qY)
    (hq : q ≤ E + d) (hloc : qX + qY ≤ q + ε) :
    β ≤ (d + ε) / g := by
  apply (le_div_iff₀ hg).2
  nlinarith

/-- Without an exterior gap, normalizing the retained vector costs an
additional `d * β / (1 - β)`. -/
theorem retained_energy_le_of_bottom_localization
    {E d ε β q qX qY : ℝ}
    (hβ : 0 ≤ β) (hβlt : β < 1)
    (hq : q ≤ E + d) (hY : E * β ≤ qY)
    (hloc : qX + qY ≤ q + ε) :
    qX / (1 - β) ≤ q + (d * β + ε) / (1 - β) := by
  have hden : 0 < 1 - β := sub_pos.mpr hβlt
  apply (div_le_iff₀ hden).2
  have hcancel : (d * β + ε) / (1 - β) * (1 - β) = d * β + ε :=
    div_mul_cancel₀ (d * β + ε) (ne_of_gt hden)
  nlinarith [mul_nonneg (sub_nonneg.mpr hq) hβ]

/-- Mass and energy bounds for a low-energy state under an exterior gap. -/
theorem gap_localization_rates (Cg Ci D g : ℝ)
    (hCg : 0 < Cg) (hCi : 0 < Ci) (hD : 0 < D) (hg : 0 < g) :
    ∃ C A : ℝ, 0 < C ∧ 1 ≤ A ∧ ∀ α : ℝ, A ≤ α →
      ∀ E β q qX qY : ℝ, 0 ≤ β →
      (E-Cg*α⁻¹^2)*(1-β) ≤ qX → (E+g)*β ≤ qY →
      q ≤ E+D*α⁻¹^2 → qX+qY ≤ q+Ci*α⁻¹^4 →
      β ≤ C*α⁻¹^2 ∧ 1/2 ≤ 1-β ∧ qX/(1-β) ≤ q+C*α⁻¹^4 := by
  let Cb := (Cg+D+Ci)/g
  let C := Cb+2*Ci
  have hCb : 0 < Cb := div_pos (by positivity) hg
  have hC : 0 < C := by dsimp only [C]; positivity
  have hinv : Tendsto (fun α : ℝ => α⁻¹^2) atTop (𝓝 0) := by
    have hi : Tendsto (fun α : ℝ => α⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    simpa only [zero_pow (by decide : (2:ℕ) ≠ 0)] using hi.pow 2
  have hb : ∀ᶠ α : ℝ in atTop, Cb*α⁻¹^2 < 1/2 := by
    have ht := (tendsto_const_nhds (x := Cb)).mul hinv
    have hz : Tendsto (fun α : ℝ => Cb*α⁻¹^2) atTop (𝓝 0) := by simpa using ht
    exact hz.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))
  have hd : ∀ᶠ α : ℝ in atTop, D*α⁻¹^2 < g := by
    have hz : Tendsto (fun α : ℝ => D*α⁻¹^2) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := D)).mul hinv
    exact hz.eventually (gt_mem_nhds hg)
  obtain ⟨A,hA⟩ := eventually_atTop.mp (hb.and hd)
  refine ⟨C,max 1 A,hC,le_max_left _ _,?_⟩
  intro α hlarge E β q qX qY hβ hX hY hq hloc
  have hα : 1 ≤ α := (le_max_left _ _).trans hlarge
  have hsmall := hA α ((le_max_right _ _).trans hlarge)
  have ht0 : 0 ≤ α⁻¹ := inv_nonneg.mpr (zero_le_one.trans hα)
  have ht1 : α⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hα
  have ht2 : α⁻¹^2 ≤ 1 := by nlinarith only [ht0,ht1]
  have ht4 : α⁻¹^4 ≤ α⁻¹^2 := by nlinarith only [sq_nonneg (α⁻¹^2),ht2,sq_nonneg α⁻¹]
  have hden : 0 < Cg*α⁻¹^2+g := add_pos_of_nonneg_of_pos (mul_nonneg hCg.le (sq_nonneg _)) hg
  have hm := exterior_mass_le_of_localization
    (mul_nonneg hCg.le (sq_nonneg α⁻¹)) hg hX hY hq hloc
  have hm' := (le_div_iff₀ hden).mp hm
  have hnonneg := mul_nonneg hβ (mul_nonneg hCg.le (sq_nonneg α⁻¹))
  have herr := mul_le_mul_of_nonneg_left ht4 hCi.le
  have hmass : β ≤ Cb*α⁻¹^2 := by
    have htmp : β ≤ ((Cg+D+Ci)*α⁻¹^2)/g := by
      apply (le_div_iff₀ hg).mpr
      nlinarith only [hm',hnonneg,herr]
    simpa only [Cb,div_mul_eq_mul_div] using htmp
  have hhalf : 1/2 ≤ 1-β := by linarith only [hmass,hsmall.1]
  have hβlt : β < 1 := by linarith only [hhalf]
  have hqg : q ≤ E+g := by linarith only [hq,hsmall.2]
  have hret := retained_energy_le_of_localization hβ hβlt hqg hY hloc
  have herror : Ci*α⁻¹^4/(1-β) ≤ 2*Ci*α⁻¹^4 := by
    apply (div_le_iff₀ (by linarith only [hhalf] : 0 < 1-β)).mpr
    have hp := mul_le_mul_of_nonneg_left hhalf (mul_nonneg (by positivity : 0 ≤ 2*Ci) (by positivity : 0 ≤ α⁻¹^4))
    nlinarith only [hp]
  have hCbC : Cb ≤ C := by dsimp only [C]; linarith only [hCi]
  have hCiC : 2*Ci ≤ C := by dsimp only [C]; linarith only [hCb]
  refine ⟨hmass.trans (mul_le_mul_of_nonneg_right hCbC (sq_nonneg _)),hhalf,?_⟩
  exact hret.trans (add_le_add le_rfl (herror.trans
    (mul_le_mul_of_nonneg_right hCiC (by positivity))))

end StrongCoupling.Localization
