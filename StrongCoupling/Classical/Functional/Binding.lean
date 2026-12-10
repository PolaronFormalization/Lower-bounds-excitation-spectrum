module

public import StrongCoupling.Classical.Functional.Infimum
public import Mathlib.Analysis.Normed.Group.Bounded

/-!
# Cubic mass scaling and strict binding

Scaling in both directions gives the cubic mass law. Negativity at unit
mass implies strict binding. If the mass and energy split along a sequence,
a nonzero limiting state must carry all the mass.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory
open StrongCoupling.Analysis.Sobolev StrongCoupling.Analysis.Riesz
open Filter
open scoped Topology

namespace StrongCoupling.Pekar

theorem massEnergy_zero : massEnergy 0 = 0 := by
  have he : electronEnergy (0 : WeakSpace 1) = 0 := by
    have h := electronEnergy_real_smul (0 : ℝ) unitTrial
    simpa using h
  apply le_antisymm
  · exact (massEnergy_le (u := 0) (by simp)).trans_eq he
  · simpa using (massEnergy_lower_bound (m := 0) (by rfl))

theorem massEnergy_eq_cube_mul (m : ℝ) (hm : 0 < m) :
    massEnergy m = m ^ 3 * massEnergy 1 := by
  have hp : 0 < m ^ 3 := pow_pos hm _
  apply le_antisymm
  · have hdiv : massEnergy m / m ^ 3 ≤ massEnergy 1 := by
      apply le_massEnergy (by norm_num)
      intro u hu
      have hmass : ‖(rescaleMass m hm u).val (MultiIndex.zero 1)‖ ^ 2 = m := by
        rw [rescaleMass_mass, hu, mul_one]
      have h := massEnergy_le hmass
      rw [rescaleMass_energy] at h
      exact (div_le_iff₀ hp).mpr (by simpa only [mul_comm] using h)
    have h := (div_le_iff₀ hp).mp hdiv
    simpa only [mul_comm] using h
  · apply le_massEnergy hm.le
    intro u hu
    have hmass : ‖(rescaleMass m⁻¹ (inv_pos.mpr hm) u).val
        (MultiIndex.zero 1)‖ ^ 2 = 1 := by
      rw [rescaleMass_mass, hu, inv_mul_cancel₀ hm.ne']
    have h := massEnergy_le hmass
    rw [rescaleMass_energy] at h
    have h' := mul_le_mul_of_nonneg_left h hp.le
    have hc : m ^ 3 * ((m⁻¹) ^ 3 * electronEnergy u) = electronEnergy u := by
      field_simp [hm.ne']
    simpa only [hc] using h'

theorem massEnergy_strict_binding {m : ℝ} (hm : 0 < m) (hm1 : m < 1) :
    massEnergy 1 < massEnergy m + massEnergy (1 - m) := by
  rw [massEnergy_eq_cube_mul m hm, massEnergy_eq_cube_mul (1 - m) (sub_pos.mpr hm1)]
  have hp : 0 < m * (1 - m) := mul_pos hm (sub_pos.mpr hm1)
  have hn : m * (1 - m) * massEnergy 1 < 0 :=
    mul_neg_of_pos_of_neg hp massEnergy_one_neg
  have he : m ^ 3 * massEnergy 1 + (1 - m) ^ 3 * massEnergy 1 =
      massEnergy 1 - 3 * (m * (1 - m) * massEnergy 1) := by ring
  rw [he]
  linarith

lemma norm_sq_le_of_mass_one (u : WeakSpace 1) {E : ℝ}
    (hm : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1) (he : electronEnergy u ≤ E) :
    ‖u‖ ^ 2 ≤ 1 + 2 * E + coercivityConstant ^ 2 := by
  have h := norm_sq_le_energy u
  have h6 : ‖u.val (MultiIndex.zero 1)‖ ^ 6 = 1 := by
    rw [show (6 : ℕ) = 2 * 3 by norm_num, pow_mul, hm]
    norm_num
  rw [hm, h6, mul_one] at h
  linarith

/-- In particular every normalized sequence with a uniform upper energy bound
is bounded in the H¹ norm, as required of minimizing sequences. -/
theorem isBounded_of_energy_le (u : ℕ → WeakSpace 1) {E : ℝ}
    (hm : ∀ n, ‖(u n).val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (he : ∀ n, electronEnergy (u n) ≤ E) : Bornology.IsBounded (Set.range u) := by
  apply isBounded_iff_forall_norm_le.mpr
  refine ⟨2 + 2 * E + coercivityConstant ^ 2, ?_⟩
  rintro _ ⟨n, rfl⟩
  have h := norm_sq_le_of_mass_one (u n) (hm n) (he n)
  nlinarith [sq_nonneg (‖u n‖ - 1)]

lemma massEnergy_eq_cube_mul_of_nonneg (m : ℝ) (hm : 0 ≤ m) :
    massEnergy m = m ^ 3 * massEnergy 1 := by
  rcases lt_or_eq_of_le hm with hp | he
  · exact massEnergy_eq_cube_mul m hp
  · subst m
    simp only [massEnergy_zero, zero_pow (by decide : (3 : ℕ) ≠ 0), zero_mul]

lemma electronEnergy_ge_cubic_mass (u : WeakSpace 1) :
    (‖u.val (MultiIndex.zero 1)‖ ^ 2) ^ 3 * massEnergy 1 ≤ electronEnergy u := by
  have h := massEnergy_le (u := u) rfl
  rw [massEnergy_eq_cube_mul_of_nonneg _ (sq_nonneg _)] at h
  exact h

lemma remainder_energy_limit_lower_bound (r : ℕ → WeakSpace 1)
    {m E : ℝ}
    (hm : Tendsto (fun n => ‖(r n).val (MultiIndex.zero 1)‖ ^ 2) atTop (𝓝 m))
    (he : Tendsto (fun n => electronEnergy (r n)) atTop (𝓝 E)) :
    m ^ 3 * massEnergy 1 ≤ E := by
  have ht := he.sub ((hm.pow 3).mul_const (massEnergy 1))
  have hnonneg : 0 ≤ E - m ^ 3 * massEnergy 1 :=
    ge_of_tendsto ht (Eventually.of_forall (fun n =>
      sub_nonneg.mpr (electronEnergy_ge_cubic_mass (r n))))
  linarith

/-- Once nonvanishing and analytic splitting provide a nonzero weak limit,
strict binding excludes partial mass and identifies its minimizing energy. -/
theorem no_partial_mass (u : WeakSpace 1) (r : ℕ → WeakSpace 1)
    (hu : 0 < ‖u.val (MultiIndex.zero 1)‖ ^ 2)
    (hu1 : ‖u.val (MultiIndex.zero 1)‖ ^ 2 ≤ 1)
    (hm : Tendsto (fun n => ‖(r n).val (MultiIndex.zero 1)‖ ^ 2) atTop
      (𝓝 (1 - ‖u.val (MultiIndex.zero 1)‖ ^ 2)))
    (he : Tendsto (fun n => electronEnergy (r n)) atTop
      (𝓝 (massEnergy 1 - electronEnergy u))) :
    ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1 ∧ electronEnergy u = massEnergy 1 := by
  have hr := remainder_energy_limit_lower_bound r hm he
  have hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1 := by
    rcases lt_or_eq_of_le hu1 with hlt | heq
    · have hs := massEnergy_strict_binding hu hlt
      have hlow := massEnergy_le (u := u) rfl
      have hrem : massEnergy (1 - ‖u.val (MultiIndex.zero 1)‖ ^ 2) ≤
          massEnergy 1 - electronEnergy u := by
        rw [massEnergy_eq_cube_mul_of_nonneg _ (sub_nonneg.mpr hu1)]
        exact hr
      linarith
    · exact heq
  refine ⟨hmass, le_antisymm ?_ (massEnergy_le hmass)⟩
  rw [hmass] at hr
  norm_num at hr
  linarith

end StrongCoupling.Pekar
