module

public import StrongCoupling.Classical.Minimizers.Translation
public import StrongCoupling.Classical.Functional

/-!
# Minimizing sequences for the three Pekar functionals

An electron minimizing sequence exists by approximation of the infimum.
Completing the square compares minimizing sequences for the joint and
electron problems. A field minimizing sequence can also be lifted to one
for the joint problem, even before attainment is known.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Set
open scoped Topology
open StrongCoupling.Analysis.Sobolev

namespace StrongCoupling.Pekar

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ volume

/-- Simultaneous translation preserves the joint energy. -/
theorem jointEnergy_translate (a : ℝ³) (u : WeakSpace 1) (η : L²₃) :
    jointEnergy (translate 1 a u) (lpTranslation 2 a η) = jointEnergy u η := by
  rw [jointEnergy_eq_add_sq, electronEnergy_translate, optimalField_translate,
    ← map_sub, LinearIsometry.norm_map, ← jointEnergy_eq_add_sq]

private lemma fieldEnergy_translate_le (a : ℝ³) (η : L²₃) :
    fieldEnergy (lpTranslation 2 a η) ≤ fieldEnergy η := by
  apply le_csInf (jointEnergy_values_nonempty η)
  rintro _ ⟨u, hm, rfl⟩
  have ht : ‖(translate 1 a u).val (MultiIndex.zero 1)‖ ^ 2 = 1 := by
    rw [translate_coordinate, LinearIsometry.norm_map]
    exact hm
  exact (fieldEnergy_le_jointEnergy ht _).trans_eq (jointEnergy_translate a u η)

theorem fieldEnergy_translate (a : ℝ³) (η : L²₃) :
    fieldEnergy (lpTranslation 2 a η) = fieldEnergy η := by
  refine le_antisymm (fieldEnergy_translate_le _ _) ?_
  simpa only [lpTranslation_neg_left] using fieldEnergy_translate_le (-a) (lpTranslation 2 a η)

theorem isBounded_of_minimizing_sequence (v : ℕ → WeakSpace 1)
    (hmass : ∀ n, ‖(v n).val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : Tendsto (fun n => electronEnergy (v n)) atTop (𝓝 (massEnergy 1))) :
    Bornology.IsBounded (range v) := by
  obtain ⟨E, hE⟩ := (Metric.isBounded_range_of_tendsto _ henergy).exists_norm_le
  exact isBounded_of_energy_le v hmass (E := E) (fun n =>
    (le_abs_self (electronEnergy (v n))).trans
      (by simpa only [Real.norm_eq_abs] using hE _ (mem_range_self n)))

theorem exists_minimizing_sequence : ∃ u : ℕ → WeakSpace 1,
    (∀ n, ‖(u n).val (MultiIndex.zero 1)‖ ^ 2 = 1) ∧
    Tendsto (fun n => electronEnergy (u n)) atTop (𝓝 (massEnergy 1)) ∧
    Bornology.IsBounded (Set.range u) := by
  let ε := fun n : ℕ => 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hs : (electronEnergy '' {u : WeakSpace 1 |
      ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1}).Nonempty :=
    (massConstraint_nonempty (m := 1) (by norm_num)).image electronEnergy
  have hex (n : ℕ) : ∃ u : WeakSpace 1,
      ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1 ∧
      electronEnergy u < massEnergy 1 + ε n := by
    have hh : massEnergy 1 < massEnergy 1 + ε n := by linarith [hε n]
    obtain ⟨_, ⟨u, hu, rfl⟩, he⟩ := exists_lt_of_csInf_lt hs hh
    exact ⟨u, hu, he⟩
  choose u hu he using hex
  have ht : Tendsto (fun n => electronEnergy (u n) - massEnergy 1)
      atTop (𝓝 0) := by
    apply squeeze_zero (fun n => sub_nonneg.mpr (massEnergy_le (hu n)))
      (fun n => show electronEnergy (u n) - massEnergy 1 ≤ ε n from by
        linarith [he n])
    exact tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  refine ⟨u, hu, ?_, ?_⟩
  · simpa only [sub_add_cancel, zero_add] using ht.add_const (massEnergy 1)
  · apply isBounded_of_energy_le u hu (E := massEnergy 1 + 1)
    intro n
    have hbound : ε n ≤ 1 := by
      dsimp [ε]
      apply (div_le_iff₀ (by positivity : 0 < (n : ℝ) + 1)).mpr
      linarith [Nat.cast_nonneg (α := ℝ) n]
    linarith [he n]

/-- The electron energy converges to the common minimum and the distance from
each field to its optimal choice goes to zero. -/
theorem minimizing_joint_limits (v : ℕ → WeakSpace 1) (η : ℕ → L²₃)
    (hm : ∀ n, ‖(v n).val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (hj : Tendsto (fun n => jointEnergy (v n) (η n)) atTop (𝓝 (massEnergy 1))) :
    Tendsto (fun n => electronEnergy (v n)) atTop (𝓝 (massEnergy 1)) ∧
      Tendsto (fun n => ‖η n - optimalField (v n)‖) atTop (𝓝 0) := by
  have he := tendsto_of_tendsto_of_tendsto_of_le_of_le
    (tendsto_const_nhds (x := massEnergy 1)) hj
    (fun n => massEnergy_le (hm n)) (fun n => electronEnergy_le_jointEnergy (v n) (η n))
  refine ⟨he, ?_⟩
  have hsq := hj.sub he
  simp only [jointEnergy_eq_add_sq, add_sub_cancel_left, sub_self] at hsq
  simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto 0).comp hsq

/-- Choose an electron at each field with approximation error at most 1/(n+1). -/
theorem exists_joint_sequence_of_field_limit (η : ℕ → L²₃)
    (hη : Tendsto (fun n => fieldEnergy (η n)) atTop (𝓝 (massEnergy 1))) :
    ∃ v : ℕ → WeakSpace 1, (∀ n, ‖(v n).val (MultiIndex.zero 1)‖ ^ 2 = 1) ∧
      Tendsto (fun n => jointEnergy (v n) (η n)) atTop (𝓝 (massEnergy 1)) := by
  have hex (n : ℕ) : ∃ u : WeakSpace 1, ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1 ∧
      jointEnergy u (η n) < fieldEnergy (η n) + 1 / ((n : ℝ) + 1) := by
    have h : fieldEnergy (η n) < fieldEnergy (η n) + 1 / ((n : ℝ) + 1) :=
      lt_add_of_pos_right _ (by positivity)
    obtain ⟨_, ⟨u, hm, rfl⟩, hu⟩ := exists_lt_of_csInf_lt (jointEnergy_values_nonempty (η n)) h
    exact ⟨u, hm, hu⟩
  choose v hm hv using hex
  refine ⟨v, hm, ?_⟩
  have ht := hη.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  rw [add_zero] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hη ht
    (fun n => fieldEnergy_le_jointEnergy (hm n) _) (fun n => (hv n).le)

end StrongCoupling.Pekar
