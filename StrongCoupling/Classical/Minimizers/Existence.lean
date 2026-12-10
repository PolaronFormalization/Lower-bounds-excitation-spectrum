module

public import StrongCoupling.Classical.Minimizers.Nonvanishing
public import StrongCoupling.Classical.Minimizers.Compactness
public import StrongCoupling.Classical.Minimizers.Sequences

/-!
# Existence and compactness modulo translations

Translating the cubes of concentration to the origin reduces an arbitrary
minimizing sequence to the centered case. The electron minimizer and its
optimal field attain the three equivalent variational problems.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Set
open scoped Topology
open StrongCoupling.Analysis.Sobolev StrongCoupling.Analysis.Riesz

namespace StrongCoupling.Pekar

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ volume

/-- Every normalized minimizing sequence has a subsequence which, after
translations, converges strongly to a normalized minimizer. -/
theorem minimizing_sequence_compactness
    (v : ℕ → WeakSpace 1)
    (hmass : ∀ n, ‖(v n).val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : Tendsto (fun n => electronEnergy (v n)) atTop (𝓝 (massEnergy 1))) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ q : ℕ → ℝ³,
      ∃ u : WeakSpace 1, ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1 ∧
        electronEnergy u = massEnergy 1 ∧
        Tendsto (fun n => translate 1 (q n) (v (σ n))) atTop (𝓝 u) := by
  have hvbound := isBounded_of_minimizing_sequence v hmass henergy
  obtain ⟨B, hB⟩ := hvbound.exists_norm_le
  have hnorm (n : ℕ) : ‖v n‖ ≤ B := hB _ (mem_range_self n)
  obtain ⟨η, hη, σ, hσ, a, ha⟩ := exists_nonvanishing_cubes v B hnorm
    massEnergy_one_neg henergy
  let w (n : ℕ) := translate 1 (-latticeCorner (a n)) (v (σ n))
  have hwbound (n : ℕ) : ‖w n‖ ≤ B := by
    simpa only [w, translate_norm] using hnorm (σ n)
  have hwmass (n : ℕ) : ‖(w n).val (MultiIndex.zero 1)‖ ^ 2 = 1 := by
    simpa only [w, translate_coordinate, LinearIsometry.norm_map] using hmass (σ n)
  have hwenergy : Tendsto (fun n => electronEnergy (w n)) atTop (𝓝 (massEnergy 1)) := by
    simpa only [w, electronEnergy_translate, Function.comp_def] using henergy.comp hσ.tendsto_atTop
  have hwcube (n : ℕ) : η ≤ ∫ x in latticeCube 0,
      ‖(w n).val (MultiIndex.zero 1) x‖ ^ 2 := by
    exact (ha n).trans_eq (integral_mass_translate_corner (a n) (v (σ n))).symm
  obtain ⟨τ, hτ, u, humass, huenergy, hstrong⟩ :=
    centered_compactness_of_integral w hwbound hwmass hwenergy hη hwcube
  exact ⟨σ ∘ τ, hσ.comp hτ, (fun n => -latticeCorner (a (τ n))),
    u, humass, huenergy, hstrong⟩

/-- The infimum at unit mass is attained in H¹. -/
theorem exists_minimizer : ∃ u : WeakSpace 1,
    ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1 ∧ electronEnergy u = massEnergy 1 := by
  obtain ⟨v, hmass, henergy, hbound⟩ := exists_minimizing_sequence
  obtain ⟨σ, hσ, q, u, humass, huenergy, ht⟩ :=
    minimizing_sequence_compactness v hmass henergy
  exact ⟨u, humass, huenergy⟩

/-- An electron minimizer paired with its optimal field attains the joint minimum. -/
theorem exists_minimizing_pair : ∃ (u : WeakSpace 1) (η : L²₃),
    ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1 ∧
    electronEnergy u = massEnergy 1 ∧ fieldEnergy η = massEnergy 1 ∧
    jointEnergy u η = massEnergy 1 := by
  obtain ⟨u, hm, he⟩ := exists_minimizer
  exact ⟨u, optimalField u, hm, he, fieldEnergy_optimalField_of_minimizer hm he,
    (jointEnergy_optimalField u).trans he⟩

theorem exists_field_minimizer : ∃ η : L²₃, fieldEnergy η = massEnergy 1 := by
  obtain ⟨_, η, _, _, hf, _⟩ := exists_minimizing_pair
  exact ⟨η, hf⟩

/-- Joint minimizers are compact modulo a common sequence of translations
of the electrons and the fields. -/
theorem joint_minimizing_sequence_compactness (v : ℕ → WeakSpace 1) (η : ℕ → L²₃)
    (hm : ∀ n, ‖(v n).val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (hj : Tendsto (fun n => jointEnergy (v n) (η n)) atTop (𝓝 (massEnergy 1))) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ q : ℕ → ℝ³, ∃ u : WeakSpace 1,
      ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1 ∧ electronEnergy u = massEnergy 1 ∧
      Tendsto (fun n => translate 1 (q n) (v (σ n))) atTop (𝓝 u) ∧
      Tendsto (fun n => lpTranslation 2 (q n) (η (σ n))) atTop (𝓝 (optimalField u)) := by
  obtain ⟨he, hdiff⟩ := minimizing_joint_limits v η hm hj
  obtain ⟨σ, hσ, q, u, hum, hue, hv⟩ := minimizing_sequence_compactness v hm he
  refine ⟨σ, hσ, q, u, hum, hue, hv, ?_⟩
  have hf : Tendsto (fun n => lpTranslation 2 (q n) (optimalField (v (σ n))))
      atTop (𝓝 (optimalField u)) := by
    simpa only [Function.comp_def, optimalField_translate] using
      (continuous_optimalField.tendsto u).comp hv
  have hz : Tendsto (fun n => lpTranslation 2 (q n) (η (σ n) - optimalField (v (σ n))))
      atTop (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simpa only [Function.comp_def, sub_zero, LinearIsometry.norm_map] using hdiff.comp hσ.tendsto_atTop
  simpa only [map_sub, sub_add_cancel, zero_add] using hz.add hf

/-- Field minimizing sequences are compact modulo translations in L². -/
theorem field_minimizing_sequence_compactness (η : ℕ → L²₃)
    (hη : Tendsto (fun n => fieldEnergy (η n)) atTop (𝓝 (massEnergy 1))) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ q : ℕ → ℝ³, ∃ u : WeakSpace 1,
      ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1 ∧ electronEnergy u = massEnergy 1 ∧
      Tendsto (fun n => lpTranslation 2 (q n) (η (σ n))) atTop (𝓝 (optimalField u)) := by
  obtain ⟨v, hm, hj⟩ := exists_joint_sequence_of_field_limit η hη
  obtain ⟨σ, hσ, q, u, hum, hue, _, ht⟩ := joint_minimizing_sequence_compactness v η hm hj
  exact ⟨σ, hσ, q, u, hum, hue, ht⟩

open scoped InnerProductSpace

/-- For a minimizing field the electron infimum at this very field is attained.
The weak limit cannot vanish, since then the fields would converge weakly to
zero as well, contradicting the strict negativity of the minimum. -/
theorem fieldEnergy_eq_massEnergy_iff (η : L²₃) :
    fieldEnergy η = massEnergy 1 ↔ ∃ u : WeakSpace 1,
      ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1 ∧ electronEnergy u = massEnergy 1 ∧
      η = optimalField u := by
  constructor
  · intro hη
    obtain ⟨v, hm, hj⟩ := exists_joint_sequence_of_field_limit (fun _ => η)
      (by simpa only [hη] using (tendsto_const_nhds (x := fieldEnergy η)))
    obtain ⟨he, hd⟩ := minimizing_joint_limits v (fun _ => η) hm hj
    have hf : Tendsto (fun n => optimalField (v n)) atTop (𝓝 η) := by
      apply tendsto_iff_norm_sub_tendsto_zero.mpr
      simpa only [norm_sub_rev η] using hd
    obtain ⟨B, hB⟩ := (isBounded_of_minimizing_sequence v hm he).exists_norm_le
    have hv (n : ℕ) : ‖v n‖ ≤ B := hB _ (mem_range_self n)
    obtain ⟨σ, hσ, u, _, hw, _, _, hl⟩ := WeakSpace.exists_weak_boundedSet_subsequence v hv
    have hσf := hf.comp hσ.tendsto_atTop
    have hp : 0 < ‖u.val (MultiIndex.zero 1)‖ ^ 2 := by
      by_contra hn
      have hz : u.val (MultiIndex.zero 1) = 0 := by
        apply norm_eq_zero.mp
        nlinarith
      have hweak := optimalField_weak_zero_of_local_l2 (fun n => v (σ n)) B
        (fun n => hv (σ n)) (fun R _ => by
          simpa only [hz, map_zero] using hl (Metric.closedBall 0 R) Metric.isBounded_closedBall) η
      have hlim : Tendsto (fun n => ⟪optimalField (v (σ n)), η⟫_ℂ) atTop (𝓝 ⟪η, η⟫_ℂ) :=
        hσf.inner tendsto_const_nhds
      have hzero : η = 0 := inner_self_eq_zero.mp (tendsto_nhds_unique hlim hweak)
      have hkin := he.add (hf.norm.pow 2)
      simp only [hzero, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero,
        electronEnergy, sub_add_cancel] at hkin
      exact massEnergy_one_neg.not_ge
        (ge_of_tendsto hkin (Eventually.of_forall fun n => sq_nonneg _))
    obtain ⟨hum, hue, ht⟩ := strong_convergence_of_positive_mass (fun n => v (σ n)) u
      (fun n => hm (σ n)) (he.comp hσ.tendsto_atTop) hw hl hp
    exact ⟨u, hum, hue, tendsto_nhds_unique hσf ((continuous_optimalField.tendsto u).comp ht)⟩
  · rintro ⟨u, hm, he, rfl⟩
    exact fieldEnergy_optimalField_of_minimizer hm he

end StrongCoupling.Pekar
