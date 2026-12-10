module

public import StrongCoupling.Classical.Functional.Coercivity

/-!
# Constrained Pekar infima and a negative trial state

Each nonnegative mass admits a trial state, and the coercivity estimate
bounds the energy from below. At unit mass a dilation makes the attractive
term dominate the kinetic energy.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory
open StrongCoupling.Analysis.Sobolev StrongCoupling.Analysis.Riesz

namespace StrongCoupling.Pekar

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

lemma toLp_compactSpatialCutoff_ne_zero : Test.toLp 2 compactSpatialCutoff ≠ 0 := by
  intro hz
  have ha := Test.toLp_ae 2 compactSpatialCutoff
  rw [hz] at ha
  have he : compactSpatialCutoff.val = (0 : ℝ³ → ℂ) :=
    (Continuous.ae_eq_iff_eq volume compactSpatialCutoff.val.continuous continuous_const).mp
      (ha.symm.trans (Lp.coeFn_zero ℂ 2 volume))
  have h0 := congrFun he (0 : ℝ³)
  have hc : compactSpatialCutoff.val (0 : ℝ³) = 1 := by
    rw [compactSpatialCutoff_apply, unitSpatialCutoff_eq_one (by simp)]
    norm_num
  rw [hc] at h0
  exact one_ne_zero h0

/-- A fixed trial function obtained by normalizing the compact cutoff. -/
def unitTrial : WeakSpace 1 :=
  (‖Test.toLp 2 compactSpatialCutoff‖⁻¹ : ℝ) •
    ofTest 1 compactSpatialCutoff

lemma unitTrial_mass_norm : ‖unitTrial.val (MultiIndex.zero 1)‖ = 1 := by
  change ‖(‖Test.toLp 2 compactSpatialCutoff‖⁻¹ : ℝ) •
    (ofTest 1 compactSpatialCutoff).val (MultiIndex.zero 1)‖ = 1
  rw [ofTest_zeroth, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr toLp_compactSpatialCutoff_ne_zero)

theorem massConstraint_nonempty {m : ℝ} (hm : 0 ≤ m) :
    {u : WeakSpace 1 | ‖u.val (MultiIndex.zero 1)‖ ^ 2 = m}.Nonempty := by
  refine ⟨(Real.sqrt m : ℝ) • unitTrial, ?_⟩
  change ‖(Real.sqrt m : ℝ) • unitTrial.val (MultiIndex.zero 1)‖ ^ 2 = m
  rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    unitTrial_mass_norm, mul_one, Real.sq_sqrt hm]

theorem bddBelow_massEnergy_values {m : ℝ} :
    BddBelow (electronEnergy '' {u : WeakSpace 1 |
      ‖u.val (MultiIndex.zero 1)‖ ^ 2 = m}) := by
  refine ⟨-(coercivityConstant ^ 2 / 4) * m ^ 3, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  have h := electronEnergy_lower_bound u
  have hp : ‖u.val (MultiIndex.zero 1)‖ ^ 6 = m ^ 3 := by
    rw [show (6 : ℕ) = 2 * 3 by norm_num, pow_mul, hu]
  simpa only [hp] using h

lemma massEnergy_le {u : WeakSpace 1} {m : ℝ}
    (hu : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = m) :
    massEnergy m ≤ electronEnergy u :=
  csInf_le bddBelow_massEnergy_values ⟨u, hu, rfl⟩

lemma le_massEnergy {m a : ℝ} (hm : 0 ≤ m)
    (ha : ∀ u : WeakSpace 1,
      ‖u.val (MultiIndex.zero 1)‖ ^ 2 = m → a ≤ electronEnergy u) :
    a ≤ massEnergy m := by
  apply le_csInf ((massConstraint_nonempty hm).image electronEnergy)
  rintro _ ⟨u, hu, rfl⟩
  exact ha u hu

lemma massEnergy_lower_bound {m : ℝ} (hm : 0 ≤ m) :
    -(coercivityConstant ^ 2 / 4) * m ^ 3 ≤ massEnergy m := by
  apply le_massEnergy hm
  intro u hu
  have h := electronEnergy_lower_bound u
  have hp : ‖u.val (MultiIndex.zero 1)‖ ^ 6 = m ^ 3 := by
    rw [show (6 : ℕ) = 2 * 3 by norm_num, pow_mul, hu]
  simpa only [hp] using h

/-- A sufficiently broad dilation of the unit trial has negative energy. -/
theorem exists_negative_energy_of_mass_one : ∃ u : WeakSpace 1,
    ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1 ∧ electronEnergy u < 0 := by
  have hne : unitTrial ≠ 0 := by
    intro hz
    have h := unitTrial_mass_norm
    rw [hz] at h
    norm_num at h
  let T := gradientNorm unitTrial ^ 2
  let D := ‖optimalField unitTrial‖ ^ 2
  have hD : 0 < D := norm_optimalField_sq_pos unitTrial hne
  have hT : 0 ≤ T := sq_nonneg _
  let a := (T + 1) / D
  have ha : 0 < a := div_pos (by linarith) hD
  have haD : a * D = T + 1 := div_mul_cancel₀ _ hD.ne'
  refine ⟨dilate a ha unitTrial, ?_, ?_⟩
  · rw [dilate_mass, unitTrial_mass_norm]
    norm_num
  · rw [electronEnergy_dilate]
    change a⁻¹ ^ 2 * T - a⁻¹ * D < 0
    have he : a⁻¹ ^ 2 * T - a⁻¹ * D = a⁻¹ ^ 2 * (T - a * D) := by
      field_simp [ha.ne']
    rw [he]
    exact mul_neg_of_pos_of_neg (sq_pos_of_pos (inv_pos.mpr ha)) (by rw [haD]; linarith)

theorem massEnergy_one_neg : massEnergy 1 < 0 := by
  obtain ⟨u, hm, he⟩ := exists_negative_energy_of_mass_one
  exact (massEnergy_le hm).trans_lt he

end StrongCoupling.Pekar
