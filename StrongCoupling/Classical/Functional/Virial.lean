module

public import StrongCoupling.Classical.Functional.Binding
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Virial identities for a normalized Pekar minimizer

Differentiating the scalar energy of the dilation curve at `1` separates the
kinetic energy and the attraction for any normalized minimizing state.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory
open StrongCoupling.Analysis.Sobolev StrongCoupling.Analysis.Riesz
open Filter
open scoped Topology

namespace StrongCoupling.Pekar

/-- Scalar minimality of t²T−tD gives the virial identity. -/
theorem minimizer_virial (u : WeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy u = massEnergy 1) :
    2 * gradientNorm u ^ 2 = ‖optimalField u‖ ^ 2 := by
  let F : ℝ → ℝ := fun t => t ^ 2 * gradientNorm u ^ 2 -
    t * ‖optimalField u‖ ^ 2
  have hF : F 1 = massEnergy 1 := by
    simpa only [F, one_pow, one_mul, electronEnergy] using henergy
  have hmin : IsLocalMin F 1 := by
    change ∀ᶠ t in 𝓝 (1 : ℝ), F 1 ≤ F t
    filter_upwards [lt_mem_nhds (by norm_num : (0 : ℝ) < 1)] with t ht
    have hm : ‖(dilate t⁻¹ (inv_pos.mpr ht) u).val
        (MultiIndex.zero 1)‖ ^ 2 = 1 := by
      rw [dilate_mass, hmass]
    have h := massEnergy_le hm
    rw [electronEnergy_dilate, inv_inv] at h
    rw [hF]
    exact h
  have hd : HasDerivAt F
      (2 * gradientNorm u ^ 2 - ‖optimalField u‖ ^ 2) 1 := by
    convert (((hasDerivAt_id (1 : ℝ)).pow 2).mul_const (gradientNorm u ^ 2)).sub
      ((hasDerivAt_id (1 : ℝ)).mul_const (‖optimalField u‖ ^ 2)) using 1 <;>
      simp only [F, Nat.cast_ofNat, mul_one, one_mul]
    all_goals first | rfl | norm_num
  have hz := hmin.hasDerivAt_eq_zero hd
  linarith

theorem minimizer_kinetic_energy (u : WeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy u = massEnergy 1) :
    gradientNorm u ^ 2 = -massEnergy 1 := by
  have hv := minimizer_virial u hmass henergy
  unfold electronEnergy at henergy
  linarith

theorem minimizer_interaction_energy (u : WeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy u = massEnergy 1) :
    ‖optimalField u‖ ^ 2 = -2 * massEnergy 1 := by
  have hv := minimizer_virial u hmass henergy
  have hT := minimizer_kinetic_energy u hmass henergy
  linarith

/-- The scalar multiplier appearing in the weak Euler equation. -/
theorem minimizer_multiplier (u : WeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy u = massEnergy 1) :
    gradientNorm u ^ 2 - 2 * ‖optimalField u‖ ^ 2 = 3 * massEnergy 1 ∧
      gradientNorm u ^ 2 - 2 * ‖optimalField u‖ ^ 2 < 0 := by
  have hT := minimizer_kinetic_energy u hmass henergy
  have hD := minimizer_interaction_energy u hmass henergy
  constructor <;> linarith [massEnergy_one_neg]

lemma neg_three_mul_massEnergy_pos : 0 < -3 * massEnergy 1 := by
  linarith [massEnergy_one_neg]

end StrongCoupling.Pekar
