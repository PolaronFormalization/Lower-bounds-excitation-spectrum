module

public import StrongCoupling.Classical.Minimizers.LocalEstimate

/-!
# From local mass bounds to global L^(10/3) vanishing

Summation over the lattice costs only the overlap constant. Consequently
a bounded H¹ sequence whose maximal cube mass tends to zero has vanishing
L^(10/3) moment.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Set
open scoped Topology
open StrongCoupling.Analysis.Sobolev

namespace StrongCoupling.Pekar

theorem integrable_tenThirds (u : WeakSpace 1) :
    Integrable (fun x => ‖u.val (MultiIndex.zero 1) x‖ ^ (10 / 3 : ℝ)) volume := by
  let f := u.val (MultiIndex.zero 1)
  have h2 : Integrable (fun x => ‖f x‖ ^ (2 : ℕ)) volume :=
    (Lp.memLp f).integrable_norm_pow (by norm_num)
  have h6 : Integrable (fun x => ‖f x‖ ^ (6 : ℕ)) volume :=
    (memLp_six u).integrable_norm_pow (by norm_num)
  apply (h2.add h6).mono'
    ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 10 / 3)).comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable f).norm)
  exact Eventually.of_forall (fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    change ‖f x‖ ^ (10 / 3 : ℝ) ≤ ‖f x‖ ^ (2 : ℕ) + ‖f x‖ ^ (6 : ℕ)
    by_cases hx : ‖f x‖ ≤ 1
    · have h := Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg (f x)) hx
        (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (2 : ℝ) ≤ 10 / 3)
      have h' : ‖f x‖ ^ (10 / 3 : ℝ) ≤ ‖f x‖ ^ (2 : ℕ) := by
        simpa only [Real.rpow_ofNat] using h
      exact h'.trans (le_add_of_nonneg_right (pow_nonneg (norm_nonneg (f x)) 6))
    · have h := Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hx)
        (by norm_num : (10 / 3 : ℝ) ≤ 6)
      have h' : ‖f x‖ ^ (10 / 3 : ℝ) ≤ ‖f x‖ ^ (6 : ℕ) := by
        simpa only [Real.rpow_ofNat] using h
      exact h'.trans (le_add_of_nonneg_left (sq_nonneg _)))

lemma integral_localEnergyDensity (u : WeakSpace 1) :
    (∫ x, localEnergyDensity u x) = ‖u‖ ^ 2 := by
  have hi (β : MultiIndex 1) : Integrable (fun x => ‖u.val β x‖ ^ 2) volume :=
    (Lp.memLp (u.val β)).integrable_norm_pow (by norm_num)
  change (∫ x, ‖u.val (MultiIndex.zero 1) x‖ ^ 2 +
    ∑ j : Fin 3, ‖u.val (firstIndex j) x‖ ^ 2) = _
  rw [integral_add (hi _) (integrable_finsetSum Finset.univ (fun j _ => hi (firstIndex j))),
    integral_finsetSum Finset.univ (fun j _ => hi (firstIndex j))]
  simp only [← MathPhys.L2.norm_sq (𝕜 := ℂ)]
  have h := weakSpace_norm_sq 1 u
  rw [sum_firstOrderIndex] at h
  exact h.symm

/-- A common bound on cube masses controls the global 10/3 moment. -/
theorem global_tenThirds_bound (u : WeakSpace 1) (M : ℝ) (hM : 0 ≤ M)
    (hmass : ∀ a : Fin 3 → ℤ,
      (∫ x in latticeCube a, ‖u.val (MultiIndex.zero 1) x‖ ^ 2) ≤ M) :
    (∫ x, ‖u.val (MultiIndex.zero 1) x‖ ^ (10 / 3 : ℝ)) ≤
      27 * localSobolevConstant * M ^ (2 / 3 : ℝ) * ‖u‖ ^ 2 := by
  have hC : 0 ≤ localSobolevConstant := localSobolevConstant_pos.le
  have hP : 0 ≤ M ^ (2 / 3 : ℝ) := Real.rpow_nonneg hM _
  have hlocal (a : Fin 3 → ℤ) :
      (∫ x in latticeCube a, ‖u.val (MultiIndex.zero 1) x‖ ^ (10 / 3 : ℝ)) ≤
        (localSobolevConstant * M ^ (2 / 3 : ℝ)) *
          ∫ x in enlargedLatticeCube a, localEnergyDensity u x := by
    have hp := Real.rpow_le_rpow (integral_nonneg (fun _ => sq_nonneg _))
      (hmass a) (by norm_num : (0 : ℝ) ≤ 2 / 3)
    exact (local_tenThirds_bound a u).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hC)
        (integral_nonneg (localEnergyDensity_nonneg u)))
  rw [integral_eq_tsum_latticeCube (integrable_tenThirds u)]
  apply Real.tsum_le_of_sum_le
    (fun a => integral_nonneg (fun x => Real.rpow_nonneg (norm_nonneg _) _))
  intro s
  calc
    _ ≤ ∑ a ∈ s, (localSobolevConstant * M ^ (2 / 3 : ℝ)) *
        ∫ x in enlargedLatticeCube a, localEnergyDensity u x :=
      Finset.sum_le_sum (fun a _ => hlocal a)
    _ = (localSobolevConstant * M ^ (2 / 3 : ℝ)) *
        ∑ a ∈ s, ∫ x in enlargedLatticeCube a, localEnergyDensity u x :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ (localSobolevConstant * M ^ (2 / 3 : ℝ)) *
        (27 * ∫ x, localEnergyDensity u x) :=
      mul_le_mul_of_nonneg_left (sum_integral_enlargedLatticeCube_le s
        (localEnergyDensity_integrable u)
        (Eventually.of_forall (localEnergyDensity_nonneg u))) (mul_nonneg hC hP)
    _ = _ := by rw [integral_localEnergyDensity]; ring

/-- Uniform vanishing of cube masses forces the 10/3 moment to zero
along every bounded H¹ sequence. -/
theorem tenThirds_moment_tendsto_zero
    (u : ℕ → WeakSpace 1) (B : ℝ) (hB : ∀ k, ‖u k‖ ≤ B)
    (M : ℕ → ℝ) (hM : ∀ k, 0 ≤ M k) (ht : Tendsto M atTop (𝓝 0))
    (hmass : ∀ k a, (∫ x in latticeCube a,
      ‖(u k).val (MultiIndex.zero 1) x‖ ^ 2) ≤ M k) :
    Tendsto (fun k => ∫ x, ‖(u k).val (MultiIndex.zero 1) x‖ ^ (10 / 3 : ℝ))
      atTop (𝓝 0) := by
  have hB0 : 0 ≤ B := (norm_nonneg (u 0)).trans (hB 0)
  apply squeeze_zero
    (fun k => integral_nonneg (fun x => Real.rpow_nonneg (norm_nonneg _) _))
    (fun k => (global_tenThirds_bound (u k) (M k) (hM k) (hmass k)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hB k) 2)
        (mul_nonneg (mul_nonneg (by norm_num) localSobolevConstant_pos.le)
          (Real.rpow_nonneg (hM k) _))))
  have h := ((ht.rpow_const (Or.inr (by norm_num : (0 : ℝ) ≤ 2 / 3))).const_mul
    (27 * localSobolevConstant)).mul_const (B ^ 2)
  simpa only [Real.zero_rpow (by norm_num : (2 / 3 : ℝ) ≠ 0), mul_zero, zero_mul] using h

end StrongCoupling.Pekar
