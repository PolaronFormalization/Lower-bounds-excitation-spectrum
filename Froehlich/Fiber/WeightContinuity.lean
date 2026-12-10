module

public import Froehlich.Fiber.Kinetic
public import MathPhys.Analysis.Spaces.WeightedEstimates

/-!
# Momentum dependence of normalized fiber coefficients

The energy weight is Lipschitz in the total momentum with constant one.
Its reciprocal and the normalized square-root number coefficient have
the same bound. The normalized momentum components have Lipschitz constant
two. All estimates are uniform in the particle number and configuration.
-/

@[expose] public section

noncomputable section

namespace Froehlich.Fiber

theorem norm_le_energyWeight (P : Fock.Momentum) (n : ℕ) (k : Fock.Configuration n) :
    ‖Fock.sectorMomentum n k - P‖ ≤ energyWeight P n k := by
  apply (sq_le_sq₀ (norm_nonneg _) (zero_le_one.trans (one_le_energyWeight P n k))).mp
  rw [energyWeight_sq]
  unfold freeSymbol
  linarith [Nat.cast_nonneg (α := ℝ) n]

theorem energyWeight_le_add (P Q : Fock.Momentum) (n : ℕ) (k : Fock.Configuration n) :
    energyWeight P n k ≤ energyWeight Q n k + ‖P - Q‖ := by
  have hnorm : ‖Fock.sectorMomentum n k - P‖ ≤ ‖Fock.sectorMomentum n k - Q‖ + ‖P - Q‖ := by
    calc
      _ = ‖(Fock.sectorMomentum n k - Q) + (Q - P)‖ := by congr 1; abel
      _ ≤ ‖Fock.sectorMomentum n k - Q‖ + ‖Q - P‖ := norm_add_le _ _
      _ = _ := by rw [norm_sub_rev Q P]
  have hsq := mul_self_le_mul_self (norm_nonneg _) hnorm
  have hmul := mul_le_mul_of_nonneg_right (norm_le_energyWeight Q n k) (norm_nonneg (P - Q))
  apply (sq_le_sq₀ (zero_le_one.trans (one_le_energyWeight P n k))
    (add_nonneg (zero_le_one.trans (one_le_energyWeight Q n k)) (norm_nonneg _))).mp
  have hp := energyWeight_sq P n k
  have hq := energyWeight_sq Q n k
  unfold freeSymbol at hp hq
  nlinarith

theorem energyWeight_sub_le (P Q : Fock.Momentum) (n : ℕ) (k : Fock.Configuration n) :
    |energyWeight P n k - energyWeight Q n k| ≤ ‖P - Q‖ := by
  have hp := energyWeight_le_add P Q n k
  have hq := energyWeight_le_add Q P n k
  rw [norm_sub_rev Q P] at hq
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem reciprocalWeight_sub_le (P Q : Fock.Momentum) (n : ℕ) (k : Fock.Configuration n) :
    ‖reciprocalWeight P n k - reciprocalWeight Q n k‖ ≤ ‖P - Q‖ := by
  have h := MathPhys.normalized_sub_le 1 1 (energyWeight P n k) (energyWeight Q n k)
    (one_le_energyWeight P n k) (zero_lt_one.trans_le (one_le_energyWeight Q n k))
    (by simpa only [abs_one] using one_le_energyWeight Q n k)
  simp only [one_div, sub_self, abs_zero, zero_add] at h
  rw [reciprocalWeight, reciprocalWeight, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact h.trans (energyWeight_sub_le P Q n k)

theorem kineticRatio_sub_le (P Q : Fock.Momentum) (j : Fin 3) (n : ℕ) (k : Fock.Configuration n) :
    |kineticRatio P j n k - kineticRatio Q j n k| ≤ 2 * ‖P - Q‖ := by
  have hb : |kineticSymbol Q j n k| ≤ energyWeight Q n k := by
    apply le_trans _ (norm_le_energyWeight Q n k)
    simpa only [kineticSymbol, PiLp.sub_apply, Real.norm_eq_abs] using
      PiLp.norm_apply_le (Fock.sectorMomentum n k - Q) j
  have h := MathPhys.normalized_sub_le (kineticSymbol P j n k) (kineticSymbol Q j n k)
    (energyWeight P n k) (energyWeight Q n k) (one_le_energyWeight P n k)
    (zero_lt_one.trans_le (one_le_energyWeight Q n k)) hb
  have hd : |kineticSymbol P j n k - kineticSymbol Q j n k| ≤ ‖P - Q‖ := by
    have he : kineticSymbol P j n k - kineticSymbol Q j n k = -(P - Q) j := by
      simp only [kineticSymbol, PiLp.sub_apply]
      ring
    rw [he, abs_neg]
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (P - Q) j
  change |kineticRatio P j n k - kineticRatio Q j n k| ≤ _ at h
  linarith [energyWeight_sub_le P Q n k]

theorem numberRatio_sub_le (P Q : Fock.Momentum) (n : ℕ) (k : Fock.Configuration n) :
    |numberRatio P n k - numberRatio Q n k| ≤ ‖P - Q‖ := by
  have hb : |Real.sqrt (n : ℝ)| ≤ energyWeight Q n k := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (zero_le_one.trans (one_le_energyWeight Q n k))).mp
    rw [Real.sq_sqrt (Nat.cast_nonneg n), energyWeight_sq]
    unfold freeSymbol
    nlinarith [sq_nonneg ‖Fock.sectorMomentum n k - Q‖]
  have h := MathPhys.normalized_sub_le (Real.sqrt n) (Real.sqrt n)
    (energyWeight P n k) (energyWeight Q n k) (one_le_energyWeight P n k)
    (zero_lt_one.trans_le (one_le_energyWeight Q n k)) hb
  simp only [sub_self, abs_zero, zero_add] at h
  exact h.trans (energyWeight_sub_le P Q n k)

end Froehlich.Fiber
