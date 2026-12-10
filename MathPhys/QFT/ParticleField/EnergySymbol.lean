module

public import MathPhys.QFT.ParticleField.Basic
public import MathPhys.Analysis.Spaces.WeightedEstimates
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Free particle-field energy weights

In particle momentum `p` and phonon sector `n`, the free energy is
`‖p‖² + n`. Its shifted square-root weight is `√(1 + ‖p‖² + n)`.
The reciprocal and normalized momentum and number coefficients are
uniformly bounded and Lipschitz in `p`, independently of `n`.
These coefficients involve no total-momentum or model-specific data.
-/

@[expose] public section

noncomputable section

namespace ParticleField

def energyWeight (p : Fock.Momentum) (n : ℕ) : ℝ :=
  Real.sqrt (1 + ‖p‖ ^ 2 + n)

theorem one_le_energyWeight (p : Fock.Momentum) (n : ℕ) : 1 ≤ energyWeight p n := by
  apply Real.le_sqrt_of_sq_le
  nlinarith [sq_nonneg ‖p‖, Nat.cast_nonneg (α := ℝ) n]

theorem energyWeight_pos (p : Fock.Momentum) (n : ℕ) : 0 < energyWeight p n :=
  zero_lt_one.trans_le (one_le_energyWeight p n)

theorem energyWeight_sq (p : Fock.Momentum) (n : ℕ) :
    energyWeight p n ^ 2 = 1 + ‖p‖ ^ 2 + n :=
  Real.sq_sqrt (by positivity)

theorem norm_le_energyWeight (p : Fock.Momentum) (n : ℕ) : ‖p‖ ≤ energyWeight p n := by
  apply (sq_le_sq₀ (norm_nonneg _) (energyWeight_pos p n).le).mp
  rw [energyWeight_sq]
  linarith [Nat.cast_nonneg (α := ℝ) n]

theorem sqrt_number_le_energyWeight (p : Fock.Momentum) (n : ℕ) :
    Real.sqrt n ≤ energyWeight p n := by
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (energyWeight_pos p n).le).mp
  rw [Real.sq_sqrt (Nat.cast_nonneg n), energyWeight_sq]
  nlinarith [sq_nonneg ‖p‖]

theorem energyWeight_le_add (p q : Fock.Momentum) (n : ℕ) :
    energyWeight p n ≤ energyWeight q n + ‖p - q‖ := by
  have hn : ‖p‖ ≤ ‖q‖ + ‖p - q‖ := by
    simpa only [norm_sub_rev q p] using norm_le_norm_add_norm_sub q p
  have hs := mul_self_le_mul_self (norm_nonneg _) hn
  have hm := mul_le_mul_of_nonneg_right (norm_le_energyWeight q n) (norm_nonneg (p - q))
  apply (sq_le_sq₀ (energyWeight_pos p n).le
    (add_nonneg (energyWeight_pos q n).le (norm_nonneg _))).mp
  have hp := energyWeight_sq p n
  have hq := energyWeight_sq q n
  nlinarith

theorem energyWeight_sub_le (p q : Fock.Momentum) (n : ℕ) :
    |energyWeight p n - energyWeight q n| ≤ ‖p - q‖ := by
  have hp := energyWeight_le_add p q n
  have hq := energyWeight_le_add q p n
  rw [norm_sub_rev q p] at hq
  exact abs_le.mpr ⟨by linarith, by linarith⟩

def reciprocalWeight (p : Fock.Momentum) (n : ℕ) : ℝ := (energyWeight p n)⁻¹

def momentumRatio (p : Fock.Momentum) (j : Fin 3) (n : ℕ) : ℝ := p j / energyWeight p n

def numberRatio (p : Fock.Momentum) (n : ℕ) : ℝ := Real.sqrt n / energyWeight p n

theorem reciprocalWeight_bound (p : Fock.Momentum) (n : ℕ) : |reciprocalWeight p n| ≤ 1 := by
  rw [reciprocalWeight, abs_of_nonneg (inv_nonneg.mpr (energyWeight_pos p n).le)]
  exact inv_le_one_of_one_le₀ (one_le_energyWeight p n)

theorem momentumRatio_bound (p : Fock.Momentum) (j : Fin 3) (n : ℕ) :
    |momentumRatio p j n| ≤ 1 := by
  rw [momentumRatio, abs_div, abs_of_pos (energyWeight_pos p n)]
  apply (div_le_one (energyWeight_pos p n)).mpr
  have hpj : |p j| ≤ ‖p‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le p j
  exact hpj.trans (norm_le_energyWeight p n)

theorem numberRatio_bound (p : Fock.Momentum) (n : ℕ) : |numberRatio p n| ≤ 1 := by
  rw [numberRatio, abs_div, abs_of_nonneg (Real.sqrt_nonneg _),
    abs_of_pos (energyWeight_pos p n)]
  exact (div_le_one (energyWeight_pos p n)).mpr (sqrt_number_le_energyWeight p n)

theorem reciprocalWeight_sub_le (p q : Fock.Momentum) (n : ℕ) :
    |reciprocalWeight p n - reciprocalWeight q n| ≤ ‖p - q‖ := by
  have h := MathPhys.normalized_sub_le 1 1 (energyWeight p n) (energyWeight q n)
    (one_le_energyWeight p n) (energyWeight_pos q n)
    (by simpa only [abs_one] using one_le_energyWeight q n)
  simp only [one_div, sub_self, abs_zero, zero_add] at h
  exact h.trans (energyWeight_sub_le p q n)

theorem momentumRatio_sub_le (p q : Fock.Momentum) (j : Fin 3) (n : ℕ) :
    |momentumRatio p j n - momentumRatio q j n| ≤ 2 * ‖p - q‖ := by
  have hqj : |q j| ≤ ‖q‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le q j
  have hb : |q j| ≤ energyWeight q n := hqj.trans (norm_le_energyWeight q n)
  have hd : |p j - q j| ≤ ‖p - q‖ := by
    simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (p - q) j
  have h := MathPhys.normalized_sub_le (p j) (q j) (energyWeight p n) (energyWeight q n)
    (one_le_energyWeight p n) (energyWeight_pos q n) hb
  change |momentumRatio p j n - momentumRatio q j n| ≤ _ at h
  linarith [energyWeight_sub_le p q n]

theorem numberRatio_sub_le (p q : Fock.Momentum) (n : ℕ) :
    |numberRatio p n - numberRatio q n| ≤ ‖p - q‖ := by
  have hb : |Real.sqrt n| ≤ energyWeight q n := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact sqrt_number_le_energyWeight q n
  have h := MathPhys.normalized_sub_le (Real.sqrt n) (Real.sqrt n)
    (energyWeight p n) (energyWeight q n) (one_le_energyWeight p n) (energyWeight_pos q n) hb
  simp only [sub_self, abs_zero, zero_add] at h
  exact h.trans (energyWeight_sub_le p q n)

end ParticleField
