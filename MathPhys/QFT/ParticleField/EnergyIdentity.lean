module

public import MathPhys.QFT.ParticleField.EnergyAction

/-!
# The physical free energy norm identity

The squared coordinate norm is exactly the sum of the three electron
momentum norms, the square-root number norm, and the physical norm.
The proof uses the literal scalar coefficients, sums over particle
sectors, and integrates over electron momentum. Fourier unitarity then
gives the identity in the position representation.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace ParticleField

theorem energy_sector_identity (p : Fock.Momentum) (u : Fock.Space) (n : ℕ) :
    (∑ j : Fin 3, ‖momentumMap p j u n‖ ^ 2) + ‖numberMap p u n‖ ^ 2 +
      ‖reciprocalMap p u n‖ ^ 2 = ‖u n‖ ^ 2 := by
  have hm (j : Fin 3) : ‖momentumMap p j u n‖ ^ 2 =
      (p j) ^ 2 * ‖reciprocalMap p u n‖ ^ 2 := by
    rw [momentumMap_eq]
    change ‖(p j : ℂ) • reciprocalMap p u n‖ ^ 2 = _
    rw [norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hn : ‖numberMap p u n‖ ^ 2 = (n : ℝ) * ‖reciprocalMap p u n‖ ^ 2 := by
    rw [numberMap_eq, norm_smul, mul_pow, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]
  have he : (energyWeight p n : ℂ) • reciprocalMap p u n = u n := by
    rw [reciprocalMap_apply, smul_smul]
    simp [reciprocalWeight, (energyWeight_pos p n).ne']
  have hs : energyWeight p n ^ 2 * ‖reciprocalMap p u n‖ ^ 2 = ‖u n‖ ^ 2 := by
    have h := congrArg (fun w : Fock.Sector n => ‖w‖ ^ 2) he
    rw [norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
    exact h
  simp_rw [hm]
  rw [← Finset.sum_mul, ← EuclideanSpace.real_norm_sq_eq, hn]
  rw [energyWeight_sq] at hs
  nlinarith only [hs]

theorem energy_map_identity (p : Fock.Momentum) (u : Fock.Space) :
    (∑ j : Fin 3, ‖momentumMap p j u‖ ^ 2) + ‖numberMap p u‖ ^ 2 +
      ‖reciprocalMap p u‖ ^ 2 = ‖u‖ ^ 2 := by
  have hm (j : Fin 3) : Summable (fun n => ‖momentumMap p j u n‖ ^ 2) :=
    (lp.memℓp_two_iff_sq _).mp (momentumMap p j u).property
  have hms : Summable (fun n => ∑ j : Fin 3, ‖momentumMap p j u n‖ ^ 2) :=
    summable_sum (fun j _ => hm j)
  have hn : Summable (fun n => ‖numberMap p u n‖ ^ 2) :=
    (lp.memℓp_two_iff_sq _).mp (numberMap p u).property
  have hr : Summable (fun n => ‖reciprocalMap p u n‖ ^ 2) :=
    (lp.memℓp_two_iff_sq _).mp (reciprocalMap p u).property
  have hsum : (∑' n, ∑ j : Fin 3, ‖momentumMap p j u n‖ ^ 2) =
      ∑ j : Fin 3, ‖momentumMap p j u‖ ^ 2 := by
    rw [Summable.tsum_finsetSum (fun j _ => hm j)]
    simp_rw [← Fock.norm_sq_eq_tsum]
  rw [← hsum, Fock.norm_sq_eq_tsum (numberMap p u),
    Fock.norm_sq_eq_tsum (reciprocalMap p u), ← hms.tsum_add hn,
    ← (hms.add hn).tsum_add hr]
  simp_rw [energy_sector_identity]
  exact (Fock.norm_sq_eq_tsum u).symm

theorem energy_multiplier_identity (u : Space) :
    (∑ j : Fin 3, ‖(momentumField j).toL2 u‖ ^ 2) + ‖numberField.toL2 u‖ ^ 2 +
      ‖reciprocalField.toL2 u‖ ^ 2 = ‖u‖ ^ 2 := by
  have hm (j : Fin 3) : Integrable (fun p => ‖(momentumField j).toL2 u p‖ ^ 2) volume :=
    (Lp.memLp ((momentumField j).toL2 u)).integrable_norm_pow (p := 2) (by norm_num)
  have hn : Integrable (fun p => ‖numberField.toL2 u p‖ ^ 2) volume :=
    (Lp.memLp (numberField.toL2 u)).integrable_norm_pow (p := 2) (by norm_num)
  have hr : Integrable (fun p => ‖reciprocalField.toL2 u p‖ ^ 2) volume :=
    (Lp.memLp (reciprocalField.toL2 u)).integrable_norm_pow (p := 2) (by norm_num)
  have hms := integrable_finsetSum Finset.univ (fun j _ => hm j)
  simp_rw [MathPhys.L2.norm_sq (𝕜 := ℂ)]
  rw [← integral_finsetSum Finset.univ (fun j _ => hm j)]
  apply Eq.trans (congrArg (fun r : ℝ => r + ∫ p, ‖reciprocalField.toL2 u p‖ ^ 2)
    (integral_add hms hn).symm)
  apply Eq.trans (integral_add (hms.add hn) hr).symm
  apply integral_congr_ae
  have hma : ∀ᵐ p ∂volume, ∀ j : Fin 3,
      (momentumField j).toL2 u p = momentumMap p j (u p) := by
    rw [ae_all_iff]
    exact fun j => (momentumField j).toL2_apply u
  filter_upwards [hma, numberField.toL2_apply u, reciprocalField.toL2_apply u]
    with p hmp hnp hrp
  simp only [Pi.add_apply, hmp, hnp, hrp]
  exact energy_map_identity p (u p)

/-- The complete norm is precisely physical kinetic energy, number energy, and norm. -/
theorem energy_norm_identity (u : EnergySpace) :
    (∑ j : Fin 3, ‖momentumAction j u‖ ^ 2) + ‖numberAction u‖ ^ 2 +
      ‖energyEmbedding u‖ ^ 2 = ‖u‖ ^ 2 := by
  simp_rw [momentumAction_norm, numberAction_norm, energyEmbedding_norm]
  exact (energy_multiplier_identity (energyCoordinates u)).trans
    (congrArg (fun r : ℝ => r ^ 2) (energyCoordinates.norm_map u))

theorem freeForm_physical_energy (u : EnergySpace) :
    freeForm.diagonal u = (∑ j : Fin 3, ‖momentumAction j u‖ ^ 2) + ‖numberAction u‖ ^ 2 := by
  rw [freeForm_diagonal]
  linarith [energy_norm_identity u]

end ParticleField
