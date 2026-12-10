module

public import Froehlich.Fiber.Kinetic

/-!
# The physical free energy identity

The coordinate norm splits exactly into the physical norm, the three
squared shifted momentum norms, and the number energy. The proof first
integrates the pointwise identity in each sector, then sums the integrable
sector energies. This identifies the closed free form with
`(P - P_f)² + N` on the complete energy domain.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped InnerProductSpace

namespace Froehlich.Fiber

/-- The free energy decomposition in each physical particle sector. -/
theorem energy_sector_identity (P : Fock.Momentum) (u : EnergySpace P) (n : ℕ) :
    (∑ j : Fin 3, ‖kinetic P j u n‖ ^ 2) +
      (n : ℝ) * ‖energyEmbedding P u n‖ ^ 2 + ‖energyEmbedding P u n‖ ^ 2 =
      ‖energyCoordinates P u n‖ ^ 2 := by
  let ψ := Fock.sectorEmbedding n (energyEmbedding P u n)
  have hi (j : Fin 3) := Fock.real_product_norm_sq n (kineticSymbol P j n)
    (energyEmbedding P u n) (kinetic P j u n) (kinetic_ae P j u n)
  have hψ : Integrable (fun k => ‖ψ k‖ ^ 2) (Fock.sectorMeasure n) :=
    (Lp.memLp ψ).integrable_norm_pow (p := 2) (by norm_num)
  have hsum : Integrable (fun k => ∑ j : Fin 3, kineticSymbol P j n k ^ 2 * ‖ψ k‖ ^ 2)
      (Fock.sectorMeasure n) := integrable_finsetSum Finset.univ (fun j _ => (hi j).1)
  have hs : (∑ j : Fin 3, ‖kinetic P j u n‖ ^ 2) =
      ∫ k, ∑ j : Fin 3, kineticSymbol P j n k ^ 2 * ‖ψ k‖ ^ 2 ∂Fock.sectorMeasure n := by
    calc
      _ = ∑ j : Fin 3, ∫ k, kineticSymbol P j n k ^ 2 * ‖ψ k‖ ^ 2 ∂Fock.sectorMeasure n :=
        Finset.sum_congr rfl (fun j _ => (hi j).2)
      _ = _ := (integral_finsetSum Finset.univ (fun j _ => (hi j).1)).symm
  rw [hs, Fock.sector_norm_sq n (energyEmbedding P u n),
    Fock.sector_norm_sq n (energyCoordinates P u n)]
  change (∫ k, ∑ j : Fin 3, kineticSymbol P j n k ^ 2 * ‖ψ k‖ ^ 2 ∂Fock.sectorMeasure n) +
    (n : ℝ) * (∫ k, ‖ψ k‖ ^ 2 ∂Fock.sectorMeasure n) +
    (∫ k, ‖ψ k‖ ^ 2 ∂Fock.sectorMeasure n) = _
  rw [← integral_const_mul]
  apply Eq.trans (congrArg (fun r : ℝ => r + ∫ k, ‖ψ k‖ ^ 2 ∂Fock.sectorMeasure n)
    (integral_add hsum (hψ.const_mul (n : ℝ))).symm)
  apply Eq.trans (integral_add (hsum.add (hψ.const_mul (n : ℝ))) hψ).symm
  apply integral_congr_ae
  filter_upwards [sectorEnergyEmbedding_weighted_ae P n (energyCoordinates P u n)] with k hk
  dsimp only [Pi.add_apply]
  change (energyWeight P n k : ℂ) • ψ k = Fock.sectorEmbedding n (energyCoordinates P u n) k at hk
  rw [← hk, norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, energyWeight_sq]
  rw [← Finset.sum_mul]
  have he : (∑ j : Fin 3, kineticSymbol P j n k ^ 2) = ‖Fock.sectorMomentum n k - P‖ ^ 2 := by
    simpa only [kineticSymbol, PiLp.sub_apply] using
      (EuclideanSpace.real_norm_sq_eq (Fock.sectorMomentum n k - P)).symm
  rw [he]
  unfold freeSymbol
  ring

/-- The complete energy norm is precisely kinetic, number, and physical norm. -/
theorem energy_norm_identity (P : Fock.Momentum) (u : EnergySpace P) :
    (∑ j : Fin 3, ‖kinetic P j u‖ ^ 2) + ‖numberAction P u‖ ^ 2 +
      ‖energyEmbedding P u‖ ^ 2 = ‖u‖ ^ 2 := by
  have hd (j : Fin 3) : Summable (fun n => ‖kinetic P j u n‖ ^ 2) :=
    (lp.memℓp_two_iff_sq _).mp (kinetic P j u).property
  have hds : Summable (fun n => ∑ j : Fin 3, ‖kinetic P j u n‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun n => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
      (fun n => by
        have he := energy_sector_identity P u n
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg ‖energyEmbedding P u n‖),
          sq_nonneg ‖energyEmbedding P u n‖])
      ((lp.memℓp_two_iff_sq _).mp (energyCoordinates P u).property)
  have hn := (Fock.numberRoot_domain_iff (energyEmbedding P u)).mp (energyEmbedding_mem_numberRoot P u)
  have hj := (lp.memℓp_two_iff_sq _).mp (energyEmbedding P u).property
  have hsum : (∑' n, ∑ j : Fin 3, ‖kinetic P j u n‖ ^ 2) =
      ∑ j : Fin 3, ‖kinetic P j u‖ ^ 2 := by
    rw [Summable.tsum_finsetSum (fun j _ => hd j)]
    simp_rw [← Fock.norm_sq_eq_tsum]
  rw [← hsum, ← numberInput_action, Fock.numberRoot_norm_sq, numberInput_coe,
    Fock.norm_sq_eq_tsum (energyEmbedding P u),
    ← Summable.tsum_add hds hn, ← Summable.tsum_add (hds.add hn) hj]
  simp_rw [energy_sector_identity]
  rw [← Fock.norm_sq_eq_tsum, LinearIsometryEquiv.norm_map]

/-- The literal fiber energy instantiates the model-independent kinetic-energy interface. -/
def kineticEnergy (P : Fock.Momentum) : Fock.KineticEnergy (EnergySpace P) (Fin 3) where
  energy := freeEnergyForm P
  numberInput := numberInput P
  numberInput_coe := numberInput_coe P
  momentum j := (kinetic P j).toLinearMap
  energy_identity u := by
    change (freeForm P).diagonal u =
      (∑ j : Fin 3, ‖kinetic P j u‖ ^ 2) + ‖Fock.numberPower (1 / 2) (numberInput P u)‖ ^ 2
    rw [freeForm_diagonal, numberInput_action]
    linarith [energy_norm_identity P u]

end Froehlich.Fiber
