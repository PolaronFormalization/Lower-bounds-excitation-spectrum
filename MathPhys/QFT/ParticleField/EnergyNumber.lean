module

public import MathPhys.QFT.ParticleField.EnergyAction
public import MathPhys.Analysis.Fourier.Map

/-!
# The physical square-root number action

Fourier transform acts only on the particle variable and commutes with
each bounded sector projection. The normalized momentum-space number
action therefore gives the actual square-root number action almost
everywhere in particle position. The domain statement uses the full
sector summability condition, and its action is a global L² vector.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace ParticleField

theorem numberAction_sector (u : EnergySpace) (n : ℕ) :
    (lp.evalCLM ℂ Fock.Sector 2 n).compLp (numberAction u) =
      (Real.sqrt n : ℂ) • (lp.evalCLM ℂ Fock.Sector 2 n).compLp (energyEmbedding u) := by
  let T := lp.evalCLM ℂ Fock.Sector 2 n
  have hm : T.compLp (numberField.toL2 (energyCoordinates u)) =
      (Real.sqrt n : ℂ) • T.compLp (reciprocalField.toL2 (energyCoordinates u)) := by
    apply Lp.ext
    filter_upwards [T.coeFn_compLp (numberField.toL2 (energyCoordinates u)),
      T.coeFn_compLp (reciprocalField.toL2 (energyCoordinates u)),
      Lp.coeFn_smul (Real.sqrt n : ℂ) (T.compLp (reciprocalField.toL2 (energyCoordinates u))),
      numberField.toL2_apply (energyCoordinates u), reciprocalField.toL2_apply (energyCoordinates u)]
      with p hn hj hs hn' hj'
    rw [hn, hs, Pi.smul_apply, hj, hn', hj']
    exact numberMap_eq p (energyCoordinates u p) n
  have h := congrArg (MathPhys.L2.physicalFourier Fock.Momentum (Fock.Sector n)).symm hm
  rw [MathPhys.L2.physicalFourier_symm_map, map_smul,
    MathPhys.L2.physicalFourier_symm_map] at h
  exact h

/-- The square-root number action holds simultaneously in all sectors almost everywhere. -/
theorem numberAction_ae (u : EnergySpace) :
    ∀ᵐ x ∂volume, ∀ n : ℕ,
      numberAction u x n = (Real.sqrt n : ℂ) • energyEmbedding u x n := by
  rw [ae_all_iff]
  intro n
  let T := lp.evalCLM ℂ Fock.Sector 2 n
  have h := numberAction_sector u n
  filter_upwards [T.coeFn_compLp (numberAction u), T.coeFn_compLp (energyEmbedding u),
    Lp.coeFn_smul (Real.sqrt n : ℂ) (T.compLp (energyEmbedding u))] with x hn hj hs
  have hx := congrArg (fun w : Lp (Fock.Sector n) 2 (volume : Measure Fock.Momentum) => w x) h
  rw [hs, Pi.smul_apply, hj, hn] at hx
  exact hx

/-- Physical energy vectors belong to the exact number-root domain in position space. -/
theorem energyEmbedding_mem_numberRoot (u : EnergySpace) :
    ∀ᵐ x ∂volume, energyEmbedding u x ∈ (Fock.numberPower (1 / 2)).domain := by
  filter_upwards [numberAction_ae u] with x hx
  rw [Fock.numberRoot_domain_iff]
  have h := (lp.memℓp_two_iff_sq _).mp (numberAction u x).property
  apply h.congr
  intro n
  rw [hx, norm_smul, mul_pow, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]

/-- The global L² number action represents the actual pointwise operator graph. -/
theorem numberAction_graph (u : EnergySpace) :
    ∀ᵐ x ∂volume, (energyEmbedding u x, numberAction u x) ∈
      (Fock.numberPower (1 / 2)).graph := by
  filter_upwards [numberAction_ae u, energyEmbedding_mem_numberRoot u] with x hx hd
  apply (Fock.numberPower (1 / 2)).mem_graph_iff.mpr
  refine ⟨⟨energyEmbedding u x, hd⟩, rfl, ?_⟩
  apply lp.ext
  funext n
  exact (Fock.numberRoot_apply _ n).trans (hx n).symm

end ParticleField
