module

public import Froehlich.Fiber.Energy
public import MathPhys.QFT.Fock.KineticEnergy

/-!
# Momentum and number on the fiber energy domain

The shifted momentum components `Σkᵢⱼ - Pⱼ` and the square-root number
operator act boundedly from the complete energy coordinates to Fock space.
Their normalized coefficients are the corresponding symbols divided by
the energy weight. Almost-everywhere identities identify these maps with
their physical actions after the energy embedding.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped InnerProductSpace

namespace Froehlich.Fiber

def kineticSymbol (P : Fock.Momentum) (j : Fin 3) (n : ℕ) (k : Fock.Configuration n) : ℝ :=
  Fock.sectorMomentum n k j - P j

def kineticRatio (P : Fock.Momentum) (j : Fin 3) (n : ℕ) (k : Fock.Configuration n) : ℝ :=
  kineticSymbol P j n k / energyWeight P n k

theorem kineticSymbol_measurable (P : Fock.Momentum) (j : Fin 3) (n : ℕ) :
    Measurable (kineticSymbol P j n) :=
  ((PiLp.continuous_apply (p := 2) (β := fun _ : Fin 3 => ℝ) j).measurable.comp
    (Fock.sectorMomentum_measurable n)).sub measurable_const

theorem kineticRatio_measurable (P : Fock.Momentum) (j : Fin 3) (n : ℕ) :
    Measurable (kineticRatio P j n) :=
  (kineticSymbol_measurable P j n).div (energyWeight_measurable P n)

theorem kineticRatio_bound (P : Fock.Momentum) (j : Fin 3) (n : ℕ) (k : Fock.Configuration n) :
    |kineticRatio P j n k| ≤ 1 := by
  have hc : |kineticSymbol P j n k| ≤ ‖Fock.sectorMomentum n k - P‖ := by
    simpa only [kineticSymbol, PiLp.sub_apply, Real.norm_eq_abs] using
      PiLp.norm_apply_le (Fock.sectorMomentum n k - P) j
  have hw : ‖Fock.sectorMomentum n k - P‖ ≤ energyWeight P n k := by
    apply (sq_le_sq₀ (norm_nonneg _) (zero_le_one.trans (one_le_energyWeight P n k))).mp
    rw [energyWeight_sq]
    unfold freeSymbol
    linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [kineticRatio, abs_div, abs_of_nonneg (zero_le_one.trans (one_le_energyWeight P n k))]
  exact (div_le_one (zero_lt_one.trans_le (one_le_energyWeight P n k))).mpr (hc.trans hw)

theorem kineticRatio_permutation (P : Fock.Momentum) (j : Fin 3) (n : ℕ)
    (τ : Equiv.Perm (Fin n)) (k : Fock.Configuration n) :
    kineticRatio P j n (fun i => k (τ i)) = kineticRatio P j n k := by
  simp only [kineticRatio, kineticSymbol, Fock.sectorMomentum_permutation, energyWeight_permutation]

def kineticSector (P : Fock.Momentum) (j : Fin 3) (n : ℕ) : Fock.Sector n →L[ℂ] Fock.Sector n :=
  Fock.sectorMultiplier n (fun k => (kineticRatio P j n k : ℂ))
    (Complex.continuous_ofReal.measurable.comp (kineticRatio_measurable P j n))
    (fun τ k => congrArg (fun r : ℝ => (r : ℂ)) (kineticRatio_permutation P j n τ k))
    (C := 1) (fun k => by simpa only [Complex.norm_real, Real.norm_eq_abs] using kineticRatio_bound P j n k)

theorem kineticSector_norm (P : Fock.Momentum) (j : Fin 3) (n : ℕ) : ‖kineticSector P j n‖ ≤ 1 :=
  Fock.sectorMultiplier_opNorm_le n _ _ _ zero_le_one _

/-- The physical shifted momentum component acting on energy coordinates. -/
def kinetic (P : Fock.Momentum) (j : Fin 3) : EnergySpace P →L[ℂ] Fock.Space :=
  (lp.diagonalMap (kineticSector P j) zero_le_one (kineticSector_norm P j)).comp
    (energyCoordinates P).toLinearIsometry.toContinuousLinearMap

theorem kinetic_ae (P : Fock.Momentum) (j : Fin 3) (u : EnergySpace P) (n : ℕ) :
    (fun k => (kineticSymbol P j n k : ℂ) •
      Fock.sectorEmbedding n (energyEmbedding P u n) k) =ᵐ[Fock.sectorMeasure n]
      Fock.sectorEmbedding n (kinetic P j u n) := by
  have hd := Fock.sectorMultiplier_ae n (fun k => (kineticRatio P j n k : ℂ))
    (Complex.continuous_ofReal.measurable.comp (kineticRatio_measurable P j n))
    (fun τ k => congrArg (fun r : ℝ => (r : ℂ)) (kineticRatio_permutation P j n τ k))
    (C := 1) (fun k => by simpa only [Complex.norm_real, Real.norm_eq_abs] using kineticRatio_bound P j n k)
    (energyCoordinates P u n)
  filter_upwards [sectorEnergyEmbedding_weighted_ae P n (energyCoordinates P u n), hd] with k hw hd
  change (energyWeight P n k : ℂ) • Fock.sectorEmbedding n (energyEmbedding P u n) k =
    Fock.sectorEmbedding n (energyCoordinates P u n) k at hw
  change (kineticRatio P j n k : ℂ) • Fock.sectorEmbedding n (energyCoordinates P u n) k =
    Fock.sectorEmbedding n (kinetic P j u n) k at hd
  rw [← hd, ← hw, smul_smul]
  have hn : energyWeight P n k ≠ 0 := ne_of_gt (zero_lt_one.trans_le (one_le_energyWeight P n k))
  rw [← Complex.ofReal_mul, kineticRatio, div_mul_cancel₀ _ hn]

def numberRatio (P : Fock.Momentum) (n : ℕ) (k : Fock.Configuration n) : ℝ :=
  Real.sqrt n / energyWeight P n k

theorem numberRatio_bound (P : Fock.Momentum) (n : ℕ) (k : Fock.Configuration n) :
    |numberRatio P n k| ≤ 1 := by
  have hw : Real.sqrt n ≤ energyWeight P n k := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (zero_le_one.trans (one_le_energyWeight P n k))).mp
    rw [Real.sq_sqrt (Nat.cast_nonneg n), energyWeight_sq]
    unfold freeSymbol
    nlinarith [sq_nonneg ‖Fock.sectorMomentum n k - P‖]
  rw [numberRatio, abs_div, abs_of_nonneg (Real.sqrt_nonneg _),
    abs_of_nonneg (zero_le_one.trans (one_le_energyWeight P n k))]
  exact (div_le_one (zero_lt_one.trans_le (one_le_energyWeight P n k))).mpr hw

def numberSector (P : Fock.Momentum) (n : ℕ) : Fock.Sector n →L[ℂ] Fock.Sector n :=
  Fock.sectorMultiplier n (fun k => (numberRatio P n k : ℂ))
    (Complex.continuous_ofReal.measurable.comp (measurable_const.div (energyWeight_measurable P n)))
    (fun τ k => by simp only [numberRatio, energyWeight_permutation])
    (C := 1) (fun k => by simpa only [Complex.norm_real, Real.norm_eq_abs] using numberRatio_bound P n k)

theorem numberSector_norm (P : Fock.Momentum) (n : ℕ) : ‖numberSector P n‖ ≤ 1 :=
  Fock.sectorMultiplier_opNorm_le n _ _ _ zero_le_one _

theorem numberSector_eq (P : Fock.Momentum) (n : ℕ) (u : Fock.Sector n) :
    numberSector P n u = (Real.sqrt n : ℂ) • sectorEnergyEmbedding P n u := by
  apply (Fock.sectorEmbedding n).injective
  rw [map_smul]
  apply Lp.ext
  have hn := Fock.sectorMultiplier_ae n (fun k => (numberRatio P n k : ℂ))
    (Complex.continuous_ofReal.measurable.comp (measurable_const.div (energyWeight_measurable P n)))
    (fun τ k => by simp only [numberRatio, energyWeight_permutation])
    (C := 1) (fun k => by simpa only [Complex.norm_real, Real.norm_eq_abs] using numberRatio_bound P n k) u
  filter_upwards [hn, sectorEnergyEmbedding_ae P n u,
    Lp.coeFn_smul (Real.sqrt n : ℂ) (Fock.sectorEmbedding n (sectorEnergyEmbedding P n u))]
    with k hn he hs
  change (numberRatio P n k : ℂ) • Fock.sectorEmbedding n u k =
    Fock.sectorEmbedding n (numberSector P n u) k at hn
  simp only [Pi.smul_apply] at hs
  rw [← hn, hs, ← he]
  simp only [smul_smul, numberRatio, reciprocalWeight, div_eq_mul_inv,
    Complex.ofReal_mul, Complex.ofReal_inv]

/-- The square-root number action is bounded on the complete energy domain. -/
def numberAction (P : Fock.Momentum) : EnergySpace P →L[ℂ] Fock.Space :=
  (lp.diagonalMap (numberSector P) zero_le_one (numberSector_norm P)).comp
    (energyCoordinates P).toLinearIsometry.toContinuousLinearMap

theorem numberAction_apply (P : Fock.Momentum) (u : EnergySpace P) (n : ℕ) :
    numberAction P u n = (Real.sqrt n : ℂ) • energyEmbedding P u n :=
  numberSector_eq P n (energyCoordinates P u n)

theorem energyEmbedding_mem_numberRoot (P : Fock.Momentum) (u : EnergySpace P) :
    energyEmbedding P u ∈ (Fock.numberPower (1 / 2)).domain := by
  change Memℓp (fun n : ℕ => (((n : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • energyEmbedding P u n) 2
  have he : (fun n : ℕ => (((n : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • energyEmbedding P u n) =
      (fun n : ℕ => numberAction P u n) := by
    funext n
    rw [numberAction_apply, ← Real.sqrt_eq_rpow]
  rw [he]
  exact lp.memℓp (numberAction P u)

/-- The physical embedding takes values in the actual square-root number domain. -/
def numberInput (P : Fock.Momentum) : EnergySpace P →ₗ[ℂ] Fock.NumberRoot where
  toFun u := ⟨energyEmbedding P u, energyEmbedding_mem_numberRoot P u⟩
  map_add' u v := Subtype.ext (map_add (energyEmbedding P) u v)
  map_smul' c u := Subtype.ext (map_smul (energyEmbedding P) c u)

@[simp] theorem numberInput_coe (P : Fock.Momentum) (u : EnergySpace P) :
    (numberInput P u : Fock.Space) = energyEmbedding P u := rfl

theorem numberInput_action (P : Fock.Momentum) (u : EnergySpace P) :
    Fock.numberPower (1 / 2) (numberInput P u) = numberAction P u := by
  apply lp.ext
  funext n
  rw [Fock.numberRoot_apply, numberAction_apply]
  rfl

end Froehlich.Fiber
