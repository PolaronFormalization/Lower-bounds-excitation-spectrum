module

public import MathPhys.QFT.ParticleField.EnergyNumber
public import MathPhys.QFT.Fock.NumberEnergy

/-!
# Shifted number coordinates of physical energy vectors

The coefficient `√(n+1) / √(1+‖p‖²+n)` defines a bounded map from
physical energy coordinates to the full L² space. After inverse Fourier
transform it is the actual shifted square-root number action. Applying
the bounded reciprocal number weight recovers the physical vector.
This gives measurable, complete number-domain coordinates for fields
with position-dependent coefficients.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace ParticleField

def shiftedRatio (p : Fock.Momentum) (n : ℕ) : ℝ := Fock.numberWeight n / energyWeight p n

theorem numberWeight_le_energyWeight (p : Fock.Momentum) (n : ℕ) :
    Fock.numberWeight n ≤ energyWeight p n := by
  apply (sq_le_sq₀ (Fock.numberWeight_pos n).le (energyWeight_pos p n).le).mp
  rw [Fock.numberWeight_sq, energyWeight_sq]
  nlinarith [sq_nonneg ‖p‖]

theorem shiftedRatio_bound (p : Fock.Momentum) (n : ℕ) : |shiftedRatio p n| ≤ 1 := by
  rw [shiftedRatio, abs_div, abs_of_pos (Fock.numberWeight_pos n), abs_of_pos (energyWeight_pos p n)]
  exact (div_le_one (energyWeight_pos p n)).mpr (numberWeight_le_energyWeight p n)

theorem shiftedRatio_sub_le (p q : Fock.Momentum) (n : ℕ) :
    |shiftedRatio p n - shiftedRatio q n| ≤ ‖p - q‖ := by
  have hb : |Fock.numberWeight n| ≤ energyWeight q n := by
    rw [abs_of_pos (Fock.numberWeight_pos n)]
    exact numberWeight_le_energyWeight q n
  have h := MathPhys.normalized_sub_le (Fock.numberWeight n) (Fock.numberWeight n)
    (energyWeight p n) (energyWeight q n) (one_le_energyWeight p n) (energyWeight_pos q n) hb
  simp only [sub_self, abs_zero, zero_add] at h
  exact h.trans (energyWeight_sub_le p q n)

def shiftedMap (p : Fock.Momentum) : Fock.Space →L[ℂ] Fock.Space :=
  lp.scalarMap (fun n => (shiftedRatio p n : ℂ)) zero_le_one
    (fun n => by simpa only [Complex.norm_real, Real.norm_eq_abs] using shiftedRatio_bound p n)

@[simp] theorem shiftedMap_apply (p : Fock.Momentum) (u : Fock.Space) (n : ℕ) :
    shiftedMap p u n = (shiftedRatio p n : ℂ) • u n := rfl

theorem shiftedMap_norm_le (p : Fock.Momentum) : ‖shiftedMap p‖ ≤ 1 :=
  lp.scalarMap_norm_le _ _ _

theorem shiftedMap_lipschitz : LipschitzWith 1 shiftedMap := by
  apply LipschitzWith.of_dist_le_mul
  intro p q
  simp only [dist_eq_norm, NNReal.coe_one, one_mul]
  apply lp.scalarMap_sub_norm_le _ _ _ _ _ _ (norm_nonneg _)
  intro n
  simpa only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using shiftedRatio_sub_le p q n

def shiftedField : MathPhys.OperatorField (volume : Measure Fock.Momentum) Fock.Space Fock.Space where
  operator := shiftedMap
  measurable := shiftedMap_lipschitz.continuous.stronglyMeasurable.aestronglyMeasurable
  bound := 1
  bound_nonneg := zero_le_one
  norm_le := Filter.Eventually.of_forall shiftedMap_norm_le

/-- The physical shifted number-root action on the full energy domain. -/
def shiftedAction : EnergySpace →L[ℂ] Space :=
  (MathPhys.L2.physicalFourier Fock.Momentum Fock.Space).symm.toLinearIsometry.toContinuousLinearMap.comp
    (shiftedField.toL2.comp energyCoordinates.toLinearIsometry.toContinuousLinearMap)

theorem shiftedAction_norm_le (u : EnergySpace) : ‖shiftedAction u‖ ≤ ‖u‖ := by
  change ‖(MathPhys.L2.physicalFourier Fock.Momentum Fock.Space).symm
    (shiftedField.toL2 (energyCoordinates u))‖ ≤ ‖u‖
  rw [(MathPhys.L2.physicalFourier Fock.Momentum Fock.Space).symm.norm_map]
  have h := shiftedField.toL2.le_of_opNorm_le shiftedField.toL2_norm_le (energyCoordinates u)
  simpa only [show shiftedField.bound = 1 from rfl, one_mul, energyCoordinates.norm_map] using h

theorem numberEmbedding_shiftedMap (p : Fock.Momentum) (u : Fock.Space) :
    Fock.numberEmbedding (shiftedMap p u) = reciprocalMap p u := by
  apply lp.ext
  funext n
  rw [Fock.numberEmbedding_apply, shiftedMap_apply, reciprocalMap_apply, smul_smul]
  congr 1
  rw [← Complex.ofReal_mul]
  congr 1
  simp [shiftedRatio, reciprocalWeight, div_eq_mul_inv, (Fock.numberWeight_pos n).ne']

/-- Reciprocal number multiplication recovers the literal position-space embedding. -/
theorem numberEmbedding_shiftedAction (u : EnergySpace) :
    Fock.numberEmbedding.compLp (shiftedAction u) = energyEmbedding u := by
  have hm : Fock.numberEmbedding.compLp (shiftedField.toL2 (energyCoordinates u)) =
      reciprocalField.toL2 (energyCoordinates u) := by
    apply Lp.ext
    filter_upwards [Fock.numberEmbedding.coeFn_compLp (shiftedField.toL2 (energyCoordinates u)),
      shiftedField.toL2_apply (energyCoordinates u), reciprocalField.toL2_apply (energyCoordinates u)]
      with p hn hs hj
    rw [hn, hs, hj]
    exact numberEmbedding_shiftedMap p (energyCoordinates u p)
  have h := congrArg (MathPhys.L2.physicalFourier Fock.Momentum Fock.Space).symm hm
  rw [MathPhys.L2.physicalFourier_symm_map] at h
  exact h

/-- A canonical pointwise number-domain input, with no arbitrary domain choices. -/
def numberInput (u : EnergySpace) (x : Fock.Momentum) : Fock.NumberRoot :=
  Fock.numberInput (shiftedAction u x)

theorem numberInput_ae (u : EnergySpace) :
    ∀ᵐ x ∂volume, (numberInput u x : Fock.Space) = energyEmbedding u x := by
  have h := Fock.numberEmbedding.coeFn_compLp (shiftedAction u)
  rw [numberEmbedding_shiftedAction] at h
  filter_upwards [h] with x hx
  exact hx.symm

theorem numberInput_action_ae (u : EnergySpace) :
    ∀ᵐ x ∂volume, Fock.numberPower (1 / 2) (numberInput u x) = numberAction u x := by
  filter_upwards [numberInput_ae u, numberAction_ae u] with x hj hn
  apply lp.ext
  funext n
  rw [Fock.numberRoot_apply, hj]
  exact (hn n).symm

@[simp] theorem numberInput_shifted (u : EnergySpace) (x : Fock.Momentum) :
    Fock.shiftedNumberPower (1 / 2) (Fock.shiftedRootInput (numberInput u x)) = shiftedAction u x :=
  Fock.numberInput_shifted _

end ParticleField
