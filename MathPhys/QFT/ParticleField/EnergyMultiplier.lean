module

public import MathPhys.QFT.ParticleField.EnergySymbol
public import MathPhys.Analysis.Operators.ScalarDiagonal
public import MathPhys.Analysis.Measure.OperatorField

/-!
# Normalized free-energy multipliers

At particle momentum `p`, the reciprocal energy weight and the normalized
momentum and square-root number coefficients act diagonally on Fock space.
They are contractions and depend continuously on `p` in operator norm.
The resulting measurable operator fields act on the full momentum L²
space. The reciprocal multiplier is injective and self-adjoint.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace ParticleField

def reciprocalMap (p : Fock.Momentum) : Fock.Space →L[ℂ] Fock.Space :=
  lp.scalarMap (fun n => (reciprocalWeight p n : ℂ)) zero_le_one
    (fun n => by simpa only [Complex.norm_real, Real.norm_eq_abs] using reciprocalWeight_bound p n)

def momentumMap (p : Fock.Momentum) (j : Fin 3) : Fock.Space →L[ℂ] Fock.Space :=
  lp.scalarMap (fun n => (momentumRatio p j n : ℂ)) zero_le_one
    (fun n => by simpa only [Complex.norm_real, Real.norm_eq_abs] using momentumRatio_bound p j n)

def numberMap (p : Fock.Momentum) : Fock.Space →L[ℂ] Fock.Space :=
  lp.scalarMap (fun n => (numberRatio p n : ℂ)) zero_le_one
    (fun n => by simpa only [Complex.norm_real, Real.norm_eq_abs] using numberRatio_bound p n)

@[simp] theorem reciprocalMap_apply (p : Fock.Momentum) (u : Fock.Space) (n : ℕ) :
    reciprocalMap p u n = (reciprocalWeight p n : ℂ) • u n := rfl

@[simp] theorem momentumMap_apply (p : Fock.Momentum) (j : Fin 3) (u : Fock.Space) (n : ℕ) :
    momentumMap p j u n = (momentumRatio p j n : ℂ) • u n := rfl

@[simp] theorem numberMap_apply (p : Fock.Momentum) (u : Fock.Space) (n : ℕ) :
    numberMap p u n = (numberRatio p n : ℂ) • u n := rfl

theorem reciprocalMap_norm_le (p : Fock.Momentum) : ‖reciprocalMap p‖ ≤ 1 :=
  lp.scalarMap_norm_le _ _ _

theorem momentumMap_norm_le (p : Fock.Momentum) (j : Fin 3) : ‖momentumMap p j‖ ≤ 1 :=
  lp.scalarMap_norm_le _ _ _

theorem numberMap_norm_le (p : Fock.Momentum) : ‖numberMap p‖ ≤ 1 :=
  lp.scalarMap_norm_le _ _ _

theorem reciprocalMap_lipschitz : LipschitzWith 1 reciprocalMap := by
  apply LipschitzWith.of_dist_le_mul
  intro p q
  simp only [dist_eq_norm, NNReal.coe_one, one_mul]
  apply lp.scalarMap_sub_norm_le _ _ _ _ _ _ (norm_nonneg _)
  intro n
  simpa only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using
    reciprocalWeight_sub_le p q n

theorem momentumMap_lipschitz (j : Fin 3) : LipschitzWith 2 (fun p => momentumMap p j) := by
  apply LipschitzWith.of_dist_le_mul
  intro p q
  simp only [dist_eq_norm, NNReal.coe_ofNat]
  apply lp.scalarMap_sub_norm_le _ _ _ _ _ _ (by positivity)
  intro n
  simpa only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using
    momentumRatio_sub_le p q j n

theorem numberMap_lipschitz : LipschitzWith 1 numberMap := by
  apply LipschitzWith.of_dist_le_mul
  intro p q
  simp only [dist_eq_norm, NNReal.coe_one, one_mul]
  apply lp.scalarMap_sub_norm_le _ _ _ _ _ _ (norm_nonneg _)
  intro n
  simpa only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using
    numberRatio_sub_le p q n

def reciprocalField : MathPhys.OperatorField (volume : Measure Fock.Momentum) Fock.Space Fock.Space where
  operator := reciprocalMap
  measurable := reciprocalMap_lipschitz.continuous.stronglyMeasurable.aestronglyMeasurable
  bound := 1
  bound_nonneg := zero_le_one
  norm_le := Filter.Eventually.of_forall reciprocalMap_norm_le

def momentumField (j : Fin 3) : MathPhys.OperatorField (volume : Measure Fock.Momentum) Fock.Space Fock.Space where
  operator p := momentumMap p j
  measurable := (momentumMap_lipschitz j).continuous.stronglyMeasurable.aestronglyMeasurable
  bound := 1
  bound_nonneg := zero_le_one
  norm_le := Filter.Eventually.of_forall (fun p => momentumMap_norm_le p j)

def numberField : MathPhys.OperatorField (volume : Measure Fock.Momentum) Fock.Space Fock.Space where
  operator := numberMap
  measurable := numberMap_lipschitz.continuous.stronglyMeasurable.aestronglyMeasurable
  bound := 1
  bound_nonneg := zero_le_one
  norm_le := Filter.Eventually.of_forall numberMap_norm_le

theorem reciprocalMap_injective (p : Fock.Momentum) : Function.Injective (reciprocalMap p) := by
  apply lp.scalarMap_injective _ _ _
  intro n
  exact_mod_cast inv_ne_zero (energyWeight_pos p n).ne'

theorem reciprocalMap_adjoint (p : Fock.Momentum) : (reciprocalMap p).adjoint = reciprocalMap p := by
  apply Eq.symm
  apply (ContinuousLinearMap.eq_adjoint_iff (reciprocalMap p) (reciprocalMap p)).mpr
  intro u v
  exact lp.scalarMap_symmetric (reciprocalWeight p) zero_le_one _ u v

theorem reciprocalField_injective : Function.Injective reciprocalField.toL2 :=
  reciprocalField.toL2_injective (Filter.Eventually.of_forall reciprocalMap_injective)

theorem reciprocalField_adjoint : reciprocalField.toL2.adjoint = reciprocalField.toL2 :=
  reciprocalField.toL2_adjoint_eq (Filter.Eventually.of_forall reciprocalMap_adjoint)

theorem reciprocalField_dense : DenseRange reciprocalField.toL2 := by
  change Dense (reciprocalField.toL2.range : Set Space)
  apply Submodule.dense_iff_topologicalClosure_eq_top.mpr
  apply reciprocalField.toL2.range.topologicalClosure_eq_top_iff.mpr
  rw [reciprocalField.toL2.orthogonal_range, reciprocalField_adjoint]
  exact LinearMap.ker_eq_bot.mpr reciprocalField_injective

end ParticleField
