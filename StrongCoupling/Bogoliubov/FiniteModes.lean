module

public import Mathlib.Logic.Equiv.Fin.Basic
public import StrongCoupling.Bogoliubov.QuadraticForm
public import StrongCoupling.Fock.FiniteMode.Squeezing

/-!
# Squeezing the first internal modes

The residual Fock factor contains all translation modes and the remaining
internal modes. The associated correction tends to the full correction
plus three halves.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys StrongCoupling.Pekar
open Fock StrongCoupling.Oscillator Filter
open scoped InnerProductSpace Classical
namespace StrongCoupling.Bogoliubov

/-- Selected internal modes, then translation directions and shifted internal tail. -/
def finiteModeIndex (M : ℕ) : (Fin M ⊕ (Fin 3 ⊕ ℕ)) ≃ (Fin 3 ⊕ ℕ) :=
  (((Equiv.sumAssoc (Fin M) (Fin 3) ℕ).symm.trans
    ((Equiv.sumComm (Fin M) (Fin 3)).sumCongr (Equiv.refl ℕ))).trans
      (Equiv.sumAssoc (Fin 3) (Fin M) ℕ)).trans
        ((Equiv.refl (Fin 3)).sumCongr (finSumNatEquiv M))

@[simp] theorem finiteModeIndex_inl (M : ℕ) (i : Fin M) :
    finiteModeIndex M (Sum.inl i) = Sum.inr i.val := rfl

@[simp] theorem finiteModeIndex_translation (M : ℕ) (j : Fin 3) :
    finiteModeIndex M (Sum.inr (Sum.inl j)) = Sum.inl j := rfl

@[simp] theorem finiteModeIndex_tail (M n : ℕ) :
    finiteModeIndex M (Sum.inr (Sum.inr n)) = Sum.inr (M+n) := rfl

private theorem relabelCoordinates_single_one {I J : Type*} [DecidableEq I] [DecidableEq J]
    (e : I ≃ J) (i : I) :
    relabelCoordinates e (lp.single 2 i (1 : ℂ)) = (lp.single 2 (e i) (1 : ℂ) : lp (fun _ : J => ℂ) 2) := by
  apply lp.ext
  funext j
  rw [relabelCoordinates_apply]
  by_cases hj : j = e i
  · subst j
    simp
  · have hi : e.symm j ≠ i := by
      intro h
      apply hj
      simpa only [Equiv.apply_symm_apply] using congrArg e h
    simp [lp.single_apply, hj, hi]

/-- The same one-particle basis, reindexed by existing lp unitaries. -/
def finiteModeBasis (M : ℕ) : HilbertBasis (Fin M ⊕ (Fin 3 ⊕ ℕ)) ℂ OneParticleSpace :=
  HilbertBasis.ofRepr (hessianComplexBasis.repr.trans (relabelCoordinates (finiteModeIndex M).symm))

theorem finiteModeBasis_apply (M : ℕ) (i : Fin M ⊕ (Fin 3 ⊕ ℕ)) :
    finiteModeBasis M i = hessianComplexBasis (finiteModeIndex M i) := by
  apply (finiteModeBasis M).repr.injective
  rw [(finiteModeBasis M).repr_self]
  change lp.single 2 i (1 : ℂ) = relabelCoordinates (finiteModeIndex M).symm
    (hessianComplexBasis.repr (hessianComplexBasis (finiteModeIndex M i)))
  rw [hessianComplexBasis.repr_self, relabelCoordinates_single_one]
  simp only [Equiv.symm_apply_apply]

@[simp] theorem finiteModeBasis_inl (M : ℕ) (i : Fin M) :
    finiteModeBasis M (Sum.inl i) = hessianComplexBasis (Sum.inr i.val) := by
  rw [finiteModeBasis_apply, finiteModeIndex_inl]

def finiteModeCoupling (M : ℕ) (i : Fin M) : ℝ := internalResponseEigenvalue i.val

lemma finiteModeCoupling_lt_one (M : ℕ) (i : Fin M) : finiteModeCoupling M i < 1 :=
  internalResponseEigenvalue_lt_one i.val

/-- The finite-mode expression agrees with the Hessian truncation. -/
theorem finiteModeQuadraticEnergy_eq (M : ℕ) (u : Space) :
    finiteModeQuadraticEnergy (finiteModeBasis M) (finiteModeCoupling M) u =
      truncatedQuadraticEnergy M u := by
  have hsum : (∑ j ∈ quadraticCutoff M,
      quadraticFieldWeight j * ‖numberEnergy.fieldMap (hessianComplexBasis j) u‖ ^ 2) =
      ∑ i : Fin M, finiteModeCoupling M i *
        ‖numberEnergy.fieldMap (finiteModeBasis M (Sum.inl i)) u‖ ^ 2 := by
    unfold quadraticCutoff
    rw [Finset.sum_image]
    · change (∑ n ∈ Finset.range M, internalResponseEigenvalue n *
        ‖numberEnergy.fieldMap (hessianComplexBasis (Sum.inr n)) u‖ ^ 2) = _
      rw [Finset.sum_range (fun n => internalResponseEigenvalue n *
        ‖numberEnergy.fieldMap (hessianComplexBasis (Sum.inr n)) u‖ ^ 2)]
      apply Finset.sum_congr rfl
      intro i _
      rw [finiteModeBasis_inl]
      rfl
    · intro i _ j _ h
      exact Sum.inr.inj h
  unfold finiteModeQuadraticEnergy truncatedQuadraticEnergy truncatedNumberQuadraticEnergy truncatedFieldEnergy
  rw [hsum]

/-- The finite squeezing unitary on the Fock carrier. -/
def finiteSqueezing (M : ℕ) : Space ≃ₗᵢ[ℂ] Space :=
  finiteModePhysicalDilation (finiteModeBasis M) (finiteModeCoupling M) (finiteModeCoupling_lt_one M)

/-- The finite Bogoliubov shift, distinct from the number-graph product bound. -/
def finiteBogoliubovCorrection (M : ℕ) : ℝ :=
  (1/2 : ℝ) * (∑ i : Fin M, (Real.sqrt (1-finiteModeCoupling M i)-1))

lemma finiteBogoliubovCorrection_eq_sum (M : ℕ) :
    finiteBogoliubovCorrection M =
      (1/2 : ℝ) * (∑ n ∈ Finset.range M, (internalModeFrequency n-1)) := by
  unfold finiteBogoliubovCorrection
  rw [Finset.sum_range (fun n => internalModeFrequency n-1)]
  rfl

/-- The exact constant, including the three translation modes' +3/2 correction. -/
theorem finiteBogoliubovCorrection_tendsto :
    Tendsto finiteBogoliubovCorrection atTop (nhds (bogoliubovCorrection + 3/2)) := by
  have hp : Tendsto (fun M => ∑ n ∈ Finset.range M, (internalModeFrequency n-1)) atTop
      (nhds (∑' n, (internalModeFrequency n-1))) :=
    internalModeFrequency_shift_summable.hasSum.tendsto_sum_nat
  have he : finiteBogoliubovCorrection =
      (fun M => (1/2 : ℝ) * (∑ n ∈ Finset.range M, (internalModeFrequency n-1))) :=
    funext finiteBogoliubovCorrection_eq_sum
  have hc : (1/2 : ℝ) * (∑' n, (internalModeFrequency n-1)) = bogoliubovCorrection + 3/2 := by
    have h := bogoliubovCorrection_eq_series
    linarith
  rw [he]
  simpa only [hc] using hp.const_mul (1/2 : ℝ)

end StrongCoupling.Bogoliubov

end
