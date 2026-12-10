module

public import MathPhys.Analysis.Measure.OperatorField

/-!
# Invertible bounded operator fields

Two measurable uniformly bounded fields that are inverse almost
everywhere induce inverse maps on Bochner L². Their resulting bounded
linear equivalence has the literal fiberwise action and inverse action.
The construction uses actual pointwise inverses, with no global inverse
or domain property assumed beyond the stated field identities.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace MathPhys.OperatorField

variable {X E F : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  (M : OperatorField μ E F) (N : OperatorField μ F E)

theorem toL2_leftInverse (h : ∀ᵐ x ∂μ, Function.LeftInverse (N x) (M x)) :
    Function.LeftInverse N.toL2 M.toL2 := by
  intro u
  apply Lp.ext
  filter_upwards [N.toL2_apply (M.toL2 u),M.toL2_apply u,h] with x hn hm hi
  rw [hn,hm,hi]

/-- The bounded equivalence obtained from two actual inverse operator fields. -/
def toL2Equiv (hM : ∀ᵐ x ∂μ, Function.LeftInverse (N x) (M x))
    (hN : ∀ᵐ x ∂μ, Function.RightInverse (N x) (M x)) :
    Lp E 2 μ ≃L[ℂ] Lp F 2 μ :=
  ContinuousLinearEquiv.equivOfInverse M.toL2 N.toL2
    (M.toL2_leftInverse N hM) (N.toL2_leftInverse M hN)

theorem toL2Equiv_apply (hM : ∀ᵐ x ∂μ, Function.LeftInverse (N x) (M x))
    (hN : ∀ᵐ x ∂μ, Function.RightInverse (N x) (M x)) (u : Lp E 2 μ) :
    M.toL2Equiv N hM hN u = M.toL2 u := rfl

theorem toL2Equiv_symm_apply (hM : ∀ᵐ x ∂μ, Function.LeftInverse (N x) (M x))
    (hN : ∀ᵐ x ∂μ, Function.RightInverse (N x) (M x)) (u : Lp F 2 μ) :
    (M.toL2Equiv N hM hN).symm u = N.toL2 u := rfl

theorem toL2Equiv_ae (hM : ∀ᵐ x ∂μ, Function.LeftInverse (N x) (M x))
    (hN : ∀ᵐ x ∂μ, Function.RightInverse (N x) (M x)) (u : Lp E 2 μ) :
    M.toL2Equiv N hM hN u =ᵐ[μ] fun x => M x (u x) := M.toL2_apply u

theorem toL2Equiv_symm_ae (hM : ∀ᵐ x ∂μ, Function.LeftInverse (N x) (M x))
    (hN : ∀ᵐ x ∂μ, Function.RightInverse (N x) (M x)) (u : Lp F 2 μ) :
    (M.toL2Equiv N hM hN).symm u =ᵐ[μ] fun x => N x (u x) := N.toL2_apply u

end MathPhys.OperatorField
