module

public import Froehlich.Gross.Cutoff
public import MathPhys.QFT.Fock.WeylContinuity

/-!
# The fiber Gross unitary

The Gross transform is the actual Fock Weyl displacement by `-b`, where
`b` is the negative high-momentum dressing coefficient. Its inverse is
the displacement by `b`. Finite ultraviolet cutoffs converge strongly
on the full Fock space to this unitary.
-/

@[expose] public section

noncomputable section

open Filter
open scoped NNReal Topology

namespace Froehlich.Fiber.Gross

/-- The unitary taking the interacting fiber to its dressed representation. -/
def unitary (α : ℝ≥0) (K : ℝ) (hK : 0 < K) : Fock.Space ≃ₗᵢ[ℂ] Fock.Space :=
  Fock.weyl (-Froehlich.Gross.coefficientL2 α K hK)

theorem unitary_symm (α : ℝ≥0) (K : ℝ) (hK : 0 < K) (u : Fock.Space) :
    (unitary α K hK).symm u = Fock.weyl (Froehlich.Gross.coefficientL2 α K hK) u := by
  rw [unitary, Fock.weyl_symm, neg_neg]

/-- The finite ultraviolet displacement, with the same sign convention. -/
def cutoffUnitary (α : ℝ≥0) (K : ℝ) (hK : 0 < K) (Λ : ℝ) :
    Fock.Space ≃ₗᵢ[ℂ] Fock.Space :=
  Fock.weyl (-Froehlich.Gross.cutoffCoefficientL2 α K hK Λ)

theorem cutoffUnitary_tendsto (α : ℝ≥0) (K : ℝ) (hK : 0 < K) (u : Fock.Space) :
    Tendsto (fun Λ => cutoffUnitary α K hK Λ u) atTop (𝓝 (unitary α K hK u)) :=
  (Fock.weyl_continuous u).continuousAt.tendsto.comp
    (Froehlich.Gross.cutoffCoefficientL2_tendsto α K hK).neg

theorem cutoffUnitary_symm_tendsto (α : ℝ≥0) (K : ℝ) (hK : 0 < K) (u : Fock.Space) :
    Tendsto (fun Λ => (cutoffUnitary α K hK Λ).symm u) atTop
      (𝓝 ((unitary α K hK).symm u)) := by
  simp only [cutoffUnitary, unitary, Fock.weyl_symm, neg_neg]
  exact (Fock.weyl_continuous u).continuousAt.tendsto.comp
    (Froehlich.Gross.cutoffCoefficientL2_tendsto α K hK)

end Froehlich.Fiber.Gross
