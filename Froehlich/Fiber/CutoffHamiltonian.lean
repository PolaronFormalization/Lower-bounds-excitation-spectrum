module

public import Froehlich.Fiber.CutoffBounds
public import Froehlich.Fiber.Hamiltonian

/-!
# Ultraviolet cutoff Hamiltonians

The ordinary field with coefficient `1_{‖k‖ ≤ Λ} √α / ‖k‖` perturbs the
free fiber form on its unchanged energy domain. Splitting each cutoff at
the fixed interaction radius gives a relative bound of one half with a
remainder independent of the cutoff. Thus all cutoff Hamiltonians and
the singular Hamiltonian have a common real resolvent parameter.

The operator is constructed from the form. Its self-adjointness, exact
weak graph, domain, and field pairing follow from the representation
theorem, rather than being additional hypotheses.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace NNReal

namespace Froehlich.Fiber

/-- The cutoff total form, with coercivity constants uniform in the cutoff radius. -/
def cutoffForm (α : ℝ≥0) (Λ : ℝ) (P : Fock.Momentum) :
    MathPhys.CoerciveForm (EnergySpace P) Fock.Space :=
  (freeEnergyForm P).perturb (cutoffInteraction α Λ P)
    ((kineticEnergy P).fieldForm_hermitian _) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) (Interaction.remainder_nonneg α)
    (cutoffInteraction_relative_bound α Λ P)

@[simp] theorem cutoffForm_embedding (α : ℝ≥0) (Λ : ℝ) (P : Fock.Momentum) :
    (cutoffForm α Λ P).embedding = energyEmbedding P := rfl

@[simp] theorem cutoffForm_apply (α : ℝ≥0) (Λ : ℝ) (P : Fock.Momentum)
    (u v : EnergySpace P) :
    (cutoffForm α Λ P).form u v = freeForm P u v + cutoffInteraction α Λ P u v := rfl

@[simp] theorem cutoffForm_shift (α : ℝ≥0) (Λ : ℝ) (P : Fock.Momentum) :
    (cutoffForm α Λ P).shift = Interaction.remainder α + 1 := rfl

/-- The actual self-adjoint operator associated with the ordinary cutoff field. -/
def cutoffHamiltonian (α : ℝ≥0) (Λ : ℝ) (P : Fock.Momentum) : Fock.Space →ₗ.[ℂ] Fock.Space :=
  (cutoffForm α Λ P).associatedOperator

theorem cutoffHamiltonian_isSelfAdjoint (α : ℝ≥0) (Λ : ℝ) (P : Fock.Momentum) :
    IsSelfAdjoint (cutoffHamiltonian α Λ P) :=
  (cutoffForm α Λ P).associatedOperator_isSelfAdjoint

theorem cutoffHamiltonian_isClosed (α : ℝ≥0) (Λ : ℝ) (P : Fock.Momentum) :
    (cutoffHamiltonian α Λ P).IsClosed := (cutoffForm α Λ P).associatedOperator_isClosed

/-- Exact graph, written using the actual creation-plus-annihilation field. -/
theorem cutoffHamiltonian_graph_iff (α : ℝ≥0) (Λ : ℝ) (P : Fock.Momentum)
    (x y : Fock.Space) :
    (x, y) ∈ (cutoffHamiltonian α Λ P).graph ↔
      ∃ u : EnergySpace P, energyEmbedding P u = x ∧
        ∀ v : EnergySpace P,
          freeForm P v u +
            ⟪energyEmbedding P v, Fock.field (cutoffL2 α Λ) (numberInput P u)⟫_ℂ =
              ⟪energyEmbedding P v, y⟫_ℂ := by
  simpa only [cutoffHamiltonian, cutoffForm_embedding, cutoffForm_apply, cutoffInteraction_apply] using
    (cutoffForm α Λ P).associatedOperator_isAssociatedWith x y

theorem cutoffHamiltonian_domain_iff (α : ℝ≥0) (Λ : ℝ) (P : Fock.Momentum) (x : Fock.Space) :
    x ∈ (cutoffHamiltonian α Λ P).domain ↔
      ∃ u : EnergySpace P, energyEmbedding P u = x ∧
        ∃ y : Fock.Space, ∀ v : EnergySpace P,
          freeForm P v u +
            ⟪energyEmbedding P v, Fock.field (cutoffL2 α Λ) (numberInput P u)⟫_ℂ =
              ⟪energyEmbedding P v, y⟫_ℂ := by
  simpa only [cutoffHamiltonian, cutoffForm_embedding, cutoffForm_apply, cutoffInteraction_apply] using
    (cutoffForm α Λ P).associatedOperator_domain_iff x

theorem cutoffHamiltonian_form_identity (α : ℝ≥0) (Λ : ℝ) (P : Fock.Momentum)
    (u : (cutoffHamiltonian α Λ P).domain) (v : EnergySpace P) :
    freeForm P v ((cutoffForm α Λ P).formCoordinate u) +
      ⟪energyEmbedding P v,
        Fock.field (cutoffL2 α Λ) (numberInput P ((cutoffForm α Λ P).formCoordinate u))⟫_ℂ =
          ⟪energyEmbedding P v, cutoffHamiltonian α Λ P u⟫_ℂ := by
  simpa only [cutoffHamiltonian, cutoffForm_embedding, cutoffForm_apply, cutoffInteraction_apply] using
    (cutoffForm α Λ P).associatedOperator_form_identity u v

theorem cutoffHamiltonian_lower_bound (α : ℝ≥0) (Λ : ℝ) (P : Fock.Momentum)
    (u : (cutoffHamiltonian α Λ P).domain) :
    -(Interaction.remainder α + 1) * ‖(u : Fock.Space)‖ ^ 2 ≤
      (⟪(u : Fock.Space), cutoffHamiltonian α Λ P u⟫_ℂ).re :=
  (cutoffForm α Λ P).associatedOperator_lower_bound u

/-- The cutoff resolvent at the same spectral parameter as the singular resolvent. -/
def cutoffResolvent (α : ℝ≥0) (Λ : ℝ) (P : Fock.Momentum) : Fock.Space →L[ℂ] Fock.Space :=
  (cutoffForm α Λ P).resolvent

theorem cutoff_isResolvent (α : ℝ≥0) (Λ : ℝ) (P : Fock.Momentum) :
    (cutoffHamiltonian α Λ P).IsResolvent (-(Interaction.remainder α + 1 : ℝ) : ℂ)
      (cutoffResolvent α Λ P) := (cutoffForm α Λ P).isResolvent

/-- Every cutoff and the singular interaction use exactly the free form domain. -/
theorem cutoffForm_domain (α : ℝ≥0) (Λ : ℝ) (P : Fock.Momentum) :
    (cutoffForm α Λ P).domain = (freeEnergyForm P).toCoerciveForm.domain := rfl

end Froehlich.Fiber
