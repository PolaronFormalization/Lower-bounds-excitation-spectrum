module

public import Froehlich.Fiber.EnergyIdentity
public import Froehlich.Interaction.Basic
public import Froehlich.FormFactor.ShellMomentum
public import MathPhys.QFT.Fock.EnergyCommutator

/-!
# Cutoff interaction forms and the ultraviolet commutator

The cutoff interaction is the ordinary field with the actual L² cutoff
coefficient. The additive momentum symbol identifies each shell field
with the momentum commutator form. Consequently the singular interaction
differs from a sufficiently large cutoff by precisely its remaining
ultraviolet tail, with no change of energy domain.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped InnerProductSpace NNReal

namespace Froehlich.Fiber

/-- The ordinary field form with ultraviolet cutoff `Λ`. -/
def cutoffInteraction (α : ℝ≥0) (Λ : ℝ) (P : Fock.Momentum) : MathPhys.Form (EnergySpace P) :=
  (kineticEnergy P).fieldForm (cutoffL2 α Λ)

theorem cutoffInteraction_apply (α : ℝ≥0) (Λ : ℝ) (P : Fock.Momentum) (u v : EnergySpace P) :
    cutoffInteraction α Λ P u v =
      ⟪energyEmbedding P u, Fock.field (cutoffL2 α Λ) (numberInput P v)⟫_ℂ :=
  (kineticEnergy P).fieldForm_eq_pairing _ u v

theorem kineticSymbol_succ (P : Fock.Momentum) (j : Fin 3) (n : ℕ)
    (k : Fock.Configuration (n + 1)) :
    kineticSymbol P j (n + 1) k =
      kineticSymbol P j n (fun i => k i.succ) + (k 0) j := by
  simp only [kineticSymbol, Fock.sectorMomentum_succ, PiLp.add_apply]
  ring

theorem kineticEnergy_action (P : Fock.Momentum) (j : Fin 3) (u : EnergySpace P) :
    Fock.HasSectorAction (kineticSymbol P j)
      ((kineticEnergy P).energy.embedding u) ((kineticEnergy P).momentum j u) :=
  fun n => (kinetic_ae P j u n).symm

/-- The shell commutator is exactly the difference of the original cutoff field forms. -/
theorem cutoffInteraction_sub (α : ℝ≥0) (R Λ : ℝ) (hR : 0 < R) (hΛ : 0 < Λ)
    (hRΛ : R ≤ Λ) (P : Fock.Momentum) :
    cutoffInteraction α Λ P - cutoffInteraction α R P =
      (kineticEnergy P).momentumForm (shellVector α R Λ hR hΛ) := by
  have h := (kineticEnergy P).momentumForm_eq_fieldForm
    (kineticSymbol P) (fun j k => k j) (kineticSymbol_succ P) (kineticEnergy_action P)
    (fun j => Fock.momentumCutoff j Λ (shellVector α R Λ hR hΛ j))
    (shellVector α R Λ hR hΛ) (shellVector_momentum_ae α R Λ hR hΛ hRΛ)
  rw [shellVector_momentum_eq α R Λ hR hΛ hRΛ,
    (kineticEnergy P).fieldForm_sub] at h
  exact h.symm

end Froehlich.Fiber
