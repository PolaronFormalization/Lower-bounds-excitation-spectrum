module

public import MathPhys.QFT.ParticleField.Phase
public import MathPhys.QFT.Fock.TranslationField

/-!
# Position-dependent smearing of the field

At particle position `x`, the smearing function is
`fₓ(k) = exp(-i k · x) f(k)`. It has the same L² norm as `f`.
Conjugation by `exp(i x · Pf)` removes this phase on the exact common
number-root domain of creation and annihilation.

These are pointwise Fock-space statements. A full particle-field operator
also requires a Bochner L² domain and its global integrability condition.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace ParticleField

/-- The physical smearing function at particle position `x`. -/
def smearing (f : Fock.OneParticleSpace) (x : Fock.Momentum) : Fock.OneParticleSpace :=
  Fock.modulate (-x) f

/-- The smearing has exactly the negative plane-wave convention. -/
theorem smearing_ae (f : Fock.OneParticleSpace) (x : Fock.Momentum) :
    smearing f x =ᵐ[volume] fun k => phase k x * f k := by
  apply (Fock.modulate_ae (-x) f).trans
  apply Filter.Eventually.of_forall
  intro k
  simp only [Fock.modulationPhase, inner_neg_left, phase, real_inner_comm x k]

@[simp] theorem smearing_norm (f : Fock.OneParticleSpace) (x : Fock.Momentum) :
    ‖smearing f x‖ = ‖f‖ := Fock.modulate_norm (-x) f

/-- The field phase is removed by the gauge with the prescribed sign. -/
theorem field_translation (f : Fock.OneParticleSpace) (x : Fock.Momentum) (u : Fock.NumberRoot) :
    Fock.translation x (Fock.field (smearing f x) u) =
      Fock.field f (Fock.translationRoot x u) := Fock.translation_field_phase x f u

theorem smearing_continuous (f : Fock.OneParticleSpace) : Continuous (smearing f) := by
  have hm : Continuous (fun x => Fock.modulate x f) :=
    MathPhys.L2.continuous_boundedMultiplier Fock.modulationPhase Fock.modulationPhase_measurable
      (fun k => by unfold Fock.modulationPhase; fun_prop) zero_le_one
      (fun x k => (Fock.modulationPhase_norm x k).le) f
  exact hm.comp continuous_neg

end ParticleField
