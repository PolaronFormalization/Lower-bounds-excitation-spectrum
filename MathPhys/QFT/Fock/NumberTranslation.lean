module

public import MathPhys.QFT.Fock.NumberEnergy
public import MathPhys.QFT.Fock.TranslationField
public import MathPhys.QFT.Fock.EnergyField

/-!
# Translation covariance in normalized number coordinates

Field translations commute with the reciprocal number weight. The
normalized creation and annihilation maps therefore satisfy the same
phase covariance as their unbounded number-domain restrictions.
These are identities of genuine Fock-space vectors and need no domain
choices or continuity of unbounded operators.
-/

@[expose] public section

noncomputable section

namespace Fock

theorem numberEmbedding_translation (x : Momentum) (u : Space) :
    numberEmbedding (translation x u) = translation x (numberEmbedding u) := by
  apply lp.ext
  funext n
  rw [numberEmbedding_apply, translation_apply, translation_apply, numberEmbedding_apply, map_smul]

theorem numberInput_translation (x : Momentum) (u : Space) :
    numberInput (translation x u) = translationRoot x (numberInput u) :=
  Subtype.ext (numberEmbedding_translation x u)

theorem numberCreation_translation (x : Momentum) (f : OneParticleSpace) (u : Space) :
    translation x (numberEnergy.creationMap (modulate (-x) f) u) =
      numberEnergy.creationMap f (translation x u) := by
  change translation x (creationOnRoot (modulate (-x) f) (numberInput u)) =
    creationOnRoot f (numberInput (translation x u))
  rw [translation_creation, ← modulate_add, add_neg_cancel, modulate_zero,
    numberInput_translation]

theorem numberAnnihilation_translation (x : Momentum) (f : OneParticleSpace) (u : Space) :
    translation x (numberEnergy.annihilationMap (modulate (-x) f) u) =
      numberEnergy.annihilationMap f (translation x u) := by
  change translation x (annihilationOnRoot (modulate (-x) f) (numberInput u)) =
    annihilationOnRoot f (numberInput (translation x u))
  rw [translation_annihilation, ← modulate_add, add_neg_cancel, modulate_zero,
    numberInput_translation]

end Fock
