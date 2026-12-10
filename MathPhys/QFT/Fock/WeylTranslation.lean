module

public import MathPhys.QFT.Fock.Weyl
public import MathPhys.QFT.Fock.ExponentialSector
public import MathPhys.QFT.Fock.TranslationField

/-!
# Translation covariance of Weyl displacement

Field translation sends the exponential vector at `g` to that at
`exp(i x·k) g`. Consequently it conjugates `W(f)` to
`W(exp(i x·k) f)`. This is an equality on the entire Fock space,
proved from the concrete sector maps and exponential-vector totality.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace Fock

theorem translation_tensorPower (x : Momentum) (n : ℕ) (g : OneParticleSpace) :
    translationSector x n (tensorPower n g) = tensorPower n (modulate x g) := by
  induction n with
  | zero =>
    change translationPhase x 0 (fun i => Fin.elim0 i) • (1 : ℂ) = (1 : ℂ)
    simp [translationPhase,sectorMomentum]
  | succ n ih =>
    have h := translationSector_creation x g n (tensorPower n g)
    rw [creationSector_tensorPower,map_smul,ih,creationSector_tensorPower] at h
    have hn : (Real.sqrt (n+1 : ℕ) : ℂ) ≠ 0 := by
      exact_mod_cast (ne_of_gt (Real.sqrt_pos.mpr (by positivity : 0 < (n+1 : ℝ))))
    exact (smul_right_injective (Sector (n+1)) hn) h

/-- Translation acts on exponential vectors by modulation of their one-particle coefficient. -/
theorem translation_exponential (x : Momentum) (g : OneParticleSpace) :
    translation x (exponential g) = exponential (modulate x g) := by
  apply lp.ext
  funext n
  change translationSector x n (exponentialSector g n) = exponentialSector (modulate x g) n
  unfold exponentialSector
  rw [map_smul,translation_tensorPower]

theorem modulate_inner (x : Momentum) (f g : OneParticleSpace) :
    ⟪modulate x f,modulate x g⟫_ℂ = ⟪f,g⟫_ℂ :=
  (LinearMap.norm_map_iff_inner_map_map (modulate x)).mp (modulate_norm x) f g

/-- Conjugation by field translation modulates the Weyl displacement. -/
theorem translation_weyl (x : Momentum) (f : OneParticleSpace) (u : Space) :
    translation x (weyl f u) = weyl (modulate x f) (translation x u) := by
  have h : (translation x : Space →L[ℂ] Space).comp (weyl f : Space →L[ℂ] Space) =
      (weyl (modulate x f) : Space →L[ℂ] Space).comp (translation x : Space →L[ℂ] Space) := by
    apply exponential_ext
    intro g
    change translation x (weyl f (exponential g)) =
      weyl (modulate x f) (translation x (exponential g))
    rw [weyl_exponential,map_smul,translation_exponential,translation_exponential,weyl_exponential]
    simp only [Weyl.coefficient,modulate_norm,modulate_inner,map_add]
  exact congrArg (fun T : Space →L[ℂ] Space => T u) h

end Fock
