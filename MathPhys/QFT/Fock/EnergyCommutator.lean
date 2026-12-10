module

public import MathPhys.QFT.Fock.Commutator
public import MathPhys.QFT.Fock.EnergyFieldLinearity

/-!
# Identifying momentum forms with ordinary fields

When the kinetic components have additive sector symbols, the weak field
commutator identifies the momentum form with the field smeared by
`Σⱼ bⱼ gⱼ`. The hypotheses refer to the actual almost-everywhere sector
actions. No extra mixed operator domain is imposed on the energy vectors.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace Fock.KineticEnergy

variable {Q ι : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [Fintype ι]
variable (d : KineticEnergy Q ι)

theorem skewMap_apply (f : OneParticleSpace) (u : Q) :
    d.skewMap f u = skewField f (d.numberInput u) := rfl

theorem fieldForm_eq_pairing (f : OneParticleSpace) (u v : Q) :
    d.fieldForm f u v = ⟪d.energy.embedding u, field f (d.numberInput v)⟫_ℂ := by
  rw [d.fieldForm_apply, field_apply, d.creationMap_apply, d.annihilationMap_apply]

/-- Actual additive momentum actions identify the entire commutator form. -/
theorem momentumForm_eq_fieldForm
    (a : ι → ∀ n, Configuration n → ℝ) (b : ι → Momentum → ℝ)
    (ha : ∀ j n (k : Configuration (n + 1)),
      a j (n + 1) k = a j n (fun i => k i.succ) + b j (k 0))
    (hD : ∀ j u, HasSectorAction (a j) (d.energy.embedding u) (d.momentum j u))
    (f g : ι → OneParticleSpace)
    (hfg : ∀ j, (f j : Momentum → ℂ) =ᵐ[volume] fun k => (b j k : ℂ) * g j k) :
    d.momentumForm g = d.fieldForm (∑ j, f j) := by
  rw [d.fieldForm_sum Finset.univ f]
  ext u v
  simp only [momentumForm, MathPhys.Form.crossSum_apply, LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  have h := field_commutator (a j) (b j) (ha j) (f j) (g j) (hfg j)
    (d.numberInput u) (d.numberInput v) (d.momentum j u) (d.momentum j v)
    (by simpa only [d.numberInput_coe] using hD j u)
    (by simpa only [d.numberInput_coe] using hD j v)
  rw [d.numberInput_coe] at h
  simpa only [ContinuousLinearMap.coe_coe, skewMap_apply, d.fieldForm_eq_pairing] using h

end Fock.KineticEnergy
