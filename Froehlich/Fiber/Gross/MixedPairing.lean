module

public import Froehlich.Fiber.Gross.MomentumGraph
public import Froehlich.Fiber.Gross.NumberGraph
public import Froehlich.Fiber.Gross.ConvolutionGraph
public import Froehlich.Fiber.Cutoff
public import MathPhys.QFT.Fock.DressingForm

/-!
# Pairings of mixed graph actions

The weak creation commutator moves a kinetic component from the test
vector to an actual free-domain vector. This identifies the Hermitian
momentum–annihilation cross form with a field–momentum graph action and
the second-moment annihilation correction. Field squares are identified
by symmetry on the proved number-root domain of the intermediate field.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace Froehlich.Fiber.Gross

/-- A weak momentum commutator identifies one mixed form term on the free domain. -/
theorem mixedGraph_pairing (P : Fock.Momentum) (j : Fin 3) (f g : Fock.OneParticleSpace)
    (hfg : (f : Fock.Momentum → ℂ) =ᵐ[volume] fun k => (k j : ℂ) * g k)
    (u : EnergySpace P) (v : Fock.Space) :
    ⟪kinetic P j u, (kineticEnergy P).annihilationMap g (graphEnergyInput P v)⟫_ℂ +
      ⟪(kineticEnergy P).annihilationMap g u, kinetic P j (graphEnergyInput P v)⟫_ℂ =
      ⟪energyEmbedding P u, -fieldMomentumGraph P j g v - annihilationGraph P f v⟫_ℂ := by
  have hc := Fock.creation_commutator (kineticSymbol P j) (fun k => k j)
    (kineticSymbol_succ P j) f g hfg (numberInput P u) (numberInput P (graphEnergyInput P v))
    (kinetic P j u) (kinetic P j (graphEnergyInput P v))
    (by intro n; simpa only [numberInput_coe] using (kinetic_ae P j u n).symm)
    (by intro n; simpa only [numberInput_coe] using (kinetic_ae P j (graphEnergyInput P v) n).symm)
  rw [Fock.creationOnRoot_pairing] at hc
  simp only [numberInput_coe] at hc
  have hp := Fock.field_symmetric g (numberInput P u) (momentumNumberInput P j v)
  rw [numberInput_coe, momentumNumberInput_coe, momentumGraph_eq_kinetic,
    ← fieldMomentumGraph_apply, Fock.field_apply, inner_add_left] at hp
  simp only [inner_neg_right] at hp
  simp only [Fock.KineticEnergy.annihilationMap_apply, kineticEnergy, inner_sub_right, inner_neg_right,
    annihilationGraph_apply]
  change _ = -⟪energyEmbedding P u, fieldMomentumGraph P j g v⟫_ℂ -
    ⟪energyEmbedding P u, Fock.annihilationOnRoot f (numberInput P (graphEnergyInput P v))⟫_ℂ
  linear_combination -hc - hp

theorem annihilationGraph_add (P : Fock.Momentum) (f g : Fock.OneParticleSpace) :
    annihilationGraph P (f + g) = annihilationGraph P f + annihilationGraph P g := by
  apply ContinuousLinearMap.ext
  intro u
  exact congrArg (fun L : Fock.NumberRoot →ₗ[ℂ] Fock.Space => L (graphNumberInput P u))
    (Fock.annihilationOnRoot_add f g)

theorem annihilationGraph_sum (P : Fock.Momentum) {ι : Type*} (s : Finset ι)
    (f : ι → Fock.OneParticleSpace) :
    annihilationGraph P (∑ j ∈ s, f j) = ∑ j ∈ s, annihilationGraph P (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, annihilationGraph_zero]
  | @insert j s hj ih => rw [Finset.sum_insert hj, annihilationGraph_add, ih, Finset.sum_insert hj]

theorem freeNumberInput_root (P : Fock.Momentum) (u : Fock.Space) :
    Fock.numberRootInput (freeNumberInput P u) = graphNumberInput P u := by
  apply Subtype.ext
  rw [Fock.numberRootInput_coe, freeNumberInput_coe, graphNumberInput_coe]

/-- The field-square graph action is the quadratic field form, on its exact intermediate domain. -/
theorem fieldProductGraph_pairing (P : Fock.Momentum) (f : Fock.OneParticleSpace)
    (u : EnergySpace P) (v : Fock.Space) :
    ⟪(kineticEnergy P).fieldMap f u,
      (kineticEnergy P).fieldMap f (graphEnergyInput P v)⟫_ℂ =
      ⟪energyEmbedding P u, fieldProductGraph P f f v⟫_ℂ := by
  have h := Fock.field_symmetric f (numberInput P u) (Fock.fieldNumberRoot f (freeNumberInput P v))
  rw [Fock.fieldNumberRoot_coe, freeNumberInput_root, numberInput_coe,
    ← fieldProductGraph_apply] at h
  exact h

end Froehlich.Fiber.Gross
