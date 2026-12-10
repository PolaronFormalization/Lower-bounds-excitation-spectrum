module

public import MathPhys.QFT.Fock.SmearingContinuity
public import MathPhys.QFT.Fock.NumberCoordinates

/-!
# Field limits in complete number-root coordinates

The ordinary field depends continuously on both its L² smearing vector
and its input in the shifted number-root norm. This is obtained from the
bounded creation and annihilation maps on complete number coordinates,
without treating the inherited norm on the domain subtype as a graph norm.
-/

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace Fock

/-- The ordinary field in normalized complete number-form coordinates. -/
def fieldCoordinates (f : OneParticleSpace) : Space →L[ℂ] Space :=
  numberEnergy.creationMap f + numberEnergy.annihilationMap f

@[simp] theorem fieldCoordinates_apply (f : OneParticleSpace) (u : Space) :
    fieldCoordinates f u = field f (numberInput u) := rfl

theorem fieldCoordinates_coordinates (f : OneParticleSpace) (u : NumberRoot) :
    fieldCoordinates f (numberRootCoordinates u) = field f u := by
  rw [fieldCoordinates_apply,numberInput_coordinates]

theorem fieldCoordinates_continuous : Continuous fieldCoordinates :=
  numberEnergy.creationMap_coefficient_lipschitz.continuous.add
    numberEnergy.annihilationMap_coefficient_lipschitz.continuous

/-- Both the coefficient and the full number-root input may vary in this limit. -/
theorem field_tendsto {T : Type*} {l : Filter T} {f : T → OneParticleSpace}
    {f₀ : OneParticleSpace} {u : T → NumberRoot} {u₀ : NumberRoot}
    (hf : Tendsto f l (𝓝 f₀))
    (hu : Tendsto (fun t => numberRootCoordinates (u t)) l (𝓝 (numberRootCoordinates u₀))) :
    Tendsto (fun t => field (f t) (u t)) l (𝓝 (field f₀ u₀)) := by
  have hc : Continuous (fun p : OneParticleSpace × Space => fieldCoordinates p.1 p.2) :=
    (fieldCoordinates_continuous.comp continuous_fst).clm_apply continuous_snd
  have h := (hc.tendsto (f₀,numberRootCoordinates u₀)).comp (hf.prodMk_nhds hu)
  simpa only [Function.comp_def,fieldCoordinates_coordinates] using h

end Fock
