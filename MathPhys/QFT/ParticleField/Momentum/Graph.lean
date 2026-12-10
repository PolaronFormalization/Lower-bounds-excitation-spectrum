module

public import MathPhys.QFT.ParticleField.Momentum.Shift

/-!
# Global momentum-space field outputs and pairings

The creation and annihilation graph characterizations require a single
full L² output, not merely pointwise Fock-domain membership. They use the
physical energy vector under the explicit momentum shear. The form
pairing is the integral of the ordinary Fock field pairing in these
coordinates, with the canonical number-domain inputs identified almost
everywhere with those physical vectors.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace ParticleField.Momentum

/-- Exact creation output, including the global L² condition on `v`. -/
theorem creation_eq_iff (f : Fock.OneParticleSpace) (u : EnergySpace) (v : Space) :
    creation f u = v ↔ ∀ᵐ P ∂volume,
      (ParticleField.momentumShift (energyEmbedding u) P,
        ParticleField.momentumShift v P) ∈ (Fock.creation f).graph := by
  have hgraph : ∀ᵐ P ∂volume,
      (ParticleField.momentumShift (energyEmbedding u) P,
        ParticleField.momentumShift (creation f u) P) ∈ (Fock.creation f).graph := by
    filter_upwards [creation_shift_ae f u, numberInput_ae u] with P hc hu
    rw [hc, ← hu]
    exact (Fock.creation f).mem_graph
      ⟨numberInput u P, Fock.creation_mem_root f (numberInput u P)⟩
  constructor
  · intro h
    simpa only [h] using hgraph
  · intro hv
    apply ParticleField.momentumShift.injective
    apply Lp.ext
    filter_upwards [hgraph, hv] with P hP hvP
    exact (Fock.creation f).mem_graph_snd_inj hP hvP rfl

/-- Exact annihilation output, including the global L² condition on `v`. -/
theorem annihilation_eq_iff (f : Fock.OneParticleSpace) (u : EnergySpace) (v : Space) :
    annihilation f u = v ↔ ∀ᵐ P ∂volume,
      (ParticleField.momentumShift (energyEmbedding u) P,
        ParticleField.momentumShift v P) ∈ (Fock.annihilation f).graph := by
  have hgraph : ∀ᵐ P ∂volume,
      (ParticleField.momentumShift (energyEmbedding u) P,
        ParticleField.momentumShift (annihilation f u) P) ∈ (Fock.annihilation f).graph := by
    filter_upwards [annihilation_shift_ae f u, numberInput_ae u] with P ha hu
    rw [ha, ← hu]
    exact (Fock.annihilation f).mem_graph
      ⟨numberInput u P, Fock.annihilation_mem_root f (numberInput u P)⟩
  constructor
  · intro h
    simpa only [h] using hgraph
  · intro hv
    apply ParticleField.momentumShift.injective
    apply Lp.ext
    filter_upwards [hgraph, hv] with P hP hvP
    exact (Fock.annihilation f).mem_graph_snd_inj hP hvP rfl

/-- The literal Fock field integral after the joint momentum shear. -/
theorem fieldForm_shift_integral (f : Fock.OneParticleSpace) (u v : EnergySpace) :
    fieldForm f u v = ∫ P,
      ⟪ParticleField.momentumShift (energyEmbedding u) P,
        Fock.field f (numberInput v P)⟫_ℂ := by
  rw [fieldForm_apply, ← ParticleField.momentumShift.inner_map_map,
    MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [field_shift_ae f v] with P hP
  rw [hP]

end ParticleField.Momentum
