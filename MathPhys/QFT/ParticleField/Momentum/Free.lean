module

public import MathPhys.QFT.ParticleField.Free
public import MathPhys.QFT.ParticleField.EnergyIdentity
public import MathPhys.Analysis.Forms.Equivalence

/-!
# Free particle-field energy in electron momentum

The physical momentum-space embedding is multiplication by
`(1 + ‖p‖² + n)⁻¹ᐟ²` on sector `n`. The energy coordinates carry the
complete L² norm. The free form is their inner product minus the physical
inner product. The associated operator is the maximal multiplier
`‖p‖²+n`; Fourier equivalence with the position construction is separate.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace ParticleField.Momentum

/-- Embed the normalized energy coordinates by the reciprocal free weight. -/
def energyEmbedding : EnergySpace →L[ℂ] Space :=
  ParticleField.reciprocalField.toL2.comp
    ParticleField.energyCoordinates.toLinearIsometry.toContinuousLinearMap

theorem energyEmbedding_ae (u : EnergySpace) :
    ∀ᵐ p ∂volume, ∀ n : ℕ,
      energyEmbedding u p n = (ParticleField.reciprocalWeight p n : ℂ) •
        ParticleField.energyCoordinates u p n := by
  change ∀ᵐ p ∂volume, ∀ n : ℕ,
    ParticleField.reciprocalField.toL2 (ParticleField.energyCoordinates u) p n = _
  filter_upwards [ParticleField.reciprocalField.toL2_apply
    (ParticleField.energyCoordinates u)] with p hp
  intro n
  rw [hp]
  rfl

/-- The position embedding becomes precisely this multiplier under Fourier. -/
theorem fourier_embedding (u : EnergySpace) :
    (MathPhys.L2.physicalFourier Fock.Momentum Fock.Space) (ParticleField.energyEmbedding u) = energyEmbedding u :=
  ParticleField.fourier_energyEmbedding u

theorem embedding_norm (u : EnergySpace) :
    ‖energyEmbedding u‖ = ‖ParticleField.energyEmbedding u‖ := by
  rw [← fourier_embedding, LinearIsometryEquiv.norm_map]

/-- The free kinetic plus number form in normalized momentum coordinates. -/
def freeForm : MathPhys.Form EnergySpace :=
  innerₛₗ ℂ - MathPhys.Form.pullbackInner energyEmbedding

@[simp] theorem freeForm_apply (u v : EnergySpace) :
    freeForm u v = ⟪u, v⟫_ℂ - ⟪energyEmbedding u, energyEmbedding v⟫_ℂ := rfl

theorem freeForm_eq_position : freeForm = ParticleField.freeForm := by
  ext u v
  change ⟪u, v⟫_ℂ - ⟪energyEmbedding u, energyEmbedding v⟫_ℂ =
    ⟪u, v⟫_ℂ - ⟪ParticleField.energyEmbedding u, ParticleField.energyEmbedding v⟫_ℂ
  rw [← fourier_embedding, ← fourier_embedding, (MathPhys.L2.physicalFourier Fock.Momentum Fock.Space).inner_map_map]

/-- The complete nonnegative free form on the electron momentum space. -/
def freeEnergyForm : MathPhys.EnergyForm EnergySpace Space where
  embedding := energyEmbedding
  embedding_injective := by
    intro u v h
    apply ParticleField.energyEmbedding_injective
    apply (MathPhys.L2.physicalFourier Fock.Momentum Fock.Space).injective
    simpa only [fourier_embedding] using h
  embedding_dense := by
    have h := (MathPhys.L2.physicalFourier Fock.Momentum Fock.Space).surjective.denseRange.comp
      ParticleField.energyEmbedding_dense (MathPhys.L2.physicalFourier Fock.Momentum Fock.Space).continuous
    change DenseRange (fun u => (MathPhys.L2.physicalFourier Fock.Momentum Fock.Space) (ParticleField.energyEmbedding u)) at h
    simpa only [fourier_embedding] using h
  form := freeForm
  hermitian := by
    rw [freeForm_eq_position]
    exact ParticleField.freeForm_hermitian
  nonnegative u := by
    rw [freeForm_eq_position]
    exact ParticleField.freeEnergyForm.nonnegative u
  norm_sq u := by
    rw [freeForm_eq_position, embedding_norm]
    exact ParticleField.freeEnergyForm.norm_sq u

/-- The free momentum-space Hamiltonian, constructed from its free form. -/
def freeHamiltonian : Space →ₗ.[ℂ] Space :=
  freeEnergyForm.toCoerciveForm.associatedOperator

theorem freeHamiltonian_isSelfAdjoint : IsSelfAdjoint freeHamiltonian :=
  freeEnergyForm.toCoerciveForm.associatedOperator_isSelfAdjoint

/-- Fourier equivalence identifies the entire position and momentum free operators. -/
theorem freeHamiltonian_eq_fourier : freeHamiltonian =
    ParticleField.freeHamiltonian.unitaryConj (MathPhys.L2.physicalFourier Fock.Momentum Fock.Space) := by
  symm
  apply MathPhys.CoerciveForm.associatedOperator_unitaryConj_eq
    ParticleField.freeEnergyForm.toCoerciveForm freeEnergyForm.toCoerciveForm
    (LinearEquiv.refl ℂ EnergySpace) (MathPhys.L2.physicalFourier Fock.Momentum Fock.Space)
  · intro u
    exact (fourier_embedding u).symm
  · intro u v
    change freeForm u v = ParticleField.freeForm u v
    rw [freeForm_eq_position]

/-- Literal maximal multiplication graph, with a single global L² output. -/
theorem freeHamiltonian_graph_iff (u v : Space) :
    (u, v) ∈ freeHamiltonian.graph ↔ ∀ᵐ p ∂volume, ∀ n : ℕ,
      ((‖p‖ ^ 2 + n : ℝ) : ℂ) • u p n = v p n := by
  rw [freeHamiltonian_eq_fourier, LinearPMap.unitaryConj_graph_iff]
  simpa only [LinearIsometryEquiv.apply_symm_apply] using
    ParticleField.freeHamiltonian_graph_iff ((MathPhys.L2.physicalFourier Fock.Momentum Fock.Space).symm u) ((MathPhys.L2.physicalFourier Fock.Momentum Fock.Space).symm v)

end ParticleField.Momentum
