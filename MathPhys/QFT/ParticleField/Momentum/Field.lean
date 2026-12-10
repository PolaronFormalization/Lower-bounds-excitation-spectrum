module

public import MathPhys.QFT.ParticleField.Momentum.Free
public import MathPhys.QFT.ParticleField.EnergyInteraction

/-!
# Creation, annihilation and fields in electron momentum

The bounded actions from the free energy coordinates to the physical
momentum space are the Fourier transforms of the position-dependent
creation and annihilation actions with coefficient `exp(-ik·x) f(k)`.
They are not maximal operators on the whole Hilbert space. Their sum
is the cutoff field on the free form domain. No LLP map is used in their
construction. `Momentum.Shift` characterizes their exact action after
the literal momentum shear, and `Momentum.Sector` gives the normalized
creation and annihilation sector pairings in those coordinates.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace ParticleField.Momentum

/-- Creation action on the free energy domain in electron momentum. -/
def creation (f : Fock.OneParticleSpace) : EnergySpace →L[ℂ] Space :=
  (MathPhys.L2.physicalFourier Fock.Momentum Fock.Space).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (ParticleField.creationAction f)

/-- Annihilation action on the free energy domain in electron momentum. -/
def annihilation (f : Fock.OneParticleSpace) : EnergySpace →L[ℂ] Space :=
  (MathPhys.L2.physicalFourier Fock.Momentum Fock.Space).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (ParticleField.annihilationAction f)

/-- The sum of creation and annihilation on the free energy domain. -/
def field (f : Fock.OneParticleSpace) : EnergySpace →L[ℂ] Space :=
  creation f + annihilation f

@[simp] theorem field_apply (f : Fock.OneParticleSpace) (u : EnergySpace) :
    field f u = creation f u + annihilation f u := rfl

theorem field_fourier (f : Fock.OneParticleSpace) (u : EnergySpace) :
    field f u = (MathPhys.L2.physicalFourier Fock.Momentum Fock.Space) (ParticleField.creationAction f u +
      ParticleField.annihilationAction f u) := by
  change (MathPhys.L2.physicalFourier Fock.Momentum Fock.Space) (ParticleField.creationAction f u) +
    (MathPhys.L2.physicalFourier Fock.Momentum Fock.Space) (ParticleField.annihilationAction f u) = _
  rw [map_add]

/-- Creation is bounded in the complete free form norm. -/
theorem creation_norm_le (f : Fock.OneParticleSpace) (u : EnergySpace) :
    ‖creation f u‖ ≤ ‖f‖ * ‖u‖ := by
  change ‖(MathPhys.L2.physicalFourier Fock.Momentum Fock.Space) (ParticleField.creationAction f u)‖ ≤ _
  rw [(MathPhys.L2.physicalFourier Fock.Momentum Fock.Space).norm_map]
  exact (ParticleField.creationAction_norm_le f u).trans
    (mul_le_mul_of_nonneg_left (ParticleField.shiftedAction_norm_le u) (norm_nonneg _))

/-- Annihilation is bounded in the complete free form norm. -/
theorem annihilation_norm_le (f : Fock.OneParticleSpace) (u : EnergySpace) :
    ‖annihilation f u‖ ≤ ‖f‖ * ‖u‖ := by
  change ‖(MathPhys.L2.physicalFourier Fock.Momentum Fock.Space) (ParticleField.annihilationAction f u)‖ ≤ _
  rw [(MathPhys.L2.physicalFourier Fock.Momentum Fock.Space).norm_map]
  exact (ParticleField.annihilationAction_norm_le f u).trans
    (mul_le_mul_of_nonneg_left (ParticleField.numberAction_norm_le u) (norm_nonneg _))

theorem field_norm_le (f : Fock.OneParticleSpace) (u : EnergySpace) :
    ‖field f u‖ ≤ 2 * ‖f‖ * ‖u‖ := by
  rw [field_apply]
  calc
    _ ≤ ‖creation f u‖ + ‖annihilation f u‖ := norm_add_le _ _
    _ ≤ ‖f‖ * ‖u‖ + ‖f‖ * ‖u‖ :=
      add_le_add (creation_norm_le f u) (annihilation_norm_le f u)
    _ = _ := by ring

/-- The Hermitian field pairing in momentum space. -/
def fieldForm (f : Fock.OneParticleSpace) : MathPhys.Form EnergySpace :=
  MathPhys.Form.cross energyEmbedding.toLinearMap (annihilation f).toLinearMap

theorem fieldForm_hermitian (f : Fock.OneParticleSpace) : (fieldForm f).IsHermitian :=
  MathPhys.Form.cross_hermitian _ _

/-- Fourier unitarity identifies the cutoff pairing with its position-space counterpart. -/
theorem fieldForm_eq_position (f : Fock.OneParticleSpace) :
    fieldForm f = ParticleField.fieldForm f := by
  ext u v
  change ⟪energyEmbedding u, (MathPhys.L2.physicalFourier Fock.Momentum Fock.Space) (ParticleField.annihilationAction f v)⟫_ℂ +
    ⟪(MathPhys.L2.physicalFourier Fock.Momentum Fock.Space) (ParticleField.annihilationAction f u), energyEmbedding v⟫_ℂ =
    ⟪ParticleField.energyEmbedding u, ParticleField.annihilationAction f v⟫_ℂ +
    ⟪ParticleField.annihilationAction f u, ParticleField.energyEmbedding v⟫_ℂ
  rw [← fourier_embedding, ← fourier_embedding, (MathPhys.L2.physicalFourier Fock.Momentum Fock.Space).inner_map_map, (MathPhys.L2.physicalFourier Fock.Momentum Fock.Space).inner_map_map]

/-- The form really pairs the physical vector with the creation-plus-annihilation sum. -/
theorem fieldForm_apply (f : Fock.OneParticleSpace) (u v : EnergySpace) :
    fieldForm f u v = ⟪energyEmbedding u, field f v⟫_ℂ := by
  rw [fieldForm_eq_position, ParticleField.fieldForm_pairing, field_fourier,
    ← fourier_embedding, (MathPhys.L2.physicalFourier Fock.Momentum Fock.Space).inner_map_map]

end ParticleField.Momentum
