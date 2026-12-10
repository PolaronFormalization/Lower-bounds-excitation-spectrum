module

public import MathPhys.QFT.ParticleField.EnergyMultiplier
public import MathPhys.Analysis.Fourier.Physical
public import MathPhys.Analysis.Forms.EnergyForm

/-!
# The physical free particle-field energy space

Normalized energy coordinates form the complete Hilbert space
`L²(ℝ³_p; Fock)`. The physical position-space embedding first multiplies
sector `n` by `(1 + ‖p‖² + n)⁻¹ᐟ²` and then applies the inverse physical
Fourier transform. This construction is independent of total momentum,
the LLP transformation, and any interacting model.

The free form is the coordinate inner product minus the physical inner
product. Its nonnegativity and closedness follow from the contractive,
injective, dense embedding and the complete coordinate norm.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace ParticleField

/-- Complete normalized coordinates for the physical free energy domain. -/
def EnergySpace : Type := Space

instance : NormedAddCommGroup EnergySpace := inferInstanceAs (NormedAddCommGroup Space)
instance : InnerProductSpace ℂ EnergySpace := inferInstanceAs (InnerProductSpace ℂ Space)
instance : CompleteSpace EnergySpace := inferInstanceAs (CompleteSpace Space)

def energyCoordinates : EnergySpace ≃ₗᵢ[ℂ] Space := LinearIsometryEquiv.refl ℂ Space

/-- The physical free energy embedding, defined without LLP or model data. -/
def energyEmbedding : EnergySpace →L[ℂ] Space :=
  (MathPhys.L2.physicalFourier Fock.Momentum Fock.Space).symm.toLinearIsometry.toContinuousLinearMap.comp
    (reciprocalField.toL2.comp energyCoordinates.toLinearIsometry.toContinuousLinearMap)

theorem fourier_energyEmbedding (u : EnergySpace) :
    MathPhys.L2.physicalFourier Fock.Momentum Fock.Space (energyEmbedding u) =
      reciprocalField.toL2 (energyCoordinates u) :=
  (MathPhys.L2.physicalFourier Fock.Momentum Fock.Space).apply_symm_apply _

/-- The literal reciprocal weight in momentum space, respecting the L² quotient. -/
theorem fourier_energyEmbedding_ae (u : EnergySpace) :
    MathPhys.L2.physicalFourier Fock.Momentum Fock.Space (energyEmbedding u) =ᵐ[volume]
      fun p => reciprocalMap p (energyCoordinates u p) := by
  rw [fourier_energyEmbedding]
  exact reciprocalField.toL2_apply _

theorem energyEmbedding_norm_le (u : EnergySpace) : ‖energyEmbedding u‖ ≤ ‖u‖ := by
  change ‖(MathPhys.L2.physicalFourier Fock.Momentum Fock.Space).symm
    (reciprocalField.toL2 (energyCoordinates u))‖ ≤ ‖u‖
  rw [(MathPhys.L2.physicalFourier Fock.Momentum Fock.Space).symm.norm_map]
  have h := reciprocalField.toL2.le_of_opNorm_le reciprocalField.toL2_norm_le (energyCoordinates u)
  simpa only [show reciprocalField.bound = 1 from rfl, one_mul, energyCoordinates.norm_map] using h

theorem energyEmbedding_injective : Function.Injective energyEmbedding :=
  (MathPhys.L2.physicalFourier Fock.Momentum Fock.Space).symm.injective.comp
    (reciprocalField_injective.comp energyCoordinates.injective)

theorem energyEmbedding_dense : DenseRange energyEmbedding := by
  exact (MathPhys.L2.physicalFourier Fock.Momentum Fock.Space).symm.surjective.denseRange.comp
    (reciprocalField_dense.comp energyCoordinates.surjective.denseRange reciprocalField.toL2.continuous)
    (MathPhys.L2.physicalFourier Fock.Momentum Fock.Space).symm.continuous

/-- The independently defined physical free form. -/
def freeForm : MathPhys.Form EnergySpace :=
  innerₛₗ ℂ - MathPhys.Form.pullbackInner energyEmbedding

@[simp] theorem freeForm_apply (u v : EnergySpace) :
    freeForm u v = ⟪u, v⟫_ℂ - ⟪energyEmbedding u, energyEmbedding v⟫_ℂ := rfl

theorem freeForm_hermitian : freeForm.IsHermitian := by
  intro u v
  simp only [freeForm_apply, star_sub, Complex.star_def, inner_conj_symm]

theorem freeForm_diagonal (u : EnergySpace) :
    freeForm.diagonal u = ‖u‖ ^ 2 - ‖energyEmbedding u‖ ^ 2 := by
  change (freeForm u u).re = _
  rw [freeForm_apply, Complex.sub_re]
  have hu : ‖u‖ ^ 2 = (⟪u, u⟫_ℂ).re := norm_sq_eq_re_inner (𝕜 := ℂ) u
  have hj : ‖energyEmbedding u‖ ^ 2 = (⟪energyEmbedding u, energyEmbedding u⟫_ℂ).re :=
    norm_sq_eq_re_inner (𝕜 := ℂ) (energyEmbedding u)
  rw [← hu, ← hj]

/-- The complete nonnegative free form in the particle-position representation. -/
def freeEnergyForm : MathPhys.EnergyForm EnergySpace Space where
  embedding := energyEmbedding
  embedding_injective := energyEmbedding_injective
  embedding_dense := energyEmbedding_dense
  form := freeForm
  hermitian := freeForm_hermitian
  nonnegative u := by
    rw [freeForm_diagonal]
    exact sub_nonneg.mpr (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mpr
      (energyEmbedding_norm_le u))
  norm_sq u := by rw [freeForm_diagonal]; ring

end ParticleField
