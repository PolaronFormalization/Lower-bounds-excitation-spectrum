module

public import Froehlich.DirectIntegral.Form

/-!
# The global free energy form in total momentum

The reciprocal energy weights normalize the free energy norm: the free
form is the energy-coordinate inner product minus the physical inner
product. Its nonnegativity follows from the contraction property of the
embedding. The integral formulas retain the exact fiber free energies.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace Froehlich.DirectIntegral

/-- The free energy on the common global fiber energy coordinates. -/
def freeForm : MathPhys.Form ParticleField.Space :=
  innerₛₗ ℂ - MathPhys.Form.pullbackInner embedding

@[simp] theorem freeForm_apply (u v : ParticleField.Space) :
    freeForm u v = ⟪u, v⟫_ℂ - ⟪embedding u, embedding v⟫_ℂ := rfl

theorem freeForm_diagonal (u : ParticleField.Space) :
    freeForm.diagonal u = ‖u‖ ^ 2 - ‖embedding u‖ ^ 2 := by
  change (⟪u, u⟫_ℂ - ⟪embedding u, embedding u⟫_ℂ).re = _
  rw [Complex.sub_re]
  exact congrArg₂ (· - ·) (norm_sq_eq_re_inner (𝕜 := ℂ) u).symm
    (norm_sq_eq_re_inner (𝕜 := ℂ) (embedding u)).symm

/-- The normalized complete free-energy structure in total momentum coordinates. -/
def energyForm : MathPhys.EnergyForm ParticleField.Space ParticleField.Space where
  embedding := embedding
  embedding_injective := embedding_injective
  embedding_dense := embedding_dense
  form := freeForm
  hermitian u v := by
    simp only [freeForm_apply, star_sub, Complex.star_def, inner_conj_symm]
  nonnegative u := by
    rw [freeForm_diagonal]
    have h := embedding.le_of_opNorm_le embedding_norm_le u
    simp only [one_mul] at h
    nlinarith [norm_nonneg u, norm_nonneg (embedding u)]
  norm_sq u := by rw [freeForm_diagonal]; ring

theorem embedding_pairing_integrable (u v : ParticleField.Space) :
    Integrable (fun P => ⟪Fiber.energyEmbedding P (u P), Fiber.energyEmbedding P (v P)⟫_ℂ) := by
  apply (MeasureTheory.L2.integrable_inner (𝕜 := ℂ) (embedding u) (embedding v)).congr
  filter_upwards [embedding_ae u, embedding_ae v] with P hu hv
  rw [hu, hv]

theorem embedding_inner (u v : ParticleField.Space) :
    ⟪embedding u, embedding v⟫_ℂ =
      ∫ P, ⟪Fiber.energyEmbedding P (u P), Fiber.energyEmbedding P (v P)⟫_ℂ := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [embedding_ae u, embedding_ae v] with P hu hv
  rw [hu, hv]

theorem freeForm_integrable (u v : ParticleField.Space) :
    Integrable (fun P => ⟪u P, v P⟫_ℂ -
      ⟪Fiber.energyEmbedding P (u P), Fiber.energyEmbedding P (v P)⟫_ℂ) :=
  (MeasureTheory.L2.integrable_inner (𝕜 := ℂ) u v).sub (embedding_pairing_integrable u v)

theorem freeForm_integral (u v : ParticleField.Space) :
    freeForm u v = ∫ P, ⟪u P, v P⟫_ℂ -
      ⟪Fiber.energyEmbedding P (u P), Fiber.energyEmbedding P (v P)⟫_ℂ := by
  rw [freeForm_apply, embedding_inner, MeasureTheory.L2.inner_def,
    integral_sub (MeasureTheory.L2.integrable_inner (𝕜 := ℂ) u v)
      (embedding_pairing_integrable u v)]

theorem embedding_sq_integrable (u : ParticleField.Space) :
    Integrable (fun P => ‖Fiber.energyEmbedding P (u P)‖ ^ 2) := by
  apply ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (embedding u))).mp
    (Lp.memLp (embedding u))).congr
  exact (embedding_ae u).mono (fun P hP => congrArg (fun w : Fock.Space => ‖w‖ ^ 2) hP)

theorem embedding_norm_sq (u : ParticleField.Space) :
    ‖embedding u‖ ^ 2 = ∫ P, ‖Fiber.energyEmbedding P (u P)‖ ^ 2 := by
  rw [MathPhys.L2.norm_sq (𝕜 := ℂ)]
  exact integral_congr_ae ((embedding_ae u).mono
    (fun P hP => congrArg (fun w : Fock.Space => ‖w‖ ^ 2) hP))

end Froehlich.DirectIntegral
