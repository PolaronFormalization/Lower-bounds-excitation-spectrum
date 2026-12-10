module

public import MathPhys.QFT.ParticleField.Basic
public import MathPhys.QFT.Fock.Translation
public import MathPhys.Analysis.Measure.UnitaryFamily

/-!
# Position-dependent field translation

The gauge unitary acts on the full particle-field space by
`(gauge Ψ)(x) = exp(i x · Pf) Ψ(x)`. In the `n`-boson sector this is
multiplication by `exp(i x · Σ kᵢ)`. Strong continuity of field
translations supplies Bochner measurability on the full Hilbert space.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace ParticleField

/-- Position-dependent translation of the field. -/
def gauge : Space ≃ₗᵢ[ℂ] Space :=
  MathPhys.L2.unitaryFamily Fock.translation Fock.translation_continuous

theorem gauge_ae (u : Space) :
    gauge u =ᵐ[volume] fun x => Fock.translation x (u x) :=
  MathPhys.L2.unitaryFamily_ae _ _ u

/-- The exact sector formula, with both L² quotients respected. -/
theorem gauge_sector_ae (u : Space) :
    ∀ᵐ x ∂volume, ∀ n,
      Fock.sectorEmbedding n (gauge u x n) =ᵐ[Fock.sectorMeasure n]
        fun k => Fock.translationPhase x n k • Fock.sectorEmbedding n (u x n) k := by
  filter_upwards [gauge_ae u] with x hx
  intro n
  rw [hx, Fock.translation_apply]
  exact (Fock.translationSector_ae x n (u x n)).symm

theorem gauge_symm_ae (u : Space) :
    gauge.symm u =ᵐ[volume] fun x => Fock.translation (-x) (u x) := by
  have h := gauge_ae (gauge.symm u)
  rw [gauge.apply_symm_apply] at h
  filter_upwards [h] with x hx
  rw [hx, ← Fock.translation_add, neg_add_cancel, Fock.translation_zero]

end ParticleField
