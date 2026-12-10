module

public import MathPhys.QFT.ParticleField.Basic
public import MathPhys.QFT.Fock.Coordinates
public import MathPhys.Analysis.Fourier.Map

/-!
# Particle-field sector coordinates

The bounded coordinate maps extract each boson sector from a Fock-valued
L² function. Their ambient versions include the symmetric sector in the
ordinary configuration-space L² space, uniformly including the vacuum.
Together these coordinates determine the original full-space vector.
They commute with the physical Fourier transform in the particle variable.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace ParticleField

/-- Evaluation of one Fock sector in its ambient configuration-space L² space. -/
def sectorEvaluation (n : ℕ) : Fock.Space →L[ℂ] Fock.AmbientSector n :=
  (Fock.sectorEmbedding n).toContinuousLinearMap.comp (lp.evalCLM ℂ Fock.Sector 2 n)

@[simp] theorem sectorEvaluation_apply (n : ℕ) (u : Fock.Space) :
    sectorEvaluation n u = Fock.sectorEmbedding n (u n) := rfl

/-- The ambient sector-valued L² coordinate of a full particle-field vector. -/
def ambientCoordinate (n : ℕ) : Space →L[ℂ]
    Lp (Fock.AmbientSector n) 2 (volume : Measure Fock.Momentum) :=
  (sectorEvaluation n).compLpL 2 volume

theorem ambientCoordinate_ae (n : ℕ) (u : Space) :
    ambientCoordinate n u =ᵐ[volume] fun x => Fock.sectorEmbedding n (u x n) :=
  (sectorEvaluation n).coeFn_compLp u

/-- All ambient sector coordinates jointly distinguish full-space vectors. -/
theorem ambientCoordinate_ext {u v : Space}
    (h : ∀ n, ambientCoordinate n u = ambientCoordinate n v) : u = v := by
  apply Lp.ext
  filter_upwards [ae_all_iff.mpr (fun n => ambientCoordinate_ae n u),
    ae_all_iff.mpr (fun n => ambientCoordinate_ae n v)] with x hu hv
  apply lp.ext
  funext n
  apply (Fock.sectorEmbedding n).injective
  rw [← hu n, ← hv n, h n]

/-- The Fourier transform acts independently on each ambient sector coordinate. -/
theorem ambientCoordinate_fourier (n : ℕ) (u : Space) :
    ambientCoordinate n (MathPhys.L2.physicalFourier Fock.Momentum Fock.Space u) =
      MathPhys.L2.physicalFourier Fock.Momentum (Fock.AmbientSector n) (ambientCoordinate n u) :=
  (MathPhys.L2.physicalFourier_map (sectorEvaluation n) u).symm

theorem ambientCoordinate_fourier_symm (n : ℕ) (u : Space) :
    ambientCoordinate n ((MathPhys.L2.physicalFourier Fock.Momentum Fock.Space).symm u) =
      (MathPhys.L2.physicalFourier Fock.Momentum (Fock.AmbientSector n)).symm
        (ambientCoordinate n u) :=
  (MathPhys.L2.physicalFourier_symm_map (sectorEvaluation n) u).symm

end ParticleField
