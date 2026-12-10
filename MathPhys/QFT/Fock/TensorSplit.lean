module

public import MathPhys.QFT.Fock.Tensor
public import MathPhys.Analysis.Measure.Equivalence

/-!
# Splitting tensor coordinates

Separating one momentum coordinate is unitary on the ambient sector.
The product of one-particle factors splits into the first factor and the
remaining product. The empty configuration L² space is exactly scalar vacuum.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter

namespace Fock

/-- The ambient L² unitary splitting off one distinguished momentum coordinate. -/
def splitSector (n : ℕ) (j : Fin (n+1)) :
    AmbientSector (n+1) ≃ₗᵢ[ℂ] Lp ℂ 2 ((volume : Measure Momentum).prod (sectorMeasure n)) :=
  MathPhys.L2.pullback (splitCoordinates n j).symm ((splitCoordinates_preserving n j).symm _)

theorem splitSector_ae (n : ℕ) (j : Fin (n+1)) (u : AmbientSector (n+1)) :
    splitSector n j u =ᵐ[(volume : Measure Momentum).prod (sectorMeasure n)]
      fun z => u ((splitCoordinates n j).symm z) := MathPhys.L2.pullback_ae _ _ _

theorem splitSector_prepend (n : ℕ) (f : OneParticleSpace) (u : AmbientSector n) :
    splitSector n 0 (prepend f n u) = MathPhys.L2.tensor f u := by
  exact MathPhys.L2.pullback_inverse (splitCoordinates n 0).symm
    ((splitCoordinates_preserving n 0).symm _) _

theorem prepend_tensor (n : ℕ) (f : OneParticleSpace) (g : Fin n → OneParticleSpace) :
    prepend f n (tensor n g) = tensor (n+1) (Fin.cons f g) := by
  apply Lp.ext
  have htail : QuasiMeasurePreserving
      (fun k : Configuration (n+1) => fun i : Fin n => k i.succ)
      (sectorMeasure (n+1)) (sectorMeasure n) :=
    (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure Momentum)) (ν := sectorMeasure n)).comp
      (splitCoordinates_preserving n 0).quasiMeasurePreserving
  filter_upwards [prepend_ae f n (tensor n g), htail.ae (tensor_ae n g),
    tensor_ae (n+1) (Fin.cons f g)] with k h₁ h₂ h₃
  rw [h₁,h₂,h₃]
  simp [tensorRep, Fin.prod_univ_succ]

theorem tensor_split (n : ℕ) (f : Fin (n+1) → OneParticleSpace) :
    splitSector n 0 (tensor (n+1) f) =
      MathPhys.L2.tensor (f 0) (tensor n (fun i => f i.succ)) := by
  have he : Fin.cons (f 0) (fun i => f i.succ) = f := by ext i; refine Fin.cases ?_ (fun _ => ?_) i <;> rfl
  rw [← he, ← prepend_tensor, splitSector_prepend]
  rfl

theorem tensor_zero (f : Fin 0 → OneParticleSpace) : tensor 0 f = vacuumEmbedding 1 := by
  apply Lp.ext
  filter_upwards [tensor_ae 0 f, vacuumEmbedding_ae 1] with k hk h1
  rw [hk,h1]
  simp [tensorRep]

theorem vacuumEmbedding_surjective : Function.Surjective vacuumEmbedding := by
  intro u
  refine ⟨u (fun i => Fin.elim0 i), ?_⟩
  apply Lp.ext
  exact (vacuumEmbedding_ae _).trans
    (Eventually.of_forall (fun k => congrArg u (Subsingleton.elim _ k)))

end Fock
