module

public import Froehlich.Fiber.WeylContinuity
public import Froehlich.DirectIntegral.Form
public import MathPhys.Analysis.Measure.OperatorFieldEquiv

/-!
# Integrated Weyl equivalence on fiber energy coordinates

The momentum-continuous fiber energy maps have one uniform bound over
all total momenta. They and their inverses therefore act as actual
bounded inverse maps on the full Bochner L² energy space. Their physical
embedding is the constant Fock Weyl unitary applied in every fiber.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter

namespace Froehlich.DirectIntegral

variable (f : Fock.OneParticleSpace) (mf : Fin 3 → Fock.OneParticleSpace)
  (hf : ∀ j, (fun k => (k j : ℂ) * f k) =ᵐ[volume] mf j)

/-- The genuine uniformly bounded field of Weyl energy-coordinate maps. -/
def weylEnergyField : MathPhys.OperatorField (volume : Measure Fock.Momentum) Fock.Space Fock.Space where
  operator P := Fiber.weylEnergyMap P f mf hf
  measurable := (Fiber.weylEnergyMap_continuous f mf hf).stronglyMeasurable.aestronglyMeasurable
  bound := Fiber.weylEnergyBound f mf
  bound_nonneg := Fiber.weylEnergyBound_nonneg f mf
  norm_le := Eventually.of_forall (fun P => Fiber.weylEnergyMap_norm_le P f mf hf)

/-- The inverse field is the same construction for the negative displacement. -/
def inverseWeylEnergyField : MathPhys.OperatorField (volume : Measure Fock.Momentum) Fock.Space Fock.Space :=
  weylEnergyField (-f) (fun j => -mf j)
    (fun j => Fock.realProduct_neg (fun k => k j) f (mf j) (hf j))

theorem weylEnergyField_leftInverse (P : Fock.Momentum) :
    Function.LeftInverse (inverseWeylEnergyField f mf hf P) (weylEnergyField f mf hf P) := by
  intro u
  exact Fiber.weylEnergyMap_neg_apply P f mf hf u

theorem weylEnergyField_rightInverse (P : Fock.Momentum) :
    Function.RightInverse (inverseWeylEnergyField f mf hf P) (weylEnergyField f mf hf P) := by
  intro u
  exact Fiber.weylEnergyMap_apply_neg P f mf hf u

/-- The bounded equivalence on the full L² space of fiber energy coordinates. -/
def weylEnergy : ParticleField.Space ≃L[ℂ] ParticleField.Space :=
  (weylEnergyField f mf hf).toL2Equiv (inverseWeylEnergyField f mf hf)
    (Eventually.of_forall (weylEnergyField_leftInverse f mf hf))
    (Eventually.of_forall (weylEnergyField_rightInverse f mf hf))

theorem weylEnergy_ae (u : ParticleField.Space) :
    weylEnergy f mf hf u =ᵐ[volume] fun P => Fiber.weylEnergyMap P f mf hf (u P) :=
  (weylEnergyField f mf hf).toL2Equiv_ae _ _ _ u

theorem weylEnergy_symm_ae (u : ParticleField.Space) :
    (weylEnergy f mf hf).symm u =ᵐ[volume]
      fun P => inverseWeylEnergyField f mf hf P (u P) :=
  (weylEnergyField f mf hf).toL2Equiv_symm_ae _ _ _ u

/-- The full energy-coordinate lift has the exact physical Weyl action fiberwise. -/
theorem weylEnergy_embedding (u : ParticleField.Space) :
    embedding (weylEnergy f mf hf u) =
      (Fock.weyl f : Fock.Space →L[ℂ] Fock.Space).compLp (embedding u) := by
  apply Lp.ext
  filter_upwards [embedding_ae (weylEnergy f mf hf u),weylEnergy_ae f mf hf u,
    embedding_ae u,(Fock.weyl f : Fock.Space →L[ℂ] Fock.Space).coeFn_compLp (embedding u)]
    with P hJ hT hu hW
  rw [hJ,hT,hW,hu,Fiber.weylEnergyMap_embedding]
  rfl

theorem weylEnergy_norm_le (u : ParticleField.Space) :
    ‖weylEnergy f mf hf u‖ ≤ Fiber.weylEnergyBound f mf * ‖u‖ := by
  exact ((weylEnergyField f mf hf).toL2).le_of_opNorm_le
    (weylEnergyField f mf hf).toL2_norm_le u

theorem weylEnergy_symm_norm_le (u : ParticleField.Space) :
    ‖(weylEnergy f mf hf).symm u‖ ≤ Fiber.weylEnergyBound f mf * ‖u‖ := by
  change ‖(inverseWeylEnergyField f mf hf).toL2 u‖ ≤ _
  have h := ((inverseWeylEnergyField f mf hf).toL2).le_of_opNorm_le
    (inverseWeylEnergyField f mf hf).toL2_norm_le u
  have hb : (inverseWeylEnergyField f mf hf).bound = Fiber.weylEnergyBound f mf := by
    change Fiber.weylEnergyBound (-f) (fun j => -mf j) = _
    simp only [Fiber.weylEnergyBound,norm_neg,inner_neg_left,inner_neg_right,neg_neg]
  rwa [hb] at h

end Froehlich.DirectIntegral
