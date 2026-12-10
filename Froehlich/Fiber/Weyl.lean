module

public import Froehlich.Fiber.MomentumDomain
public import MathPhys.QFT.Fock.WeylDomain
public import MathPhys.QFT.Fock.WeylField
public import MathPhys.QFT.Fock.WeylRootEnergy
public import MathPhys.Analysis.Operators.DomainLift

/-!
# Weyl displacement on the fiber energy domain

An L² displacement with three L² momentum moments preserves the entire
fiber form domain. It therefore induces an actual bounded equivalence
of complete energy coordinates. The physical inclusion, shifted momentum
components, and number form obey the exact Weyl covariance formulas.
The scalar first moments are retained; centered Gross coefficients are
a specialization rather than an extra construction assumption.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace Froehlich.Fiber

variable (P : Fock.Momentum) (f : Fock.OneParticleSpace) (mf : Fin 3 → Fock.OneParticleSpace)
  (hf : ∀ j, (fun k => (k j : ℂ) * f k) =ᵐ[volume] mf j)

include hf in
/-- The actual Weyl unitary preserves the full physical free-form domain. -/
theorem weyl_mem_energyDomain (u : EnergySpace P) :
    Fock.weyl f (energyEmbedding P u) ∈ energyDomain P := by
  apply (energyDomain_iff_momentum P _).mpr
  refine ⟨?_,fun j => ?_⟩
  · exact (Fock.weylRootInput f (numberInput P u)).property
  · apply (Fock.weyl_mem_momentum_iff j f (mf j) (hf j) (numberInput P u)).mpr
    exact (Fock.momentum j).mem_domain_of_mem_graph (kinetic_momentum_graph P j u)

/-- Bounded Weyl equivalence on complete fiber energy coordinates. -/
def weylEnergy : EnergySpace P ≃L[ℂ] EnergySpace P :=
  ContinuousLinearEquiv.domainLift (energyEmbedding P) (energyEmbedding_injective P)
    (Fock.weyl f).toContinuousLinearEquiv (weyl_mem_energyDomain P f mf hf)
    (fun u => by
      change (Fock.weyl f).symm (energyEmbedding P u) ∈ energyDomain P
      rw [Fock.weyl_symm]
      exact weyl_mem_energyDomain P (-f) (fun j => -mf j)
        (fun j => Fock.realProduct_neg (fun k => k j) f (mf j) (hf j)) u)

/-- The coordinate equivalence is the literal Fock Weyl unitary after physical inclusion. -/
theorem weylEnergy_embedding (u : EnergySpace P) :
    energyEmbedding P (weylEnergy P f mf hf u) = Fock.weyl f (energyEmbedding P u) :=
  ContinuousLinearEquiv.domainLift_embedding _ _ _ _ _ u

theorem weylEnergy_symm_embedding (u : EnergySpace P) :
    energyEmbedding P ((weylEnergy P f mf hf).symm u) = (Fock.weyl f).symm (energyEmbedding P u) :=
  ContinuousLinearEquiv.domainLift_symm_embedding _ _ _ _ _ u

theorem weylEnergy_numberInput (u : EnergySpace P) :
    numberInput P (weylEnergy P f mf hf u) = Fock.weylRootInput f (numberInput P u) :=
  Subtype.ext (weylEnergy_embedding P f mf hf u)

/-- Exact shifted momentum covariance, including an arbitrary nonzero scalar first moment. -/
theorem weylEnergy_kinetic (j : Fin 3) (u : EnergySpace P) :
    kinetic P j (weylEnergy P f mf hf u) = Fock.weyl f
      (kinetic P j u + Fock.field (mf j) (numberInput P u) +
        ⟪f,mf j⟫_ℂ • energyEmbedding P u) := by
  have hw := Fock.weyl_momentum_graph j f (mf j) (hf j) (numberInput P u)
    (kinetic P j u + (P j : ℂ) • energyEmbedding P u) (kinetic_momentum_graph P j u)
  have he : kinetic P j u + (P j : ℂ) • energyEmbedding P u +
      Fock.field (mf j) (numberInput P u) + ⟪f,mf j⟫_ℂ • energyEmbedding P u =
      (kinetic P j u + Fock.field (mf j) (numberInput P u) +
        ⟪f,mf j⟫_ℂ • energyEmbedding P u) + (P j : ℂ) • energyEmbedding P u := by abel
  rw [numberInput_coe,he,map_add,map_smul] at hw
  have hg := kinetic_momentum_graph P j (weylEnergy P f mf hf u)
  rw [weylEnergy_embedding] at hg
  exact add_right_cancel ((Fock.momentum j).mem_graph_snd_inj hg hw rfl)

/-- Centered displacements have no scalar contribution in momentum covariance. -/
theorem weylEnergy_kinetic_of_centered (hc : ∀ j, ⟪f,mf j⟫_ℂ = 0)
    (j : Fin 3) (u : EnergySpace P) :
    kinetic P j (weylEnergy P f mf hf u) =
      Fock.weyl f (kinetic P j u + Fock.field (mf j) (numberInput P u)) := by
  rw [weylEnergy_kinetic,hc,zero_smul,add_zero]

/-- The exact number form transforms on every energy-domain vector. -/
theorem weylEnergy_number_energy (u : EnergySpace P) :
    ‖numberAction P (weylEnergy P f mf hf u)‖ ^ 2 = ‖numberAction P u‖ ^ 2 +
      (⟪energyEmbedding P u,Fock.field f (numberInput P u)⟫_ℂ).re +
      ‖f‖ ^ 2 * ‖energyEmbedding P u‖ ^ 2 := by
  rw [← numberInput_action,weylEnergy_numberInput,Fock.weyl_numberRoot_energy,
    numberInput_action,numberInput_coe]

end Froehlich.Fiber
