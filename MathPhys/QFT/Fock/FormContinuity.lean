module

public import MathPhys.QFT.Fock.SmearingContinuity

/-!
# Continuity of field and commutator forms in their coefficients

On fixed energy vectors, the ordinary field and momentum commutator forms
depend continuously on their L² smearing coefficients. The proof uses the
operator-norm Lipschitz bounds for creation and annihilation, and applies
to arbitrary finite families of kinetic components.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace Fock.KineticEnergy

variable {Q ι : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [Fintype ι]
variable (d : KineticEnergy Q ι)

theorem fieldForm_coefficient_continuous (u v : Q) :
    Continuous (fun f => d.fieldForm f u v) := by
  have ha (w : Q) : Continuous (fun f => d.annihilationMap f w) :=
    d.annihilationMap_coefficient_lipschitz.continuous.clm_apply continuous_const
  change Continuous (fun f => ⟪d.energy.embedding u, d.annihilationMap f v⟫_ℂ +
    ⟪d.annihilationMap f u, d.energy.embedding v⟫_ℂ)
  exact (continuous_const.inner (ha v)).add ((ha u).inner continuous_const)

theorem momentumForm_coefficient_continuous (u v : Q) :
    Continuous (fun g : ι → OneParticleSpace => d.momentumForm g u v) := by
  have hs (j : ι) (w : Q) : Continuous (fun g : ι → OneParticleSpace => d.skewMap (g j) w) :=
    ((d.creationMap_coefficient_lipschitz.continuous.comp (continuous_apply j)).sub
      (d.annihilationMap_coefficient_lipschitz.continuous.comp (continuous_apply j))).clm_apply
        continuous_const
  simp only [momentumForm, MathPhys.Form.crossSum_apply, ContinuousLinearMap.coe_coe]
  exact continuous_finsetSum _ (fun j _ =>
    (continuous_const.inner (hs j v)).add ((hs j u).inner continuous_const))

end Fock.KineticEnergy
