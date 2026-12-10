module

public import Froehlich.Fiber.Gross.ConvolutionGraph
public import Froehlich.Fiber.EnergyIdentity
public import MathPhys.QFT.Fock.SmearingContinuity
public import MathPhys.Analysis.Forms.EnergyRestriction

/-!
# Ordinary fields on complete free graph coordinates

The free graph-to-energy map is the adjoint of the reciprocal-energy
embedding and is a contraction. Every L²-smeared field is bounded on these
graph coordinates and depends Lipschitz continuously on its coefficient.
On the actual free operator domain it has relative operator bound zero,
with a uniform explicit remainder independent of total momentum.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace Froehlich.Fiber.Gross

theorem graphEnergyInput_eq_adjoint (P : Fock.Momentum) (u : Fock.Space) :
    graphEnergyInput P u = (energyEmbedding P).adjoint u := by
  have h : ∀ v, freeForm P v (graphEnergyInput P u) =
      ⟪energyEmbedding P v, freeHamiltonian P (graphInput P u)⟫_ℂ :=
    (freeEnergyForm P).toCoerciveForm.associatedOperator_form_identity (graphInput P u)
  have he := (freeForm_weak_iff P _ _).mp h
  rw [graphEnergyInput_embedding, graphInput_action, sub_add_cancel] at he
  exact he

/-- The bounded canonical inclusion of normalized graph coordinates into energy coordinates. -/
def graphEnergyMap (P : Fock.Momentum) : Fock.Space →L[ℂ] EnergySpace P :=
  (energyEmbedding P).adjoint

@[simp] theorem graphEnergyMap_apply (P : Fock.Momentum) (u : Fock.Space) :
    graphEnergyMap P u = graphEnergyInput P u := (graphEnergyInput_eq_adjoint P u).symm

theorem graphEnergyMap_norm_le (P : Fock.Momentum) : ‖graphEnergyMap P‖ ≤ 1 := by
  rw [graphEnergyMap, ContinuousLinearMap.adjoint.norm_map]
  exact (energyEmbedding P).opNorm_le_bound zero_le_one
    (fun u => by simpa only [one_mul] using energyEmbedding_norm_le P u)

/-- The ordinary field composed with the actual shifted free resolvent. -/
def fieldGraph (P : Fock.Momentum) (f : Fock.OneParticleSpace) : Fock.Space →L[ℂ] Fock.Space :=
  ((kineticEnergy P).creationMap f + (kineticEnergy P).annihilationMap f).comp (graphEnergyMap P)

@[simp] theorem fieldGraph_apply (P : Fock.Momentum) (f : Fock.OneParticleSpace) (u : Fock.Space) :
    fieldGraph P f u = Fock.field f (graphNumberInput P u) := by
  change (kineticEnergy P).creationMap f (graphEnergyMap P u) +
    (kineticEnergy P).annihilationMap f (graphEnergyMap P u) = _
  rw [graphEnergyMap_apply]
  rfl

theorem fieldGraph_norm_le (P : Fock.Momentum) (f : Fock.OneParticleSpace) :
    ‖fieldGraph P f‖ ≤ 2 * ‖f‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  have h := Fock.field_norm_le f (graphNumberInput P u)
  have hs := (kineticEnergy P).shiftedRoot_norm_le (graphEnergyInput P u)
  have hg := (graphEnergyMap P).le_of_opNorm_le (graphEnergyMap_norm_le P) u
  rw [one_mul, graphEnergyMap_apply] at hg
  rw [fieldGraph_apply]
  exact h.trans (mul_le_mul_of_nonneg_left (hs.trans hg) (by positivity))

theorem fieldGraph_sub (P : Fock.Momentum) (f g : Fock.OneParticleSpace) :
    fieldGraph P (f - g) = fieldGraph P f - fieldGraph P g := by
  apply ContinuousLinearMap.ext
  intro u
  simp only [sub_apply, fieldGraph_apply, Fock.field_apply,
    Fock.creationOnRoot_sub, Fock.annihilationOnRoot_sub, LinearMap.sub_apply]
  abel

theorem fieldGraph_lipschitz (P : Fock.Momentum) : LipschitzWith 2 (fieldGraph P) := by
  apply LipschitzWith.of_dist_le_mul
  intro f g
  rw [dist_eq_norm, dist_eq_norm, ← fieldGraph_sub]
  exact fieldGraph_norm_le P (f - g)

theorem fieldGraph_on_free (P : Fock.Momentum) (f : Fock.OneParticleSpace)
    (u : (freeHamiltonian P).domain) :
    fieldGraph P f (graphCoordinates P u) =
      Fock.field f (numberInput P ((freeEnergyForm P).toCoerciveForm.formCoordinate u)) := by
  rw [fieldGraph_apply]
  change Fock.field f (numberInput P ((freeEnergyForm P).toCoerciveForm.formCoordinate
    (graphInput P (graphCoordinates P u)))) = _
  rw [graphInput_coordinates]

/-- The low field is infinitesimally bounded relative to the free operator, uniformly in `P`. -/
theorem fieldGraph_relative_bound (P : Fock.Momentum) (f : Fock.OneParticleSpace)
    {a : ℝ} (ha : 0 < a) (u : (freeHamiltonian P).domain) :
    ‖fieldGraph P f (graphCoordinates P u)‖ ≤ a * ‖freeHamiltonian P u‖ +
      (2 * ‖f‖ + (2 * ‖f‖) ^ 2 / a) * ‖(u : Fock.Space)‖ := by
  let V := (kineticEnergy P).creationMap f + (kineticEnergy P).annihilationMap f
  have hV : ‖V‖ ≤ 2 * ‖f‖ := (norm_add_le _ _).trans
    (by linarith [(kineticEnergy P).creationMap_coefficient_norm f,
      (kineticEnergy P).annihilationMap_coefficient_norm f])
  have h := (freeEnergyForm P).operatorRestriction_relative_bound V ha u
  have hcoeff : ‖V‖ + ‖V‖ ^ 2 / a ≤ 2 * ‖f‖ + (2 * ‖f‖) ^ 2 / a := by
    exact add_le_add hV (div_le_div_of_nonneg_right
      ((sq_le_sq₀ (norm_nonneg V) (by positivity)).mpr hV) ha.le)
  rw [fieldGraph_on_free]
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)))

end Froehlich.Fiber.Gross
