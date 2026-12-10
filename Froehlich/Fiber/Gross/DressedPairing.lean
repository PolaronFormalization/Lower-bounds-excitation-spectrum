module

public import Froehlich.Fiber.Gross.MixedLimit
public import Froehlich.Fiber.Gross.DressedGraph
public import MathPhys.QFT.Fock.DressingBounds

/-!
# The dressed form represents the explicit graph action

The limiting mixed commutator and the exact field-square pairing identify
every term of the dressed sesquilinear form on the full free operator
domain. This proves symmetry of the explicit perturbation from the
Hermiticity of the independently defined form, including its singular
annihilation term.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace NNReal

namespace Froehlich.Fiber.Gross

theorem dressingCorrection_pairing (α : ℝ≥0) (K : ℝ) (hK : 0 < K)
    (P : Fock.Momentum) (u : EnergySpace P) (v : Fock.Space) :
    (kineticEnergy P).dressingCorrection (Froehlich.Gross.momentumCoefficient α K hK)
      u (graphEnergyInput P v) =
      ⟪energyEmbedding P u, dressingCorrection α K hK P v⟫_ℂ := by
  rw [Fock.KineticEnergy.dressingCorrection_apply]
  change (2 : ℂ) * (∑ j : Fin 3,
    (⟪kinetic P j u, (kineticEnergy P).annihilationMap
      (Froehlich.Gross.momentumCoefficient α K hK j) (graphEnergyInput P v)⟫_ℂ +
    ⟪(kineticEnergy P).annihilationMap (Froehlich.Gross.momentumCoefficient α K hK j) u,
      kinetic P j (graphEnergyInput P v)⟫_ℂ)) + _ = _
  rw [mixedLimit_pairing]
  simp_rw [fieldProductGraph_pairing]
  simp only [dressingCorrection, add_apply, sub_apply, smul_apply, sum_apply,
    inner_add_right, inner_sub_right, inner_smul_right, inner_neg_right, inner_sum]
  ring

/-- The complete explicit form equals the physical pairing with the dressed free-domain action. -/
theorem dressingForm_graph_pairing (α : ℝ≥0) (K : ℝ) (hK : 0 < K)
    (P : Fock.Momentum) (u : EnergySpace P) (v : Fock.Space) :
    (kineticEnergy P).dressingForm (cutoffL2 α K) (Froehlich.Gross.momentumCoefficient α K hK)
      (Froehlich.Gross.energyShift α K) u (graphEnergyInput P v) =
      ⟪energyEmbedding P u, freeHamiltonian P (graphInput P v) + dressingGraph α K hK P v⟫_ℂ := by
  rw [Fock.KineticEnergy.dressingForm_apply, dressingCorrection_pairing,
    Fock.KineticEnergy.fieldForm_eq_pairing]
  change freeForm P u (graphEnergyInput P v) +
    ⟪energyEmbedding P u, Fock.field (cutoffL2 α K) (numberInput P (graphEnergyInput P v))⟫_ℂ +
    ⟪energyEmbedding P u, dressingCorrection α K hK P v⟫_ℂ +
    (Froehlich.Gross.energyShift α K : ℂ) *
      ⟪energyEmbedding P u, energyEmbedding P (graphEnergyInput P v)⟫_ℂ = _
  rw [graphEnergyInput_embedding]
  have hf := (freeEnergyForm P).toCoerciveForm.associatedOperator_form_identity (graphInput P v) u
  change freeForm P u (graphEnergyInput P v) =
    ⟪energyEmbedding P u, freeHamiltonian P (graphInput P v)⟫_ℂ at hf
  rw [hf]
  simp only [dressingGraph, add_apply, smul_apply, inner_add_right, inner_smul_right,
    fieldGraph_apply, graphNumberInput, LinearMap.comp_apply]
  ring

/-- The explicit perturbation is symmetric on the full original free domain. -/
theorem dressingRestriction_symmetric (α : ℝ≥0) (K : ℝ) (hK : 0 < K)
    (P : Fock.Momentum) (u v : (freeHamiltonian P).domain) :
    ⟪dressingRestriction α K hK P u, (v : Fock.Space)⟫_ℂ =
      ⟪(u : Fock.Space), dressingRestriction α K hK P v⟫_ℂ := by
  have hu := dressingForm_graph_pairing α K hK P
    (graphEnergyInput P (graphCoordinates P u)) (graphCoordinates P v)
  have hv := dressingForm_graph_pairing α K hK P
    (graphEnergyInput P (graphCoordinates P v)) (graphCoordinates P u)
  rw [graphInput_coordinates, graphEnergyInput_embedding] at hu hv
  have he (w : (freeHamiltonian P).domain) : graphEmbedding P (graphCoordinates P w) = (w : Fock.Space) :=
    graphEmbedding_right P w
  rw [he u] at hu
  rw [he v] at hv
  have hh := (kineticEnergy P).dressingForm_hermitian (cutoffL2 α K)
    (Froehlich.Gross.momentumCoefficient α K hK) (Froehlich.Gross.energyShift α K)
    (graphEnergyInput P (graphCoordinates P u)) (graphEnergyInput P (graphCoordinates P v))
  rw [hu, hv] at hh
  simp only [Complex.star_def, inner_conj_symm, inner_add_right, map_add] at hh
  have hfree : (freeHamiltonian P).IsFormalAdjoint (freeHamiltonian P) := by
    simpa only [LinearPMap.isSelfAdjoint_def.mp (freeHamiltonian_isSelfAdjoint P)] using
      LinearPMap.adjoint_isFormalAdjoint (freeHamiltonian_isSelfAdjoint P).dense_domain
  have hs := hfree u v
  change ⟪dressingGraph α K hK P (graphCoordinates P u), (v : Fock.Space)⟫_ℂ =
    ⟪(u : Fock.Space), dressingGraph α K hK P (graphCoordinates P v)⟫_ℂ
  linear_combination -hh - hs

end Froehlich.Fiber.Gross
