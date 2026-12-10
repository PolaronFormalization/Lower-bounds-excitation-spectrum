module

public import Froehlich.Fiber.Gross.FieldGraph
public import Froehlich.Fiber.Gross.MomentumGraph
public import Froehlich.Fiber.Gross.NumberGraph
public import Froehlich.Fiber.Gross.Singular
public import Froehlich.Gross.Energy

/-!
# The explicit Gross perturbation on the free operator domain

The dressed interaction is assembled from actual fields, the mixed field–
particle-momentum actions, field squares, and the ultraviolet limit of
the second-moment annihilation. Every term acts on complete free graph
coordinates. The scalar term uses the independently integrated Gross
energy. Symmetry and identification with the dressed closed form are
separate statements; the graph action here assumes neither.
-/

@[expose] public section

noncomputable section

open scoped NNReal

namespace Froehlich.Fiber.Gross

/-- The high-momentum graph terms, without the regular field or scalar energy. -/
def dressingCorrection (α : ℝ≥0) (K : ℝ) (hK : 0 < K) (P : Fock.Momentum) :
    Fock.Space →L[ℂ] Fock.Space :=
  -(2 : ℂ) • (∑ j : Fin 3, fieldMomentumGraph P j (Froehlich.Gross.momentumCoefficient α K hK j)) -
    (2 : ℂ) • singularAnnihilation α K hK P +
      ∑ j : Fin 3, fieldProductGraph P (Froehlich.Gross.momentumCoefficient α K hK j)
        (Froehlich.Gross.momentumCoefficient α K hK j)

/-- The explicit perturbation in normalized free graph coordinates. -/
def dressingGraph (α : ℝ≥0) (K : ℝ) (hK : 0 < K) (P : Fock.Momentum) :
    Fock.Space →L[ℂ] Fock.Space :=
  fieldGraph P (cutoffL2 α K) + dressingCorrection α K hK P +
    (Froehlich.Gross.energyShift α K : ℂ) • graphEmbedding P

/-- The explicit perturbation on the entire free operator domain. -/
def dressingRestriction (α : ℝ≥0) (K : ℝ) (hK : 0 < K) (P : Fock.Momentum) :
    (freeHamiltonian P).domain →ₗ[ℂ] Fock.Space :=
  (dressingGraph α K hK P).toLinearMap.comp (graphCoordinates P)

theorem dressingGraph_apply (α : ℝ≥0) (K : ℝ) (hK : 0 < K) (P : Fock.Momentum) (u : Fock.Space) :
    dressingGraph α K hK P u = fieldGraph P (cutoffL2 α K) u -
      (2 : ℂ) • (∑ j : Fin 3,
        Fock.field (Froehlich.Gross.momentumCoefficient α K hK j) (momentumNumberInput P j u)) -
      (2 : ℂ) • singularAnnihilation α K hK P u +
      (∑ j : Fin 3, Fock.field (Froehlich.Gross.momentumCoefficient α K hK j)
        (Fock.fieldNumberRoot (Froehlich.Gross.momentumCoefficient α K hK j) (freeNumberInput P u))) +
      (Froehlich.Gross.energyShift α K : ℂ) • graphEmbedding P u := by
  simp only [dressingGraph, dressingCorrection, add_apply,
    sub_apply, smul_apply, sum_apply,
    neg_smul, fieldMomentumGraph_apply, fieldProductGraph_apply]
  abel

/-- The graph correction is controlled by its actual one-particle norms and convolution tail. -/
theorem dressingCorrection_norm_le (α : ℝ≥0) (K : ℝ) (hK : 0 < K) (P : Fock.Momentum) :
    ‖dressingCorrection α K hK P‖ ≤
      2 * (∑ j : Fin 3, ‖Froehlich.Gross.momentumCoefficient α K hK j‖) +
      Real.sqrt (Froehlich.Gross.convolutionError α K) +
      6 * (∑ j : Fin 3, ‖Froehlich.Gross.momentumCoefficient α K hK j‖ ^ 2) := by
  have hm : ‖∑ j : Fin 3, fieldMomentumGraph P j (Froehlich.Gross.momentumCoefficient α K hK j)‖ ≤
      ∑ j : Fin 3, ‖Froehlich.Gross.momentumCoefficient α K hK j‖ :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum (fun j _ => fieldMomentumGraph_norm_le P j _))
  have hs : ‖∑ j : Fin 3, fieldProductGraph P (Froehlich.Gross.momentumCoefficient α K hK j)
      (Froehlich.Gross.momentumCoefficient α K hK j)‖ ≤
      6 * (∑ j : Fin 3, ‖Froehlich.Gross.momentumCoefficient α K hK j‖ ^ 2) := by
    calc
      _ ≤ ∑ j : Fin 3, ‖fieldProductGraph P (Froehlich.Gross.momentumCoefficient α K hK j)
          (Froehlich.Gross.momentumCoefficient α K hK j)‖ := norm_sum_le _ _
      _ ≤ ∑ j : Fin 3, 6 * ‖Froehlich.Gross.momentumCoefficient α K hK j‖ ^ 2 :=
        Finset.sum_le_sum (fun j _ => by
          simpa only [pow_two, mul_assoc] using fieldProductGraph_norm_le P
            (Froehlich.Gross.momentumCoefficient α K hK j) (Froehlich.Gross.momentumCoefficient α K hK j))
      _ = _ := (Finset.mul_sum _ _ _).symm
  have ha := singularAnnihilation_norm_le α K hK P
  calc
    _ ≤ ‖-(2 : ℂ) • (∑ j : Fin 3, fieldMomentumGraph P j (Froehlich.Gross.momentumCoefficient α K hK j)) -
        (2 : ℂ) • singularAnnihilation α K hK P‖ +
        ‖∑ j : Fin 3, fieldProductGraph P (Froehlich.Gross.momentumCoefficient α K hK j)
          (Froehlich.Gross.momentumCoefficient α K hK j)‖ := norm_add_le _ _
    _ ≤ (2 * ‖∑ j : Fin 3, fieldMomentumGraph P j (Froehlich.Gross.momentumCoefficient α K hK j)‖ +
        2 * ‖singularAnnihilation α K hK P‖) +
        ‖∑ j : Fin 3, fieldProductGraph P (Froehlich.Gross.momentumCoefficient α K hK j)
          (Froehlich.Gross.momentumCoefficient α K hK j)‖ := by
      gcongr
      simpa only [norm_smul, norm_neg, Complex.norm_ofNat] using norm_sub_le
        (-(2 : ℂ) • (∑ j : Fin 3, fieldMomentumGraph P j (Froehlich.Gross.momentumCoefficient α K hK j)))
        ((2 : ℂ) • singularAnnihilation α K hK P)
    _ ≤ _ := by linarith

end Froehlich.Fiber.Gross
