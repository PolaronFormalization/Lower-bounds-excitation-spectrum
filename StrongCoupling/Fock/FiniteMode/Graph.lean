module

public import StrongCoupling.Fock.FiniteMode.Coordinates

/-!
# Squeezing as a bounded map on number energy coordinates
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys
open MeasureTheory Filter
open scoped ENNReal Topology InnerProductSpace

namespace Fock

variable {K : Type*} {M : ℕ}

/-- n−(1/4)ΣκᵢΦ(bᵢ)² on the complete number form domain. -/
def finiteModeQuadraticEnergy (b : HilbertBasis (Fin M ⊕ K) ℂ OneParticleSpace)
    (κ : Fin M → ℝ) (u : Space) : ℝ :=
  ‖numberRootMap u‖ ^ 2 - (1 / 4 : ℝ) *
    ∑ i : Fin M, κ i * ‖numberEnergy.fieldMap (b (Sum.inl i)) u‖ ^ 2

/-- The finite-mode form is graph continuous, using existing field maps. -/
theorem finiteModeQuadraticEnergy_continuous (b : HilbertBasis (Fin M ⊕ K) ℂ OneParticleSpace)
    (κ : Fin M → ℝ) : Continuous (finiteModeQuadraticEnergy b κ) := by
  unfold finiteModeQuadraticEnergy
  fun_prop

/-- The squeezing unitary in number energy coordinates. -/
def finiteModeDilationGraphLinear (b : HilbertBasis (Fin M ⊕ K) ℂ OneParticleSpace)
    (κ : Fin M → ℝ) (hκ : ∀ i, κ i < 1) : Space →ₗ[ℂ] Space where
  toFun u := numberRootEquiv (finiteModePhysicalDilationNumberInput b κ hκ (numberInput u))
  map_add' u v := by
    rw [← numberRootEquiv.map_add]
    apply congrArg numberRootEquiv
    apply Subtype.ext
    rw [numberInput.map_add]
    exact map_add (finiteModePhysicalDilation b κ hκ) (numberEmbedding u) (numberEmbedding v)
  map_smul' a u := by
    rw [← numberRootEquiv.map_smul]
    apply congrArg numberRootEquiv
    apply Subtype.ext
    rw [numberInput.map_smul]
    exact map_smul (finiteModePhysicalDilation b κ hκ) a (numberEmbedding u)

@[simp] theorem finiteModeDilationGraph_embedding (b : HilbertBasis (Fin M ⊕ K) ℂ OneParticleSpace)
    (κ : Fin M → ℝ) (hκ : ∀ i, κ i < 1) (u : Space) :
    numberEmbedding (finiteModeDilationGraphLinear b κ hκ u) =
      finiteModePhysicalDilation b κ hκ (numberEmbedding u) :=
  numberEmbedding_equiv _

/-- The graph estimate uses the number operator values on both sides. -/
theorem finiteModeDilationGraph_norm_sq_le (b : HilbertBasis (Fin M ⊕ K) ℂ OneParticleSpace)
    (κ : Fin M → ℝ) (hκ : ∀ i, κ i < 1) (u : Space) :
    ‖finiteModeDilationGraphLinear b κ hκ u‖ ^ 2 ≤
      (∏ i, max 1 (max (Real.sqrt (1 - κ i)) (Real.sqrt (1 - κ i))⁻¹)) * ‖u‖ ^ 2 := by
  have hi : numberInput (finiteModeDilationGraphLinear b κ hκ u) =
      finiteModePhysicalDilationNumberInput b κ hκ (numberInput u) := by
    apply Subtype.ext
    exact finiteModeDilationGraph_embedding b κ hκ u
  have he : ‖finiteModeDilationGraphLinear b κ hκ u‖ ^ 2 =
      ‖finiteModePhysicalDilation b κ hκ (numberEmbedding u)‖ ^ 2 +
      ‖numberPower (1/2) (finiteModePhysicalDilationNumberInput b κ hκ (numberInput u))‖ ^ 2 := by
    rw [numberCoordinates_norm_sq, finiteModeDilationGraph_embedding]
    change _ + ‖numberPower (1/2) (numberInput (finiteModeDilationGraphLinear b κ hκ u))‖ ^ 2 = _
    rw [hi]
  have hu : ‖u‖ ^ 2 = ‖numberEmbedding u‖ ^ 2 +
      ‖numberPower (1/2) (numberInput u)‖ ^ 2 :=
    numberCoordinates_norm_sq u
  have h := finiteModePhysicalDilation_number_bound b κ hκ (numberInput u)
  change ‖finiteModePhysicalDilation b κ hκ (numberEmbedding u)‖ ^ 2 + _ ≤
    _ * (‖numberEmbedding u‖ ^ 2 + _) at h
  rw [← he, ← hu] at h
  exact h

private theorem finiteMode_bound_nonneg (κ : Fin M → ℝ) :
    0 ≤ ∏ i, max 1 (max (Real.sqrt (1 - κ i)) (Real.sqrt (1 - κ i))⁻¹) :=
  Finset.prod_nonneg (fun _ _ => zero_le_one.trans (le_max_left _ _))

/-- The physical product map is continuous in the complete number graph. -/
def finiteModeDilationGraphMap (b : HilbertBasis (Fin M ⊕ K) ℂ OneParticleSpace)
    (κ : Fin M → ℝ) (hκ : ∀ i, κ i < 1) : Space →L[ℂ] Space :=
  (finiteModeDilationGraphLinear b κ hκ).mkContinuous
    (Real.sqrt (∏ i, max 1 (max (Real.sqrt (1 - κ i)) (Real.sqrt (1 - κ i))⁻¹))) (by
      intro u
      apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
      rw [mul_pow, Real.sq_sqrt (finiteMode_bound_nonneg κ)]
      exact finiteModeDilationGraph_norm_sq_le b κ hκ u)

/-- This is the precise continuity needed for the finite-core extension. -/
theorem finiteModeQuadraticEnergy_dilated_continuous (b : HilbertBasis (Fin M ⊕ K) ℂ OneParticleSpace)
    (κ : Fin M → ℝ) (hκ : ∀ i, κ i < 1) :
    Continuous (fun u : Space =>
      finiteModeQuadraticEnergy b κ (finiteModeDilationGraphMap b κ hκ u)) :=
  (finiteModeQuadraticEnergy_continuous b κ).comp (finiteModeDilationGraphMap b κ hκ).continuous

end Fock

end
