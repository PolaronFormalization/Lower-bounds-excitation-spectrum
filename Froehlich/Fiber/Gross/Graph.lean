module

public import Froehlich.Fiber.Free
public import MathPhys.Analysis.Operators.DiagonalMap

/-!
# Complete coordinates for the free fiber operator domain

The reciprocal multiplier `(1 + h₀(P))⁻¹` is the actual free resolvent at
`-1`. Its range is exactly the complete free operator domain. We use Fock
space as normalized graph coordinates: a coordinate vector `w` represents
`u = (H₀(P)+1)⁻¹ w`, and its norm is precisely `‖(H₀(P)+1)u‖`.
This gives a complete source for ultraviolet limits of graph-bounded maps.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped InnerProductSpace

namespace Froehlich.Fiber.Gross

/-- The reciprocal shifted free symbol. -/
def graphReciprocal (P : Fock.Momentum) (n : ℕ) (k : Fock.Configuration n) : ℂ :=
  (((1 + freeSymbol P n k)⁻¹ : ℝ) : ℂ)

theorem graphReciprocal_measurable (P : Fock.Momentum) (n : ℕ) :
    Measurable (graphReciprocal P n) :=
  Complex.continuous_ofReal.measurable.comp
    (measurable_const.add (freeSymbol_measurable P n)).inv

theorem graphReciprocal_permutation (P : Fock.Momentum) (n : ℕ) (τ : Equiv.Perm (Fin n))
    (k : Fock.Configuration n) :
    graphReciprocal P n (fun i => k (τ i)) = graphReciprocal P n k := by
  simp only [graphReciprocal, freeSymbol_permutation]

theorem graphReciprocal_bound (P : Fock.Momentum) (n : ℕ) (k : Fock.Configuration n) :
    ‖graphReciprocal P n k‖ ≤ 1 := by
  have h : 0 ≤ freeSymbol P n k := freeSymbol_nonneg P n k
  rw [graphReciprocal, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact inv_le_one_of_one_le₀ (by linarith)

/-- The free graph embedding on a single particle sector. -/
def sectorGraphEmbedding (P : Fock.Momentum) (n : ℕ) : Fock.Sector n →L[ℂ] Fock.Sector n :=
  Fock.sectorMultiplier n (graphReciprocal P n) (graphReciprocal_measurable P n)
    (graphReciprocal_permutation P n) (graphReciprocal_bound P n)

theorem sectorGraphEmbedding_norm_le (P : Fock.Momentum) (n : ℕ) :
    ‖sectorGraphEmbedding P n‖ ≤ 1 :=
  Fock.sectorMultiplier_opNorm_le n _ _ _ zero_le_one _

/-- The complete normalized graph carrier is Fock space itself. -/
def graphEmbedding (P : Fock.Momentum) : Fock.Space →L[ℂ] Fock.Space :=
  lp.diagonalMap (sectorGraphEmbedding P) zero_le_one (sectorGraphEmbedding_norm_le P)

@[simp] theorem graphEmbedding_apply (P : Fock.Momentum) (u : Fock.Space) (n : ℕ) :
    graphEmbedding P u n = sectorGraphEmbedding P n (u n) := rfl

theorem graphEmbedding_ae (P : Fock.Momentum) (u : Fock.Space) (n : ℕ) :
    (fun k => graphReciprocal P n k * Fock.sectorEmbedding n (u n) k) =ᵐ[Fock.sectorMeasure n]
      Fock.sectorEmbedding n (graphEmbedding P u n) :=
  Fock.sectorMultiplier_ae n _ _ _ _ (u n)

theorem graphEmbedding_graph (P : Fock.Momentum) (u : Fock.Space) :
    (graphEmbedding P u, u - graphEmbedding P u) ∈ (freeHamiltonian P).graph := by
  apply (freeHamiltonian_graph_iff P _ _).mpr
  intro n
  have hs : Fock.sectorEmbedding n ((u - graphEmbedding P u) n) =ᵐ[Fock.sectorMeasure n]
      fun k => Fock.sectorEmbedding n (u n) k - Fock.sectorEmbedding n (graphEmbedding P u n) k := by
    change Fock.sectorEmbedding n (u n - graphEmbedding P u n) =ᵐ[Fock.sectorMeasure n] _
    rw [map_sub]
    exact Lp.coeFn_sub _ _
  filter_upwards [graphEmbedding_ae P u n, hs] with k he hs
  rw [hs, ← he]
  change (freeSymbol P n k : ℂ) * (graphReciprocal P n k * _) = _
  have hn : (1 + freeSymbol P n k : ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt (show 0 < 1 + freeSymbol P n k by linarith [freeSymbol_nonneg P n k])
  simp only [graphReciprocal, Complex.ofReal_inv, Complex.ofReal_add, Complex.ofReal_one]
  field_simp [hn]
  ring

/-- The physical vector represented by graph coordinates belongs to the exact free domain. -/
def graphInput (P : Fock.Momentum) : Fock.Space →ₗ[ℂ] (freeHamiltonian P).domain where
  toFun u := ⟨graphEmbedding P u,
    (freeHamiltonian P).mem_domain_iff.mpr ⟨u - graphEmbedding P u, graphEmbedding_graph P u⟩⟩
  map_add' u v := Subtype.ext (map_add (graphEmbedding P) u v)
  map_smul' c u := Subtype.ext (map_smul (graphEmbedding P) c u)

@[simp] theorem graphInput_coe (P : Fock.Momentum) (u : Fock.Space) :
    (graphInput P u : Fock.Space) = graphEmbedding P u := rfl

theorem graphInput_action (P : Fock.Momentum) (u : Fock.Space) :
    freeHamiltonian P (graphInput P u) = u - graphEmbedding P u :=
  (freeHamiltonian P).mem_graph_snd_inj ((freeHamiltonian P).mem_graph (graphInput P u))
    (graphEmbedding_graph P u) rfl

theorem graphEmbedding_right (P : Fock.Momentum) (u : (freeHamiltonian P).domain) :
    graphEmbedding P (freeHamiltonian P u + (u : Fock.Space)) = (u : Fock.Space) := by
  have hfree := (freeHamiltonian_graph_iff P _ _).mp ((freeHamiltonian P).mem_graph u)
  apply lp.ext
  funext n
  apply (Fock.sectorEmbedding n).injective
  apply Lp.ext
  have ha : Fock.sectorEmbedding n ((freeHamiltonian P u + (u : Fock.Space)) n) =ᵐ[Fock.sectorMeasure n]
      fun k => Fock.sectorEmbedding n (freeHamiltonian P u n) k + Fock.sectorEmbedding n ((u : Fock.Space) n) k := by
    change Fock.sectorEmbedding n (freeHamiltonian P u n + (u : Fock.Space) n) =ᵐ[Fock.sectorMeasure n] _
    rw [map_add]
    exact Lp.coeFn_add _ _
  filter_upwards [graphEmbedding_ae P (freeHamiltonian P u + (u : Fock.Space)) n, ha, hfree n]
    with k he ha hf
  rw [← he, ha, ← hf]
  change graphReciprocal P n k * ((freeSymbol P n k : ℂ) * _ + _) = _
  have hn : (1 + freeSymbol P n k : ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt (show 0 < 1 + freeSymbol P n k by linarith [freeSymbol_nonneg P n k])
  simp only [graphReciprocal, Complex.ofReal_inv, Complex.ofReal_add, Complex.ofReal_one]
  field_simp [hn]
  ring

/-- The graph embedding is the genuine two-sided free resolvent at `-1`. -/
theorem graphEmbedding_isResolvent (P : Fock.Momentum) :
    (freeHamiltonian P).IsResolvent (-1) (graphEmbedding P) where
  mem_domain u := (graphInput P u).property
  left_inv u := by
    change freeHamiltonian P (graphInput P u) - (-1 : ℂ) • graphEmbedding P u = u
    rw [graphInput_action, neg_one_smul, sub_neg_eq_add, sub_add_cancel]
  right_inv u := by
    change graphEmbedding P (freeHamiltonian P u - (-1 : ℂ) • (u : Fock.Space)) = (u : Fock.Space)
    rw [neg_one_smul, sub_neg_eq_add]
    exact graphEmbedding_right P u

theorem graphEmbedding_range (P : Fock.Momentum) : (graphEmbedding P).range = (freeHamiltonian P).domain := by
  ext u
  constructor
  · rintro ⟨w, rfl⟩
    exact (graphInput P w).property
  · intro hu
    exact ⟨freeHamiltonian P ⟨u, hu⟩ + u, graphEmbedding_right P ⟨u, hu⟩⟩

/-- Normalized graph coordinates of a vector in the full free operator domain. -/
def graphCoordinates (P : Fock.Momentum) : (freeHamiltonian P).domain →ₗ[ℂ] Fock.Space :=
  (freeHamiltonian P).toFun + (freeHamiltonian P).domain.subtype

@[simp] theorem graphCoordinates_apply (P : Fock.Momentum) (u : (freeHamiltonian P).domain) :
    graphCoordinates P u = freeHamiltonian P u + (u : Fock.Space) := rfl

@[simp] theorem graphCoordinates_input (P : Fock.Momentum) (u : Fock.Space) :
    graphCoordinates P (graphInput P u) = u := by
  rw [graphCoordinates_apply, graphInput_action, graphInput_coe, sub_add_cancel]

@[simp] theorem graphInput_coordinates (P : Fock.Momentum) (u : (freeHamiltonian P).domain) :
    graphInput P (graphCoordinates P u) = u :=
  Subtype.ext (graphEmbedding_right P u)

/-- Every complete free graph coordinate also determines its canonical energy coordinate. -/
def graphEnergyInput (P : Fock.Momentum) : Fock.Space →ₗ[ℂ] EnergySpace P :=
  (freeEnergyForm P).toCoerciveForm.formCoordinate.comp (graphInput P)

@[simp] theorem graphEnergyInput_embedding (P : Fock.Momentum) (u : Fock.Space) :
    energyEmbedding P (graphEnergyInput P u) = graphEmbedding P u :=
  (freeEnergyForm P).toCoerciveForm.formCoordinate_embedding (graphInput P u)

/-- The normalized source norm is exactly the shifted free graph norm. -/
theorem graph_norm (P : Fock.Momentum) (u : Fock.Space) :
    ‖freeHamiltonian P (graphInput P u) + (graphInput P u : Fock.Space)‖ = ‖u‖ := by
  rw [graphInput_action, graphInput_coe, sub_add_cancel]

end Froehlich.Fiber.Gross
