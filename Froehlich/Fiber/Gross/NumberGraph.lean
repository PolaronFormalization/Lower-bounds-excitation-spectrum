module

public import Froehlich.Fiber.Gross.Graph
public import MathPhys.QFT.Fock.FieldSquare

/-!
# Number graph coordinates inside the free fiber domain

The ratio `(n+1)/(1+h₀(P))` is a contraction. It sends complete free graph
coordinates to complete number graph coordinates, proving the exact
inclusion `D(H₀(P)) ⊆ D(N)`. Products of ordinary fields therefore act on
the free domain and obey uniform graph bounds, with no total-momentum
dependence in the constants.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace Froehlich.Fiber.Gross

/-- The multiplier of `(N+1)(H₀(P)+1)⁻¹`. -/
def numberGraphRatio (P : Fock.Momentum) (n : ℕ) (k : Fock.Configuration n) : ℝ :=
  ((n : ℝ) + 1) / (1 + freeSymbol P n k)

theorem numberGraphRatio_measurable (P : Fock.Momentum) (n : ℕ) :
    Measurable (numberGraphRatio P n) :=
  measurable_const.div (measurable_const.add (freeSymbol_measurable P n))

theorem numberGraphRatio_permutation (P : Fock.Momentum) (n : ℕ)
    (τ : Equiv.Perm (Fin n)) (k : Fock.Configuration n) :
    numberGraphRatio P n (fun i => k (τ i)) = numberGraphRatio P n k := by
  simp only [numberGraphRatio, freeSymbol_permutation]

theorem numberGraphRatio_bound (P : Fock.Momentum) (n : ℕ) (k : Fock.Configuration n) :
    |numberGraphRatio P n k| ≤ 1 := by
  have hd : 0 < 1 + freeSymbol P n k := by linarith [freeSymbol_nonneg P n k]
  rw [numberGraphRatio, abs_of_nonneg (by positivity)]
  apply (div_le_one hd).mpr
  unfold freeSymbol
  nlinarith [sq_nonneg ‖Fock.sectorMomentum n k - P‖]

def numberGraphSector (P : Fock.Momentum) (n : ℕ) : Fock.Sector n →L[ℂ] Fock.Sector n :=
  Fock.sectorMultiplier n (fun k => (numberGraphRatio P n k : ℂ))
    (Complex.continuous_ofReal.measurable.comp (numberGraphRatio_measurable P n))
    (fun τ k => congrArg (fun r : ℝ => (r : ℂ)) (numberGraphRatio_permutation P n τ k))
    (C := 1) (fun k => by simpa only [Complex.norm_real, Real.norm_eq_abs] using numberGraphRatio_bound P n k)

theorem numberGraphSector_norm_le (P : Fock.Momentum) (n : ℕ) : ‖numberGraphSector P n‖ ≤ 1 :=
  Fock.sectorMultiplier_opNorm_le n _ _ _ zero_le_one _

/-- The contraction from normalized free graph coordinates to number graph coordinates. -/
def freeNumberGraph (P : Fock.Momentum) : Fock.Space →L[ℂ] Fock.Space :=
  lp.diagonalMap (numberGraphSector P) zero_le_one (numberGraphSector_norm_le P)

theorem freeNumberGraph_norm_le (P : Fock.Momentum) : ‖freeNumberGraph P‖ ≤ 1 :=
  lp.diagonalMap_opNorm_le _ zero_le_one (numberGraphSector_norm_le P)

theorem freeNumberGraph_ae (P : Fock.Momentum) (u : Fock.Space) (n : ℕ) :
    (fun k => (numberGraphRatio P n k : ℂ) * Fock.sectorEmbedding n (u n) k) =ᵐ[Fock.sectorMeasure n]
      Fock.sectorEmbedding n (freeNumberGraph P u n) :=
  Fock.sectorMultiplier_ae n _ _ _ _ (u n)

theorem numberGraphEmbedding_freeNumberGraph (P : Fock.Momentum) (u : Fock.Space) :
    Fock.numberGraphEmbedding (freeNumberGraph P u) = graphEmbedding P u := by
  apply lp.ext
  funext n
  apply (Fock.sectorEmbedding n).injective
  apply Lp.ext
  have hs : Fock.sectorEmbedding n (Fock.numberGraphEmbedding (freeNumberGraph P u) n) =ᵐ[Fock.sectorMeasure n]
      fun k => (((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)) * Fock.sectorEmbedding n (freeNumberGraph P u n) k := by
    rw [Fock.numberGraphEmbedding_apply, map_smul]
    exact Lp.coeFn_smul _ _
  filter_upwards [freeNumberGraph_ae P u n, graphEmbedding_ae P u n, hs] with k hn hg hs
  rw [hs, ← hn, ← hg]
  simp only [numberGraphRatio, graphReciprocal, div_eq_mul_inv, Complex.ofReal_mul, Complex.ofReal_inv]
  have hn : (((n : ℝ) + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  field_simp [hn]

/-- The same free-domain vector with its proved number-domain membership. -/
def freeNumberInput (P : Fock.Momentum) : Fock.Space →ₗ[ℂ] Fock.number.domain :=
  Fock.numberGraphInput.comp (freeNumberGraph P).toLinearMap

@[simp] theorem freeNumberInput_coe (P : Fock.Momentum) (u : Fock.Space) :
    (freeNumberInput P u : Fock.Space) = graphEmbedding P u :=
  numberGraphEmbedding_freeNumberGraph P u

theorem freeNumberInput_coordinates (P : Fock.Momentum) (u : Fock.Space) :
    Fock.numberGraphCoordinates (freeNumberInput P u) = freeNumberGraph P u :=
  Fock.numberGraphCoordinates_input _

theorem free_domain_le_number (P : Fock.Momentum) : (freeHamiltonian P).domain ≤ Fock.number.domain := by
  intro u hu
  have h := (freeNumberInput P (graphCoordinates P ⟨u, hu⟩)).property
  rw [freeNumberInput_coe, graphCoordinates_apply, graphEmbedding_right] at h
  exact h

/-- A literal product of two fields on the complete free graph coordinates. -/
def fieldProductGraph (P : Fock.Momentum) (f g : Fock.OneParticleSpace) : Fock.Space →L[ℂ] Fock.Space :=
  (Fock.fieldProductMap f g).comp (freeNumberGraph P)

@[simp] theorem fieldProductGraph_apply (P : Fock.Momentum) (f g : Fock.OneParticleSpace) (u : Fock.Space) :
    fieldProductGraph P f g u = Fock.field f (Fock.fieldNumberRoot g (freeNumberInput P u)) :=
  Fock.fieldProductMap_apply f g (freeNumberGraph P u)

theorem fieldProductGraph_norm_le (P : Fock.Momentum) (f g : Fock.OneParticleSpace) :
    ‖fieldProductGraph P f g‖ ≤ 6 * ‖f‖ * ‖g‖ := by
  calc
    _ ≤ ‖Fock.fieldProductMap f g‖ * ‖freeNumberGraph P‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (6 * ‖f‖ * ‖g‖) * 1 := mul_le_mul (Fock.fieldProductMap_norm_le f g)
      (freeNumberGraph_norm_le P) (norm_nonneg _) (by positivity)
    _ = _ := mul_one _

end Froehlich.Fiber.Gross
