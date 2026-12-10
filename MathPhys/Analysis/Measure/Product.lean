module

public import MathPhys.Analysis.Measure.ProductIsometry
public import MathPhys.Analysis.Measure.RectangleDensity

/-!
# The product L² unitary

The Fubini isometry is surjective because its range contains all finite
rectangle indicators. This constructs the genuine unitary between
iterated and product L², with no arbitrary representative evaluation.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped Topology InnerProductSpace ENNReal

namespace MathPhys.L2

variable {Y Z E : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (μ : Measure Y) (ν : Measure Z) [SigmaFinite μ] [SigmaFinite ν]

lemma productIsometry_surjective : Function.Surjective (productIsometry (E := E) μ ν) := by
  have hr : (productIsometry (E := E) μ ν).toLinearMap.range = ⊤ := by
    apply rectangle_dense_criterion μ ν _ (productIsometry μ ν).isometry.isClosedEmbedding.isClosed_range
    intro A B hA hB hAf hBf e
    exact ⟨indicatorConstLp 2 hA hAf (indicatorConstLp 2 hB hBf e),
      productIsometry_rectangle μ ν A B hA hB hAf hBf e⟩
  exact LinearMap.range_eq_top.mp hr

/-- The actual product unitary, obtained from simple functions and the proved dense range. -/
def product : Lp (Lp E 2 ν) 2 μ ≃ₗᵢ[ℂ] Lp E 2 (μ.prod ν) :=
  LinearIsometryEquiv.ofSurjective (productIsometry μ ν) (productIsometry_surjective μ ν)

lemma product_rectangle (A : Set Y) (B : Set Z)
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hAf : μ A ≠ ∞) (hBf : ν B ≠ ∞) (e : E) :
    product μ ν (indicatorConstLp 2 hA hAf (indicatorConstLp 2 hB hBf e)) =
      indicatorConstLp 2 (hA.prod hB) (by rw [Measure.prod_prod]; exact ENNReal.mul_ne_top hAf hBf) e :=
  productIsometry_rectangle μ ν A B hA hB hAf hBf e

omit [CompleteSpace E] in
lemma product_map_ext {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (A B : Lp E 2 (μ.prod ν) →L[ℂ] F)
    (h : ∀ (S : Set Y) (T : Set Z) (hS : MeasurableSet S) (hT : MeasurableSet T)
      (hSf : μ S ≠ ∞) (hTf : ν T ≠ ∞) (e : E),
      A (indicatorConstLp 2 (hS.prod hT) (by rw [Measure.prod_prod]; exact ENNReal.mul_ne_top hSf hTf) e) =
      B (indicatorConstLp 2 (hS.prod hT) (by rw [Measure.prod_prod]; exact ENNReal.mul_ne_top hSf hTf) e)) : A = B := by
  have ht : (A-B).ker = ⊤ := by
    apply rectangle_dense_criterion μ ν _ (A-B).isClosed_ker
    intro S T hS hT hSf hTf e
    change A _ - B _ = 0
    exact sub_eq_zero.mpr (h S T hS hT hSf hTf e)
  apply ContinuousLinearMap.ext
  intro f
  have hf : f ∈ (A-B).ker := ht ▸ Submodule.mem_top
  exact sub_eq_zero.mp hf


end MathPhys.L2
