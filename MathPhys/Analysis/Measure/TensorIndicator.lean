module

public import MathPhys.Analysis.Measure.Tensor
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-!
# Rectangle indicators as L² tensors

The product of two finite-measure indicator functions is the indicator
of the corresponding rectangle. This identifies the elementary tensors
used in product-space density arguments.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace MathPhys.L2

variable {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {μ : Measure X} {ν : Measure Y} [SigmaFinite μ] [SigmaFinite ν]

omit [SigmaFinite μ] in
theorem tensor_indicator (A : Set X) (B : Set Y)
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hAf : μ A ≠ ∞) (hBf : ν B ≠ ∞) (e : E) :
    tensor (indicatorConstLp 2 hA hAf (1 : ℂ)) (indicatorConstLp 2 hB hBf e) =
      indicatorConstLp 2 (hA.prod hB) (by rw [Measure.prod_prod]; exact ENNReal.mul_ne_top hAf hBf) e := by
  apply Lp.ext
  filter_upwards [tensor_ae (indicatorConstLp 2 hA hAf (1 : ℂ)) (indicatorConstLp 2 hB hBf e),
    (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := ν)).ae
      (indicatorConstLp_coeFn (p := 2) (hs := hA) (hμs := hAf) (c := (1 : ℂ))),
    (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := ν)).ae
      (indicatorConstLp_coeFn (p := 2) (hs := hB) (hμs := hBf) (c := e)),
    indicatorConstLp_coeFn (p := 2) (hs := hA.prod hB)
      (hμs := by rw [Measure.prod_prod]; exact ENNReal.mul_ne_top hAf hBf) (c := e)]
      with p ht ha hb hab
  rw [ht,ha,hb,hab]
  by_cases h₁ : p.1 ∈ A <;> by_cases h₂ : p.2 ∈ B <;> simp [h₁,h₂]

end MathPhys.L2
