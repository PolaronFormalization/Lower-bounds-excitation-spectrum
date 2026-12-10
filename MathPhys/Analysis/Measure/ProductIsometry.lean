module

public import MathPhys.Analysis.Measure.ProductSimple

/-!
# The Fubini isometry

The finite-simple-function product map extends uniquely to an isometry
from iterated L² to product L². Its action on finite-measure rectangle
indicators is proved explicitly.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped Topology InnerProductSpace ENNReal

namespace MathPhys.L2

variable {Y Z E : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (μ : Measure Y) (ν : Measure Z) [SigmaFinite μ] [SigmaFinite ν]

attribute [local instance] Lp.simpleFunc.smul Lp.simpleFunc.module Lp.simpleFunc.normedSpace

/-- Norm-limit extension from finite simple iterated functions; no arbitrary-class evaluation. -/
def productIsometry : Lp (Lp E 2 ν) 2 μ →ₗᵢ[ℂ] Lp E 2 (μ.prod ν) :=
  (simpleProductLinear μ ν).extendOfIsometry (simpleInclusion_dense μ ν)
    (simpleProductLinear_norm μ ν)

lemma productIsometry_simple (s : Lp.simpleFunc (Lp E 2 ν) 2 μ) :
    productIsometry μ ν (s : Lp (Lp E 2 ν) 2 μ) = simpleProductLinear μ ν s :=
  LinearMap.extendOfIsometry_eq _ _ _ s

lemma productIsometry_toLp (s : SimpleFunc Y (Lp E 2 ν)) (hs : MemLp s 2 μ) :
    productIsometry μ ν (hs.toLp s) = simpleProductClass μ ν s hs := by
  change productIsometry μ ν ((s.toLp hs : Lp.simpleFunc (Lp E 2 ν) 2 μ) : Lp (Lp E 2 ν) 2 μ) = _
  rw [productIsometry_simple]
  exact simpleProductClass_congr μ ν (Lp.simpleFunc.toSimpleFunc (s.toLp hs)) s
    (Lp.simpleFunc.memLp (s.toLp hs)) hs (Lp.simpleFunc.toSimpleFunc_toLp s hs)

lemma productIsometry_indicator_ae (A : Set Y) (hA : MeasurableSet A) (hAf : μ A ≠ ∞)
    (v : Lp E 2 ν) :
    productIsometry μ ν (indicatorConstLp 2 hA hAf v) =ᵐ[μ.prod ν]
      (Prod.fst ⁻¹' A).indicator (fun p => v p.2) := by
  classical
  let s : SimpleFunc Y (Lp E 2 ν) :=
    (SimpleFunc.const Y v).piecewise A hA (SimpleFunc.const Y 0)
  have hsfun : (s : Y → Lp E 2 ν) = A.indicator (fun _ => v) := by
    funext y; by_cases hy : y ∈ A <;> simp [s,SimpleFunc.piecewise_apply,hy]
  have hs : MemLp s 2 μ := hsfun ▸ memLp_indicator_const 2 hA.nullMeasurableSet v (.inr hAf)
  have he : indicatorConstLp 2 hA hAf v = hs.toLp s := by
    apply Lp.ext
    exact indicatorConstLp_coeFn.trans (hsfun ▸ hs.coeFn_toLp.symm)
  rw [he,productIsometry_toLp]
  apply (simpleProductClass_ae μ ν s hs).trans
  filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := μ) (ν := ν)).ae (Lp.coeFn_zero E 2 ν)] with p hp
  change s p.1 p.2 = _
  by_cases hy : p.1 ∈ A
  · simp [s,SimpleFunc.piecewise_apply,hy]
  · simpa [s,SimpleFunc.piecewise_apply,hy] using hp

lemma productIsometry_rectangle (A : Set Y) (B : Set Z)
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hAf : μ A ≠ ∞) (hBf : ν B ≠ ∞) (e : E) :
    productIsometry μ ν (indicatorConstLp 2 hA hAf (indicatorConstLp 2 hB hBf e)) =
      indicatorConstLp 2 (hA.prod hB) (by rw [Measure.prod_prod]; exact ENNReal.mul_ne_top hAf hBf) e := by
  apply Lp.ext
  filter_upwards [productIsometry_indicator_ae μ ν A hA hAf (indicatorConstLp 2 hB hBf e),
    (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := ν)).ae
      (indicatorConstLp_coeFn (p := 2) (hs := hB) (hμs := hBf) (c := e)),
    indicatorConstLp_coeFn (μ := μ.prod ν) (p := 2) (hs := hA.prod hB)
      (hμs := by rw [Measure.prod_prod]; exact ENNReal.mul_ne_top hAf hBf) (c := e)] with p h₁ h₂ h₃
  rw [h₁,h₃]
  by_cases ha : p.1 ∈ A <;> by_cases hb : p.2 ∈ B <;> simp [ha,hb,h₂]


end MathPhys.L2
