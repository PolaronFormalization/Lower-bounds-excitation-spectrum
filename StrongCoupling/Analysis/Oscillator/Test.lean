module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# A dense core of compactly supported Schwartz tests
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
open MeasureTheory Set
open scoped ContDiff ENNReal

namespace StrongCoupling.Oscillator

abbrev CompactSchwartzTest :=
  {f : SchwartzMap ℝ ℂ // HasCompactSupport (f : ℝ → ℂ)}

namespace CompactSchwartzTest

def ofFunction (f : ℝ → ℂ) (hs : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    CompactSchwartzTest := ⟨hc.toSchwartzMap hs, hc⟩

@[simp] lemma ofFunction_apply (f : ℝ → ℂ) (hs : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (x : ℝ) : (ofFunction f hs hc).val x = f x := rfl

def toLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : CompactSchwartzTest) :
    Lp ℂ p (volume : Measure ℝ) := SchwartzMap.toLpCLM ℂ ℂ p volume f.val

lemma toLp_ae (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : CompactSchwartzTest) :
    toLp p f =ᵐ[volume] (f.val : ℝ → ℂ) := f.val.coeFn_toLp p volume

lemma continuous_toLp (p : ℝ≥0∞) [Fact (1 ≤ p)] : Continuous (toLp p) :=
  (SchwartzMap.toLpCLM ℂ ℂ p (volume : Measure ℝ)).continuous.comp continuous_subtype_val

/-- Compactly supported smooth functions are dense in complex L² on the real line. -/
theorem denseRange_toLp_two : DenseRange (toLp 2) := by
  have hd := Lp.dense_hasCompactSupport_contDiff (E := ℝ) (F := ℂ)
    (μ := (volume : Measure ℝ)) (p := 2) (by norm_num)
  change Dense (Set.range (toLp 2))
  apply hd.mono
  rintro u ⟨g, hug, hgc, hgs⟩
  refine ⟨ofFunction g hgs hgc, ?_⟩
  apply Lp.ext
  exact (toLp_ae 2 (ofFunction g hgs hgc)).trans hug.symm

end CompactSchwartzTest

end StrongCoupling.Oscillator
