module

public import MathPhys.Analysis.Measure.Dominated
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-!
# Limits of L² indicators

Eventually convergent indicator functions on a common finite-measure
set converge in L². This supports finite-rectangle approximation.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped Topology InnerProductSpace ENNReal

namespace MathPhys.L2

variable {Y Z E : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (μ : Measure Y) (ν : Measure Z) [SigmaFinite μ] [SigmaFinite ν]

omit [CompleteSpace E] in
/-- Squared-error dominated convergence for indicators inside one finite-measure set. -/
lemma indicatorLp_tendsto {X : Type*} [MeasurableSpace X] (ρ : Measure X)
    (R C : Set X) (S : ℕ → Set X) (hR : MeasurableSet R) (hRf : ρ R ≠ ∞)
    (hC : MeasurableSet C) (hCf : ρ C ≠ ∞) (hS : ∀ n, MeasurableSet (S n))
    (hSf : ∀ n, ρ (S n) ≠ ∞) (hSR : ∀ n, S n ⊆ R)
    (hl : ∀ x, ∀ᶠ n in atTop, x ∈ S n ↔ x ∈ C) (e : E) :
    Tendsto (fun n => indicatorConstLp 2 (hS n) (hSf n) e) atTop
      (𝓝 (indicatorConstLp 2 hC hCf e)) := by
  classical
  obtain ⟨hs,hf,ht⟩ := MathPhys.L2.tendsto_toLp_of_dominated (𝕜 := ℂ)
    (μ := ρ) (fs := fun n => (S n).indicator (fun _ => e))
    (f := C.indicator (fun _ => e)) (g := R.indicator (fun _ => ‖e‖))
    (fun n => stronglyMeasurable_const.aestronglyMeasurable.indicator (hS n))
    (Eventually.of_forall (fun x => tendsto_const_nhds.congr' ((hl x).mono (fun n hn => by
      simp only [Set.indicator]; rw [hn]))))
    (measurable_const.indicator hR)
    ((memLp_indicator_const 2 hR.nullMeasurableSet ‖e‖ (.inr hRf)).integrable_norm_pow
      (p := 2) (by norm_num) |>.congr (Eventually.of_forall (fun x => by
        by_cases hx : x ∈ R <;> simp [hx])))
    (fun n => Eventually.of_forall (fun x => by
      by_cases hx : x ∈ S n
      · simp [hx,hSR n hx]
      · by_cases hr : x ∈ R <;> simp [hx,hr]))
  have heq n : (hs n).toLp _ = indicatorConstLp 2 (hS n) (hSf n) e := by
    apply Lp.ext
    exact (hs n).coeFn_toLp.trans indicatorConstLp_coeFn.symm
  have heqf : hf.toLp _ = indicatorConstLp 2 hC hCf e := by
    apply Lp.ext
    exact hf.coeFn_toLp.trans indicatorConstLp_coeFn.symm
  simpa only [heq,heqf] using tendsto_iff_norm_sub_tendsto_zero.mpr ht

omit [InnerProductSpace ℂ E] [CompleteSpace E] in
lemma indicatorLp_set_congr {X : Type*} [MeasurableSpace X] (ρ : Measure X)
    {S T : Set X} (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hfS : ρ S ≠ ∞) (hfT : ρ T ≠ ∞) (h : S = T) (e : E) :
    indicatorConstLp 2 hS hfS e = indicatorConstLp 2 hT hfT e := by
  subst T
  rfl


end MathPhys.L2
