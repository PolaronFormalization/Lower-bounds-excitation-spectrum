module

public import MathPhys.Analysis.Measure.IndicatorLimit
public import Mathlib.MeasureTheory.PiSystem

/-!
# Density of finite rectangles in product L²

A closed linear subspace containing all finite-measure rectangle
indicators is the whole product L² space. The proof first works inside
one finite rectangle and then exhausts the two sigma-finite factors.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped Topology InnerProductSpace ENNReal

namespace MathPhys.L2

variable {Y Z E : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (μ : Measure Y) (ν : Measure Z) [SigmaFinite μ] [SigmaFinite ν]

omit [CompleteSpace E] [SigmaFinite μ] in
/-- Rectangle approximation extends to measurable subsets by pi-system induction. -/
lemma rectangle_indicator_restriction
    (V : Submodule ℂ (Lp E 2 (μ.prod ν))) (hV : IsClosed (V : Set (Lp E 2 (μ.prod ν))))
    (hrect : ∀ (A : Set Y) (B : Set Z) (hA : MeasurableSet A) (hB : MeasurableSet B)
      (hAf : μ A ≠ ∞) (hBf : ν B ≠ ∞) (e : E),
      indicatorConstLp 2 (hA.prod hB) (by rw [Measure.prod_prod]; exact ENNReal.mul_ne_top hAf hBf) e ∈ V)
    (A₀ : Set Y) (B₀ : Set Z) (hA₀ : MeasurableSet A₀) (hB₀ : MeasurableSet B₀)
    (hAf₀ : μ A₀ ≠ ∞) (hBf₀ : ν B₀ ≠ ∞) :
    ∀ C (hC : MeasurableSet C) (e : E),
      indicatorConstLp 2 (hC.inter (hA₀.prod hB₀))
        ((measure_mono Set.inter_subset_right).trans_lt (by
          rw [Measure.prod_prod]; exact ENNReal.mul_lt_top hAf₀.lt_top hBf₀.lt_top)).ne e ∈ V := by
  classical
  let R := A₀ ×ˢ B₀
  have hR : MeasurableSet R := hA₀.prod hB₀
  have hRf : (μ.prod ν) R < ∞ := by
    rw [Measure.prod_prod]; exact ENNReal.mul_lt_top hAf₀.lt_top hBf₀.lt_top
  have hf (C : Set (Y × Z)) : (μ.prod ν) (C ∩ R) ≠ ∞ :=
    ((measure_mono Set.inter_subset_right).trans_lt hRf).ne
  intro D hD
  refine MeasurableSpace.induction_on_inter generateFrom_prod.symm isPiSystem_prod ?_ ?_ ?_ ?_ D hD
  · intro e
    have he : indicatorConstLp (μ := μ.prod ν) 2 (MeasurableSet.empty.inter hR) (hf ∅) e = 0 := by
      apply Lp.ext
      filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := MeasurableSet.empty.inter hR)
        (hμs := hf ∅) (c := e), Lp.coeFn_zero E 2 (μ.prod ν)] with p hp h0
      simp
    rw [he]; exact V.zero_mem
  · rintro _ ⟨A,hA,B,hB,rfl⟩ e
    have he : (A ×ˢ B) ∩ R = (A ∩ A₀) ×ˢ (B ∩ B₀) := by ext p; simp [R]; tauto
    have h := hrect (A ∩ A₀) (B ∩ B₀) (hA.inter hA₀) (hB.inter hB₀)
      ((measure_mono Set.inter_subset_right).trans_lt hAf₀.lt_top).ne
      ((measure_mono Set.inter_subset_right).trans_lt hBf₀.lt_top).ne e
    exact (indicatorLp_set_congr (μ.prod ν) _ _ _ _ he e) ▸ h
  · intro C hC ih e
    have he : indicatorConstLp 2 (hC.compl.inter hR) (hf Cᶜ) e =
        indicatorConstLp 2 hR hRf.ne e - indicatorConstLp 2 (hC.inter hR) (hf C) e := by
      apply Lp.ext
      filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hC.compl.inter hR) (hμs := hf Cᶜ) (c := e),
        indicatorConstLp_coeFn (p := 2) (hs := hR) (hμs := hRf.ne) (c := e),
        indicatorConstLp_coeFn (p := 2) (hs := hC.inter hR) (hμs := hf C) (c := e),
        Lp.coeFn_sub (indicatorConstLp 2 hR hRf.ne e) (indicatorConstLp 2 (hC.inter hR) (hf C) e)]
        with p h₁ h₂ h₃ h₄
      rw [h₁,h₄]; simp only [Pi.sub_apply]; rw [h₂,h₃]
      by_cases hc : p ∈ C <;> by_cases hr : p ∈ R <;> simp [hc,hr]
    rw [he]
    exact V.sub_mem (hrect A₀ B₀ hA₀ hB₀ hAf₀ hBf₀ e) (ih e)
  · intro C hd hC ih e
    let S (n : ℕ) := ⋃ i ∈ Finset.range n, C i
    have hS n : MeasurableSet (S n) := by exact MeasurableSet.iUnion (fun i => MeasurableSet.iUnion (fun _ => hC i))
    have hSmem n : indicatorConstLp 2 ((hS n).inter hR) (hf (S n)) e ∈ V := by
      induction n with
      | zero =>
        have he : indicatorConstLp (μ := μ.prod ν) 2 ((hS 0).inter hR) (hf (S 0)) e = 0 := by
          apply Lp.ext
          filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := (hS 0).inter hR) (hμs := hf (S 0)) (c := e),
            Lp.coeFn_zero E 2 (μ.prod ν)] with p hp h0
          simp [S]
        rw [he]; exact V.zero_mem
      | succ n hn =>
        have hdis : Disjoint (S n ∩ R) (C n ∩ R) := by
          rw [Set.disjoint_left]
          rintro p ⟨hp,_⟩ ⟨hq,_⟩
          rcases Set.mem_iUnion.mp hp with ⟨i,hi⟩
          rcases Set.mem_iUnion.mp hi with ⟨hi,hpi⟩
          exact Set.disjoint_left.mp (hd (Finset.mem_range.mp hi).ne) hpi hq
        have he : S (n+1) ∩ R = (S n ∩ R) ∪ (C n ∩ R) := by
          ext p
          simp only [S,Set.mem_inter_iff,Set.mem_union,Set.mem_iUnion,Finset.mem_range]
          constructor
          · rintro ⟨⟨i,hi,hpi⟩,hr⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
            · exact Or.inl ⟨⟨i,hi,hpi⟩,hr⟩
            · exact Or.inr ⟨hpi,hr⟩
          · rintro (⟨⟨i,hi,hpi⟩,hr⟩ | ⟨hp,hr⟩)
            · exact ⟨⟨i,hi.trans (Nat.lt_succ_self n),hpi⟩,hr⟩
            · exact ⟨⟨n,Nat.lt_succ_self n,hp⟩,hr⟩
        have heq := indicatorConstLp_disjoint_union (p := 2) ((hS n).inter hR) ((hC n).inter hR)
          (hf (S n)) (hf (C n)) hdis e
        have heq' := (indicatorLp_set_congr (μ.prod ν) ((hS (n+1)).inter hR)
          (((hS n).inter hR).union ((hC n).inter hR)) (hf (S (n+1))) _ he e).trans heq
        rw [heq']
        exact V.add_mem hn (ih n e)
    apply hV.mem_of_tendsto (indicatorLp_tendsto (μ.prod ν) R ((⋃ i, C i) ∩ R)
      (fun n => S n ∩ R) hR hRf.ne ((MeasurableSet.iUnion hC).inter hR) (hf (⋃ i,C i))
      (fun n => (hS n).inter hR) (fun n => hf (S n)) (fun _ => Set.inter_subset_right) ?_ e)
      (Eventually.of_forall hSmem)
    intro p
    by_cases hp : p ∈ ⋃ i,C i
    · rcases Set.mem_iUnion.mp hp with ⟨i,hi⟩
      filter_upwards [eventually_gt_atTop i] with n hn
      constructor
      · rintro ⟨_,hr⟩; exact ⟨Set.mem_iUnion.mpr ⟨i,hi⟩,hr⟩
      · rintro ⟨_,hr⟩; exact ⟨Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨Finset.mem_range.mpr hn,hi⟩⟩,hr⟩
    · exact Eventually.of_forall (fun n => by
        have hn : p ∉ S n := by
          intro hh; rcases Set.mem_iUnion.mp hh with ⟨i,hi⟩
          rcases Set.mem_iUnion.mp hi with ⟨_,hi⟩
          exact hp (Set.mem_iUnion.mpr ⟨i,hi⟩)
        simp [hp,hn])

omit [CompleteSpace E] in
/-- Exhaust the factors after the finite-rectangle induction, then use native simple density. -/
lemma rectangle_dense_criterion
    (V : Submodule ℂ (Lp E 2 (μ.prod ν))) (hV : IsClosed (V : Set (Lp E 2 (μ.prod ν))))
    (hrect : ∀ (A : Set Y) (B : Set Z) (hA : MeasurableSet A) (hB : MeasurableSet B)
      (hAf : μ A ≠ ∞) (hBf : ν B ≠ ∞) (e : E),
      indicatorConstLp 2 (hA.prod hB) (by rw [Measure.prod_prod]; exact ENNReal.mul_ne_top hAf hBf) e ∈ V) :
    V = ⊤ := by
  have hind (C : Set (Y × Z)) (hC : MeasurableSet C) (hCf : (μ.prod ν) C ≠ ∞) (e : E) :
      indicatorConstLp 2 hC hCf e ∈ V := by
    let R (n : ℕ) := spanningSets μ n ×ˢ spanningSets ν n
    have hR n : MeasurableSet (R n) := (measurableSet_spanningSets μ n).prod (measurableSet_spanningSets ν n)
    have hCR n : MeasurableSet (C ∩ R n) := hC.inter (hR n)
    have hf n : (μ.prod ν) (C ∩ R n) ≠ ∞ := ((measure_mono Set.inter_subset_left).trans_lt hCf.lt_top).ne
    apply hV.mem_of_tendsto (indicatorLp_tendsto (μ.prod ν) C C (fun n => C ∩ R n)
      hC hCf hC hCf hCR hf (fun _ => Set.inter_subset_left) ?_ e)
      (Eventually.of_forall (fun n => rectangle_indicator_restriction μ ν V hV hrect
        (spanningSets μ n) (spanningSets ν n) (measurableSet_spanningSets μ n)
        (measurableSet_spanningSets ν n) (measure_spanningSets_lt_top μ n).ne
        (measure_spanningSets_lt_top ν n).ne C hC e))
    intro p
    filter_upwards [eventually_mem_spanningSets μ p.1,eventually_mem_spanningSets ν p.2] with n hn hm
    simp [R,hn,hm]
  apply top_unique
  intro f _
  apply Lp.induction (p := 2) (μ := μ.prod ν) (by norm_num) (fun f => f ∈ V)
    (fun e C hC hCf => hind C hC hCf.ne e)
    (fun _ _ _ _ _ hf hg => V.add_mem hf hg) hV f


end MathPhys.L2
