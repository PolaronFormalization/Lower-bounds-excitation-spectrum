module

public import MathPhys.Analysis.Measure.MultiplierCutoff
public import MathPhys.Analysis.Operators.Multiplier

/-!
# Bounded cutoffs of a real multiplier

Cutting off the coefficient constructs domain vectors converging to every
L² vector. The same cutoffs intertwine the unbounded product with bounded
multipliers, which proves closedness of the maximal operator graph.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped Topology InnerProductSpace ENNReal

namespace MathPhys.L2

variable {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] {μ : Measure X}

def realCutoffSet (m : X → ℝ) (n : ℕ) : Set X := {x | |m x| ≤ (n : ℝ)}

lemma realCutoffSet_measurable {m : X → ℝ} (hm : Measurable m) (n : ℕ) :
    MeasurableSet (realCutoffSet m n) := measurableSet_le (continuous_abs.measurable.comp hm) measurable_const

/-- The cutoff to the region where the coefficient has magnitude at most `n`. -/
def realCutoff {m : X → ℝ} (hm : Measurable m) (n : ℕ) : Lp H 2 μ →L[ℂ] Lp H 2 μ :=
  cutoff (realCutoffSet m n) (realCutoffSet_measurable hm n)

lemma realCutoff_ae {m : X → ℝ} (hm : Measurable m) (n : ℕ) (u : Lp H 2 μ) :
    (realCutoffSet m n).indicator (u : X → H) =ᵐ[μ] realCutoff hm n u :=
  cutoff_ae _ _ u

lemma truncatedReal_bound (m : X → ℝ) (n : ℕ) :
    ∀ᵐ x ∂μ, ‖(realCutoffSet m n).indicator (fun x => (m x : ℂ)) x‖ ≤ (n : ℝ) := by
  apply Filter.Eventually.of_forall
  intro x
  by_cases hx : x ∈ realCutoffSet m n
  · have hle : |m x| ≤ (n : ℝ) := hx
    simpa only [Set.indicator_of_mem hx,Complex.norm_real,Real.norm_eq_abs] using hle
  · simp only [Set.indicator_of_notMem hx,norm_zero]
    exact Nat.cast_nonneg n

def truncatedReal {m : X → ℝ} (hm : Measurable m) (n : ℕ) : Lp H 2 μ →L[ℂ] Lp H 2 μ :=
  boundedMultiplier ((realCutoffSet m n).indicator (fun x => (m x : ℂ)))
    ((Complex.continuous_ofReal.measurable.comp hm).indicator (realCutoffSet_measurable hm n))
    (truncatedReal_bound m n)

lemma truncatedReal_ae {m : X → ℝ} (hm : Measurable m) (n : ℕ) (u : Lp H 2 μ) :
    (fun x => (realCutoffSet m n).indicator (fun x => (m x : ℂ)) x • u x) =ᵐ[μ]
      truncatedReal hm n u := boundedMultiplier_ae _ _ _ u

lemma realCutoff_mem_domain {m : X → ℝ} (hm : Measurable m) (n : ℕ) (u : Lp H 2 μ) :
    realCutoff hm n u ∈ (realMultiplier (H := H) m μ).domain := by
  refine ⟨truncatedReal hm n u,?_⟩
  filter_upwards [realCutoff_ae hm n u,truncatedReal_ae hm n u] with x hx hy
  rw [← hx,← hy]
  by_cases he : x ∈ realCutoffSet m n <;> simp [he]

lemma realCutoff_tendsto {m : X → ℝ} (hm : Measurable m) (u : Lp H 2 μ) :
    Filter.Tendsto (fun n => realCutoff hm n u) Filter.atTop (𝓝 u) := by
  have he : ∀ᵐ x ∂μ, ∀ᶠ n : ℕ in Filter.atTop, x ∈ realCutoffSet m n := by
    apply Filter.Eventually.of_forall
    intro x
    obtain ⟨N,hN⟩ := exists_nat_ge |m x|
    exact (Filter.eventually_ge_atTop N).mono (fun n hn => hN.trans (Nat.cast_le.mpr hn))
  exact cutoff_tendsto
    (realCutoffSet m) (realCutoffSet_measurable hm) he u

lemma realMultiplier_dense {m : X → ℝ} (hm : Measurable m) :
    Dense ((realMultiplier (H := H) m μ).domain : Set (Lp H 2 μ)) := by
  intro u
  exact mem_closure_of_tendsto (realCutoff_tendsto hm u)
    (Filter.Eventually.of_forall (fun n => realCutoff_mem_domain hm n u))

lemma realCutoff_action {m : X → ℝ} (hm : Measurable m) (n : ℕ)
    (u : (realMultiplier (H := H) m μ).domain) :
    realCutoff hm n (realMultiplier (H := H) m μ u) = truncatedReal hm n (u : Lp H 2 μ) := by
  apply Lp.ext
  filter_upwards [realCutoff_ae hm n (realMultiplier (H := H) m μ u),
    truncatedReal_ae hm n (u : Lp H 2 μ),realMultiplier_ae m u] with x hc ht hu
  rw [← hc,← ht]
  by_cases hx : x ∈ realCutoffSet m n <;> simp [hx,← hu]

lemma realMultiplier_closed {m : X → ℝ} (hm : Measurable m) :
    (realMultiplier (H := H) m μ).IsClosed := by
  apply isSeqClosed_iff_isClosed.mp
  intro a p ha hp
  have he (n : ℕ) : realCutoff hm n p.2 = truncatedReal hm n p.1 := by
    have hseq (j : ℕ) : realCutoff hm n (a j).2 = truncatedReal hm n (a j).1 := by
      obtain ⟨u,hu⟩ := (realMultiplier (H := H) m μ).mem_graph_iff'.mp (ha j)
      rw [← hu]
      exact realCutoff_action hm n u
    have h1 := ((realCutoff (H := H) (μ := μ) hm n).continuous.tendsto p.2).comp ((continuous_snd.tendsto p).comp hp)
    have h2 := ((truncatedReal (H := H) (μ := μ) hm n).continuous.tendsto p.1).comp ((continuous_fst.tendsto p).comp hp)
    exact tendsto_nhds_unique h1 (h2.congr' (Filter.Eventually.of_forall (fun j => (hseq j).symm)))
  have htrunc (n : ℕ) : (realCutoffSet m n).indicator (p.2 : X → H) =ᵐ[μ]
      (fun x => (realCutoffSet m n).indicator (fun x => (m x : ℂ)) x • p.1 x) := by
    have hcoe : ((realCutoff hm n p.2 : Lp H 2 μ) : X → H) =ᵐ[μ]
        (truncatedReal hm n p.1 : X → H) := Filter.EventuallyEq.of_eq (congrArg (fun u : Lp H 2 μ => (u : X → H)) (he n))
    exact (realCutoff_ae hm n p.2).trans (hcoe.trans (truncatedReal_ae hm n p.1).symm)
  have hprod : (fun x => (m x : ℂ) • p.1 x) =ᵐ[μ] p.2 := by
    filter_upwards [ae_all_iff.mpr htrunc] with x hx
    obtain ⟨N,hN⟩ := exists_nat_ge |m x|
    have hmem : x ∈ realCutoffSet m N := hN
    simpa only [Set.indicator_of_mem hmem] using (hx N).symm
  let u : (realMultiplier (H := H) m μ).domain := ⟨p.1,⟨p.2,hprod⟩⟩
  apply (realMultiplier (H := H) m μ).mem_graph_iff.mpr
  refine ⟨u,rfl,?_⟩
  apply Lp.ext
  exact (realMultiplier_ae m u).symm.trans hprod

end MathPhys.L2
