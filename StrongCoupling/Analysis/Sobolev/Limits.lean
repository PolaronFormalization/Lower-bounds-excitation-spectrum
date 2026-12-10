module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Subsequences and representatives of L² limits

For a finite family of L² convergent sequences, one subsequence gives pointwise
convergence of all chosen representatives off a common null set.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter
open scoped Topology ENNReal
namespace StrongCoupling.Analysis.Sobolev
variable {X E : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Norm convergence in L² has an almost everywhere convergent subsequence. -/
theorem exists_strictMono_tendsto_ae_of_tendsto_L2 [NormedAddCommGroup E]
    {u : ℕ → Lp E 2 μ} {v : Lp E 2 μ} (h : Tendsto u atTop (𝓝 v)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∀ᵐ x ∂μ, Tendsto (fun n => u (σ n) x) atTop (𝓝 (v x)) :=
  (tendstoInMeasure_of_tendsto_Lp h).exists_seq_tendsto_ae

/-- Two L² limits can be realized along the same strictly increasing subsequence. -/
theorem exists_strictMono_tendsto_ae_pair_of_tendsto_L2 [NormedAddCommGroup E]
    {u w : ℕ → Lp E 2 μ} {v z : Lp E 2 μ}
    (hu : Tendsto u atTop (𝓝 v)) (hw : Tendsto w atTop (𝓝 z)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ᵐ x ∂μ,
      Tendsto (fun n => u (σ n) x) atTop (𝓝 (v x)) ∧
      Tendsto (fun n => w (σ n) x) atTop (𝓝 (z x)) := by
  obtain ⟨σ, hσ, hσu⟩ := exists_strictMono_tendsto_ae_of_tendsto_L2 hu
  obtain ⟨τ, hτ, hτw⟩ :=
    exists_strictMono_tendsto_ae_of_tendsto_L2 (hw.comp hσ.tendsto_atTop)
  refine ⟨σ ∘ τ, hσ.comp hτ, ?_⟩
  filter_upwards [hσu, hτw] with x hx hy
  exact ⟨hx.comp hτ.tendsto_atTop, hy⟩

/-- Fatou's lemma transfers a uniform extended-integral bound to a lower limit. -/
theorem lintegral_le_of_ae_le_liminf {g : X → ℝ≥0∞} {f : ℕ → X → ℝ≥0∞}
    {C : ℝ≥0∞} (hf : ∀ n, AEMeasurable (f n) μ)
    (hg : ∀ᵐ x ∂μ, g x ≤ liminf (fun n => f n x) atTop)
    (hC : ∀ n, ∫⁻ x, f n x ∂μ ≤ C) : ∫⁻ x, g x ∂μ ≤ C := by
  calc
    _ ≤ ∫⁻ x, liminf (fun n => f n x) atTop ∂μ := lintegral_mono_ae hg
    _ ≤ liminf (fun n => ∫⁻ x, f n x ∂μ) atTop := lintegral_liminf_le' hf
    _ ≤ C := by
      rw [liminf_eq_iSup_iInf_of_nat]
      exact iSup_le fun n => (iInf_le_of_le n (iInf_le_of_le le_rfl (hC n)))

/-- Choose a strongly measurable representative of a pointwise almost everywhere limit. -/
theorem exists_stronglyMeasurable_limit_of_ae_exists [NormedAddCommGroup E]
    {s : ℕ → X → E} (hs : ∀ n, StronglyMeasurable (s n))
    (hlim : ∀ᵐ x ∂μ, ∃ l : E, Tendsto (fun n => s n x) atTop (𝓝 l)) :
    ∃ t : X → E, StronglyMeasurable t ∧
      ∀ᵐ x ∂μ, Tendsto (fun n => s n x) atTop (𝓝 (t x)) :=
  exists_stronglyMeasurable_limit_of_tendsto_ae (fun n => (hs n).aestronglyMeasurable) hlim

end StrongCoupling.Analysis.Sobolev

open Filter
open scoped Topology

namespace StrongCoupling.Analysis.Sobolev

variable {X E ι : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup E]

/-- Finitely many L²-convergent sequences have a common strictly increasing
subsequence along which all their canonical representatives converge almost
everywhere. No finite-measure assumption is needed. -/
theorem exists_strictMono_tendsto_ae_finset_of_tendsto_L2
    {u : ι → ℕ → Lp E 2 μ} {v : ι → Lp E 2 μ} (s : Finset ι)
    (h : ∀ i ∈ s, Tendsto (u i) atTop (𝓝 (v i))) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∀ᵐ x ∂μ, ∀ i ∈ s,
        Tendsto (fun n => u i (σ n) x) atTop (𝓝 (v i x)) := by
  classical
  revert h
  induction s using Finset.induction_on with
  | empty =>
      intro _
      refine ⟨id, strictMono_id, ?_⟩
      exact Filter.Eventually.of_forall (by simp)
  | @insert i s hi ih =>
      intro h
      obtain ⟨σ, hσ, hσu⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
      obtain ⟨τ, hτ, hτu⟩ := exists_strictMono_tendsto_ae_of_tendsto_L2
        ((h i (Finset.mem_insert_self i s)).comp hσ.tendsto_atTop)
      refine ⟨σ ∘ τ, hσ.comp hτ, ?_⟩
      filter_upwards [hσu, hτu] with x hx hy
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hy
      · exact (hx j hj).comp hτ.tendsto_atTop

/-- The finite-indexed version of the common subsequence theorem. -/
theorem exists_strictMono_tendsto_ae_finite_of_tendsto_L2 [Finite ι]
    {u : ι → ℕ → Lp E 2 μ} {v : ι → Lp E 2 μ}
    (h : ∀ i, Tendsto (u i) atTop (𝓝 (v i))) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∀ᵐ x ∂μ, ∀ i,
        Tendsto (fun n => u i (σ n) x) atTop (𝓝 (v i x)) := by
  classical
  let := Fintype.ofFinite ι
  obtain ⟨σ, hσ, hσu⟩ :=
    exists_strictMono_tendsto_ae_finset_of_tendsto_L2 (Finset.univ : Finset ι)
      (fun i _ => h i)
  refine ⟨σ, hσ, ?_⟩
  filter_upwards [hσu] with x hx
  exact fun i => hx i (Finset.mem_univ i)

end StrongCoupling.Analysis.Sobolev

open Filter
open scoped Topology
namespace StrongCoupling.Analysis.Sobolev
variable {X E ι : Type*} [MeasurableSpace X] {μ : Measure X} [NormedAddCommGroup E]

/-- A finite family of L²-convergent sequences has one common pointwise a.e.
subsequence for any specified representatives of the sequence and limit classes. -/
theorem exists_strictMono_tendsto_ae_finite_representatives [Finite ι]
    {u : ι → ℕ → Lp E 2 μ} {v : ι → Lp E 2 μ}
    {f : ι → ℕ → X → E} {g : ι → X → E}
    (h : ∀ i, Tendsto (u i) atTop (𝓝 (v i)))
    (hf : ∀ i n, f i n =ᵐ[μ] (u i n : X → E))
    (hg : ∀ i, g i =ᵐ[μ] (v i : X → E)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ᵐ x ∂μ, ∀ i,
      Tendsto (fun n => f i (σ n) x) atTop (𝓝 (g i x)) := by
  obtain ⟨σ, hσ, hs⟩ := exists_strictMono_tendsto_ae_finite_of_tendsto_L2 h
  have hf' : ∀ᵐ x ∂μ, ∀ i n, f i n x = u i n x :=
    ae_all_iff.mpr (fun i => ae_all_iff.mpr (hf i))
  have hg' : ∀ᵐ x ∂μ, ∀ i, g i x = v i x := ae_all_iff.mpr hg
  refine ⟨σ, hσ, ?_⟩
  filter_upwards [hs, hf', hg'] with x hx hfx hgx
  intro i
  have he : (fun n => f i (σ n) x) = (fun n => u i (σ n) x) :=
    funext (fun n => hfx i (σ n))
  rw [he, hgx i]
  exact hx i

/-- The one-sequence representative version follows from the finite-family result. -/
theorem exists_strictMono_tendsto_ae_representatives
    {u : ℕ → Lp E 2 μ} {v : Lp E 2 μ} {f : ℕ → X → E} {g : X → E}
    (h : Tendsto u atTop (𝓝 v)) (hf : ∀ n, f n =ᵐ[μ] (u n : X → E))
    (hg : g =ᵐ[μ] (v : X → E)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∀ᵐ x ∂μ, Tendsto (fun n => f (σ n) x) atTop (𝓝 (g x)) := by
  obtain ⟨σ, hσ, hs⟩ := exists_strictMono_tendsto_ae_finite_representatives
    (ι := Unit) (u := fun _ => u) (v := fun _ => v)
    (f := fun _ => f) (g := fun _ => g) (fun _ => h) (fun _ => hf) (fun _ => hg)
  refine ⟨σ, hσ, ?_⟩
  filter_upwards [hs] with x hx
  exact hx ()

end StrongCoupling.Analysis.Sobolev
