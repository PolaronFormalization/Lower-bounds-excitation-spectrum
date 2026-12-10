module

public import MathPhys.Analysis.Measure.Multiplier
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Order.Filter.Finite
public import StrongCoupling.Analysis.Riesz.Coulomb
public import StrongCoupling.Analysis.Riesz.Fourier
public import StrongCoupling.Analysis.Sobolev

/-!
# A common compact test sequence for finitely many Lᵖ norms
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2
open StrongCoupling.Analysis.Sobolev

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace StrongCoupling.Analysis.Riesz

private lemma finite_positive_lower_bound {ι : Type*} [Fintype ι]
    (η : ι → ℝ) (hη : ∀ i, 0 < η i) : ∃ ε : ℝ, 0 < ε ∧ ∀ i, ε ≤ η i := by
  classical
  have h : ∀ s : Finset ι, ∃ ε : ℝ, 0 < ε ∧ ∀ i ∈ s, ε ≤ η i := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨1, by norm_num, by simp⟩
    | @insert a s ha ih =>
      obtain ⟨ε, hε, hb⟩ := ih
      refine ⟨min ε (η a), lt_min hε (hη a), ?_⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hb i hi)
  obtain ⟨ε, hε, hb⟩ := h Finset.univ
  exact ⟨ε, hε, fun i => hb i (Finset.mem_univ i)⟩

private lemma cutoffRepresentative_ae_toLp (p : ℝ≥0∞) (R : ℝ)
    (u : ℝ³ → ℂ) (hu : MemLp u p volume) :
    cutoffRepresentative R (hu.toLp u) =ᵐ[volume] cutoffRepresentative R u := by
  filter_upwards [hu.coeFn_toLp] with x hx
  simp only [cutoffRepresentative, hx]

/-- One common cutoff and one fixed radial mollifier achieve any prescribed finite-family
error, with arbitrarily large cutoff index and arbitrarily small positive mollifier scale. -/
lemma exists_fixed_cutoff_mollifier_approximation {ι : Type*} [Fintype ι] [Nonempty ι]
    (p : ι → ℝ≥0∞) [∀ i, Fact (1 ≤ p i)] (hp : ∀ i, p i ≠ ⊤)
    (u : ℝ³ → ℂ) (hu : ∀ i, MemLp u (p i) volume)
    (δ : ℝ) (hδ : 0 < δ) (Nmin : ℕ) (εmax : ℝ) (hεmax : 0 < εmax) :
    ∃ N : ℕ, ∃ ε : ℝ, ∃ hε : 0 < ε,
      ∃ hv : Integrable (cutoffRepresentative ((N : ℝ) + 1) u) volume,
      ∃ hvc : HasCompactSupport (cutoffRepresentative ((N : ℝ) + 1) u),
        Nmin ≤ N ∧ ε < εmax ∧ ∀ i,
          ‖Test.toLp (p i)
              (compactMollification ε hε (cutoffRepresentative ((N : ℝ) + 1) u) hv hvc) -
            (hu i).toLp u‖ ≤ δ := by
  classical
  let U (i : ι) := (hu i).toLp u
  have hcut : ∀ᶠ N : ℕ in atTop, ∀ i,
      ‖cutoffLp (p i) ((N : ℝ) + 1) (U i) - U i‖ < δ / 2 := by
    apply eventually_all.mpr
    intro i
    exact (norm_cutoffLp_sub_tendsto (p i) (hp i) (U i)).eventually
      (Iio_mem_nhds (half_pos hδ))
  obtain ⟨N, hNcut, hN⟩ := (hcut.and (eventually_ge_atTop Nmin)).exists
  let R : ℝ := (N : ℝ) + 1
  have hR : 0 < R := by dsimp [R]; positivity
  let v := cutoffRepresentative R u
  have hAE (i : ι) : cutoffRepresentative R (U i) =ᵐ[volume] v :=
    cutoffRepresentative_ae_toLp (p i) R u (hu i)
  have hvp (i : ι) : MemLp v (p i) volume :=
    MemLp.ae_eq (hAE i) (cutoffRepresentative_memLp (p i) R (U i))
  have hclass (i : ι) : (hvp i).toLp v = cutoffLp (p i) R (U i) := by
    apply Lp.ext
    exact (hvp i).coeFn_toLp.trans ((cutoffLp_ae (p i) R (U i)).trans (hAE i)).symm
  let i₀ : ι := Classical.choice inferInstance
  have hv : Integrable v volume :=
    (cutoffRepresentative_integrable (p i₀) (hp i₀) hR (U i₀)).congr (hAE i₀)
  have hvc : HasCompactSupport v := cutoffRepresentative_hasCompactSupport hR u
  have hmoll (i : ι) := mollifiedLp_approximates (p i) (hp i)
    (cutoffLp (p i) R (U i)) (δ / 2) (half_pos hδ)
  choose η hη hηbound using hmoll
  obtain ⟨θ, hθ, hθle⟩ := finite_positive_lower_bound η hη
  let ε := min θ (εmax / 2)
  have hε : 0 < ε := lt_min hθ (half_pos hεmax)
  have hεmax' : ε < εmax := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  refine ⟨N, ε, hε, hv, hvc, hN, hεmax', ?_⟩
  intro i
  rw [compactMollification_toLp (p i) (hp i) ε hε v hv hvc (hvp i), hclass i]
  have hm := hηbound i ε hε ((min_le_left _ _).trans (hθle i))
  have hc := (hNcut i).le
  calc
    ‖mollifiedLp (p i) ε hε (cutoffLp (p i) R (U i)) - U i‖ =
        ‖(mollifiedLp (p i) ε hε (cutoffLp (p i) R (U i)) - cutoffLp (p i) R (U i)) +
          (cutoffLp (p i) R (U i) - U i)‖ := by congr 1; abel
    _ ≤ ‖mollifiedLp (p i) ε hε (cutoffLp (p i) R (U i)) - cutoffLp (p i) R (U i)‖ +
          ‖cutoffLp (p i) R (U i) - U i‖ := norm_add_le _ _
    _ ≤ δ / 2 + δ / 2 := add_le_add hm hc
    _ = δ := by ring

/-- A single compact Schwartz sequence converges in every exponent of a finite family.
The sequence is constructed using the fixed spatial cutoff and fixed radial mollifier. -/
theorem exists_simultaneous_compactSchwartzTest_approximation {ι : Type*} [Fintype ι]
    (p : ι → ℝ≥0∞) [∀ i, Fact (1 ≤ p i)] (hp : ∀ i, p i ≠ ⊤)
    (u : ℝ³ → ℂ) (hu : ∀ i, MemLp u (p i) volume) :
    ∃ f : ℕ → Test, ∀ i,
      Tendsto (fun n => Test.toLp (p i) (f n)) atTop (𝓝 ((hu i).toLp u)) := by
  classical
  by_cases hι : Nonempty ι
  · let : Nonempty ι := hι
    have hex : ∀ n : ℕ, ∃ f : Test, ∀ i,
        ‖Test.toLp (p i) f - (hu i).toLp u‖ ≤ 1 / ((n : ℝ) + 1) := by
      intro n
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      obtain ⟨N, ε, hε, hv, hvc, hN, hεmax, hb⟩ :=
        exists_fixed_cutoff_mollifier_approximation p hp u hu
          (1 / ((n : ℝ) + 1)) hpos n (1 / ((n : ℝ) + 1)) hpos
      exact ⟨compactMollification ε hε (cutoffRepresentative ((N : ℝ) + 1) u) hv hvc, hb⟩
    choose f hf using hex
    refine ⟨f, fun i => ?_⟩
    apply tendsto_iff_dist_tendsto_zero.mpr
    simpa only [dist_eq_norm] using
      squeeze_zero (fun n => norm_nonneg _)
        (fun n => hf n i) (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  · have : IsEmpty ι := ⟨fun i => hι ⟨i⟩⟩
    exact ⟨fun _ => compactSpatialCutoff, fun i => isEmptyElim i⟩

end StrongCoupling.Analysis.Riesz

end
