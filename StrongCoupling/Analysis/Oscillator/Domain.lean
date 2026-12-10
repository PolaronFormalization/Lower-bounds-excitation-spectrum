module

public import StrongCoupling.Analysis.Oscillator.GraphBasis

/-!
# The maximal oscillator domain in Hermite coordinates
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory
open scoped Topology ENNReal
noncomputable section

namespace StrongCoupling.Oscillator

private theorem graphWeight_pos (n : ℕ) : 0 < Real.sqrt (2 * n + 2 : ℝ) := by positivity

/-- Passing from state to graph coordinates multiplies the n-th coefficient by √(2n + 2). -/
theorem hermiteGraph_repr (u : graph) (n : ℕ) :
    hermiteGraphHilbertBasis.repr u n =
      ((Real.sqrt (2 * n + 2 : ℝ) : ℝ) : ℂ) *
        hermiteHilbertBasis.repr (u.val 0) n := by
  rw [HilbertBasis.repr_apply_apply, hermiteGraphHilbertBasis_apply]
  simp only [hermiteGraphVector, graph_inner_smul_left, Complex.conj_ofReal,
    graph_pairing_hermite]
  rw [hermiteHilbertBasis.repr_apply_apply,
    hermiteHilbertBasis_apply]
  have hr : (Real.sqrt (2 * n + 2 : ℝ))⁻¹ * (2 * n + 2 : ℝ) =
      Real.sqrt (2 * n + 2 : ℝ) := by
    apply (inv_mul_eq_iff_eq_mul₀ (ne_of_gt (graphWeight_pos n))).mpr
    exact (Real.sq_sqrt (by positivity)).symm.trans (pow_two _)
  calc
    _ = ((((Real.sqrt (2 * n + 2 : ℝ))⁻¹ * (2 * n + 2 : ℝ) : ℝ) : ℂ)) *
        inner ℂ (hermiteL2 n) (u.val 0) := by push_cast; ring
    _ = _ := by rw [hr]

private theorem weight_norm_sq (n : ℕ) (z : ℂ) :
    ‖((Real.sqrt (2 * n + 2 : ℝ) : ℝ) : ℂ) * z‖ ^ 2 =
      (2 * n + 2 : ℝ) * ‖z‖ ^ 2 := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (graphWeight_pos n).le, mul_pow, Real.sq_sqrt (by positivity)]

/-- Parseval's formula in the oscillator graph norm. -/
theorem graph_weight_hasSum (u : graph) :
    HasSum (fun n : ℕ => (2 * n + 2 : ℝ) *
      ‖hermiteHilbertBasis.repr (u.val 0) n‖ ^ 2) (‖u‖ ^ 2) := by
  have h := lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    (hermiteGraphHilbertBasis.repr u)
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, hermiteGraph_repr,
    weight_norm_sq, LinearIsometryEquiv.norm_map] using h

/-- The derivative and position energies together have weight 2n + 1. -/
theorem energy_hasSum (u : graph) :
    HasSum (fun n : ℕ => (2 * n + 1 : ℝ) *
      ‖hermiteHilbertBasis.repr (u.val 0) n‖ ^ 2)
      (‖u.val 1‖ ^ 2 + ‖u.val 2‖ ^ 2) := by
  have hs := lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    (hermiteHilbertBasis.repr (u.val 0))
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map] at hs
  convert (graph_weight_hasSum u).sub hs using 1
  · funext n
    ring
  · rw [graph_norm_sq]
    ring

/-- States admitting both a weak derivative and a position product in L². -/
def domain : Submodule ℂ State :=
  graph.map (PiLp.projₗ 2 _ 0)

private theorem state_norm_hasSum (f : State) :
    HasSum (fun n => ‖hermiteHilbertBasis.repr f n‖ ^ 2) (‖f‖ ^ 2) := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map] using
    lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
      (hermiteHilbertBasis.repr f)

theorem mem_domain (f : State) : f ∈ domain ↔ ∃ u : graph, u.val 0 = f := by
  constructor
  · rintro ⟨u, hu, he⟩
    exact ⟨⟨u, hu⟩, he⟩
  · rintro ⟨u, he⟩
    exact ⟨u.val, u.property, he⟩

/-- Domain membership in terms of the two graph conditions. -/
theorem mem_domain_iff_weak_position (f : State) :
    f ∈ domain ↔ (∃ g : State, HasWeakDerivative f g) ∧ f ∈ position.domain := by
  rw [mem_domain]
  constructor
  · rintro ⟨u, rfl⟩
    have hu := (mem_graph u.val).mp u.property
    obtain ⟨v, hv, _⟩ := position.mem_graph_iff.mp hu.2
    refine ⟨⟨u.val 1, hu.1⟩, ?_⟩
    have hv' : (v : State) = u.val 0 := hv
    rw [← hv']
    exact v.property
  · rintro ⟨⟨g, hg⟩, hp⟩
    let v : position.domain := ⟨f, hp⟩
    refine ⟨⟨WithLp.toLp 2 ![f, g, position v], ?_⟩, rfl⟩
    exact ⟨hg, position.mem_graph_iff.mpr ⟨v, rfl, rfl⟩⟩

/-- Characterization of the maximal graph domain by weighted Hermite coefficients. -/
theorem mem_domain_iff_weighted_summable (f : State) :
    f ∈ domain ↔ Summable (fun n : ℕ => (2 * n + 1 : ℝ) *
      ‖hermiteHilbertBasis.repr f n‖ ^ 2) := by
  constructor
  · intro hf
    obtain ⟨u, rfl⟩ := (mem_domain f).mp hf
    exact (energy_hasSum u).summable
  · intro hf
    have hs : Summable (fun n : ℕ => (2 * n + 2 : ℝ) *
        ‖hermiteHilbertBasis.repr f n‖ ^ 2) := by
      convert hf.add (state_norm_hasSum f).summable using 1
      funext n
      ring
    let d : lp (fun _ : ℕ => ℂ) 2 := ⟨fun n =>
        ((Real.sqrt (2 * n + 2 : ℝ) : ℝ) : ℂ) *
          hermiteHilbertBasis.repr f n, by
      apply (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mpr
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two, weight_norm_sq] using hs⟩
    let u : graph := hermiteGraphHilbertBasis.repr.symm d
    refine (mem_domain f).mpr ⟨u, ?_⟩
    apply hermiteHilbertBasis.repr.injective
    apply lp.ext
    funext n
    have he := hermiteGraph_repr u n
    have hd : hermiteGraphHilbertBasis.repr u = d :=
      hermiteGraphHilbertBasis.repr.apply_symm_apply d
    rw [hd] at he
    have hn : (((Real.sqrt (2 * n + 2 : ℝ) : ℝ) : ℂ)) ≠ 0 := by
      exact_mod_cast ne_of_gt (graphWeight_pos n)
    exact mul_left_cancel₀ hn he.symm

/-- The finite Hermite sums converge in the graph norm. -/
theorem finite_hermite_graph_hasSum (u : graph) :
    HasSum (fun n : ℕ => hermiteHilbertBasis.repr (u.val 0) n •
      schwartzGraph (complexHermiteFunction n)) u := by
  have h := hermiteGraphHilbertBasis.hasSum_repr u
  convert h using 1
  funext n
  rw [hermiteGraph_repr, hermiteGraphHilbertBasis_apply, hermiteGraphVector, smul_smul]
  congr 1
  have hn : (((Real.sqrt (2 * n + 2 : ℝ) : ℝ) : ℂ)) ≠ 0 := by
    exact_mod_cast ne_of_gt (graphWeight_pos n)
  push_cast
  field_simp

theorem finite_hermite_graph_tendsto (u : graph) :
    Filter.Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N,
      hermiteHilbertBasis.repr (u.val 0) n •
        schwartzGraph (complexHermiteFunction n))
      Filter.atTop (𝓝 u) := (finite_hermite_graph_hasSum u).tendsto_sum_nat

end StrongCoupling.Oscillator
