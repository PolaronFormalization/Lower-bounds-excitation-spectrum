module

public import MathPhys.Analysis.Forms.Bounded
public import Mathlib.Topology.MetricSpace.Cauchy

/-!
# Uniform limits of Hermitian forms

A family of Hermitian forms is uniformly bounded in a fixed energy norm.
If differences of their diagonals are bounded by `ε(R) ‖u‖²` above an
index `R`, with `ε(R) → 0`, polarization makes the corresponding bounded
forms a Cauchy family in operator norm. Completeness constructs the limit.
The limit is Hermitian, retains every common diagonal bound, and satisfies
the same quantitative approximation estimate. No ambient Hilbert space or
model-specific cutoff convention enters this construction.
-/

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace MathPhys

/-- Uniformly bounded Hermitian forms with a diagonal Cauchy estimate. -/
structure FormApproximation (ι Q : Type*) [SemilatticeSup ι]
    [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] where
  form : ι → Form Q
  hermitian : ∀ i, (form i).IsHermitian
  bound : ℝ
  bound_nonnegative : 0 ≤ bound
  diagonal_bound : ∀ i u, ‖form i u u‖ ≤ bound * ‖u‖ ^ 2
  error : ι → ℝ
  error_nonnegative : ∀ R, 0 ≤ error R
  error_tendsto : Tendsto error atTop (𝓝 0)
  difference_bound : ∀ R i j, R ≤ i → R ≤ j →
    ∀ u, ‖(form i - form j) u u‖ ≤ error R * ‖u‖ ^ 2

namespace FormApproximation

variable {ι Q : Type*} [SemilatticeSup ι]
  [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
variable (d : FormApproximation ι Q)

/-- Each approximating algebraic form, with continuity supplied by polarization. -/
def boundedForm (i : ι) : BoundedForm Q :=
  (d.form i).toBounded d.bound_nonnegative
    (Form.norm_le_of_diagonal_bound (d.form i) (d.hermitian i)
      d.bound_nonnegative (d.diagonal_bound i))

@[simp] theorem boundedForm_apply (i : ι) (u v : Q) :
    d.boundedForm i u v = d.form i u v := rfl

@[simp] theorem boundedForm_toForm (i : ι) : (d.boundedForm i).toForm = d.form i := rfl

theorem boundedForm_norm (i : ι) : ‖d.boundedForm i‖ ≤ d.bound :=
  BoundedForm.norm_le_of_diagonal_bound (d.boundedForm i) (d.hermitian i)
    d.bound_nonnegative (d.diagonal_bound i)

theorem boundedForm_difference (R i j : ι) (hi : R ≤ i) (hj : R ≤ j) :
    ‖d.boundedForm i - d.boundedForm j‖ ≤ d.error R := by
  apply BoundedForm.norm_le_of_diagonal_bound _
    ((d.hermitian i).sub (d.hermitian j)) (d.error_nonnegative R)
  exact d.difference_bound R i j hi hj

variable [Nonempty ι]

theorem boundedForm_cauchy : CauchySeq d.boundedForm := by
  apply (Metric.cauchySeq_iff (u := d.boundedForm)).mpr
  intro ε hε
  obtain ⟨R, hR⟩ := eventually_atTop.mp ((tendsto_order.mp d.error_tendsto).2 ε hε)
  refine ⟨R, fun i hi j hj => ?_⟩
  rw [dist_eq_norm (d.boundedForm i) (d.boundedForm j)]
  exact (d.boundedForm_difference R i j hi hj).trans_lt (hR R le_rfl)

/-- The operator-norm limit, constructed in the complete space of bounded forms. -/
def limit : BoundedForm Q :=
  (cauchySeq_tendsto_of_complete d.boundedForm_cauchy).choose

theorem tendsto : Tendsto d.boundedForm atTop (𝓝 d.limit) :=
  (cauchySeq_tendsto_of_complete d.boundedForm_cauchy).choose_spec

/-- The limiting form satisfies the original uniform approximation estimate. -/
theorem limit_error (R i : ι) (hi : R ≤ i) :
    ‖d.boundedForm i - d.limit‖ ≤ d.error R := by
  rw [← dist_eq_norm (d.boundedForm i) d.limit]
  have ht : Tendsto (fun j => dist (d.boundedForm i) (d.boundedForm j)) atTop
      (𝓝 (dist (d.boundedForm i) d.limit)) :=
    (tendsto_const_nhds : Tendsto (fun _ : ι => d.boundedForm i) atTop
      (𝓝 (d.boundedForm i))).dist d.tendsto
  apply le_of_tendsto ht
  filter_upwards [eventually_ge_atTop R] with j hj
  rw [dist_eq_norm (d.boundedForm i) (d.boundedForm j)]
  exact d.boundedForm_difference R i j hi hj

theorem pairing_tendsto (u v : Q) :
    Tendsto (fun i => d.form i u v) atTop (𝓝 (d.limit u v)) :=
  ((BoundedForm.continuous_apply u v).tendsto d.limit).comp d.tendsto

theorem limit_hermitian : d.limit.toForm.IsHermitian := by
  intro u v
  apply tendsto_nhds_unique (d.pairing_tendsto u v)
  apply (d.pairing_tendsto v u).star.congr'
  exact Eventually.of_forall (fun i => (d.hermitian i u v).symm)

/-- Every common pointwise diagonal bound passes to the limit. -/
theorem limit_diagonal_bound (m : Q → ℝ)
    (h : ∀ i u, ‖d.form i u u‖ ≤ m u) (u : Q) : ‖d.limit u u‖ ≤ m u := by
  apply le_of_tendsto (d.pairing_tendsto u u).norm
  exact Eventually.of_forall (fun i => h i u)

theorem limit_norm : ‖d.limit‖ ≤ d.bound := by
  have ht : Tendsto (fun i => ‖d.boundedForm i‖) atTop (𝓝 ‖d.limit‖) :=
    ((continuous_norm (E := BoundedForm Q)).tendsto d.limit).comp d.tendsto
  apply le_of_tendsto ht
  exact Eventually.of_forall d.boundedForm_norm

theorem limit_unique (b : BoundedForm Q) (h : Tendsto d.boundedForm atTop (𝓝 b)) :
    b = d.limit := tendsto_nhds_unique h d.tendsto

/-- There is a unique bounded-form limit of the approximating family. -/
theorem existsUnique_limit : ∃! b : BoundedForm Q, Tendsto d.boundedForm atTop (𝓝 b) :=
  ⟨d.limit, d.tendsto, d.limit_unique⟩

end FormApproximation
end MathPhys
