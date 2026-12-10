module

public import MathPhys.Analysis.Forms.Representation

/-!
# Eigenpairs under convergence of energy forms

For normalized approximate eigenvectors, coercivity and the ordering of the diagonals
bound their energy norms. Testing against a vector in the limiting operator domain
then makes the form error vanish. Self-adjointness turns the resulting weak identity
into a graph identity.
-/

@[expose] public section

set_option autoImplicit false

open Filter MathPhys
open scoped Topology

namespace StrongCoupling.Analysis.Spectral

variable {Q H : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The shifted eigenvalue controls the energy norm of a normalized eigenvector
of any approximating form dominating the limiting diagonal. -/
theorem eigenvector_energy_bound (q : CoerciveForm Q H) (r : Form Q)
    (hle : ∀ u, q.form.diagonal u ≤ r.diagonal u)
    (a : ℝ) (x : H) (hn : ‖x‖ = 1) (w : Q) (hw : q.embedding w = x)
    (he : ∀ v, r w v = (a : ℂ) * inner ℂ x (q.embedding v)) :
    ‖w‖ ≤ Real.sqrt ((a + q.shift) / q.lower) := by
  have hdiag : r.diagonal w = a := by
    have hi : (inner ℂ x x).re = ‖x‖ ^ 2 := (norm_sq_eq_re_inner (𝕜 := ℂ) x).symm
    simp only [Form.diagonal, he, hw, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, hi, hn, one_pow, mul_one]
  apply Real.le_sqrt_of_sq_le
  rw [le_div_iff₀ q.lower_pos, mul_comm]
  have hb := q.lower_bound w
  rw [hw, hn, one_pow, mul_one] at hb
  exact hb.trans (add_le_add_left ((hle w).trans_eq hdiag) _)

variable [CompleteSpace Q] [CompleteSpace H]

/-- A norm limit of normalized form eigenvectors is an eigenvector of the associated
operator when the eigenvalues converge and the form differences tend to zero in energy norm. -/
theorem eigenpair_of_form_limit (q : CoerciveForm Q H) (qM : ℕ → Form Q)
    (δ : ℕ → ℝ) (hδ : Tendsto δ atTop (𝓝 0))
    (herr : ∀ M u v, ‖q.form u v - qM M u v‖ ≤ δ M * ‖u‖ * ‖v‖)
    (hle : ∀ M u, q.form.diagonal u ≤ (qM M).diagonal u)
    (a : ℕ → ℝ) (c : ℝ) (ha : Tendsto a atTop (𝓝 c))
    (x : ℕ → H) (y : H) (hx : Tendsto x atTop (𝓝 y)) (hn : ∀ M, ‖x M‖ = 1)
    (he : ∀ M, ∃ w : Q, q.embedding w = x M ∧
      ∀ v, qM M w v = (a M : ℂ) * inner ℂ (x M) (q.embedding v)) :
    (y, (c : ℂ) • y) ∈ q.associatedOperator.graph := by
  have hA := q.associatedOperator_isSelfAdjoint
  have hg := q.associatedOperator.adjoint_graph_iff hA.dense_domain (y, (c : ℂ) • y)
  rw [LinearPMap.isSelfAdjoint_def.mp hA] at hg
  apply hg.mpr
  intro u
  have hleft : Tendsto
      (fun M => ‖inner ℂ (x M) (q.associatedOperator u) - (a M : ℂ) * inner ℂ (x M) (u : H)‖)
      atTop (𝓝 ‖inner ℂ y (q.associatedOperator u) - (c : ℂ) * inner ℂ y (u : H)‖) :=
    ((hx.inner tendsto_const_nhds).sub
      (((Complex.continuous_ofReal.tendsto _).comp ha).mul (hx.inner tendsto_const_nhds))).norm
  have hright : Tendsto
      (fun M => |δ M| * Real.sqrt ((a M + q.shift) / q.lower) * ‖q.formCoordinate u‖)
      atTop (𝓝 0) := by
    simpa only [abs_zero, zero_mul] using
      (hδ.abs.mul (((ha.add_const q.shift).div_const q.lower).sqrt)).mul_const ‖q.formCoordinate u‖
  have hzero : ‖inner ℂ y (q.associatedOperator u) - (c : ℂ) * inner ℂ y (u : H)‖ ≤ 0 := by
    apply le_of_tendsto_of_tendsto' hleft hright
    intro M
    obtain ⟨w, hw, hw'⟩ := he M
    have hb := eigenvector_energy_bound q (qM M) (hle M) (a M) (x M) (hn M) w hw hw'
    have h := herr M w (q.formCoordinate u)
    rw [q.associatedOperator_form_identity, hw, hw', q.formCoordinate_embedding] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (le_abs_self _) hb (norm_nonneg _) (abs_nonneg _)) (norm_nonneg _))
  have hp := sub_eq_zero.mp (norm_le_zero_iff.mp hzero)
  change inner ℂ (q.associatedOperator u) y = inner ℂ (u : H) ((c : ℂ) • y)
  rw [inner_smul_right, ← inner_conj_symm (q.associatedOperator u) y, hp, map_mul, Complex.conj_ofReal,
    inner_conj_symm]

end StrongCoupling.Analysis.Spectral
