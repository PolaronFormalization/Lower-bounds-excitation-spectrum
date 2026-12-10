module

public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import StrongCoupling.Analysis.MinMax.Basic
public import StrongCoupling.Analysis.MinMax.Kernel

/-!
# Min–max values from a diagonal expansion with multiplicities
-/

@[expose] public section

set_option autoImplicit false

open MathPhys MathPhys.Form
noncomputable section
open scoped BigOperators
namespace StrongCoupling.MinMax
variable {E J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- A convergent diagonal representation transports termwise lower bounds. -/
lemma diagonal_lower_bound_of_weights (q : Form E)
    (c : E →ₗ[ℂ] (J → ℂ)) (w : J → ℝ)
    (hnorm : ∀ u, HasSum (fun j => ‖c u j‖^2) (‖u‖^2))
    (henergy : ∀ u, HasSum (fun j => w j * ‖c u j‖^2) (diagonal q u))
    (b : ℝ) (hb : ∀ j, b ≤ w j) (u : E) : b * ‖u‖^2 ≤ diagonal q u := by
  have h := Summable.tsum_le_tsum (fun j => mul_le_mul_of_nonneg_right (hb j) (sq_nonneg _))
    ((hnorm u).mul_left b).summable (henergy u).summable
  simpa only [((hnorm u).mul_left b).tsum_eq,(henergy u).tsum_eq] using h

/-- Exact diagonal min--max, including multiplicity, below any cutoff at which
n+1 least coordinate weights are available. The first index is one. -/
theorem value_eq_of_diagonal [DecidableEq J] (q : Form E)
    (c : E →ₗ[ℂ] (J → ℂ)) (w : J → ℝ)
    (hnorm : ∀ u, HasSum (fun j => ‖c u j‖^2) (‖u‖^2))
    (henergy : ∀ u, HasSum (fun j => w j * ‖c u j‖^2) (diagonal q u))
    (b : ℝ) (hb : ∀ j, b ≤ w j) (n : ℕ)
    (idx : Fin (n+1) → J) (e : Fin (n+1) → E)
    (he : LinearIndependent ℂ e)
    (hcoord : ∀ i j, c (e i) j = if j = idx i then 1 else 0)
    (lam : ℝ) (hupper : ∀ i, w (idx i) ≤ lam)
    (hlower : ∀ j, (∀ i : Fin n, j ≠ idx i.castSucc) → lam ≤ w j) :
    value q (n+1) = lam := by
  classical
  let V := Submodule.span ℂ (Set.range e)
  have hV : V ∈ trialSubspaces (E := E) (n+1) := by
    exact ⟨Module.Finite.span_of_finite ℂ (Set.finite_range e), by simpa [V] using finrank_span_eq_card he⟩
  have hglobal := diagonal_lower_bound_of_weights q c w hnorm henergy b hb
  have htrial := trialSubspaces_nonempty_of_linearIndependent he
  apply le_antisymm
  · apply (value_le_rayleighSup q hglobal (Nat.succ_pos n) hV).trans
    let : FiniteDimensional ℂ V := hV.1
    let : Nontrivial V := Module.nontrivial_of_finrank_pos (by rw [hV.2]; omega)
    apply rayleighSup_le_of_unit_bound q V
    intro u hu
    have hzero (j : J) (hj : j ∉ Set.range idx) : c u.val j = 0 := by
      suffices ∀ x ∈ Submodule.span ℂ (Set.range e), c x j = 0 from this _ u.property
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨i,rfl⟩ := hx
        rw [hcoord,ite_eq_right (fun h => hj ⟨i,h.symm⟩)]
      | zero => simp
      | add x y _ _ hx hy => simp [map_add,hx,hy]
      | smul a x _ hx => simp [map_smul,hx]
    have ht : ∀ j, w j * ‖c u.val j‖^2 ≤ lam * ‖c u.val j‖^2 := by
      intro j
      by_cases hj : j ∈ Set.range idx
      · obtain ⟨i,rfl⟩ := hj
        exact mul_le_mul_of_nonneg_right (hupper i) (sq_nonneg _)
      · simp [hzero j hj]
    have hh := Summable.tsum_le_tsum ht (henergy u.val).summable
      ((hnorm u.val).mul_left lam).summable
    rw [(henergy u.val).tsum_eq,((hnorm u.val).mul_left lam).tsum_eq] at hh
    simpa only [show ‖u.val‖ = 1 from hu,one_pow,mul_one] using hh
  · apply le_csInf (htrial.image _)
    rintro _ ⟨W,hW,rfl⟩
    let : FiniteDimensional ℂ W := hW.1
    let T : W →ₗ[ℂ] (Fin n → ℂ) :=
      { toFun := fun u i => c u.val (idx i.castSucc)
        map_add' := by intros; ext; simp
        map_smul' := by intros; ext; simp }
    obtain ⟨u,hu,hTu⟩ := T.exists_unit_in_kernel_of_finrank_lt (by
      rw [Module.finrank_fin_fun,hW.2]
      omega)
    have ht : ∀ j, lam * ‖c u.val j‖^2 ≤ w j * ‖c u.val j‖^2 := by
      intro j
      by_cases hj : ∃ i : Fin n, j = idx i.castSucc
      · obtain ⟨i,rfl⟩ := hj
        have hz : c u.val (idx i.castSucc) = 0 := congrFun hTu i
        simp [hz]
      · exact mul_le_mul_of_nonneg_right (hlower j (by simpa only [not_exists] using hj)) (sq_nonneg _)
    have hh := Summable.tsum_le_tsum ht ((hnorm u.val).mul_left lam).summable
      (henergy u.val).summable
    rw [((hnorm u.val).mul_left lam).tsum_eq,(henergy u.val).tsum_eq] at hh
    have hunit : ‖u.val‖ = 1 := hu
    rw [hunit,one_pow,mul_one] at hh
    exact hh.trans (diagonal_le_rayleighSup q W hu)

end StrongCoupling.MinMax
