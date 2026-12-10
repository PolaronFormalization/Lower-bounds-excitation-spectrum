module

public import MathPhys.Analysis.Operators.DiagonalCore
public import MathPhys.Analysis.Operators.ScalarDiagonal
public import Mathlib.Tactic.Positivity

/-!
# Bounded coordinates for diagonal graphs

For `1≤b` and `|a|≤b`, the bounded maps `b⁻¹` and `a/b` send Hilbert-sum
coordinates to the graph of multiplication by `a`. If the `a` domain is
contained in the `b` domain, these coordinates cover the whole graph.
A dense set of coordinates consequently supplies an operator graph core.
-/

@[expose] public section

noncomputable section

open scoped Topology

namespace lp

variable (E : ℕ → Type*) [∀ n, NormedAddCommGroup (E n)]
  [∀ n, InnerProductSpace ℂ (E n)]

theorem reciprocalDiagonal_bound (b : ℕ → ℝ) (hb : ∀ n, 1 ≤ b n) (n : ℕ) :
    ‖(((b n)⁻¹ : ℝ) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (le_trans zero_le_one (hb n)))]
  exact inv_le_one_of_one_le₀ (hb n)

def reciprocalDiagonal (b : ℕ → ℝ) (hb : ∀ n, 1 ≤ b n) : lp E 2 →L[ℂ] lp E 2 :=
  scalarMap (fun n => (((b n)⁻¹ : ℝ) : ℂ)) zero_le_one (reciprocalDiagonal_bound b hb)

@[simp] theorem reciprocalDiagonal_apply (b : ℕ → ℝ) (hb : ∀ n, 1 ≤ b n)
    (u : lp E 2) (n : ℕ) : reciprocalDiagonal E b hb u n = (((b n)⁻¹ : ℝ) : ℂ) • u n := rfl

theorem ratioDiagonal_bound (a b : ℕ → ℝ) (hb : ∀ n, 1 ≤ b n)
    (ha : ∀ n, |a n| ≤ b n) (n : ℕ) : ‖((a n / b n : ℝ) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (lt_of_lt_of_le zero_lt_one (hb n))]
  exact (div_le_one (lt_of_lt_of_le zero_lt_one (hb n))).mpr (ha n)

/-- Bounded coordinates `v ↦ (b⁻¹v, (a/b)v)` for the diagonal graph. -/
def diagonalGraphMap (a b : ℕ → ℝ) (hb : ∀ n, 1 ≤ b n) (ha : ∀ n, |a n| ≤ b n) :
    lp E 2 →L[ℂ] (lp E 2 × lp E 2) :=
  (reciprocalDiagonal E b hb).prod
    (scalarMap (fun n => ((a n / b n : ℝ) : ℂ)) zero_le_one (ratioDiagonal_bound a b hb ha))

theorem diagonalGraphMap_mem (a b : ℕ → ℝ) (hb : ∀ n, 1 ≤ b n)
    (ha : ∀ n, |a n| ≤ b n) (u : lp E 2) :
    diagonalGraphMap E a b hb ha u ∈ (diagonal E a).graph := by
  rw [diagonal_graph_iff]
  intro n
  change ((a n / b n : ℝ) : ℂ) • u n = (a n : ℂ) • ((((b n)⁻¹ : ℝ) : ℂ) • u n)
  rw [smul_smul]
  congr 1
  simp only [div_eq_mul_inv, Complex.ofReal_mul, Complex.ofReal_inv]

theorem reciprocalDiagonal_diagonal (b : ℕ → ℝ) (hb : ∀ n, 1 ≤ b n)
    (u : (diagonal E b).domain) : reciprocalDiagonal E b hb (diagonal E b u) = (u : lp E 2) := by
  apply lp.ext
  funext n
  rw [reciprocalDiagonal_apply, diagonal_apply, smul_smul,
    ← Complex.ofReal_mul, inv_mul_cancel₀ (ne_of_gt (lt_of_lt_of_le zero_lt_one (hb n))),
    Complex.ofReal_one, one_smul]

theorem diagonalGraphMap_surjective (a b : ℕ → ℝ) (hb : ∀ n, 1 ≤ b n)
    (ha : ∀ n, |a n| ≤ b n) (hdom : (diagonal E a).domain ≤ (diagonal E b).domain)
    (p : lp E 2 × lp E 2) (hp : p ∈ (diagonal E a).graph) :
    ∃ v, diagonalGraphMap E a b hb ha v = p := by
  obtain ⟨u, hu, hv⟩ := (diagonal E a).mem_graph_iff.mp hp
  let w : (diagonal E b).domain := ⟨u, hdom u.property⟩
  refine ⟨diagonal E b w, ?_⟩
  apply Prod.ext
  · exact (reciprocalDiagonal_diagonal E b hb w).trans hu
  · apply lp.ext
    funext n
    change ((a n / b n : ℝ) : ℂ) • ((b n : ℂ) • (u : lp E 2) n) = p.2 n
    rw [smul_smul, ← Complex.ofReal_mul,
      div_mul_cancel₀ (a n) (ne_of_gt (lt_of_lt_of_le zero_lt_one (hb n)))]
    exact congrArg (fun z : lp E 2 => z n) hv

/-- Density in bounded graph coordinates proves density in the entire operator graph. -/
theorem diagonal_graph_closure_of_dense (a b : ℕ → ℝ) (hb : ∀ n, 1 ≤ b n)
    (ha : ∀ n, |a n| ≤ b n) (hdom : (diagonal E a).domain ≤ (diagonal E b).domain)
    (S T : Submodule ℂ (lp E 2)) (hT : Dense (T : Set (lp E 2)))
    (hTS : ∀ v ∈ T, reciprocalDiagonal E b hb v ∈ S) :
    closure (((diagonal E a).domRestrict S).graph : Set (lp E 2 × lp E 2)) =
      ((diagonal E a).graph : Set (lp E 2 × lp E 2)) := by
  apply le_antisymm
  · exact closure_minimal (LinearPMap.le_graph_of_le LinearPMap.domRestrict_le)
      (diagonal_isClosed E a)
  · intro p hp
    obtain ⟨v, rfl⟩ := diagonalGraphMap_surjective E a b hb ha hdom p hp
    apply closure_mono (s := diagonalGraphMap E a b hb ha '' (T : Set (lp E 2))) ?_
      (image_closure_subset_closure_image (diagonalGraphMap E a b hb ha).continuous
        ⟨v, hT v, rfl⟩)
    rintro q ⟨v, hv, rfl⟩
    obtain ⟨u, hu, hval⟩ := (diagonal E a).mem_graph_iff.mp
      (diagonalGraphMap_mem E a b hb ha v)
    refine ((diagonal E a).domRestrict S).mem_graph_iff.mpr ⟨⟨u, ⟨?_, u.property⟩⟩, hu, hval⟩
    rw [hu]
    exact hTS v hv

end lp
