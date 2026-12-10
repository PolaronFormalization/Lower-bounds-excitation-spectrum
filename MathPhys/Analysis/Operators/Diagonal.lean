module

public import MathPhys.Analysis.Operators.Truncation
public import Mathlib.Analysis.InnerProductSpace.LinearPMap

/-!
# Real diagonal operators on Hilbert sums

A real sequence `a` defines the maximal diagonal operator `uₙ ↦ aₙ uₙ`.
Its domain consists exactly of vectors whose weighted coordinates are
square summable. This definition retains the complete domain; it is not
merely the restriction to finitely supported vectors.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace ENNReal

namespace lp

variable (E : ℕ → Type*) [∀ n, NormedAddCommGroup (E n)]
  [∀ n, NormedSpace ℂ (E n)]

/-- The maximal square-summable product domain for the real weight `a`. -/
def diagonalDomain (a : ℕ → ℝ) : Submodule ℂ (lp E 2) where
  carrier := {u | Memℓp (fun n => (a n : ℂ) • u n) 2}
  zero_mem' := by
    change Memℓp (fun n => (a n : ℂ) • (0 : lp E 2) n) 2
    simpa only [lp.coeFn_zero, Pi.zero_apply, smul_zero, Pi.zero_def] using
      (zero_memℓp : Memℓp (fun n => (0 : E n)) 2)
  add_mem' := by
    intro u v hu hv
    change Memℓp (fun n => (a n : ℂ) • u n) 2 at hu
    change Memℓp (fun n => (a n : ℂ) • v n) 2 at hv
    change Memℓp (fun n => (a n : ℂ) • (u + v) n) 2
    simpa only [lp.coeFn_add, Pi.add_apply, smul_add, Pi.add_def] using hu.add hv
  smul_mem' := by
    intro c u hu
    change Memℓp (fun n => (a n : ℂ) • u n) 2 at hu
    change Memℓp (fun n => (a n : ℂ) • (c • u) n) 2
    simpa only [lp.coeFn_smul, Pi.smul_apply, Pi.smul_def, smul_comm (a _ : ℂ) c]
      using hu.const_smul c

/-- The real diagonal operator on its maximal domain. -/
def diagonal (a : ℕ → ℝ) : lp E 2 →ₗ.[ℂ] lp E 2 where
  domain := diagonalDomain E a
  toFun :=
    { toFun := fun u => ⟨(fun n => (a n : ℂ) • (u : lp E 2) n), u.property⟩
      map_add' := by intro u v; apply lp.ext; funext n; exact smul_add _ _ _
      map_smul' := by intro c u; apply lp.ext; funext n; exact smul_comm _ _ _ }

@[simp] theorem diagonal_apply (a : ℕ → ℝ) (u : (diagonal E a).domain) (n : ℕ) :
    diagonal E a u n = (a n : ℂ) • (u : lp E 2) n := rfl

/-- The diagonal domain is exactly the weighted square-summability condition. -/
theorem diagonal_domain_iff (a : ℕ → ℝ) (u : lp E 2) :
    u ∈ (diagonal E a).domain ↔ Summable (fun n => a n ^ 2 * ‖u n‖ ^ 2) := by
  change Memℓp (fun n => (a n : ℂ) • u n) 2 ↔ _
  rw [memℓp_gen_iff (show 0 < (2 : ℝ≥0∞).toReal by norm_num)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_smul, mul_pow,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem diagonal_norm_sq (a : ℕ → ℝ) (u : (diagonal E a).domain) :
    ‖diagonal E a u‖ ^ 2 = ∑' n, a n ^ 2 * ‖(u : lp E 2) n‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (show 0 < (2 : ℝ≥0∞).toReal by norm_num)
    (diagonal E a u)
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, diagonal_apply, norm_smul,
    mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs] using h

/-- Every single-coordinate vector belongs to the maximal diagonal domain. -/
theorem single_mem_diagonal_domain (a : ℕ → ℝ) (n : ℕ) (x : E n) :
    lp.single 2 n x ∈ (diagonal E a).domain := by
  change Memℓp (fun j => (a j : ℂ) • lp.single 2 n x j) 2
  convert lp.memℓp (lp.single 2 n ((a n : ℂ) • x)) using 1
  funext j
  by_cases hj : j = n
  · subst j; simp only [lp.single_apply_self]
  · simp only [lp.single_apply_ne _ _ _ hj, smul_zero]

theorem diagonal_single (a : ℕ → ℝ) (n : ℕ) (x : E n) :
    diagonal E a ⟨lp.single 2 n x, single_mem_diagonal_domain E a n x⟩ =
      lp.single 2 n ((a n : ℂ) • x) := by
  apply lp.ext
  funext j
  rw [diagonal_apply]
  by_cases hj : j = n
  · subst j; simp only [lp.single_apply_self]
  · simp only [lp.single_apply_ne _ _ _ hj, smul_zero]

theorem truncation_mem_diagonal_domain (a : ℕ → ℝ) (m : ℕ) (u : lp E 2) :
    truncation E m u ∈ (diagonal E a).domain := by
  rw [truncation_sum]
  exact Submodule.sum_mem _ (fun j _ => single_mem_diagonal_domain E a j (u j))

theorem finiteSupport_le_diagonal_domain (a : ℕ → ℝ) :
    finiteSupport E ≤ (diagonal E a).domain := by
  rintro u ⟨m, hm⟩
  rw [← truncation_eq_of_support E m u hm]
  exact truncation_mem_diagonal_domain E a m u

/-- Maximal real diagonal operators are densely defined. -/
theorem diagonal_dense (a : ℕ → ℝ) : Dense ((diagonal E a).domain : Set (lp E 2)) :=
  (finiteSupport_dense E).mono (finiteSupport_le_diagonal_domain E a)

/-- The constant weight one gives the everywhere-defined identity. -/
theorem diagonal_one :
    diagonal E (fun _ => 1) = (LinearMap.id : lp E 2 →ₗ[ℂ] lp E 2).toPMap ⊤ := by
  apply LinearPMap.ext
  · apply top_unique
    intro u _
    change Memℓp (fun n => (1 : ℂ) • u n) 2
    simpa only [one_smul] using lp.memℓp u
  · intro u hu ht
    change diagonal E (fun _ => 1) ⟨u, hu⟩ = u
    apply lp.ext
    funext n
    simp only [diagonal_apply, Complex.ofReal_one, one_smul]

end lp
