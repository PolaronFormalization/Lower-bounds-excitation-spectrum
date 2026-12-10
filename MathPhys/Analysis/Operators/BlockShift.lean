module

public import MathPhys.Analysis.Operators.Truncation
public import Mathlib.Analysis.InnerProductSpace.LinearPMap

/-!
# Maximal block shifts on Hilbert sums

Bounded maps between adjacent Hilbert spaces define raising and lowering
operators on their Hilbert direct sum. The domains here are maximal:
precisely the vectors whose prescribed output is square summable.
Finitely supported vectors belong to both domains, so both operators are
densely defined. Sectorwise adjoint identities give the full pairing identity.
-/

@[expose] public section

noncomputable section

open scoped ENNReal InnerProductSpace

namespace lp

section Normed

variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)]
  [∀ n, NormedSpace ℂ (E n)]

omit [∀ n, NormedSpace ℂ (E n)] in
theorem memℓp_two_iff_sq (u : ∀ n, E n) :
    Memℓp u 2 ↔ Summable (fun n => ‖u n‖ ^ 2) := by
  rw [memℓp_gen_iff (show 0 < (2 : ℝ≥0∞).toReal by norm_num)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]

/-- The maximal domain of a prescribed linear coordinate action. -/
def coordinateDomain (W : lp E 2 →ₗ[ℂ] (∀ n, E n)) : Submodule ℂ (lp E 2) where
  carrier := {u | Memℓp (W u) 2}
  zero_mem' := by
    change Memℓp (W 0) 2
    rw [map_zero]
    exact zero_memℓp
  add_mem' := by
    intro u v hu hv
    change Memℓp (W (u + v)) 2
    rw [map_add]
    exact hu.add hv
  smul_mem' := by
    intro c u hu
    change Memℓp (W (c • u)) 2
    rw [map_smul]
    exact hu.const_smul c

/-- A coordinate action realized as a partial linear map with maximal domain. -/
def coordinateOperator (W : lp E 2 →ₗ[ℂ] (∀ n, E n)) : lp E 2 →ₗ.[ℂ] lp E 2 where
  domain := coordinateDomain W
  toFun :=
    { toFun := fun u => ⟨W u, u.property⟩
      map_add' := by intro u v; apply lp.ext; exact map_add W _ _
      map_smul' := by intro c u; apply lp.ext; exact map_smul W _ _ }

@[simp] theorem coordinateOperator_apply (W : lp E 2 →ₗ[ℂ] (∀ n, E n))
    (u : (coordinateOperator W).domain) (n : ℕ) :
    coordinateOperator W u n = W u n := rfl

theorem coordinateOperator_domain_iff (W : lp E 2 →ₗ[ℂ] (∀ n, E n)) (u : lp E 2) :
    u ∈ (coordinateOperator W).domain ↔ Summable (fun n => ‖W u n‖ ^ 2) :=
  memℓp_two_iff_sq _

/-- The output family obtained by raising the sector index by one. -/
def raiseAction (C : ∀ n, E n →L[ℂ] E (n + 1)) : lp E 2 →ₗ[ℂ] (∀ n, E n) where
  toFun u := fun n => match n with | 0 => 0 | n + 1 => C n (u n)
  map_add' u v := by
    funext n
    cases n with
    | zero => exact (zero_add (0 : E 0)).symm
    | succ n => exact map_add (C n) (u n) (v n)
  map_smul' c u := by
    funext n
    cases n with
    | zero => exact (smul_zero c).symm
    | succ n => exact map_smul (C n) c (u n)

/-- The output family obtained by lowering the sector index by one. -/
def lowerAction (A : ∀ n, E (n + 1) →L[ℂ] E n) : lp E 2 →ₗ[ℂ] (∀ n, E n) where
  toFun u n := A n (u (n + 1))
  map_add' u v := funext fun n => map_add (A n) (u (n + 1)) (v (n + 1))
  map_smul' c u := funext fun n => map_smul (A n) c (u (n + 1))

/-- A maximal raising block shift. -/
def raise (C : ∀ n, E n →L[ℂ] E (n + 1)) : lp E 2 →ₗ.[ℂ] lp E 2 :=
  coordinateOperator (raiseAction C)

/-- A maximal lowering block shift. -/
def lower (A : ∀ n, E (n + 1) →L[ℂ] E n) : lp E 2 →ₗ.[ℂ] lp E 2 :=
  coordinateOperator (lowerAction A)

theorem raise_domain_iff (C : ∀ n, E n →L[ℂ] E (n + 1)) (u : lp E 2) :
    u ∈ (raise C).domain ↔ Summable (fun n => ‖C n (u n)‖ ^ 2) :=
  (coordinateOperator_domain_iff (raiseAction C) u).trans (summable_nat_add_iff 1).symm

theorem lower_domain_iff (A : ∀ n, E (n + 1) →L[ℂ] E n) (u : lp E 2) :
    u ∈ (lower A).domain ↔ Summable (fun n => ‖A n (u (n + 1))‖ ^ 2) :=
  coordinateOperator_domain_iff (lowerAction A) u

@[simp] theorem raise_zero (C : ∀ n, E n →L[ℂ] E (n + 1)) (u : (raise C).domain) :
    raise C u 0 = 0 := rfl

@[simp] theorem raise_succ (C : ∀ n, E n →L[ℂ] E (n + 1))
    (u : (raise C).domain) (n : ℕ) : raise C u (n + 1) = C n ((u : lp E 2) n) := rfl

@[simp] theorem lower_apply (A : ∀ n, E (n + 1) →L[ℂ] E n)
    (u : (lower A).domain) (n : ℕ) : lower A u n = A n ((u : lp E 2) (n + 1)) := rfl

theorem finiteSupport_le_raise (C : ∀ n, E n →L[ℂ] E (n + 1)) :
    finiteSupport E ≤ (raise C).domain := by
  intro u hu
  obtain ⟨m, hm⟩ := hu
  apply (raise_domain_iff C u).mpr
  apply summable_of_ne_finset_zero (s := Finset.range (m + 1))
  intro n hn
  have hlt : m < n := by
    have h : ¬ n < m + 1 := fun h => hn (Finset.mem_range.mpr h)
    omega
  rw [hm n hlt, map_zero, _root_.norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]

theorem finiteSupport_le_lower (A : ∀ n, E (n + 1) →L[ℂ] E n) :
    finiteSupport E ≤ (lower A).domain := by
  intro u hu
  obtain ⟨m, hm⟩ := hu
  apply (lower_domain_iff A u).mpr
  apply summable_of_ne_finset_zero (s := Finset.range (m + 1))
  intro n hn
  have hlt : m < n + 1 := by
    have h : ¬ n < m + 1 := fun h => hn (Finset.mem_range.mpr h)
    omega
  rw [hm (n + 1) hlt, map_zero, _root_.norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]

theorem raise_dense (C : ∀ n, E n →L[ℂ] E (n + 1)) :
    Dense ((raise C).domain : Set (lp E 2)) :=
  (finiteSupport_dense E).mono (finiteSupport_le_raise C)

theorem lower_dense (A : ∀ n, E (n + 1) →L[ℂ] E n) :
    Dense ((lower A).domain : Set (lp E 2)) :=
  (finiteSupport_dense E).mono (finiteSupport_le_lower A)

end Normed

section Hilbert

variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)]
  [∀ n, InnerProductSpace ℂ (E n)]

/-- Sectorwise adjoint pairings sum to the full Hilbert-sum pairing. -/
theorem raise_lower_pairing (C : ∀ n, E n →L[ℂ] E (n + 1))
    (A : ∀ n, E (n + 1) →L[ℂ] E n)
    (hCA : ∀ n (x : E n) (y : E (n + 1)), ⟪C n x, y⟫_ℂ = ⟪x, A n y⟫_ℂ)
    (u : (raise C).domain) (v : (lower A).domain) :
    ⟪raise C u, (v : lp E 2)⟫_ℂ = ⟪(u : lp E 2), lower A v⟫_ℂ := by
  let g : ℕ → ℂ := fun n => ⟪raise C u n, (v : lp E 2) n⟫_ℂ
  have hg : Summable g := lp.summable_inner (raise C u) (v : lp E 2)
  have h₀ : g 0 = 0 := by simp [g]
  calc
    _ = ∑' n, g n := lp.inner_eq_tsum _ _
    _ = ∑' n, g (n + 1) := by rw [hg.tsum_eq_zero_add, h₀, zero_add]
    _ = ∑' n, ⟪(u : lp E 2) n, lower A v n⟫_ℂ := by
      apply tsum_congr
      intro n
      exact hCA n _ _
    _ = _ := (lp.inner_eq_tsum _ _).symm

end Hilbert

end lp
