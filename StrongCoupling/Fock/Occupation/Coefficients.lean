module

public import StrongCoupling.Fock.Occupation.Actions

/-!
# Occupation coefficients of creation, annihilation and the field

Testing against each occupation vector gives formulas on the common
square-root number domain by maximal adjointness.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open scoped InnerProductSpace

namespace Fock

variable {L : Type*}

/-- Annihilation reads the coefficient of the occupation one particle higher. -/
theorem occupation_annihilation_number_coefficient (b : HilbertBasis L ℂ OneParticleSpace)
    (j : L) (m : L →₀ ℕ) (u : NumberRoot) :
    (occupationFockHilbertBasis b).repr (annihilationOnRoot (b j) u) m =
      (Real.sqrt (m j + 1 : ℝ) : ℂ) *
        (occupationFockHilbertBasis b).repr u.val (m + Finsupp.single j 1) := by
  have hg := occupationFock_creation_graph b m j
  let x : (creation (b j)).domain :=
    ⟨occupationFockVector b m, (creation (b j)).mem_domain_of_mem_graph hg⟩
  have hx := (creation (b j)).mem_graph_snd_inj ((creation (b j)).mem_graph x) hg rfl
  have hp := creation_annihilation_pairing (b j) x ⟨u, annihilation_mem_root (b j) u⟩
  change ⟪creation (b j) x, u.val⟫_ℂ =
    ⟪occupationFockVector b m, annihilationOnRoot (b j) u⟫_ℂ at hp
  rw [hx, inner_smul_left, Complex.conj_ofReal] at hp
  rw [(occupationFockHilbertBasis b).repr_apply_apply, occupationFockHilbertBasis_apply]
  conv_rhs => rw [(occupationFockHilbertBasis b).repr_apply_apply, occupationFockHilbertBasis_apply]
  simpa only [Nat.cast_add, Nat.cast_one] using hp.symm

/-- Creation reads the predecessor coefficient and vanishes at occupation zero. -/
theorem occupation_creation_number_coefficient (b : HilbertBasis L ℂ OneParticleSpace)
    (j : L) (m : L →₀ ℕ) (u : NumberRoot) :
    (occupationFockHilbertBasis b).repr (creationOnRoot (b j) u) m =
      if m j = 0 then 0 else (Real.sqrt (m j : ℝ) : ℂ) *
        (occupationFockHilbertBasis b).repr u.val (m - Finsupp.single j 1) := by
  have hg := occupationFock_annihilation_graph b m j
  let x : (annihilation (b j)).domain :=
    ⟨occupationFockVector b m, (annihilation (b j)).mem_domain_of_mem_graph hg⟩
  have hx := (annihilation (b j)).mem_graph_snd_inj ((annihilation (b j)).mem_graph x) hg rfl
  have hp := congrArg (starRingEnd ℂ)
    (creation_annihilation_pairing (b j) ⟨u, creation_mem_root (b j) u⟩ x)
  rw [inner_conj_symm, inner_conj_symm, hx] at hp
  rw [(occupationFockHilbertBasis b).repr_apply_apply, occupationFockHilbertBasis_apply]
  by_cases hj : m j = 0
  · simp only [ite_eq_left hj, inner_zero_left] at hp ⊢
    exact hp
  · simp only [ite_eq_right hj] at hp ⊢
    rw [inner_smul_left, Complex.conj_ofReal] at hp
    conv_rhs => rw [(occupationFockHilbertBasis b).repr_apply_apply, occupationFockHilbertBasis_apply]
    exact hp

/-- The field coefficient is the sum of its two neighboring contributions. -/
theorem occupation_field_number_coefficient (b : HilbertBasis L ℂ OneParticleSpace)
    (j : L) (m : L →₀ ℕ) (u : NumberRoot) :
    (occupationFockHilbertBasis b).repr (field (b j) u) m =
      (Real.sqrt (m j + 1 : ℝ) : ℂ) *
        (occupationFockHilbertBasis b).repr u.val (m + Finsupp.single j 1) +
      (if m j = 0 then 0 else (Real.sqrt (m j : ℝ) : ℂ) *
        (occupationFockHilbertBasis b).repr u.val (m - Finsupp.single j 1)) := by
  rw [field_apply, add_comm, map_add]
  exact congrArg₂ (fun a b : ℂ => a + b) (occupation_annihilation_number_coefficient b j m u)
    (occupation_creation_number_coefficient b j m u)

end Fock

end
