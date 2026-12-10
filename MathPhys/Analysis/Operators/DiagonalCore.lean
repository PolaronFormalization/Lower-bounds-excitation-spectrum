module

public import MathPhys.Analysis.Operators.Diagonal
public import MathPhys.Analysis.Operators.Adjoint

/-!
# Self-adjointness and cores of diagonal operators

Real diagonal multiplication on a Hilbert sum is self-adjoint on its
maximal domain. Finite-coordinate truncation approximates both a vector
and its image, so finitely supported vectors determine the full graph.
The argument applies to arbitrary sequences of complex Hilbert spaces.
-/

@[expose] public section

noncomputable section

open scoped Topology InnerProductSpace
open Filter

namespace lp

variable (E : ℕ → Type*) [∀ n, NormedAddCommGroup (E n)]
  [∀ n, InnerProductSpace ℂ (E n)]

/-- The diagonal graph is characterized coordinate by coordinate. -/
theorem diagonal_graph_iff (a : ℕ → ℝ) (p : lp E 2 × lp E 2) :
    p ∈ (diagonal E a).graph ↔ ∀ n, p.2 n = (a n : ℂ) • p.1 n := by
  constructor
  · intro h
    obtain ⟨u, hu, hv⟩ := (diagonal E a).mem_graph_iff.mp h
    intro n
    rw [← hv, diagonal_apply, hu]
  · intro h
    have hm : p.1 ∈ (diagonal E a).domain := by
      change Memℓp (fun n => (a n : ℂ) • p.1 n) 2
      convert lp.memℓp p.2 using 1
      exact funext (fun n => (h n).symm)
    exact (diagonal E a).mem_graph_iff.mpr
      ⟨⟨p.1, hm⟩, rfl, by apply lp.ext; funext n; exact (h n).symm⟩

/-- The maximal diagonal operator has a closed graph. -/
theorem diagonal_isClosed (a : ℕ → ℝ) : (diagonal E a).IsClosed := by
  change IsClosed ((diagonal E a).graph : Set (lp E 2 × lp E 2))
  have he : ((diagonal E a).graph : Set (lp E 2 × lp E 2)) =
      ⋂ n, {p | p.2 n = (a n : ℂ) • p.1 n} := by
    ext p
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    exact diagonal_graph_iff E a p
  rw [he]
  apply isClosed_iInter
  intro n
  exact isClosed_eq ((lp.evalCLM ℂ E 2 n).continuous.comp continuous_snd)
    (((lp.evalCLM ℂ E 2 n).continuous.comp continuous_fst).const_smul (a n : ℂ))

/-- Real diagonals satisfy the symmetric pairing identity on their domains. -/
theorem diagonal_symmetric (a : ℕ → ℝ) :
    (diagonal E a).IsFormalAdjoint (diagonal E a) := by
  intro u v
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  apply tsum_congr
  intro n
  rw [diagonal_apply, diagonal_apply, inner_smul_left, inner_smul_right]
  simp only [Complex.conj_ofReal]

theorem diagonal_truncation (a : ℕ → ℝ) (m : ℕ) (u : (diagonal E a).domain) :
    diagonal E a ⟨truncation E m u, truncation_mem_diagonal_domain E a m u⟩ =
      truncation E m (diagonal E a u) := by
  apply lp.ext
  funext n
  rw [diagonal_apply, truncation_apply, truncation_apply, diagonal_apply]
  split_ifs <;> simp only [smul_zero]

/-- Truncations converge in both the ambient and diagonal-image coordinates. -/
theorem diagonal_truncation_graph_tendsto (a : ℕ → ℝ) (u : (diagonal E a).domain) :
    Tendsto (fun m => (truncation E m u,
      diagonal E a ⟨truncation E m u, truncation_mem_diagonal_domain E a m u⟩)) atTop
      (𝓝 ((u : lp E 2), diagonal E a u)) := by
  simp only [diagonal_truncation]
  exact (truncation_tendsto E (u : lp E 2)).prodMk_nhds
    (truncation_tendsto E (diagonal E a u))

/-- The graph on finite-coordinate vectors is dense in the full diagonal graph. -/
theorem diagonal_graph_closure (a : ℕ → ℝ) :
    closure (((diagonal E a).domRestrict (finiteSupport E)).graph : Set (lp E 2 × lp E 2)) =
      ((diagonal E a).graph : Set (lp E 2 × lp E 2)) := by
  apply le_antisymm
  · exact closure_minimal (LinearPMap.le_graph_of_le LinearPMap.domRestrict_le)
      (diagonal_isClosed E a)
  · intro p hp
    obtain ⟨u, hu⟩ := (diagonal E a).mem_graph_iff'.mp hp
    rw [← hu]
    apply mem_closure_of_tendsto (diagonal_truncation_graph_tendsto E a u)
    apply Eventually.of_forall
    intro m
    exact ((diagonal E a).domRestrict (finiteSupport E)).mem_graph_iff.mpr
      ⟨⟨truncation E m u,
        ⟨truncation_mem_finiteSupport E m u, truncation_mem_diagonal_domain E a m u⟩⟩,
        rfl, rfl⟩

variable [∀ n, CompleteSpace (E n)]

/-- Testing against single-coordinate vectors determines the adjoint action. -/
theorem diagonal_adjoint_apply (a : ℕ → ℝ)
    (v : (diagonal E a).adjoint.domain) (n : ℕ) :
    (diagonal E a).adjoint v n = (a n : ℂ) • (v : lp E 2) n := by
  apply ext_inner_left ℂ
  intro x
  have h := LinearPMap.adjoint_pairing (diagonal E a) (diagonal_dense E a)
    ⟨lp.single 2 n x, single_mem_diagonal_domain E a n x⟩ v
  rw [diagonal_single, lp.inner_single_left, lp.inner_single_left,
    inner_smul_left, Complex.conj_ofReal] at h
  rw [inner_smul_right]
  exact h.symm

/-- Maximal real diagonal operators on Hilbert sums are self-adjoint. -/
theorem diagonal_isSelfAdjoint (a : ℕ → ℝ) : IsSelfAdjoint (diagonal E a) := by
  have hd := diagonal_dense E a
  apply LinearPMap.isSelfAdjoint_def.mpr
  refine le_antisymm ?_ (LinearPMap.IsFormalAdjoint.le_adjoint hd (diagonal_symmetric E a))
  refine ⟨?_, ?_⟩
  · intro v hv
    change Memℓp (fun n => (a n : ℂ) • v n) 2
    convert lp.memℓp ((diagonal E a).adjoint ⟨v, hv⟩) using 1
    exact funext (fun n => (diagonal_adjoint_apply E a ⟨v, hv⟩ n).symm)
  · intro v w hvw
    apply lp.ext
    funext n
    rw [diagonal_apply, diagonal_adjoint_apply, hvw]

end lp
