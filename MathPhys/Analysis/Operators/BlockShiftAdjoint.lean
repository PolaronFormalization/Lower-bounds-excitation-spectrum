module

public import MathPhys.Analysis.Operators.BlockShift
public import MathPhys.Analysis.Operators.Adjoint

/-!
# Exact adjoints of maximal block shifts

The adjoint of a maximal raising shift is the maximal lowering shift
with adjoint blocks, and conversely. Testing against one-coordinate
vectors identifies every output coordinate of the adjoint, including
the vacuum coordinate. The identities concern the entire domains and
imply closedness of both operators.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace lp

variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)]
  [∀ n, InnerProductSpace ℂ (E n)]

theorem coordinateOperator_graph_iff (W : lp E 2 →ₗ[ℂ] (∀ n, E n)) (u v : lp E 2) :
    (u,v) ∈ (coordinateOperator W).graph ↔ ∀ n, v n = W u n := by
  constructor
  · intro h
    obtain ⟨w, hw, hv⟩ := (coordinateOperator W).mem_graph_iff.mp h
    change (w : lp E 2) = u at hw
    change coordinateOperator W w = v at hv
    rw [← hw, ← hv]
    exact fun _ => rfl
  · intro h
    have he : W u = v := (funext h).symm
    have hu : u ∈ (coordinateOperator W).domain := by
      change Memℓp (W u) 2
      rw [he]
      exact v.property
    apply (coordinateOperator W).mem_graph_iff.mpr
    refine ⟨⟨u,hu⟩,rfl,?_⟩
    exact lp.ext he

theorem raise_single_graph (C : ∀ n, E n →L[ℂ] E (n + 1)) (n : ℕ) (u : E n) :
    (lp.single 2 n u,lp.single 2 (n+1) (C n u)) ∈ (raise C).graph := by
  rw [raise,coordinateOperator_graph_iff]
  intro j
  cases j with
  | zero => simp [raiseAction]
  | succ j =>
    by_cases h : n = j
    · subst j
      simp [raiseAction]
    · change lp.single 2 (n+1) (C n u) (j+1) = C j (lp.single 2 n u j)
      rw [lp.single_apply_ne _ _ _ (Nat.succ_ne_succ_iff.mpr (Ne.symm h)),
        lp.single_apply_ne _ _ _ (Ne.symm h),map_zero]

theorem lower_single_graph (A : ∀ n, E (n + 1) →L[ℂ] E n) (n : ℕ) (u : E (n+1)) :
    (lp.single 2 (n+1) u,lp.single 2 n (A n u)) ∈ (lower A).graph := by
  rw [lower,coordinateOperator_graph_iff]
  intro j
  by_cases h : n = j
  · subst j
    simp [lowerAction]
  · change lp.single 2 n (A n u) j = A j (lp.single 2 (n+1) u (j+1))
    rw [lp.single_apply_ne _ _ _ (Ne.symm h),
      lp.single_apply_ne _ _ _ (Nat.succ_ne_succ_iff.mpr (Ne.symm h)),map_zero]

theorem lower_vacuum_graph (A : ∀ n, E (n + 1) →L[ℂ] E n) (u : E 0) :
    (lp.single 2 0 u,0) ∈ (lower A).graph := by
  rw [lower,coordinateOperator_graph_iff]
  intro n
  simp [lowerAction]

variable [∀ n, CompleteSpace (E n)]

/-- The maximal lowering shift is exactly the adjoint of the raising shift. -/
theorem raise_adjoint (C : ∀ n, E n →L[ℂ] E (n+1))
    (A : ∀ n, E (n+1) →L[ℂ] E n)
    (hCA : ∀ n (x : E n) (y : E (n+1)), ⟪C n x,y⟫_ℂ = ⟪x,A n y⟫_ℂ) :
    (raise C).adjoint = lower A := by
  apply le_antisymm
  · apply LinearPMap.le_of_le_graph
    intro p hp
    obtain ⟨v,hv⟩ := (raise C).adjoint.mem_graph_iff'.mp hp
    rw [← hv,lower,coordinateOperator_graph_iff]
    intro n
    change (raise C).adjoint v n = A n ((v : lp E 2) (n+1))
    apply ext_inner_left ℂ
    intro x
    obtain ⟨u,hu,ha⟩ := (raise C).mem_graph_iff.mp (raise_single_graph C n x)
    have h := (raise C).adjoint_pairing (raise_dense C) u v
    rw [hu,ha,lp.inner_single_left,lp.inner_single_left] at h
    exact h.symm.trans (hCA n x _)
  · exact LinearPMap.IsFormalAdjoint.le_adjoint (raise_dense C) (raise_lower_pairing C A hCA)

/-- The maximal raising shift is exactly the adjoint of the lowering shift. -/
theorem lower_adjoint (C : ∀ n, E n →L[ℂ] E (n+1))
    (A : ∀ n, E (n+1) →L[ℂ] E n)
    (hCA : ∀ n (x : E n) (y : E (n+1)), ⟪C n x,y⟫_ℂ = ⟪x,A n y⟫_ℂ) :
    (lower A).adjoint = raise C := by
  apply le_antisymm
  · apply LinearPMap.le_of_le_graph
    intro p hp
    obtain ⟨v,hv⟩ := (lower A).adjoint.mem_graph_iff'.mp hp
    rw [← hv,raise,coordinateOperator_graph_iff]
    intro n
    cases n with
    | zero =>
      change (lower A).adjoint v 0 = 0
      apply ext_inner_left ℂ
      intro x
      obtain ⟨u,hu,ha⟩ := (lower A).mem_graph_iff.mp (lower_vacuum_graph A x)
      have h := (lower A).adjoint_pairing (lower_dense A) u v
      rw [hu,ha,inner_zero_left,lp.inner_single_left] at h
      simpa only [inner_zero_right] using h.symm
    | succ n =>
      change (lower A).adjoint v (n+1) = C n ((v : lp E 2) n)
      apply ext_inner_left ℂ
      intro x
      obtain ⟨u,hu,ha⟩ := (lower A).mem_graph_iff.mp (lower_single_graph A n x)
      have h := (lower A).adjoint_pairing (lower_dense A) u v
      rw [hu,ha,lp.inner_single_left,lp.inner_single_left] at h
      have hc := congrArg (starRingEnd ℂ) (hCA n ((v : lp E 2) n) x)
      simp only [inner_conj_symm] at hc
      exact h.symm.trans hc.symm
  · exact LinearPMap.IsFormalAdjoint.le_adjoint (lower_dense A)
      (LinearPMap.IsFormalAdjoint.symm (raise_lower_pairing C A hCA))

end lp
