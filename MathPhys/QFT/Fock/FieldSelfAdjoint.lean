module

public import MathPhys.QFT.Fock.FieldCutoff
public import MathPhys.Analysis.Operators.SymmetricClosure
public import Mathlib.Analysis.PSeries

/-!
# Essential self-adjointness of the ordinary field

The actual initial field on `D(N^(1/2))` is essentially self-adjoint.
For a nonreal eigenvector of its full adjoint, the cutoff boundary
estimate would bound the divergent harmonic series by a summable
sequence of adjacent sector masses. Thus every deficiency vector is
zero. The symmetric-closure range criterion proves self-adjointness of
the genuine graph closure, without postulating a field generator.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace ENNReal

namespace Fock

/-- The full adjoint has no nonzero eigenvector with nonreal eigenvalue. -/
theorem field_adjoint_eigenvector_zero (f : OneParticleSpace) (z : ℂ) (hz : z.im ≠ 0)
    (u : (field f).adjoint.domain) (hu : (field f).adjoint u = z • (u : Space)) :
    (u : Space) = 0 := by
  apply lp.ext
  funext n
  change (u : Space) n = 0
  by_contra hn
  let c : ℝ := |z.im| * ‖(u : Space) n‖ ^ 2
  have hc : 0 < c := mul_pos (abs_pos.mpr hz) (sq_pos_of_pos (norm_pos_iff.mpr hn))
  have hb (m : ℕ) : c ≤ ‖f‖ * ((m+n : ℕ)+1 : ℝ) *
      (‖(u : Space) (m+n)‖ ^ 2 + ‖(u : Space) (m+n+1)‖ ^ 2) := by
    have hp := lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (cutoff (m+n) (u : Space)) n
    rw [cutoff_apply,ite_eq_left (by omega)] at hp
    have hs := pow_le_pow_left₀ (norm_nonneg _) hp 2
    exact (mul_le_mul_of_nonneg_left hs (abs_nonneg _)).trans
      (FieldClosure.adjoint_cutoff_bound f z u hu (m+n))
  have hmass : Summable (fun m => ‖(u : Space) m‖ ^ 2) :=
    (lp.memℓp_two_iff_sq _).mp (u : Space).property
  have hs : Summable (fun m => ‖(u : Space) (m+n)‖ ^ 2 + ‖(u : Space) (m+n+1)‖ ^ 2) := by
    refine (((summable_nat_add_iff n).mpr hmass).add
      ((summable_nat_add_iff (n+1)).mpr hmass)).congr ?_
    intro m
    rw [Nat.add_assoc]
  have hh : Summable (fun m : ℕ => 1 / ((m+n : ℕ)+1 : ℝ)) := by
    apply Summable.of_nonneg_of_le (fun _ => by positivity) _ (hs.mul_left (‖f‖ / c))
    intro m
    have ht : (0 : ℝ) < ((m+n : ℕ)+1 : ℝ) := by positivity
    rw [div_mul_eq_mul_div]
    apply (div_le_div_iff₀ ht hc).mpr
    nlinarith [hb m]
  have hh' : Summable (fun m : ℕ => 1 / (m : ℝ)) := by
    apply (summable_nat_add_iff (n+1)).mp
    exact hh.congr (fun m => by simp only [Nat.cast_add,Nat.cast_one,add_assoc])
  exact Real.not_summable_one_div_natCast hh'

/-- The actual initial field is closable on its stated number-root domain. -/
theorem field_isClosable (f : OneParticleSpace) : (field f).IsClosable :=
  (field f).symmetric_isClosable (field_dense f) (field_symmetric f)

/-- The ordinary self-adjoint field, defined as the genuine closure of the initial field. -/
def fieldClosure (f : OneParticleSpace) : Space →ₗ.[ℂ] Space := (field f).closure

theorem fieldClosure_isSelfAdjoint (f : OneParticleSpace) : IsSelfAdjoint (fieldClosure f) :=
  (field f).closure_isSelfAdjoint_of_adjoint_eigenvectors (field_dense f) (field_symmetric f)
    (field_adjoint_eigenvector_zero f)

theorem fieldClosure_isClosed (f : OneParticleSpace) : (fieldClosure f).IsClosed :=
  (fieldClosure_isSelfAdjoint f).isClosed

theorem field_le_closure (f : OneParticleSpace) : field f ≤ fieldClosure f :=
  (field f).le_closure

/-- The entire closed graph is the topological closure of the original graph. -/
theorem fieldClosure_graph (f : OneParticleSpace) :
    (field f).graph.topologicalClosure = (fieldClosure f).graph :=
  (field_isClosable f).graph_closure_eq_closure_graph

/-- The maximal adjoint of the initial field is exactly its self-adjoint closure. -/
theorem field_adjoint_eq_closure (f : OneParticleSpace) :
    (field f).adjoint = fieldClosure f := by
  rw [← (field f).adjoint_closure_eq (field_dense f) (field_isClosable f)]
  exact fieldClosure_isSelfAdjoint f

/-- The entire closed-field graph is characterized by the initial-domain pairing. -/
theorem fieldClosure_graph_iff (f : OneParticleSpace) (u v : Space) :
    (u,v) ∈ (fieldClosure f).graph ↔
      ∀ w : NumberRoot, ⟪field f w,u⟫_ℂ = ⟪(w : Space),v⟫_ℂ := by
  rw [← field_adjoint_eq_closure]
  exact (field f).adjoint_graph_iff (field_dense f) (u,v)

/-- The maximal closed-field domain consists precisely of vectors with a pairing representative. -/
theorem fieldClosure_domain_iff (f : OneParticleSpace) (u : Space) :
    u ∈ (fieldClosure f).domain ↔
      ∃ v : Space, ∀ w : NumberRoot, ⟪field f w,u⟫_ℂ = ⟪(w : Space),v⟫_ℂ := by
  constructor
  · intro hu
    exact ⟨fieldClosure f ⟨u,hu⟩,(fieldClosure_graph_iff f u _).mp
      ((fieldClosure f).mem_graph ⟨u,hu⟩)⟩
  · rintro ⟨v,hv⟩
    obtain ⟨w,hw,_⟩ := (fieldClosure f).mem_graph_iff.mp
      ((fieldClosure_graph_iff f u v).mpr hv)
    change (w : Space) = u at hw
    rw [← hw]
    exact w.property

/-- The initial field is essentially self-adjoint. -/
theorem field_essentiallySelfAdjoint (f : OneParticleSpace) : IsSelfAdjoint (field f).closure :=
  fieldClosure_isSelfAdjoint f

end Fock
