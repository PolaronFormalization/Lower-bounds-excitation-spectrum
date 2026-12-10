module

public import StrongCoupling.Fock.Occupation.ProductBasis
public import Mathlib.GroupTheory.Perm.DomMulAct
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.Data.Fintype.Fin

/-!
# Multiplicity of a bosonic occupation

Two ordered labels yield the same occupation precisely when they differ
by a permutation. The stabilizer size determines the norm of their
symmetrized product.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open MeasureTheory Set
open scoped InnerProductSpace BigOperators Classical
namespace Fock
variable {J : Type*}

/-- Occupation counts of the labels of a finite product tensor. -/
def labelOccupation {r : ℕ} (s : Fin r → J) : J →₀ ℕ := by
  classical
  exact
    { support := Finset.univ.image s
      toFun := fun j => Fintype.card {i : Fin r // s i = j}
      mem_support_toFun := by
        intro j
        simp only [Finset.mem_image,Finset.mem_univ,true_and,
          ← Nat.pos_iff_ne_zero,Fintype.card_pos_iff,nonempty_subtype] }

lemma labelOccupation_apply {r : ℕ} (s : Fin r → J) (j : J) :
    labelOccupation s j = Nat.card {i : Fin r // s i = j} := by
  classical
  change Fintype.card {i : Fin r // s i = j} = Nat.card {i : Fin r // s i = j}
  exact (Nat.card_eq_fintype_card).symm

lemma labelOccupation_support {r : ℕ} (s : Fin r → J) :
    (labelOccupation s).support = Finset.univ.image s := by
  classical
  rfl

/-- The stabilizer permutes the slots of each occupied mode independently. -/
theorem labelOccupation_stabilizer_card {r : ℕ} (s : Fin r → J) :
    Nat.card {τ : Equiv.Perm (Fin r) // s ∘ τ = s} =
      ∏ j ∈ (labelOccupation s).support, (labelOccupation s j).factorial := by
  classical
  simpa only [Nat.card_eq_fintype_card,labelOccupation_support,labelOccupation,Finsupp.coe_mk] using
    DomMulAct.stabilizer_card' s

lemma labelOccupation_particle_number {r : ℕ} (s : Fin r → J) :
    (labelOccupation s).sum (fun _ k => k) = r := by
  classical
  change (∑ j ∈ Finset.univ.image s, Fintype.card {i : Fin r // s i = j}) = r
  simp_rw [Fintype.card_subtype]
  simpa using Finset.sum_card_fiberwise_eq_card_filter
    (Finset.univ : Finset (Fin r)) (Finset.univ.image s) s

private lemma inverse_label_fixed_iff {r : ℕ} (s : Fin r → J) (τ : Equiv.Perm (Fin r)) :
    s = (fun i => s (τ.symm i)) ↔ s ∘ τ = s := by
  constructor
  · intro h
    funext i
    have hh := congrFun h (τ i)
    simpa only [Function.comp_apply,Equiv.symm_apply_apply] using hh
  · intro h
    funext i
    have hh := congrFun h (τ.symm i)
    simpa only [Function.comp_apply,Equiv.apply_symm_apply] using hh

/-- Exact diagonal matrix coefficient of the normalized permutation average. -/
theorem tensor_symmetrizer_inner (b : HilbertBasis J ℂ OneParticleSpace) {r : ℕ} (s : Fin r → J) :
    ⟪tensor r (fun i => b (s i)),symmetrizer r (tensor r (fun i => b (s i)))⟫_ℂ =
      ((∏ j ∈ (labelOccupation s).support, (labelOccupation s j).factorial : ℕ) : ℂ) / (r.factorial : ℂ) := by
  classical
  have hi (τ : Equiv.Perm (Fin r)) :
      ⟪tensor r (fun i => b (s i)),permutation r τ (tensor r (fun i => b (s i)))⟫_ℂ =
        if s ∘ τ = s then 1 else 0 := by
    rw [tensor_permutation]
    have h := (orthonormal_iff_ite.mp (tensor_basis_orthonormal b r)) s (fun i => s (τ.symm i))
    simpa only [inverse_label_fixed_iff] using h
  rw [symmetrizer_apply,inner_smul_right,inner_sum]
  simp_rw [hi]
  have hc : (∑ τ : Equiv.Perm (Fin r), if s ∘ τ = s then (1 : ℂ) else 0) =
      (Nat.card {τ : Equiv.Perm (Fin r) // s ∘ τ = s} : ℂ) := by
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
    simp
  rw [hc,labelOccupation_stabilizer_card]
  ring

/-- The product of factorials is positive, including for the empty occupation. -/
lemma occupationFactorialProduct_pos (m : J →₀ ℕ) :
    0 < ∏ j ∈ m.support, (m j).factorial := by
  exact Finset.prod_pos (fun _ _ => Nat.factorial_pos _)

/-- Squared norm of the projected product before normalization. -/
theorem tensor_symmetrizer_norm_sq (b : HilbertBasis J ℂ OneParticleSpace) {r : ℕ} (s : Fin r → J) :
    ‖symmetrizer r (tensor r (fun i => b (s i)))‖^2 =
      ((∏ j ∈ (labelOccupation s).support, (labelOccupation s j).factorial : ℕ) : ℝ) / (r.factorial : ℝ) := by
  let x := tensor r (fun i => b (s i))
  have h : ⟪symmetrizer r x,symmetrizer r x⟫_ℂ = ⟪x,symmetrizer r x⟫_ℂ := by
    rw [symmetrizer_pairing]
    have he : symmetrizer r (symmetrizer r x) = symmetrizer r x :=
      congrArg (fun A : AmbientSector r →L[ℂ] AmbientSector r => A x) (symmetrizer_idempotent r)
    rw [he]
  have hr := congrArg Complex.re h
  rw [tensor_symmetrizer_inner b s] at hr
  change ‖symmetrizer r x‖^2 = _
  have hrat : (((∏ j ∈ (labelOccupation s).support, (labelOccupation s j).factorial : ℕ) : ℂ) /
      (r.factorial : ℂ)).re =
      ((∏ j ∈ (labelOccupation s).support, (labelOccupation s j).factorial : ℕ) : ℝ) / (r.factorial : ℝ) := by
    rw [← Complex.ofReal_natCast,← Complex.ofReal_natCast,← Complex.ofReal_div,Complex.ofReal_re]
  rw [hrat] at hr
  change RCLike.re ⟪symmetrizer r x,symmetrizer r x⟫_ℂ = _ at hr
  rw [← norm_sq_eq_re_inner] at hr
  exact hr

lemma labelOccupation_eq_list_counts {r : ℕ} (s : Fin r → J) :
    labelOccupation s = ((List.ofFn s : List J) : Multiset J).toFinsupp := by
  ext j
  rw [labelOccupation_apply,Nat.card_eq_fintype_card,Multiset.toFinsupp_apply,Multiset.coe_count]
  simp only [List.count_ofFn,Fintype.card_subtype]

/-- Every finite occupation admits labels of exactly its particle number. -/
theorem exists_labels_for_occupation (m : J →₀ ℕ) :
    ∃ s : Fin (m.sum (fun _ k => k)) → J, labelOccupation s = m := by
  have hex : ∃ r : ℕ, ∃ s : Fin r → J, labelOccupation s = m := by
    let l := m.toMultiset.toList
    refine ⟨l.length,l.get,?_⟩
    rw [labelOccupation_eq_list_counts,List.ofFn_get]
    change (m.toMultiset.toList : Multiset J).toFinsupp = m
    rw [Multiset.coe_toList,Finsupp.toMultiset_toFinsupp]
  obtain ⟨r,s,hs⟩ := hex
  have hr : r = m.sum (fun _ k => k) := by
    rw [← hs,labelOccupation_particle_number]
  subst r
  exact ⟨s,hs⟩

lemma labelOccupation_perm {r : ℕ} (s : Fin r → J) (τ : Equiv.Perm (Fin r)) :
    labelOccupation (s ∘ τ) = labelOccupation s := by
  ext j
  rw [labelOccupation_apply,labelOccupation_apply]
  apply Nat.card_congr
  exact
    { toFun := fun i => ⟨τ i.val,i.property⟩
      invFun := fun i => ⟨τ.symm i.val,by simpa only [Function.comp_apply,Equiv.apply_symm_apply] using i.property⟩
      left_inv := fun i => by ext; simp
      right_inv := fun i => by ext; simp }

/-- Equal occupation counts are precisely a relabelling of the tensor slots. -/
theorem exists_permutation_of_labelOccupation_eq {r : ℕ} (s t : Fin r → J)
    (h : labelOccupation s = labelOccupation t) :
    ∃ τ : Equiv.Perm (Fin r), s ∘ τ = t := by
  have hc (j : J) : Fintype.card {i : Fin r // t i = j} = Fintype.card {i : Fin r // s i = j} := by
    have hh := congrArg (fun m : J →₀ ℕ => m j) h
    rw [labelOccupation_apply,labelOccupation_apply,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at hh
    exact hh.symm
  let e (j : J) : {i : Fin r // t i = j} ≃ {i : Fin r // s i = j} := Fintype.equivOfCardEq (hc j)
  let τ : Equiv.Perm (Fin r) :=
    (Equiv.sigmaFiberEquiv t).symm.trans ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv s))
  refine ⟨τ,?_⟩
  funext i
  exact (e (t i) ⟨i,rfl⟩).property

end Fock

end
