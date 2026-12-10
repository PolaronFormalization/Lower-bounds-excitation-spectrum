module

public import StrongCoupling.Fock.Occupation.NumberRoot
public import MathPhys.QFT.Fock.Adjoints
public import Mathlib.Data.Finsupp.Order

/-!
# Creation and annihilation on occupation vectors

Creation in mode j multiplies a normalized vector by √(mⱼ + 1) and
raises that occupation by one. Sectorwise adjointness gives the
annihilation formula, including unoccupied modes.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open MeasureTheory Set
open scoped InnerProductSpace BigOperators Classical
namespace Fock
variable {J : Type*}

lemma labelOccupation_cons {r : ℕ} (s : Fin r → J) (j : J) :
    labelOccupation (Fin.cons j s) = labelOccupation s + Finsupp.single j 1 := by
  simp only [labelOccupation_eq_list_counts,List.ofFn_succ,Fin.cons_zero,Fin.cons_succ]
  change (({j} : Multiset J)+(List.ofFn s : Multiset J)).toFinsupp =
    (List.ofFn s : Multiset J).toFinsupp+Finsupp.single j 1
  rw [Multiset.toFinsupp_add,Multiset.toFinsupp_singleton]
  exact add_comm _ _

def occupationSectorIncrement (r : ℕ) (m : OccupationSectorIndex J r) (j : J) :
    OccupationSectorIndex J (r+1) :=
  ⟨m.val+Finsupp.single j 1,by
    rw [← occupationSectorLabels_spec r m,← labelOccupation_cons]
    exact labelOccupation_particle_number _⟩

lemma occupationFactorialProduct_increment (m : J →₀ ℕ) (j : J) :
    (∏ i ∈ (m+Finsupp.single j 1).support, ((m+Finsupp.single j 1 : J →₀ ℕ) i).factorial) =
      (m j+1) * ∏ i ∈ m.support, (m i).factorial := by
  have hs : (m+Finsupp.single j 1).support = insert j m.support := by
    ext i
    by_cases hij : i = j
    · subst i
      simp [Finsupp.mem_support_iff]
    · simp [Finsupp.mem_support_iff,Finsupp.add_apply,hij]
  have hold : (m j).factorial * (∏ i ∈ m.support.erase j, (m i).factorial) =
      ∏ i ∈ m.support, (m i).factorial := by
    by_cases hj : j ∈ m.support
    · exact Finset.mul_prod_erase m.support (fun i : J => (m i).factorial) hj
    · simp [hj,Finsupp.notMem_support_iff.mp hj]
  have he : (∏ i ∈ (insert j m.support).erase j, ((m+Finsupp.single j 1 : J →₀ ℕ) i).factorial) =
      ∏ i ∈ m.support.erase j, (m i).factorial := by
    rw [Finset.erase_insert_eq_erase]
    apply Finset.prod_congr rfl
    intro i hi
    have hij : i ≠ j := (Finset.mem_erase.mp hi).1
    simp [Finsupp.add_apply,hij]
  rw [hs,← Finset.mul_prod_erase (insert j m.support)
    (fun i => ((m+Finsupp.single j 1 : J →₀ ℕ) i).factorial) (Finset.mem_insert_self _ _),he]
  simp only [Finsupp.add_apply,Finsupp.single_eq_same,Nat.factorial_succ]
  rw [mul_assoc,hold]

/-- The bosonic normalization changes by a square root upon creation. -/
lemma occupationSectorNormalization_increment (r : ℕ) (m : OccupationSectorIndex J r) (j : J) :
    Real.sqrt (r+1 : ℕ) * occupationSectorNormalization r m =
      Real.sqrt (m.val j+1 : ℕ) * occupationSectorNormalization (r+1) (occupationSectorIncrement r m j) := by
  apply (sq_eq_sq₀
    (mul_nonneg (Real.sqrt_nonneg _) (occupationSectorNormalization_pos r m).le)
    (mul_nonneg (Real.sqrt_nonneg _) (occupationSectorNormalization_pos _ _).le)).1
  rw [mul_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),Real.sq_sqrt (Nat.cast_nonneg _),
    occupationSectorNormalization_sq,occupationSectorNormalization_sq]
  change (r+1 : ℕ) * ((r.factorial : ℝ)/((∏ i ∈ m.val.support,(m.val i).factorial : ℕ) : ℝ)) = _
  rw [show (occupationSectorIncrement r m j).val = m.val+Finsupp.single j 1 from rfl,
    occupationFactorialProduct_increment,Nat.factorial_succ]
  norm_num only [Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  have hp : ((∏ i ∈ m.val.support,(m.val i).factorial : ℕ) : ℝ) ≠ 0 :=
    ne_of_gt (Nat.cast_pos.mpr (occupationFactorialProduct_pos _))
  have hj : ((m.val j : ℝ)+1) ≠ 0 := by positivity
  field_simp

/-- Symmetrizing the old slots before inserting a new factor leaves the
fully symmetrized product unchanged. The equality follows by counting the
new occupation after each permutation of the old slots. -/
private theorem symmetrizer_prepend_basis (b : HilbertBasis J ℂ OneParticleSpace) {r : ℕ}
    (s : Fin r → J) (j : J) :
    symmetrizer (r+1) (prepend (b j) r (symmetrizer r (tensor r (fun i => b (s i))))) =
      symmetrizer (r+1) (prepend (b j) r (tensor r (fun i => b (s i)))) := by
  have hcons (t : Fin r → J) :
      Fin.cons (b j) (fun i => b (t i)) =
        (fun i : Fin (r+1) => b ((Fin.cons j t : Fin (r+1) → J) i)) := by
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  have hperm (τ : Equiv.Perm (Fin r)) :
      symmetrizer (r+1) (prepend (b j) r (permutation r τ (tensor r (fun i => b (s i))))) =
        symmetrizer (r+1) (prepend (b j) r (tensor r (fun i => b (s i)))) := by
    rw [tensor_permutation, prepend_tensor, prepend_tensor, hcons (fun i => s (τ.symm i)), hcons s]
    apply symmetrizedTensor_eq_of_labelOccupation_eq
    rw [labelOccupation_cons, labelOccupation_cons]
    exact congrArg (fun m : J →₀ ℕ => m + Finsupp.single j 1) (labelOccupation_perm s τ.symm)
  rw [symmetrizer_apply r, map_smul, map_sum, map_smul, map_sum]
  simp_rw [hperm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    inv_mul_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero r : (r.factorial : ℂ) ≠ 0), one_smul]

/-- The action of creation on normalized symmetric kernels. -/
theorem occupationKernel_creation (b : HilbertBasis J ℂ OneParticleSpace) (r : ℕ)
    (m : OccupationSectorIndex J r) (j : J) :
    sectorEmbedding (r+1) (creationSector (b j) r (occupationSectorVector b r m)) =
      (Real.sqrt (m.val j+1 : ℕ) : ℂ) • occupationKernelVector b (r+1) (occupationSectorIncrement r m j) := by
  have he : sectorEmbedding r (occupationSectorVector b r m) = occupationKernelVector b r m :=
    occupationSectorVector_kernel b r m
  rw [creationSector_coe, he]
  conv_lhs => rw [occupationKernelVector, map_smul, map_smul, symmetrizer_prepend_basis, prepend_tensor]
  have hf : Fin.cons (b j) (fun i => b (occupationSectorLabels r m i)) =
      (fun i : Fin (r+1) => b ((Fin.cons j (occupationSectorLabels r m) : Fin (r+1) → J) i)) := by
    funext i
    refine Fin.cases ?_ (fun k => ?_) i <;> rfl
  rw [hf]
  have hs : labelOccupation (Fin.cons j (occupationSectorLabels r m)) =
      labelOccupation (occupationSectorLabels (r+1) (occupationSectorIncrement r m j)) := by
    rw [labelOccupation_cons,occupationSectorLabels_spec,occupationSectorLabels_spec]
    rfl
  rw [symmetrizedTensor_eq_of_labelOccupation_eq b _ _ hs,occupationKernelVector,
    smul_smul,smul_smul]
  congr 1
  have hc := congrArg (fun a : ℝ => (a : ℂ)) (occupationSectorNormalization_increment r m j)
  simpa only [Complex.ofReal_mul] using hc

/-- Sectorwise creation, including creation from the vacuum. -/
theorem occupationSector_creation (b : HilbertBasis J ℂ OneParticleSpace) (r : ℕ)
    (m : OccupationSectorIndex J r) (j : J) :
    creationSector (b j) r (occupationSectorVector b r m) =
      (Real.sqrt (m.val j+1 : ℕ) : ℂ) •
        occupationSectorVector b (r+1) (occupationSectorIncrement r m j) := by
  apply (sectorEmbedding (r+1)).injective
  rw [map_smul, occupationKernel_creation]
  exact congrArg (fun x : AmbientSector (r+1) => (Real.sqrt (m.val j+1 : ℕ) : ℂ) • x)
    (occupationSectorVector_kernel b _ (occupationSectorIncrement r m j)).symm

lemma occupationSectorIncrement_injective (r : ℕ) (j : J) :
    Function.Injective (fun m : OccupationSectorIndex J r => occupationSectorIncrement r m j) := by
  intro m p h
  apply Subtype.ext
  exact add_right_cancel (congrArg Subtype.val h)

/-- The adjoint annihilation coefficient on every occupied mode. -/
theorem occupationSector_annihilation_increment (b : HilbertBasis J ℂ OneParticleSpace) (r : ℕ)
    (m : OccupationSectorIndex J r) (j : J) :
    annihilationSector (b j) r
      (occupationSectorVector b (r+1) (occupationSectorIncrement r m j)) =
      (Real.sqrt (m.val j+1 : ℕ) : ℂ) • occupationSectorVector b r m := by
  apply sub_eq_zero.1
  apply occupationSectorVector_total b r
  intro q
  rw [inner_sub_right,← creationSector_pairing,occupationSector_creation,inner_smul_left,inner_smul_right]
  rw [(orthonormal_iff_ite.mp (occupationSectorVector_orthonormal b (r+1)))
      (occupationSectorIncrement r q j) (occupationSectorIncrement r m j),
    (orthonormal_iff_ite.mp (occupationSectorVector_orthonormal b r)) q m]
  have he : occupationSectorIncrement r q j = occupationSectorIncrement r m j ↔ q = m :=
    (occupationSectorIncrement_injective r j).eq_iff
  by_cases hq : q = m <;> simp [he,hq]

/-- A zero occupation gives exactly zero annihilation. -/
theorem occupationSector_annihilation_unoccupied (b : HilbertBasis J ℂ OneParticleSpace) (r : ℕ)
    (m : OccupationSectorIndex J (r+1)) (j : J) (hj : m.val j = 0) :
    annihilationSector (b j) r (occupationSectorVector b (r+1) m) = 0 := by
  apply occupationSectorVector_total b r
  intro q
  rw [← creationSector_pairing,occupationSector_creation,inner_smul_left]
  have hne : occupationSectorIncrement r q j ≠ m := by
    intro h
    have hc := congrArg (fun p : OccupationSectorIndex J (r+1) => p.val j) h
    simp only [occupationSectorIncrement,Finsupp.add_apply,Finsupp.single_eq_same] at hc
    rw [hj] at hc
    omega
  rw [(orthonormal_iff_ite.mp (occupationSectorVector_orthonormal b (r+1)))
    (occupationSectorIncrement r q j) m,ite_eq_right hne,mul_zero]

/-- Exact creation action in the maximal graph. -/
theorem occupationFock_creation_graph (b : HilbertBasis J ℂ OneParticleSpace) (m : J →₀ ℕ) (j : J) :
    (occupationFockVector b m,
      (Real.sqrt (m j+1 : ℕ) : ℂ) • occupationFockVector b (m+Finsupp.single j 1)) ∈
        (creation (b j)).graph := by
  let r := m.sum (fun _ k => k)
  let p : OccupationSectorIndex J r := ⟨m,rfl⟩
  have h := lp.raise_single_graph (creationSector (b j)) r
    (occupationSectorVector b r p)
  rw [occupationSector_creation,lp.single_smul,
    ← occupationFockVector_at_sector b r p,
    ← occupationFockVector_at_sector b (r+1) (occupationSectorIncrement r p j)] at h
  exact h

/-- Annihilating a particle in an occupied mode. -/
theorem occupationFock_annihilation_increment_graph (b : HilbertBasis J ℂ OneParticleSpace)
    (m : J →₀ ℕ) (j : J) :
    (occupationFockVector b (m+Finsupp.single j 1),
      (Real.sqrt (m j+1 : ℕ) : ℂ) • occupationFockVector b m) ∈
        (annihilation (b j)).graph := by
  let r := m.sum (fun _ k => k)
  let p : OccupationSectorIndex J r := ⟨m,rfl⟩
  have h := lp.lower_single_graph (annihilationSector (b j)) r
    (occupationSectorVector b (r+1) (occupationSectorIncrement r p j))
  rw [occupationSector_annihilation_increment,lp.single_smul,
    ← occupationFockVector_at_sector b r p,
    ← occupationFockVector_at_sector b (r+1) (occupationSectorIncrement r p j)] at h
  exact h

/-- Finite occupation sums are in the domain of creation. -/
lemma occupationSpan_le_creation_domain (b : HilbertBasis J ℂ OneParticleSpace) (j : J) :
    Submodule.span ℂ (Set.range (occupationFockVector b)) ≤ (creation (b j)).domain := by
  apply Submodule.span_le.2
  rintro _ ⟨m,rfl⟩
  exact (creation (b j)).mem_domain_of_mem_graph (occupationFock_creation_graph b m j)

/-- Zero occupation, including the scalar vacuum, lies in the annihilation
kernel of the maximal operator. -/
theorem occupationFock_annihilation_unoccupied_graph (b : HilbertBasis J ℂ OneParticleSpace)
    (m : J →₀ ℕ) (j : J) (hj : m j = 0) :
    (occupationFockVector b m,0) ∈ (annihilation (b j)).graph := by
  by_cases hr : m.sum (fun _ k => k) = 0
  · let p : OccupationSectorIndex J 0 := ⟨m,hr⟩
    have h := lp.lower_vacuum_graph (annihilationSector (b j))
      (occupationSectorVector b 0 p)
    rw [← occupationFockVector_at_sector b 0 p] at h
    exact h
  · obtain ⟨r,hr⟩ := Nat.exists_eq_succ_of_ne_zero hr
    let p : OccupationSectorIndex J (r+1) := ⟨m,hr⟩
    have h := lp.lower_single_graph (annihilationSector (b j)) r
      (occupationSectorVector b (r+1) p)
    rw [occupationSector_annihilation_unoccupied b r p j hj,lp.single_zero,
      ← occupationFockVector_at_sector b (r+1) p] at h
    exact h

/-- Annihilation on arbitrary occupations, with zero for an unoccupied mode. -/
theorem occupationFock_annihilation_graph (b : HilbertBasis J ℂ OneParticleSpace)
    (m : J →₀ ℕ) (j : J) :
    (occupationFockVector b m,
      if m j = 0 then 0 else (Real.sqrt (m j : ℝ) : ℂ) • occupationFockVector b (m-Finsupp.single j 1)) ∈
        (annihilation (b j)).graph := by
  by_cases hj : m j = 0
  · rw [ite_eq_left hj]
    exact occupationFock_annihilation_unoccupied_graph b m j hj
  · rw [ite_eq_right hj]
    have hle : (Finsupp.single j 1 : J →₀ ℕ) ≤ m := by
      change ∀ i, (Finsupp.single j 1 : J →₀ ℕ) i ≤ m i
      intro i
      by_cases hij : i = j
      · subst i
        simpa using Nat.one_le_iff_ne_zero.2 hj
      · simp [hij]
    have hadd : (m-Finsupp.single j 1)+Finsupp.single j 1 = m := tsub_add_cancel_of_le hle
    have h := occupationFock_annihilation_increment_graph b (m-Finsupp.single j 1) j
    have hc := congrArg (fun p : J →₀ ℕ => p j) hadd
    simp only [Finsupp.add_apply,Finsupp.single_eq_same] at hc
    rw [hadd,hc] at h
    exact h

lemma occupationSpan_le_annihilation_domain (b : HilbertBasis J ℂ OneParticleSpace) (j : J) :
    Submodule.span ℂ (Set.range (occupationFockVector b)) ≤ (annihilation (b j)).domain := by
  apply Submodule.span_le.2
  rintro _ ⟨m,rfl⟩
  exact (annihilation (b j)).mem_domain_of_mem_graph (occupationFock_annihilation_graph b m j)

/-- The number operator acts by the total occupation. -/
theorem occupationFock_number_graph (b : HilbertBasis J ℂ OneParticleSpace) (m : J →₀ ℕ) :
    (occupationFockVector b m,((m.sum (fun _ k => k) : ℕ) : ℂ) • occupationFockVector b m) ∈
      number.graph := by
  let r := m.sum (fun _ k => k)
  let p : OccupationSectorIndex J r := ⟨m,rfl⟩
  have h := (lp.diagonal Sector (fun n => (n : ℝ))).mem_graph
    ⟨lp.single 2 r (occupationSectorVector b r p),lp.single_mem_diagonal_domain Sector _ _ _⟩
  rw [lp.diagonal_single,lp.single_smul] at h
  change (lp.single 2 r (occupationSectorVector b r p),
    ((r : ℝ) : ℂ) • lp.single 2 r (occupationSectorVector b r p)) ∈
      (lp.diagonal Sector (fun n => (n : ℝ))).graph at h
  rw [← occupationFockVector_at_sector b r p] at h
  simpa only [number,p,r,Complex.ofReal_natCast] using h

end Fock

end
