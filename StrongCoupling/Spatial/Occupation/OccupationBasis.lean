import Mathlib.GroupTheory.Perm.DomMulAct
import StrongCoupling.Spatial.Fock.CreationSymmetrization
import StrongCoupling.Spatial.Fock.ProductTensors

/-!
# Occupation Basis
-/

section

/-! Product Hilbert bases in the original finite L² sectors. The proof reuses
concrete raw tensor inner products and density, without an abstract tensor API. -/
noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace
namespace Spatial.Bosons
variable {J : Type*}

lemma rawTensor_basis_orthonormal (b : HilbertBasis J ℂ OneBoson) (n : ℕ) :
    Orthonormal ℂ (fun s : Fin n → J => rawTensor n (fun i => b (s i))) := by
  classical
  rw [orthonormal_iff_ite]
  intro s t
  rw [rawTensor_inner]
  simp_rw [(orthonormal_iff_ite.mp b.orthonormal)]
  by_cases h : s = t
  · subst t
    simp
  · rw [ite_eq_right h]
    obtain ⟨i,hi⟩ : ∃ i, s i ≠ t i := by
      by_contra hn
      push Not at hn
      exact h (funext hn)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- Closed subspaces containing the basis products contain all tensors. -/
lemma rawTensor_basis_dense_criterion (b : HilbertBasis J ℂ OneBoson) (n : ℕ)
    (V : Submodule ℂ (AmbientSector n)) (hV : IsClosed (V : Set (AmbientSector n)))
    (hb : ∀ s : Fin n → J, rawTensor n (fun i => b (s i)) ∈ V) : V = ⊤ := by
  classical
  apply rawTensor_dense_criterion n V hV
  have hfactor (s : Finset (Fin n)) :
      ∀ f : Fin n → OneBoson, (∀ i, i ∉ s → ∃ j, f i = b j) → rawTensor n f ∈ V := by
    induction s using Finset.induction with
    | empty =>
      intro f hf
      choose j hj using (fun i => hf i (Finset.notMem_empty i))
      have he : f = fun i => b (j i) := funext hj
      rw [he]
      exact hb j
    | @insert i s hi ih =>
      intro f hf
      let L := (rawTensorContinuous n).toContinuousLinearMap f i
      let W := V.comap L.toLinearMap
      have hW : IsClosed (W : Set OneBoson) := hV.preimage L.continuous
      have hbj (j : J) : b j ∈ W := by
        change rawTensor n (Function.update f i (b j)) ∈ V
        apply ih
        intro k hk
        by_cases hki : k = i
        · subst k
          exact ⟨j,by simp⟩
        · rw [Function.update_of_ne hki]
          exact hf k (by simp [hki,hk])
      have hspan : Submodule.span ℂ (Set.range b) ≤ W := by
        apply Submodule.span_le.2
        rintro _ ⟨j,rfl⟩
        exact hbj j
      have hclosure := (Submodule.span ℂ (Set.range b)).topologicalClosure_minimal hspan hW
      rw [b.dense_span] at hclosure
      have hmem : f i ∈ W := hclosure Submodule.mem_top
      change rawTensor n (Function.update f i (f i)) ∈ V at hmem
      simpa only [Function.update_eq_self] using hmem
  intro f
  exact hfactor Finset.univ f (by simp)

/-- The product-basis realization stays in the existing AmbientSector n. -/
def rawTensorHilbertBasis (b : HilbertBasis J ℂ OneBoson) (n : ℕ) :
    HilbertBasis (Fin n → J) ℂ (AmbientSector n) :=
  HilbertBasis.mk (rawTensor_basis_orthonormal b n) (by
    have htop : (Submodule.span ℂ (Set.range (fun s : Fin n → J => rawTensor n (fun i => b (s i))))).topologicalClosure = ⊤ := by
      apply rawTensor_basis_dense_criterion b n _ (Submodule.isClosed_topologicalClosure _)
      intro s
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range_self s))
    rw [htop])

lemma rawTensorHilbertBasis_apply (b : HilbertBasis J ℂ OneBoson) (n : ℕ) (s : Fin n → J) :
    rawTensorHilbertBasis b n s = rawTensor n (fun i => b (s i)) :=
  congrFun (HilbertBasis.coe_mk _ _) s

end Spatial.Bosons

end
end

section

/-! Finite labels, exact occupation multiplicities, and permutation action on
original L² product tensors. Stabilizer counting is reused from mathlib. -/
noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace BigOperators Classical
namespace Spatial.Bosons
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

/-- The source's matching-permutation factor ∏_j m_j!, without a new
finite-group counting proof. -/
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

/-- Coordinate pullback permutes tensor factors in the inverse direction. -/
theorem permutationL2_rawTensor (r : ℕ) (τ : Equiv.Perm (Fin r)) (f : Fin r → OneBoson) :
    permutationL2 r τ (rawTensor r f) = rawTensor r (fun i => f (τ.symm i)) := by
  apply Lp.ext
  have hleft := permutationL2_ae r τ (rawTensor r f)
  have hraw := (coordinatePermutation_preserving r τ).quasiMeasurePreserving.ae
    (rawTensor_ae r f)
  filter_upwards [hleft,hraw,rawTensor_ae r (fun i => f (τ.symm i))] with k hl hr ht
  rw [hl,hr,ht]
  simp only [rawTensorRep,coordinatePermutation_apply]
  change (∏ i, f i (k (τ i))) = ∏ i, f (τ.symm i) (k i)
  simpa only [Equiv.symm_apply_apply] using
    (Equiv.prod_comp τ (fun i => f (τ.symm i) (k i)))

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
theorem rawTensor_symmetrizer_inner (b : HilbertBasis J ℂ OneBoson) {r : ℕ} (s : Fin r → J) :
    ⟪rawTensor r (fun i => b (s i)),symmetrizer r (rawTensor r (fun i => b (s i)))⟫_ℂ =
      ((∏ j ∈ (labelOccupation s).support, (labelOccupation s j).factorial : ℕ) : ℂ) / (r.factorial : ℂ) := by
  classical
  have hi (τ : Equiv.Perm (Fin r)) :
      ⟪rawTensor r (fun i => b (s i)),permutationL2 r τ (rawTensor r (fun i => b (s i)))⟫_ℂ =
        if s ∘ τ = s then 1 else 0 := by
    rw [permutationL2_rawTensor]
    have h := (orthonormal_iff_ite.mp (rawTensor_basis_orthonormal b r)) s (fun i => s (τ.symm i))
    simpa only [inverse_label_fixed_iff] using h
  rw [symmetrizer_apply,inner_smul_right,inner_sum]
  simp_rw [hi]
  have hc : (∑ τ : Equiv.Perm (Fin r), if s ∘ τ = s then (1 : ℂ) else 0) =
      (Nat.card {τ : Equiv.Perm (Fin r) // s ∘ τ = s} : ℂ) := by
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
    simp
  rw [hc,labelOccupation_stabilizer_card]
  ring

/-- The source normalization factor is positive, including the scalar vacuum. -/
lemma occupationFactorialProduct_pos (m : J →₀ ℕ) :
    0 < ∏ j ∈ m.support, (m j).factorial := by
  exact Finset.prod_pos (fun _ _ => Nat.factorial_pos _)

/-- Norm square before occupation normalization, with the exact source factorials. -/
theorem rawTensor_symmetrizer_norm_sq (b : HilbertBasis J ℂ OneBoson) {r : ℕ} (s : Fin r → J) :
    ‖symmetrizer r (rawTensor r (fun i => b (s i)))‖^2 =
      ((∏ j ∈ (labelOccupation s).support, (labelOccupation s j).factorial : ℕ) : ℝ) / (r.factorial : ℝ) := by
  let x := rawTensor r (fun i => b (s i))
  have h : ⟪symmetrizer r x,symmetrizer r x⟫_ℂ = ⟪x,symmetrizer r x⟫_ℂ := by
    rw [symmetrizer_pairing]
    have he : symmetrizer r (symmetrizer r x) = symmetrizer r x :=
      congrArg (fun A : AmbientSector r →L[ℂ] AmbientSector r => A x) (symmetrizer_idempotent r)
    rw [he]
  have hr := congrArg Complex.re h
  rw [rawTensor_symmetrizer_inner b s] at hr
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

end Spatial.Bosons

end
end

section

/-! Source-normalized occupation vectors on the actual sectors, including the
scalar vacuum through the existing ordinarySectorKernel equivalence. -/
noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace BigOperators Classical
namespace Spatial.Bosons
variable {J : Type*}

abbrev OccupationSectorIndex (J : Type*) (r : ℕ) :=
  {m : J →₀ ℕ // m.sum (fun _ k => k) = r}

private lemma exists_sector_labels (r : ℕ) (m : OccupationSectorIndex J r) :
    ∃ s : Fin r → J, labelOccupation s = m.val := by
  obtain ⟨m,hm⟩ := m
  subst r
  exact exists_labels_for_occupation m

def occupationSectorLabels (r : ℕ) (m : OccupationSectorIndex J r) : Fin r → J :=
  Classical.choose (exists_sector_labels r m)

lemma occupationSectorLabels_spec (r : ℕ) (m : OccupationSectorIndex J r) :
    labelOccupation (occupationSectorLabels r m) = m.val :=
  Classical.choose_spec (exists_sector_labels r m)

/-- Exactly sqrt(r!/∏m_j!), with the source's unscaled particle number. -/
def occupationSectorNormalization (r : ℕ) (m : OccupationSectorIndex J r) : ℝ :=
  Real.sqrt ((r.factorial : ℝ)/(∏ j ∈ m.val.support, (m.val j).factorial : ℕ))

lemma occupationSectorNormalization_pos (r : ℕ) (m : OccupationSectorIndex J r) :
    0 < occupationSectorNormalization r m := by
  apply Real.sqrt_pos.2
  exact div_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))
    (Nat.cast_pos.mpr (occupationFactorialProduct_pos _))

lemma occupationSectorNormalization_sq (r : ℕ) (m : OccupationSectorIndex J r) :
    occupationSectorNormalization r m ^ 2 =
      (r.factorial : ℝ)/(∏ j ∈ m.val.support, (m.val j).factorial : ℕ) :=
  Real.sq_sqrt (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

def occupationKernelVector (b : HilbertBasis J ℂ OneBoson) (r : ℕ)
    (m : OccupationSectorIndex J r) : AmbientSector r :=
  (occupationSectorNormalization r m : ℂ) •
    symmetrizer r (rawTensor r (fun i => b (occupationSectorLabels r m i)))

lemma occupationKernelVector_symmetric (b : HilbertBasis J ℂ OneBoson) (r : ℕ)
    (m : OccupationSectorIndex J r) : occupationKernelVector b r m ∈ symmetricSector r :=
  (symmetricSector r).toSubmodule.smul_mem _ (symmetrizer_mem r _)

def occupationSectorVector (b : HilbertBasis J ℂ OneBoson) (r : ℕ)
    (m : OccupationSectorIndex J r) : Sector r :=
  (ordinarySectorKernel r).symm
    ⟨occupationKernelVector b r m,(ordinaryKernelFixed_iff r _).2 (occupationKernelVector_symmetric b r m)⟩

lemma occupationSectorVector_kernel (b : HilbertBasis J ℂ OneBoson) (r : ℕ)
    (m : OccupationSectorIndex J r) :
    (ordinarySectorKernel r (occupationSectorVector b r m) : AmbientSector r) = occupationKernelVector b r m := by
  exact congrArg Subtype.val ((ordinarySectorKernel r).apply_symm_apply _)

lemma occupationKernelVector_norm (b : HilbertBasis J ℂ OneBoson) (r : ℕ)
    (m : OccupationSectorIndex J r) : ‖occupationKernelVector b r m‖ = 1 := by
  have hr : (r.factorial : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (Nat.factorial_pos _))
  have hm : ((∏ j ∈ m.val.support, (m.val j).factorial : ℕ) : ℝ) ≠ 0 :=
    ne_of_gt (Nat.cast_pos.mpr (occupationFactorialProduct_pos _))
  have hs : ‖occupationKernelVector b r m‖^2 = 1 := by
    rw [occupationKernelVector,norm_smul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (occupationSectorNormalization_pos r m),mul_pow,
      occupationSectorNormalization_sq,rawTensor_symmetrizer_norm_sq,occupationSectorLabels_spec]
    field_simp
  nlinarith [norm_nonneg (occupationKernelVector b r m)]

lemma occupationSectorVector_norm (b : HilbertBasis J ℂ OneBoson) (r : ℕ)
    (m : OccupationSectorIndex J r) : ‖occupationSectorVector b r m‖ = 1 := by
  rw [← (ordinarySectorKernel r).norm_map]
  change ‖(ordinarySectorKernel r (occupationSectorVector b r m) : AmbientSector r)‖ = 1
  rw [occupationSectorVector_kernel]
  exact occupationKernelVector_norm b r m

lemma symmetrizedTensor_eq_of_labelOccupation_eq (b : HilbertBasis J ℂ OneBoson)
    {r : ℕ} (s t : Fin r → J) (h : labelOccupation s = labelOccupation t) :
    symmetrizer r (rawTensor r (fun i => b (s i))) =
      symmetrizer r (rawTensor r (fun i => b (t i))) := by
  obtain ⟨τ,hτ⟩ := exists_permutation_of_labelOccupation_eq s t h
  have ht : (fun i => b (s (τ i))) = (fun i => b (t i)) := by
    funext i
    rw [show s (τ i) = t i from congrFun hτ i]
  have hh := creationSymmetrizer_permutation_right r τ.symm (rawTensor r (fun i => b (s i)))
  rw [rawTensor_permutation] at hh
  simpa only [Equiv.symm_symm,ht] using hh.symm

lemma rawTensor_symmetrizer_cross_inner_zero (b : HilbertBasis J ℂ OneBoson)
    {r : ℕ} (s t : Fin r → J) (h : labelOccupation s ≠ labelOccupation t) :
    ⟪rawTensor r (fun i => b (s i)),symmetrizer r (rawTensor r (fun i => b (t i)))⟫_ℂ = 0 := by
  have hi (τ : Equiv.Perm (Fin r)) :
      ⟪rawTensor r (fun i => b (s i)),permutationL2 r τ (rawTensor r (fun i => b (t i)))⟫_ℂ = 0 := by
    rw [rawTensor_permutation]
    have hne : s ≠ (fun i => t (τ.symm i)) := by
      intro he
      apply h
      rw [he]
      exact labelOccupation_perm t τ.symm
    have hh := (orthonormal_iff_ite.mp (rawTensor_basis_orthonormal b r)) s (fun i => t (τ.symm i))
    simpa only [ite_eq_right hne] using hh
  rw [symmetrizer_apply,inner_smul_right,inner_sum]
  simp_rw [hi]
  simp

lemma occupationKernelVector_orthogonal (b : HilbertBasis J ℂ OneBoson) (r : ℕ)
    (m p : OccupationSectorIndex J r) (hmp : m ≠ p) :
    ⟪occupationKernelVector b r m,occupationKernelVector b r p⟫_ℂ = 0 := by
  rw [occupationKernelVector,occupationKernelVector,inner_smul_left,inner_smul_right,
    symmetrizer_pairing]
  have hi : symmetrizer r (symmetrizer r (rawTensor r (fun i => b (occupationSectorLabels r p i)))) =
      symmetrizer r (rawTensor r (fun i => b (occupationSectorLabels r p i))) :=
    congrArg (fun A : AmbientSector r →L[ℂ] AmbientSector r => A _) (symmetrizer_idempotent r)
  rw [hi,rawTensor_symmetrizer_cross_inner_zero b]
  · simp
  · rw [occupationSectorLabels_spec,occupationSectorLabels_spec]
    exact fun he => hmp (Subtype.ext he)

lemma occupationSectorVector_orthonormal (b : HilbertBasis J ℂ OneBoson) (r : ℕ) :
    Orthonormal ℂ (occupationSectorVector b r) := by
  refine ⟨occupationSectorVector_norm b r,?_⟩
  intro m p hmp
  rw [← (ordinarySectorKernel r).inner_map_map]
  change ⟪(ordinarySectorKernel r (occupationSectorVector b r m) : AmbientSector r),
    (ordinarySectorKernel r (occupationSectorVector b r p) : AmbientSector r)⟫_ℂ = 0
  rw [occupationSectorVector_kernel,occupationSectorVector_kernel]
  exact occupationKernelVector_orthogonal b r m p hmp

/-- The source totality argument uses the already verified product basis,
followed by the bounded symmetrizing projection. -/
theorem occupationSectorVector_total (b : HilbertBasis J ℂ OneBoson) (r : ℕ)
    (x : Sector r) (hx : ∀ m, ⟪occupationSectorVector b r m,x⟫_ℂ = 0) : x = 0 := by
  let y : AmbientSector r := (ordinarySectorKernel r x : kernelFixed (E := ℂ) r)
  have hy : y ∈ symmetricSector r := (ordinaryKernelFixed_iff r _).1 (ordinarySectorKernel r x).property
  have hpair (s : Fin r → J) : ⟪rawTensor r (fun i => b (s i)),y⟫_ℂ = 0 := by
    let m : OccupationSectorIndex J r := ⟨labelOccupation s,labelOccupation_particle_number s⟩
    have hh := hx m
    rw [← (ordinarySectorKernel r).inner_map_map] at hh
    change ⟪(ordinarySectorKernel r (occupationSectorVector b r m) : AmbientSector r),y⟫_ℂ = 0 at hh
    rw [occupationSectorVector_kernel,occupationKernelVector,inner_smul_left] at hh
    have hn : (starRingEnd ℂ) (occupationSectorNormalization r m : ℂ) ≠ 0 := by
      apply (map_ne_zero (starRingEnd ℂ)).2
      exact_mod_cast ne_of_gt (occupationSectorNormalization_pos r m)
    have hi := (mul_eq_zero.mp hh).resolve_left hn
    have he := symmetrizedTensor_eq_of_labelOccupation_eq b (occupationSectorLabels r m) s
      (occupationSectorLabels_spec r m)
    rw [he,symmetrizer_pairing,symmetrizer_of_fixed r y hy] at hi
    exact hi
  have hzero : (rawTensorHilbertBasis b r).repr y = 0 := by
    apply lp.ext
    funext s
    rw [(rawTensorHilbertBasis b r).repr_apply_apply,rawTensorHilbertBasis_apply]
    exact hpair s
  have hz : y = 0 := by
    have hh := congrArg (rawTensorHilbertBasis b r).repr.symm hzero
    simpa only [LinearIsometryEquiv.symm_apply_apply,map_zero] using hh
  apply (ordinarySectorKernel r).injective
  apply Subtype.ext
  simpa only [y,map_zero,ZeroMemClass.coe_zero] using hz

/-- The occupation basis of each original sector, including Sector 0 = ℂ. -/
def occupationSectorHilbertBasis (b : HilbertBasis J ℂ OneBoson) (r : ℕ) :
    HilbertBasis (OccupationSectorIndex J r) ℂ (Sector r) :=
  HilbertBasis.mkOfOrthogonalEqBot (occupationSectorVector_orthonormal b r) (by
    apply le_antisymm ?_ bot_le
    intro x hx
    change x = 0
    apply occupationSectorVector_total b r x
    intro m
    exact (Submodule.mem_orthogonal _ _).1 hx _ (Submodule.subset_span (Set.mem_range_self m)))

lemma occupationSectorHilbertBasis_apply (b : HilbertBasis J ℂ OneBoson) (r : ℕ)
    (m : OccupationSectorIndex J r) :
    occupationSectorHilbertBasis b r m = occupationSectorVector b r m :=
  congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot _ _) m

/-- Splitting an occupation by its total particle number changes only its index. -/
def occupationSectorIndexEquiv : (Σ r : ℕ, OccupationSectorIndex J r) ≃ (J →₀ ℕ) where
  toFun p := p.2.val
  invFun m := ⟨m.sum (fun _ k => k),⟨m,rfl⟩⟩
  left_inv p := by
    obtain ⟨r,m,hm⟩ := p
    subst r
    rfl
  right_inv _ := rfl

private def occupationFockSigmaVector (b : HilbertBasis J ℂ OneBoson)
    (p : Σ r : ℕ, OccupationSectorIndex J r) : BosonicFockSpace :=
  lp.single 2 p.1 (occupationSectorVector b p.1 p.2)

private lemma occupationFockSigmaVector_orthonormal (b : HilbertBasis J ℂ OneBoson) :
    Orthonormal ℂ (occupationFockSigmaVector b) := by
  refine ⟨?_,?_⟩
  · intro p
    rw [occupationFockSigmaVector,lp.norm_single (by norm_num)]
    exact occupationSectorVector_norm b p.1 p.2
  · intro p q hpq
    obtain ⟨r,m⟩ := p
    obtain ⟨s,p⟩ := q
    by_cases hrs : r = s
    · subst s
      have hmp : m ≠ p := by
        intro h
        subst p
        exact hpq rfl
      rw [occupationFockSigmaVector,occupationFockSigmaVector,lp.inner_single_left,lp.single_apply_self]
      exact (occupationSectorVector_orthonormal b r).2 hmp
    · rw [occupationFockSigmaVector,occupationFockSigmaVector,lp.inner_single_left,
        lp.single_apply_ne _ _ _ hrs,inner_zero_right]

private theorem occupationFockSigmaVector_total (b : HilbertBasis J ℂ OneBoson)
    (x : BosonicFockSpace) (hx : ∀ p, ⟪occupationFockSigmaVector b p,x⟫_ℂ = 0) : x = 0 := by
  apply lp.ext
  funext r
  change x r = 0
  apply occupationSectorVector_total b r
  intro m
  have hh := hx ⟨r,m⟩
  rw [occupationFockSigmaVector,lp.inner_single_left] at hh
  exact hh

/-- The source occupation vector belongs to the existing BosonicFockSpace. -/
def occupationFockVector (b : HilbertBasis J ℂ OneBoson) (m : J →₀ ℕ) : BosonicFockSpace :=
  occupationFockSigmaVector b (occupationSectorIndexEquiv.symm m)

lemma occupationFockVector_orthonormal (b : HilbertBasis J ℂ OneBoson) :
    Orthonormal ℂ (occupationFockVector b) :=
  (occupationFockSigmaVector_orthonormal b).comp occupationSectorIndexEquiv.symm occupationSectorIndexEquiv.symm.injective

lemma occupationFockVector_total (b : HilbertBasis J ℂ OneBoson) (x : BosonicFockSpace)
    (hx : ∀ m, ⟪occupationFockVector b m,x⟫_ℂ = 0) : x = 0 := by
  apply occupationFockSigmaVector_total b x
  intro p
  have hh := hx (occupationSectorIndexEquiv p)
  simpa only [occupationFockVector,Equiv.symm_apply_apply] using hh

/-- The complete source occupation basis, on the original physical Fock carrier. -/
def occupationFockHilbertBasis (b : HilbertBasis J ℂ OneBoson) :
    HilbertBasis (J →₀ ℕ) ℂ BosonicFockSpace :=
  HilbertBasis.mkOfOrthogonalEqBot (occupationFockVector_orthonormal b) (by
    apply le_antisymm ?_ bot_le
    intro x hx
    change x = 0
    apply occupationFockVector_total b x
    intro m
    exact (Submodule.mem_orthogonal _ _).1 hx _ (Submodule.subset_span (Set.mem_range_self m)))

lemma occupationFockHilbertBasis_apply (b : HilbertBasis J ℂ OneBoson) (m : J →₀ ℕ) :
    occupationFockHilbertBasis b m = occupationFockVector b m :=
  congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot _ _) m

end Spatial.Bosons

end
end
