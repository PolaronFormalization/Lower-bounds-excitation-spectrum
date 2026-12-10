import StrongCoupling.Spatial.Coherent.FiniteModeComplementNumberResolution
import StrongCoupling.Spatial.Fock.CanonicalCommutationRelations
import StrongCoupling.Spatial.Fourier.PhononMomentum
import StrongCoupling.Spatial.Occupation.OccupationBasis
import StrongCoupling.Spatial.Probability.FiniteCutoffExtraction

/-!
# Extraction Complement Energy
-/

section

/-! Commuting retained-mode projections in the original configuration L²
sectors. The original raw product Hilbert basis makes their slot action
literal coefficient restrictions; no auxiliary tensor carrier is introduced. -/
noncomputable section
open scoped BigOperators InnerProductSpace ENNReal Classical
namespace Spatial.Bosons
variable {J : Type*} {d n : ℕ}

private def retainedSlotCoordinates (s : Finset (Fin n))
    (u : lp (fun _ : Fin n → Fin d ⊕ J => ℂ) 2) :
    lp (fun _ : Fin n → Fin d ⊕ J => ℂ) 2 := by
  classical
  exact ⟨fun i => if ∀ j ∈ s, ∃ a : Fin d, i j = Sum.inl a then u i else 0,
    (lp.memℓp u).mono' (fun i => by
      split_ifs
      · exact le_rfl
      · exact (norm_zero : ‖(0:ℂ)‖ = 0).le.trans (norm_nonneg _))⟩

private theorem retainedSlotCoordinates_apply (s : Finset (Fin n))
    (u : lp (fun _ : Fin n → Fin d ⊕ J => ℂ) 2) (i : Fin n → Fin d ⊕ J) :
    retainedSlotCoordinates s u i =
      if ∀ j ∈ s, ∃ a : Fin d, i j = Sum.inl a then u i else 0 := by
  classical
  rfl

private def retainedSlotCoordinatesLinear (s : Finset (Fin n)) :
    lp (fun _ : Fin n → Fin d ⊕ J => ℂ) 2 →ₗ[ℂ] lp (fun _ : Fin n → Fin d ⊕ J => ℂ) 2 where
  toFun := retainedSlotCoordinates s
  map_add' u v := by
    classical
    apply lp.ext
    funext i
    simp only [retainedSlotCoordinates_apply,lp.coeFn_add,Pi.add_apply]
    split_ifs <;> simp
  map_smul' c u := by
    classical
    apply lp.ext
    funext i
    simp only [retainedSlotCoordinates_apply,lp.coeFn_smul,Pi.smul_apply]
    split_ifs <;> simp

private theorem retainedSlotCoordinates_norm_le (s : Finset (Fin n))
    (u : lp (fun _ : Fin n → Fin d ⊕ J => ℂ) 2) : ‖retainedSlotCoordinates s u‖ ≤ ‖u‖ := by
  classical
  apply lp.norm_mono (by norm_num : (2:ℝ≥0∞) ≠ 0)
  intro i
  rw [retainedSlotCoordinates_apply]
  split_ifs
  · exact le_rfl
  · simpa only [norm_zero] using norm_nonneg (u i)

private def retainedSlotCoordinatesMap (s : Finset (Fin n)) :
    lp (fun _ : Fin n → Fin d ⊕ J => ℂ) 2 →L[ℂ] lp (fun _ : Fin n → Fin d ⊕ J => ℂ) 2 :=
  (retainedSlotCoordinatesLinear s).mkContinuous 1 (fun u => by
    change ‖retainedSlotCoordinates s u‖ ≤ 1*‖u‖
    simpa only [one_mul] using retainedSlotCoordinates_norm_le s u)

/-- Retain the selected one-boson modes in exactly the chosen tensor slots. -/
def configurationRetainedSlots (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson)
    (s : Finset (Fin n)) : AmbientSector n →L[ℂ] AmbientSector n :=
  (rawTensorHilbertBasis b n).repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((retainedSlotCoordinatesMap s).comp
      (rawTensorHilbertBasis b n).repr.toContinuousLinearEquiv.toContinuousLinearMap)

theorem configurationRetainedSlots_coeff (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson)
    (s : Finset (Fin n)) (u : AmbientSector n) (i : Fin n → Fin d ⊕ J) :
    (rawTensorHilbertBasis b n).repr (configurationRetainedSlots b s u) i =
      if ∀ j ∈ s, ∃ a : Fin d, i j = Sum.inl a then (rawTensorHilbertBasis b n).repr u i else 0 := by
  classical
  change (rawTensorHilbertBasis b n).repr
    ((rawTensorHilbertBasis b n).repr.symm
      (retainedSlotCoordinates s ((rawTensorHilbertBasis b n).repr u))) i = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  rfl

theorem configurationRetainedSlots_norm_le (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson)
    (s : Finset (Fin n)) (u : AmbientSector n) : ‖configurationRetainedSlots b s u‖ ≤ ‖u‖ := by
  change ‖(rawTensorHilbertBasis b n).repr.symm
    (retainedSlotCoordinates s ((rawTensorHilbertBasis b n).repr u))‖ ≤ _
  rw [LinearIsometryEquiv.norm_map]
  exact (retainedSlotCoordinates_norm_le s _).trans_eq ((rawTensorHilbertBasis b n).repr.norm_map u)

theorem configurationRetainedSlots_idempotent (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson)
    (s : Finset (Fin n)) (u : AmbientSector n) :
    configurationRetainedSlots b s (configurationRetainedSlots b s u) = configurationRetainedSlots b s u := by
  classical
  apply (rawTensorHilbertBasis b n).repr.injective
  apply lp.ext
  funext i
  simp only [configurationRetainedSlots_coeff]
  split_ifs <;> rfl

theorem configurationRetainedSlots_complement_coeff (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson)
    (s : Finset (Fin n)) (u : AmbientSector n) (i : Fin n → Fin d ⊕ J) :
    (rawTensorHilbertBasis b n).repr (u-configurationRetainedSlots b s u) i =
      if ∀ j ∈ s, ∃ a : Fin d, i j = Sum.inl a then 0 else (rawTensorHilbertBasis b n).repr u i := by
  classical
  rw [map_sub]
  change (rawTensorHilbertBasis b n).repr u i -
    (rawTensorHilbertBasis b n).repr (configurationRetainedSlots b s u) i = _
  rw [configurationRetainedSlots_coeff]
  split_ifs <;> simp

private theorem rawTensorBasis_norm_hasSum (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson)
    (u : AmbientSector n) :
    HasSum (fun i : Fin n → Fin d ⊕ J => ‖(rawTensorHilbertBasis b n).repr u i‖^2) (‖u‖^2) := by
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two,LinearIsometryEquiv.norm_map] using
    lp.hasSum_norm (by norm_num : 0 < (2:ℝ≥0∞).toReal) ((rawTensorHilbertBasis b n).repr u)

/-- Exact complementary norm as the discarded original product coefficients. -/
theorem configurationRetainedSlots_complement_hasSum
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (s : Finset (Fin n)) (u : AmbientSector n) :
    HasSum (fun i : Fin n → Fin d ⊕ J =>
      if ∀ j ∈ s, ∃ a : Fin d, i j = Sum.inl a then 0 else ‖(rawTensorHilbertBasis b n).repr u i‖^2)
      (‖u-configurationRetainedSlots b s u‖^2) := by
  classical
  have h := rawTensorBasis_norm_hasSum b (u-configurationRetainedSlots b s u)
  convert h using 1
  funext i
  rw [configurationRetainedSlots_complement_coeff]
  split_ifs <;> simp

/-- The exact commuting-slot union bound used in extraction compression. -/
theorem configurationRetainedSlots_complement_norm_sq_le
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (s : Finset (Fin n)) (u : AmbientSector n) :
    ‖u-configurationRetainedSlots b s u‖^2 ≤
      ∑ j ∈ s, ‖u-configurationRetainedSlots b {j} u‖^2 := by
  classical
  have hL := configurationRetainedSlots_complement_hasSum b s u
  have hR := hasSum_sum (s := s)
    (fun j _ => configurationRetainedSlots_complement_hasSum b {j} u)
  apply hasSum_le (fun i => ?_) hL hR
  by_cases hgood : ∀ j ∈ s, ∃ a : Fin d, i j = Sum.inl a
  · rw [ite_eq_left hgood]
    apply Finset.sum_nonneg
    intro j hj
    split_ifs
    · exact le_rfl
    · exact sq_nonneg _
  · rw [ite_eq_right hgood]
    push Not at hgood
    obtain ⟨j,hj,hbad⟩ := hgood
    have hnot : ¬(∀ l ∈ ({j} : Finset (Fin n)), ∃ a : Fin d, i l = Sum.inl a) := by
      intro hh
      obtain ⟨a,ha⟩ := hh j (Finset.mem_singleton_self j)
      exact hbad a ha
    have hsingle := Finset.single_le_sum
      (s := s) (f := fun l =>
        if ∀ r ∈ ({l} : Finset (Fin n)), ∃ a : Fin d, i r = Sum.inl a then (0:ℝ)
        else ‖(rawTensorHilbertBasis b n).repr u i‖^2)
      (fun l hl => by split_ifs; exact le_rfl; exact sq_nonneg _) hj
    simpa only [ite_eq_right hnot] using hsingle

private theorem inner_finiteLeft_mode_sum (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson)
    (h : OneBoson) (i : Fin d ⊕ J) :
    ⟪b i,∑ a : Fin d, ⟪b (Sum.inl a),h⟫_ℂ • b (Sum.inl a)⟫_ℂ =
      if ∃ a : Fin d, i = Sum.inl a then ⟪b i,h⟫_ℂ else 0 := by
  classical
  cases i with
  | inl a =>
    rw [ite_eq_left ⟨a,rfl⟩]
    exact (b.orthonormal.comp (fun a : Fin d => Sum.inl a) Sum.inl_injective).inner_right_fintype
      (fun a => ⟪b (Sum.inl a),h⟫_ℂ) a
  | inr j =>
    rw [ite_eq_right (by rintro ⟨a,ha⟩; cases ha),inner_sum]
    apply Finset.sum_eq_zero
    intro a ha
    rw [inner_smul_right,b.orthonormal.inner_eq_zero (by simp),mul_zero]

/-- Literal tensor-slot action on arbitrary original product tensors. -/
theorem configurationRetainedSlots_rawTensor (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson)
    (s : Finset (Fin n)) (f : Fin n → OneBoson) :
    configurationRetainedSlots b s (rawTensor n f) =
      rawTensor n (fun j => if j ∈ s then
        ∑ a : Fin d, ⟪b (Sum.inl a),f j⟫_ℂ • b (Sum.inl a) else f j) := by
  classical
  apply (rawTensorHilbertBasis b n).repr.injective
  apply lp.ext
  funext i
  rw [configurationRetainedSlots_coeff]
  simp only [HilbertBasis.repr_apply_apply,rawTensorHilbertBasis_apply,rawTensor_inner]
  by_cases hgood : ∀ j ∈ s, ∃ a : Fin d, i j = Sum.inl a
  · rw [ite_eq_left hgood]
    apply Finset.prod_congr rfl
    intro j hj
    by_cases hjs : j ∈ s
    · rw [ite_eq_left hjs,inner_finiteLeft_mode_sum,ite_eq_left (hgood j hjs)]
    · rw [ite_eq_right hjs]
  · rw [ite_eq_right hgood]
    push Not at hgood
    obtain ⟨j,hj,hbad⟩ := hgood
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    rw [ite_eq_left hj,inner_finiteLeft_mode_sum,ite_eq_right (by simpa only [not_exists] using hbad)]

private theorem slotMask_and (p q : Prop) (dp : Decidable p) (dq : Decidable q)
    (dpq : Decidable (p ∧ q)) (z : ℂ) :
    @ite ℂ p dp (@ite ℂ q dq z 0) 0 = @ite ℂ (p ∧ q) dpq z 0 := by
  classical
  by_cases hp : p <;> by_cases hq : q <;> simp [hp,hq]

/-- Composing slot restrictions retains precisely the union of their slots. -/
theorem configurationRetainedSlots_comp (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson)
    (s t : Finset (Fin n)) (u : AmbientSector n) :
    configurationRetainedSlots b s (configurationRetainedSlots b t u) =
      configurationRetainedSlots b (s ∪ t) u := by
  classical
  apply (rawTensorHilbertBasis b n).repr.injective
  apply lp.ext
  funext i
  have h : (∀ j ∈ s ∪ t, ∃ a : Fin d, i j = Sum.inl a) ↔
      (∀ j ∈ s, ∃ a : Fin d, i j = Sum.inl a) ∧ (∀ j ∈ t, ∃ a : Fin d, i j = Sum.inl a) := by
    constructor
    · intro hg
      exact ⟨fun j hj => hg j (Finset.mem_union_left t hj),
        fun j hj => hg j (Finset.mem_union_right s hj)⟩
    · rintro ⟨hs,ht⟩ j hj
      rcases Finset.mem_union.mp hj with hj | hj
      · exact hs j hj
      · exact ht j hj
  simp only [configurationRetainedSlots_coeff,h]
  exact slotMask_and (∀ j ∈ s, ∃ a : Fin d, i j = Sum.inl a)
    (∀ j ∈ t, ∃ a : Fin d, i j = Sum.inl a) _ _ _ ((rawTensorHilbertBasis b n).repr u i)

theorem configurationRetainedSlots_commute (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson)
    (s t : Finset (Fin n)) (u : AmbientSector n) :
    configurationRetainedSlots b s (configurationRetainedSlots b t u) =
      configurationRetainedSlots b t (configurationRetainedSlots b s u) := by
  rw [configurationRetainedSlots_comp,configurationRetainedSlots_comp,Finset.union_comm]

/-- These concrete coefficient restrictions are orthogonal projections. -/
theorem configurationRetainedSlots_inner (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson)
    (s : Finset (Fin n)) (u v : AmbientSector n) :
    ⟪configurationRetainedSlots b s u,v⟫_ℂ = ⟪u,configurationRetainedSlots b s v⟫_ℂ := by
  classical
  let R := (rawTensorHilbertBasis b n).repr
  calc
    _ = ⟪R (configurationRetainedSlots b s u),R v⟫_ℂ :=
      (R.inner_map_map (configurationRetainedSlots b s u) v).symm
    _ = ⟪R u,R (configurationRetainedSlots b s v)⟫_ℂ := by
      rw [lp.inner_eq_tsum,lp.inner_eq_tsum]
      apply tsum_congr
      intro i
      simp only [R,configurationRetainedSlots_coeff]
      split_ifs <;> simp
    _ = _ := R.inner_map_map u (configurationRetainedSlots b s v)

/-- Slot projection transforms with the original coordinate permutation. -/
theorem configurationRetainedSlots_permutation (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson)
    (s : Finset (Fin n)) (τ : Equiv.Perm (Fin n)) (u : AmbientSector n) :
    permutationL2 n τ (configurationRetainedSlots b s u) =
      configurationRetainedSlots b (s.image τ) (permutationL2 n τ u) := by
  classical
  let L := (permutationL2 n τ).toContinuousLinearMap.comp (configurationRetainedSlots b s)
  let R := (configurationRetainedSlots b (s.image τ)).comp (permutationL2 n τ).toContinuousLinearMap
  have hd : Dense (Submodule.span ℂ (Set.range (rawTensorHilbertBasis b n)) : Set (AmbientSector n)) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top]
    exact (rawTensorHilbertBasis b n).dense_span
  have he : L = R := by
    apply ContinuousLinearMap.ext_on hd
    rintro v ⟨i,rfl⟩
    change permutationL2 n τ (configurationRetainedSlots b s (rawTensorHilbertBasis b n i)) =
      configurationRetainedSlots b (s.image τ) (permutationL2 n τ (rawTensorHilbertBasis b n i))
    rw [rawTensorHilbertBasis_apply,configurationRetainedSlots_rawTensor,
      permutationL2_rawTensor,permutationL2_rawTensor,configurationRetainedSlots_rawTensor]
    apply congrArg (rawTensor n)
    funext j
    have hm : j ∈ s.image τ ↔ τ.symm j ∈ s := by
      constructor
      · rintro hj
        obtain ⟨a,ha,haj⟩ := Finset.mem_image.mp hj
        simpa only [←haj,Equiv.symm_apply_apply] using ha
      · intro hj
        exact Finset.mem_image.mpr ⟨τ.symm j,hj,Equiv.apply_symm_apply τ j⟩
    by_cases hj : τ.symm j ∈ s
    · rw [ite_eq_left hj,ite_eq_left (hm.mpr hj)]
    · rw [ite_eq_right hj,ite_eq_right (fun hh => hj (hm.mp hh))]
  exact congrArg (fun A : AmbientSector n →L[ℂ] AmbientSector n => A u) he

/-- Every particle slot has the same complementary norm on an actual
symmetric configuration kernel. -/
theorem configurationRetainedSlots_singleton_norm_eq
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (u : AmbientSector n)
    (hu : ∀ τ : Equiv.Perm (Fin n), permutationL2 n τ u = u) (j l : Fin n) :
    ‖u-configurationRetainedSlots b {j} u‖ = ‖u-configurationRetainedSlots b {l} u‖ := by
  calc
    _ = ‖permutationL2 n (Equiv.swap j l) (u-configurationRetainedSlots b {j} u)‖ :=
      ((permutationL2 n (Equiv.swap j l)).norm_map _).symm
    _ = _ := by
      rw [map_sub,hu,configurationRetainedSlots_permutation,hu,
        Finset.image_singleton,Equiv.swap_apply_left]

end Spatial.Bosons

end
end

section

/-! Extraction compression on original kernels and original annihilation maps. -/
noncomputable section
open scoped BigOperators InnerProductSpace ENNReal Classical
namespace Spatial.Bosons
variable {J : Type*} {d n : ℕ}

/-- The precise quadratic-pairing subtraction used by empirical compression. -/
theorem configurationRetainedSlots_quadratic_error
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (s : Finset (Fin n))
    (M : AmbientSector n →L[ℂ] AmbientSector n) (u : AmbientSector n) :
    |(⟪u,M u⟫_ℂ-⟪configurationRetainedSlots b s u,M (configurationRetainedSlots b s u)⟫_ℂ).re| ≤
      2*‖M‖*‖u‖*‖u-configurationRetainedSlots b s u‖ := by
  let v := configurationRetainedSlots b s u
  let w := u-v
  have hv : ‖v‖ ≤ ‖u‖ := configurationRetainedSlots_norm_le b s u
  have he : ⟪u,M u⟫_ℂ-⟪v,M v⟫_ℂ = ⟪w,M u⟫_ℂ+⟪v,M w⟫_ℂ := by
    dsimp only [w]
    rw [inner_sub_left,map_sub,inner_sub_right]
    abel
  calc
    _ ≤ ‖⟪u,M u⟫_ℂ-⟪v,M v⟫_ℂ‖ := Complex.abs_re_le_norm _
    _ = ‖⟪w,M u⟫_ℂ+⟪v,M w⟫_ℂ‖ := congrArg norm he
    _ ≤ ‖⟪w,M u⟫_ℂ‖+‖⟪v,M w⟫_ℂ‖ := norm_add_le _ _
    _ ≤ ‖w‖*‖M u‖+‖v‖*‖M w‖ :=
      add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
    _ ≤ ‖w‖*(‖M‖*‖u‖)+‖v‖*(‖M‖*‖w‖) := add_le_add
      (mul_le_mul_of_nonneg_left (M.le_opNorm u) (norm_nonneg w))
      (mul_le_mul_of_nonneg_left (M.le_opNorm w) (norm_nonneg v))
    _ ≤ ‖w‖*(‖M‖*‖u‖)+‖u‖*(‖M‖*‖w‖) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right hv (mul_nonneg (norm_nonneg M) (norm_nonneg w)))
    _ = _ := by change ‖w‖*(‖M‖*‖u‖)+‖u‖*(‖M‖*‖w‖) = 2*‖M‖*‖u‖*‖w‖; ring

/-- Raw contraction in the first original coordinate picks out exactly its
one-boson mode coefficient. No occupation-number normalization is hidden. -/
theorem rawTensorBasis_annihilation_coeff (b : HilbertBasis J ℂ OneBoson)
    (n : ℕ) (j : J) (i : Fin n → J) (u : AmbientSector (n+1)) :
    (rawTensorHilbertBasis b n).repr (kernelAnnihilationRaw (ordinaryKernel (b j)) n u) i =
      (rawTensorHilbertBasis b (n+1)).repr u (Fin.cons j i) := by
  have hc : prependProduct n (b j) (rawTensor n (fun r => b (i r))) =
      rawTensor (n+1) (fun r => b ((Fin.cons j i : Fin (n+1) → J) r)) := by
    simpa only [Fin.cons_zero,Fin.cons_succ] using
      ccr_tensor_prepend n (fun r => b ((Fin.cons j i : Fin (n+1) → J) r))
  simp only [HilbertBasis.repr_apply_apply,rawTensorHilbertBasis_apply]
  rw [←kernelRaw_pairing,ordinaryKernelCreationRaw,hc]

/-- Parseval for the actual contraction row, including the scalar vacuum. -/
theorem rawTensorBasis_annihilation_norm_hasSum (b : HilbertBasis J ℂ OneBoson)
    (n : ℕ) (j : J) (u : AmbientSector (n+1)) :
    HasSum (fun i : Fin n → J =>
      ‖(rawTensorHilbertBasis b (n+1)).repr u (Fin.cons j i)‖^2)
      (‖kernelAnnihilationRaw (ordinaryKernel (b j)) n u‖^2) := by
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two,LinearIsometryEquiv.norm_map,
    rawTensorBasis_annihilation_coeff] using
      lp.hasSum_norm (by norm_num : 0 < (2:ℝ≥0∞).toReal)
        ((rawTensorHilbertBasis b n).repr (kernelAnnihilationRaw (ordinaryKernel (b j)) n u))

/-- Projection in the first original coordinate is exactly the finite sum of
its original raw-annihilation row norms. -/
theorem configurationRetainedSlots_first_norm_sq
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (n : ℕ) (u : AmbientSector (n+1)) :
    ‖configurationRetainedSlots b {0} u‖^2 =
      ∑ a : Fin d, ‖kernelAnnihilationRaw (ordinaryKernel (b (Sum.inl a))) n u‖^2 := by
  classical
  let P := configurationRetainedSlots b ({0} : Finset (Fin (n+1))) u
  let g : Fin d ⊕ J → ℝ := Sum.elim
    (fun a => ‖kernelAnnihilationRaw (ordinaryKernel (b (Sum.inl a))) n u‖^2) (fun _ => 0)
  have htotal : HasSum (fun i : Fin (n+1) → Fin d ⊕ J =>
      ‖(rawTensorHilbertBasis b (n+1)).repr P i‖^2) (‖P‖^2) := by
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two,LinearIsometryEquiv.norm_map] using
      lp.hasSum_norm (by norm_num : 0 < (2:ℝ≥0∞).toReal) ((rawTensorHilbertBasis b (n+1)).repr P)
  have hprod : HasSum (fun p : (Fin d ⊕ J) × (Fin n → Fin d ⊕ J) =>
      ‖(rawTensorHilbertBasis b (n+1)).repr P (Fin.cons p.1 p.2)‖^2) (‖P‖^2) :=
    ((Fin.consEquiv (fun _ : Fin (n+1) => Fin d ⊕ J)).hasSum_iff).mpr htotal
  have hrow (r : Fin d ⊕ J) : HasSum (fun i : Fin n → Fin d ⊕ J =>
      ‖(rawTensorHilbertBasis b (n+1)).repr P (Fin.cons r i)‖^2) (g r) := by
    cases r with
    | inl a =>
      change HasSum _ (‖kernelAnnihilationRaw (ordinaryKernel (b (Sum.inl a))) n u‖^2)
      convert rawTensorBasis_annihilation_norm_hasSum b n (Sum.inl a) u using 1
      funext i
      have hg : ∀ j ∈ ({0} : Finset (Fin (n+1))), ∃ c : Fin d,
          (Fin.cons (Sum.inl a) i : Fin (n+1) → Fin d ⊕ J) j = Sum.inl c := by
        intro j hj
        have hj0 : j = 0 := Finset.mem_singleton.mp hj
        subst j
        exact ⟨a,rfl⟩
      rw [configurationRetainedSlots_coeff,ite_eq_left hg]
    | inr j =>
      change HasSum _ (0:ℝ)
      convert (hasSum_zero : HasSum (fun _ : Fin n → Fin d ⊕ J => (0:ℝ)) 0) using 1
      funext i
      have hg : ¬(∀ l ∈ ({0} : Finset (Fin (n+1))), ∃ c : Fin d,
          (Fin.cons (Sum.inr j) i : Fin (n+1) → Fin d ⊕ J) l = Sum.inl c) := by
        intro hh
        obtain ⟨c,hc⟩ := hh 0 (Finset.mem_singleton_self 0)
        cases hc
      rw [configurationRetainedSlots_coeff,ite_eq_right hg,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)]
  have hmode := hprod.prod_fiberwise hrow
  have hleft : HasSum (g ∘ Sum.inl) (∑ a : Fin d, g (Sum.inl a)) := hasSum_fintype _
  have hright : HasSum (g ∘ Sum.inr) 0 := by
    simpa only [g,Function.comp_def,Sum.elim] using (hasSum_zero : HasSum (fun _ : J => (0:ℝ)) 0)
  have he := hmode.unique (hleft.sum hright)
  simpa only [P,g,Sum.elim,add_zero] using he

/-- Exact first-slot complementary norm, prior to number-operator scaling. -/
theorem configurationRetainedSlots_first_complement_norm_sq
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (n : ℕ) (u : AmbientSector (n+1)) :
    ‖u-configurationRetainedSlots b {0} u‖^2 = ‖u‖^2 -
      ∑ a : Fin d, ‖kernelAnnihilationRaw (ordinaryKernel (b (Sum.inl a))) n u‖^2 := by
  let P := configurationRetainedSlots b ({0} : Finset (Fin (n+1))) u
  have hi := configurationRetainedSlots_inner b ({0} : Finset (Fin (n+1))) u P
  rw [configurationRetainedSlots_idempotent] at hi
  have hr : (⟪u,P⟫_ℂ).re = ‖P‖^2 := by
    calc
      _ = (⟪P,P⟫_ℂ).re := congrArg Complex.re hi.symm
      _ = _ := (norm_sq_eq_re_inner (𝕜 := ℂ) P).symm
  have hn := norm_sub_sq (𝕜 := ℂ) u P
  simp only [RCLike.re_eq_complex_re] at hn
  rw [hr] at hn
  have hp : ‖P‖^2 = ∑ a : Fin d,
      ‖kernelAnnihilationRaw (ordinaryKernel (b (Sum.inl a))) n u‖^2 :=
    configurationRetainedSlots_first_norm_sq b n u
  change ‖u-P‖^2 = _
  calc
    _ = ‖u‖^2-‖P‖^2 := by linarith only [hn]
    _ = _ := by rw [hp]

/-- Original sector annihilation carries exactly its source sqrt(n+1) factor. -/
theorem sectorAnnihilation_raw_norm_sq (f : OneBoson) (n : ℕ) (u : Sector (n+1)) :
    ‖sectorAnnihilation ordinarySectorKernel (ordinaryKernel f) n u‖^2 =
      ((n+1:ℕ):ℝ)*‖kernelAnnihilationRaw (ordinaryKernel f) n
        (SpatialInteraction.physicalSector (n+1) u)‖^2 := by
  change ‖(ordinarySectorKernel n).symm
    (kernelAnnihilation (ordinaryKernel f) n (ordinarySectorKernel (n+1) u))‖^2 = _
  rw [LinearIsometryEquiv.norm_map]
  change ‖(kernelAnnihilation (ordinaryKernel f) n
    (ordinarySectorKernel (n+1) u) : AmbientSector n)‖^2 = _
  rw [kernelAnnihilation_value,norm_smul,mul_pow,Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (Nat.cast_nonneg _),
    ordinarySectorKernel_physicalSector]

/-- Original unscaled number-half coefficients on the complete number graph. -/
theorem numberHalfMap_sector (u : PhononNumberFormGraph) (n : ℕ) :
    numberHalfMap u n = (Real.sqrt (n:ℝ) : ℂ) •
      numberDomainEmbedding (1/2) (by norm_num) u n := by
  change numberPower Sector (1/2) (numberHalfWeightedInput u) n = _
  rw [numberPower_apply Sector (1/2) (by norm_num),Real.sqrt_eq_rpow]
  rfl

/-- The physical sector resolution of the original unscaled number energy. -/
theorem numberHalfMap_sector_energy_hasSum (u : PhononNumberFormGraph) :
    HasSum (fun n : ℕ => (n:ℝ)*‖numberDomainEmbedding (1/2) (by norm_num) u n‖^2)
      (‖numberHalfMap u‖^2) := by
  have h : HasSum (fun n : ℕ => ‖numberHalfMap u n‖^2) (‖numberHalfMap u‖^2) := by
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using
      lp.hasSum_norm (by norm_num : 0 < (2:ℝ≥0∞).toReal) (numberHalfMap u)
  convert h using 1
  funext n
  rw [numberHalfMap_sector,norm_smul,mul_pow,Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (Nat.cast_nonneg _)]

/-- The original graph annihilator has precisely the original sector action. -/
theorem ordinaryAnnihilationHalfMap_sector (f : OneBoson) (u : PhononNumberFormGraph) (n : ℕ) :
    ordinaryAnnihilationHalfMap f u n =
      sectorAnnihilation ordinarySectorKernel (ordinaryKernel f) n
        (numberDomainEmbedding (1/2) (by norm_num) u (n+1)) := by
  rw [ordinaryAnnihilationHalfMap_apply,ordinaryAnnihilation_apply]
  rfl

/-- Parseval for the original annihilator, with no finite-number hypothesis. -/
theorem ordinaryAnnihilationHalfMap_raw_energy_hasSum
    (f : OneBoson) (u : PhononNumberFormGraph) :
    HasSum (fun n : ℕ => ((n+1:ℕ):ℝ)*‖kernelAnnihilationRaw (ordinaryKernel f) n
      (SpatialInteraction.physicalSector (n+1) (numberDomainEmbedding (1/2) (by norm_num) u (n+1)))‖^2)
      (‖ordinaryAnnihilationHalfMap f u‖^2) := by
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two,ordinaryAnnihilationHalfMap_sector,
    sectorAnnihilation_raw_norm_sq] using
      lp.hasSum_norm (by norm_num : 0 < (2:ℝ≥0∞).toReal) (ordinaryAnnihilationHalfMap f u)

/-- exact native N_Q as positive configuration-slot energy. No replacement
number operator or assumed sector decomposition is used. -/
theorem finiteModeComplementNumberEnergy_configuration_hasSum
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (u : PhononNumberFormGraph) :
    HasSum (fun n : ℕ => ((n+1:ℕ):ℝ)*
      ‖SpatialInteraction.physicalSector (n+1) (numberDomainEmbedding (1/2) (by norm_num) u (n+1)) -
        configurationRetainedSlots b {0}
          (SpatialInteraction.physicalSector (n+1) (numberDomainEmbedding (1/2) (by norm_num) u (n+1)))‖^2)
      (finiteModeComplementNumberEnergy b u) := by
  have hN : HasSum (fun n : ℕ => ((n+1:ℕ):ℝ)*
      ‖numberDomainEmbedding (1/2) (by norm_num) u (n+1)‖^2) (‖numberHalfMap u‖^2) := by
    simpa only [Finset.sum_range_one,Nat.cast_zero,zero_mul,sub_zero] using
      (hasSum_nat_add_iff' (f := fun n : ℕ => (n:ℝ)*
        ‖numberDomainEmbedding (1/2) (by norm_num) u n‖^2) 1).mpr
          (numberHalfMap_sector_energy_hasSum u)
  have hA := hasSum_sum (s := Finset.univ)
    (fun j _ => ordinaryAnnihilationHalfMap_raw_energy_hasSum (b (Sum.inl j)) u)
  unfold finiteModeComplementNumberEnergy
  convert hN.sub hA using 1
  funext n
  rw [configurationRetainedSlots_first_complement_norm_sq,LinearIsometry.norm_map,
    mul_sub,Finset.mul_sum]

end Spatial.Bosons

end
end
