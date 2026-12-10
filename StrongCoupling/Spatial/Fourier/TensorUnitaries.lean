import StrongCoupling.Spatial.Analysis.PhysicalFourierRepresentation
import StrongCoupling.Spatial.Fourier.SecondQuantizationNaturality

/-!
# Tensor Unitaries
-/

section

/-! Independence of the auxiliary occupation basis in the induced Fock unitary. -/
noncomputable section
open scoped InnerProductSpace Classical
namespace Spatial.Bosons
variable {J K : Type*}

/-- The physical vacuum occupation vector is independent of its mode basis. -/
theorem occupationFockVector_zero_eq (b : HilbertBasis J ℂ OneBoson) (c : HilbertBasis K ℂ OneBoson) :
    occupationFockVector b 0 = occupationFockVector c 0 := by
  rw [occupationFockVector_at_sector b 0 ⟨0,by simp⟩,
    occupationFockVector_at_sector c 0 ⟨0,by simp⟩]
  congr 1

theorem secondQuantization_vacuum (b : HilbertBasis J ℂ OneBoson)
    (U : OneBoson ≃ₗᵢ[ℂ] OneBoson) (c : HilbertBasis K ℂ OneBoson) :
    secondQuantization b U (occupationFockVector c 0) = occupationFockVector c 0 := by
  rw [occupationFockVector_zero_eq c b, secondQuantization_occupation]
  exact occupationFockVector_zero_eq _ _

private theorem occupationGraph_embedding (b : HilbertBasis J ℂ OneBoson) (m : J →₀ ℕ) :
    numberDomainEmbedding (1/2) (by norm_num) (occupationNumberGraphVector b m) = occupationFockVector b m := by
  rw [numberDomainEmbedding_apply]
  rfl

private theorem creationHalf_occupation (b : HilbertBasis J ℂ OneBoson) (m : J →₀ ℕ) (j : J) :
    ordinaryCreationHalfMap (b j) (occupationNumberGraphVector b m) =
      (Real.sqrt (m j+1 : ℕ) : ℂ) • occupationFockVector b (m+Finsupp.single j 1) := by
  rw [ordinaryCreationHalfMap_apply]
  apply (ordinaryCreation (b j)).mem_graph_snd_inj
    ((ordinaryCreation (b j)).mem_graph _) (occupationFock_creation_graph b m j)
  exact occupationGraph_embedding b m

private theorem numberGraphEmbedding_injective :
    Function.Injective (numberDomainEmbedding (1/2) (by norm_num)) := by
  intro u v h
  apply Subtype.ext
  exact (numberDomainEmbedding_apply (1/2) (by norm_num) u).symm.trans
    (h.trans (numberDomainEmbedding_apply (1/2) (by norm_num) v))

/-- Full creator covariance fixes the action on every other occupation basis.
The proof removes one particle at a time and starts at the actual scalar vacuum. -/
theorem secondQuantization_other_occupation (c : HilbertBasis K ℂ OneBoson)
    (b : HilbertBasis J ℂ OneBoson) (U : OneBoson ≃ₗᵢ[ℂ] OneBoson) (m : J →₀ ℕ) :
    secondQuantization c U (occupationFockVector b m) = occupationFockVector (unitaryImageBasis b U) m := by
  have hall (n : ℕ) : ∀ m : J →₀ ℕ, m.sum (fun _ k => k) = n →
      secondQuantization c U (occupationFockVector b m) = occupationFockVector (unitaryImageBasis b U) m := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro m hm
      by_cases hz : m = 0
      · subst m
        rw [secondQuantization_vacuum]
        exact occupationFockVector_zero_eq _ _
      obtain ⟨j,hj⟩ : ∃ j, m j ≠ 0 := by
        by_contra h
        apply hz
        ext j
        exact not_not.mp (not_exists.mp h j)
      have hle : (Finsupp.single j 1 : J →₀ ℕ) ≤ m := by
        intro i
        by_cases hij : i = j
        · subst i
          simpa using Nat.one_le_iff_ne_zero.mpr hj
        · simp [hij]
      let m' := m - Finsupp.single j 1
      have hadd : m' + Finsupp.single j 1 = m := tsub_add_cancel_of_le hle
      have hcount : m'.sum (fun _ k => k) + 1 = n := by
        rw [← hm, ← hadd, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
        simp
      have hI := ih (m'.sum (fun _ k => k)) (by omega) m' rfl
      let v := occupationNumberGraphVector b m'
      have hgraph : secondQuantizationNumberGraph c U v = occupationNumberGraphVector (unitaryImageBasis b U) m' := by
        apply numberGraphEmbedding_injective
        rw [secondQuantizationNumberGraph_embedding, occupationGraph_embedding, occupationGraph_embedding]
        exact hI
      have h := secondQuantization_creation c U (b j) v
      change secondQuantization c U (ordinaryCreationHalfMap (b j) (occupationNumberGraphVector b m')) = _ at h
      rw [creationHalf_occupation, hgraph, ← unitaryImageBasis_apply b U j,
        creationHalf_occupation, map_smul, hadd] at h
      have hn : (Real.sqrt (m' j+1 : ℕ) : ℂ) ≠ 0 := by
        exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < (m' j+1 : ℕ)))
      have h' := congrArg (fun v : BosonicFockSpace => (Real.sqrt (m' j+1 : ℕ) : ℂ)⁻¹ • v) h
      simpa only [smul_smul, inv_mul_cancel₀ hn, one_smul] using h'
  exact hall _ m rfl

/-- The auxiliary basis used to construct Γ(U) does not affect the physical operator. -/
theorem secondQuantization_basis_independent (b : HilbertBasis J ℂ OneBoson)
    (c : HilbertBasis K ℂ OneBoson) (U : OneBoson ≃ₗᵢ[ℂ] OneBoson) :
    secondQuantization b U = secondQuantization c U := by
  have hd : Dense (Submodule.span ℂ (Set.range (occupationFockHilbertBasis b)) : Set BosonicFockSpace) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top]
    exact (occupationFockHilbertBasis b).dense_span
  have heq : (secondQuantization b U).toContinuousLinearEquiv.toContinuousLinearMap =
      (secondQuantization c U).toContinuousLinearEquiv.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext_on hd
    rintro v ⟨m,rfl⟩
    rw [occupationFockHilbertBasis_apply]
    change secondQuantization b U (occupationFockVector b m) = secondQuantization c U (occupationFockVector b m)
    rw [secondQuantization_occupation, secondQuantization_other_occupation]
  apply LinearIsometryEquiv.ext
  intro u
  exact congrArg (fun T : BosonicFockSpace →L[ℂ] BosonicFockSpace => T u) heq

@[simp] theorem unitaryImageBasis_refl (b : HilbertBasis J ℂ OneBoson) :
    unitaryImageBasis b (LinearIsometryEquiv.refl ℂ OneBoson) = b := by
  apply DFunLike.ext
  intro j
  rfl

theorem unitaryImageBasis_trans (b : HilbertBasis J ℂ OneBoson)
    (U V : OneBoson ≃ₗᵢ[ℂ] OneBoson) :
    unitaryImageBasis (unitaryImageBasis b U) V = unitaryImageBasis b (U.trans V) := by
  apply DFunLike.ext
  intro j
  rfl

private theorem fockUnitary_eq_of_occupation (b : HilbertBasis J ℂ OneBoson)
    (A B : BosonicFockSpace ≃ₗᵢ[ℂ] BosonicFockSpace)
    (h : ∀ m : J →₀ ℕ, A (occupationFockVector b m) = B (occupationFockVector b m)) : A = B := by
  have hd : Dense (Submodule.span ℂ (Set.range (occupationFockHilbertBasis b)) : Set BosonicFockSpace) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top]
    exact (occupationFockHilbertBasis b).dense_span
  have heq : A.toContinuousLinearEquiv.toContinuousLinearMap = B.toContinuousLinearEquiv.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext_on hd
    rintro v ⟨m,rfl⟩
    rw [occupationFockHilbertBasis_apply]
    exact h m
  apply LinearIsometryEquiv.ext
  intro u
  exact congrArg (fun T : BosonicFockSpace →L[ℂ] BosonicFockSpace => T u) heq

@[simp] theorem secondQuantization_refl (b : HilbertBasis J ℂ OneBoson) :
    secondQuantization b (LinearIsometryEquiv.refl ℂ OneBoson) = LinearIsometryEquiv.refl ℂ BosonicFockSpace := by
  apply fockUnitary_eq_of_occupation b
  intro m
  rw [secondQuantization_occupation, unitaryImageBasis_refl]
  rfl

/-- The induced Fock operators have the same composition order as their
one-particle operators. This supplies the translation group and inverse laws. -/
theorem secondQuantization_trans (b : HilbertBasis J ℂ OneBoson)
    (U V : OneBoson ≃ₗᵢ[ℂ] OneBoson) :
    secondQuantization b (U.trans V) = (secondQuantization b U).trans (secondQuantization b V) := by
  apply fockUnitary_eq_of_occupation b
  intro m
  change secondQuantization b (U.trans V) (occupationFockVector b m) =
    secondQuantization b V (secondQuantization b U (occupationFockVector b m))
  rw [secondQuantization_occupation, secondQuantization_occupation,
    secondQuantization_other_occupation, unitaryImageBasis_trans]

@[simp] theorem secondQuantization_symm (b : HilbertBasis J ℂ OneBoson)
    (U : OneBoson ≃ₗᵢ[ℂ] OneBoson) : secondQuantization b U.symm = (secondQuantization b U).symm := by
  have hU : U.trans U.symm = LinearIsometryEquiv.refl ℂ OneBoson := by
    apply LinearIsometryEquiv.ext
    intro f
    exact U.symm_apply_apply f
  apply LinearIsometryEquiv.ext
  intro u
  have h := congrArg (fun T : BosonicFockSpace ≃ₗᵢ[ℂ] BosonicFockSpace => T ((secondQuantization b U).symm u))
    (secondQuantization_trans b U U.symm)
  rw [hU, secondQuantization_refl,
    LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply] at h
  exact h.symm

end Spatial.Bosons

end
end

section

/-! Finite tensor products of a one-particle unitary on the original L²
configuration space. This supplies per-coordinate Fourier transforms and dilations. -/
noncomputable section
open scoped InnerProductSpace Classical
namespace Spatial.Bosons
variable {J K : Type*}

private theorem continuousMultilinear_eq_of_mode_basis {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] (b : HilbertBasis J ℂ OneBoson) (n : ℕ)
    (F G : ContinuousMultilinearMap ℂ (fun _ : Fin n => OneBoson) E)
    (h : ∀ s : Fin n → J, F (fun i => b (s i)) = G (fun i => b (s i))) : F = G := by
  have hd : Dense (Submodule.span ℂ (Set.range b) : Set OneBoson) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top]
    exact b.dense_span
  have hfactor (s : Finset (Fin n)) : ∀ f : Fin n → OneBoson,
      (∀ i, i ∉ s → ∃ j, f i = b j) → F f = G f := by
    induction s using Finset.induction with
    | empty =>
      intro f hf
      choose j hj using (fun i => hf i (Finset.notMem_empty i))
      rw [show f = fun i => b (j i) from funext hj]
      exact h j
    | @insert i s hi ih =>
      intro f hf
      let L := F.toContinuousLinearMap f i
      let M := G.toContinuousLinearMap f i
      have heq : L = M := by
        apply ContinuousLinearMap.ext_on hd
        rintro x ⟨j,rfl⟩
        change F (Function.update f i (b j)) = G (Function.update f i (b j))
        apply ih
        intro k hk
        by_cases hki : k = i
        · subst k
          exact ⟨j,by simp⟩
        · rw [Function.update_of_ne hki]
          exact hf k (by simp [hki,hk])
      have hx := congrArg (fun T : OneBoson →L[ℂ] E => T (f i)) heq
      change F (Function.update f i (f i)) = G (Function.update f i (f i)) at hx
      simpa only [Function.update_eq_self] using hx
  apply DFunLike.ext
  intro f
  exact hfactor Finset.univ f (by simp)

/-- The existing raw product Hilbert bases give the finite tensor unitary on
exactly the original configuration L² space, including the empty product. -/
def configurationUnitary (b : HilbertBasis J ℂ OneBoson) (U : OneBoson ≃ₗᵢ[ℂ] OneBoson) (n : ℕ) :
    AmbientSector n ≃ₗᵢ[ℂ] AmbientSector n :=
  (rawTensorHilbertBasis b n).repr.trans (rawTensorHilbertBasis (unitaryImageBasis b U) n).repr.symm

theorem configurationUnitary_coordinates (b : HilbertBasis J ℂ OneBoson)
    (U : OneBoson ≃ₗᵢ[ℂ] OneBoson) (n : ℕ) (u : AmbientSector n) :
    (rawTensorHilbertBasis (unitaryImageBasis b U) n).repr (configurationUnitary b U n u) =
      (rawTensorHilbertBasis b n).repr u :=
  (rawTensorHilbertBasis (unitaryImageBasis b U) n).repr.apply_symm_apply _

private theorem configurationUnitary_basis (b : HilbertBasis J ℂ OneBoson)
    (U : OneBoson ≃ₗᵢ[ℂ] OneBoson) (n : ℕ) (s : Fin n → J) :
    configurationUnitary b U n (rawTensor n (fun i => b (s i))) =
      rawTensor n (fun i => U (b (s i))) := by
  have h : configurationUnitary b U n (rawTensorHilbertBasis b n s) =
      rawTensorHilbertBasis (unitaryImageBasis b U) n s := by
    apply (rawTensorHilbertBasis (unitaryImageBasis b U) n).repr.injective
    rw [configurationUnitary_coordinates, HilbertBasis.repr_self, HilbertBasis.repr_self]
  simpa only [rawTensorHilbertBasis_apply, unitaryImageBasis_apply] using h

/-- Literal action on arbitrary represented product tensors. Thus U=physical
Fourier is exactly the coordinatewise physical Fourier transform. -/
theorem configurationUnitary_rawTensor (b : HilbertBasis J ℂ OneBoson)
    (U : OneBoson ≃ₗᵢ[ℂ] OneBoson) (n : ℕ) (f : Fin n → OneBoson) :
    configurationUnitary b U n (rawTensor n f) = rawTensor n (fun i => U (f i)) := by
  let F := (configurationUnitary b U n).toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
    (rawTensorContinuous n)
  let G := (rawTensorContinuous n).compContinuousLinearMap (fun _ => U.toContinuousLinearEquiv.toContinuousLinearMap)
  have heq : F = G := by
    apply continuousMultilinear_eq_of_mode_basis b n F G
    intro s
    exact configurationUnitary_basis b U n s
  exact congrArg (fun T : ContinuousMultilinearMap ℂ (fun _ : Fin n => OneBoson) (AmbientSector n) => T f) heq

theorem configurationUnitary_basis_independent (b : HilbertBasis J ℂ OneBoson)
    (c : HilbertBasis K ℂ OneBoson) (U : OneBoson ≃ₗᵢ[ℂ] OneBoson) (n : ℕ) :
    configurationUnitary b U n = configurationUnitary c U n := by
  have hd : Dense (Submodule.span ℂ (Set.range (rawTensorHilbertBasis b n)) : Set (AmbientSector n)) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top]
    exact (rawTensorHilbertBasis b n).dense_span
  have heq : (configurationUnitary b U n).toContinuousLinearEquiv.toContinuousLinearMap =
      (configurationUnitary c U n).toContinuousLinearEquiv.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext_on hd
    rintro v ⟨s,rfl⟩
    rw [rawTensorHilbertBasis_apply]
    change configurationUnitary b U n (rawTensor n (fun i => b (s i))) =
      configurationUnitary c U n (rawTensor n (fun i => b (s i)))
    rw [configurationUnitary_rawTensor, configurationUnitary_rawTensor]
  apply LinearIsometryEquiv.ext
  intro u
  exact congrArg (fun T : AmbientSector n →L[ℂ] AmbientSector n => T u) heq

/-- The tensor unitary commutes with permutations on the full configuration space. -/
theorem configurationUnitary_permutation (b : HilbertBasis J ℂ OneBoson)
    (U : OneBoson ≃ₗᵢ[ℂ] OneBoson) (n : ℕ) (τ : Equiv.Perm (Fin n)) (u : AmbientSector n) :
    configurationUnitary b U n (permutationL2 n τ u) = permutationL2 n τ (configurationUnitary b U n u) := by
  have hd : Dense (Submodule.span ℂ (Set.range (rawTensorHilbertBasis b n)) : Set (AmbientSector n)) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top]
    exact (rawTensorHilbertBasis b n).dense_span
  have heq : (configurationUnitary b U n).toContinuousLinearEquiv.toContinuousLinearMap.comp
      (permutationL2 n τ).toContinuousLinearMap =
      (permutationL2 n τ).toContinuousLinearMap.comp (configurationUnitary b U n).toContinuousLinearEquiv.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext_on hd
    rintro v ⟨s,rfl⟩
    rw [rawTensorHilbertBasis_apply]
    change configurationUnitary b U n (permutationL2 n τ (rawTensor n (fun i => b (s i)))) =
      permutationL2 n τ (configurationUnitary b U n (rawTensor n (fun i => b (s i))))
    rw [rawTensor_permutation, configurationUnitary_rawTensor,
      configurationUnitary_rawTensor, rawTensor_permutation]
  exact congrArg (fun T : AmbientSector n →L[ℂ] AmbientSector n => T u) heq

theorem configurationUnitary_symmetrizer (b : HilbertBasis J ℂ OneBoson)
    (U : OneBoson ≃ₗᵢ[ℂ] OneBoson) (n : ℕ) (u : AmbientSector n) :
    configurationUnitary b U n (symmetrizer n u) = symmetrizer n (configurationUnitary b U n u) := by
  rw [symmetrizer_apply, map_smul, map_sum, symmetrizer_apply]
  simp_rw [configurationUnitary_permutation]

/-- The exact normalized occupation kernel is the symmetric restriction of
this finite tensor unitary, with no change in factorial normalization. -/
theorem configurationUnitary_occupationKernel (b : HilbertBasis J ℂ OneBoson)
    (U : OneBoson ≃ₗᵢ[ℂ] OneBoson) (n : ℕ) (m : OccupationSectorIndex J n) :
    configurationUnitary b U n (occupationKernelVector b n m) =
      occupationKernelVector (unitaryImageBasis b U) n m := by
  unfold occupationKernelVector
  rw [map_smul, configurationUnitary_symmetrizer, configurationUnitary_rawTensor]
  simp only [unitaryImageBasis_apply]

private theorem configurationUnitary_kernelFixed (b : HilbertBasis J ℂ OneBoson)
    (U : OneBoson ≃ₗᵢ[ℂ] OneBoson) (n : ℕ) (u : kernelFixed (E := ℂ) n) :
    configurationUnitary b U n u.val ∈ kernelFixed (E := ℂ) n := by
  apply (ordinaryKernelFixed_iff n _).mpr
  have hu : ∀ τ, permutationL2 n τ u.val = u.val := (ordinaryKernelFixed_iff n u.val).mp u.property
  change ∀ τ, permutationL2 n τ (configurationUnitary b U n u.val) = configurationUnitary b U n u.val
  intro τ
  rw [← configurationUnitary_permutation, hu τ]

private theorem configurationUnitary_symm_kernelFixed (b : HilbertBasis J ℂ OneBoson)
    (U : OneBoson ≃ₗᵢ[ℂ] OneBoson) (n : ℕ) (u : kernelFixed (E := ℂ) n) :
    (configurationUnitary b U n).symm u.val ∈ kernelFixed (E := ℂ) n := by
  apply (ordinaryKernelFixed_iff n _).mpr
  have hu : ∀ τ, permutationL2 n τ u.val = u.val := (ordinaryKernelFixed_iff n u.val).mp u.property
  change ∀ τ, permutationL2 n τ ((configurationUnitary b U n).symm u.val) = (configurationUnitary b U n).symm u.val
  intro τ
  apply (configurationUnitary b U n).injective
  rw [configurationUnitary_permutation, LinearIsometryEquiv.apply_symm_apply, hu τ]

private def kernelConfigurationUnitary (b : HilbertBasis J ℂ OneBoson)
    (U : OneBoson ≃ₗᵢ[ℂ] OneBoson) (n : ℕ) : kernelFixed (E := ℂ) n ≃ₗᵢ[ℂ] kernelFixed (E := ℂ) n where
  toFun u := ⟨configurationUnitary b U n u.val, configurationUnitary_kernelFixed b U n u⟩
  invFun u := ⟨(configurationUnitary b U n).symm u.val, configurationUnitary_symm_kernelFixed b U n u⟩
  left_inv u := Subtype.ext ((configurationUnitary b U n).symm_apply_apply u.val)
  right_inv u := Subtype.ext ((configurationUnitary b U n).apply_symm_apply u.val)
  map_add' u v := Subtype.ext ((configurationUnitary b U n).map_add u.val v.val)
  map_smul' c u := Subtype.ext ((configurationUnitary b U n).map_smul c u.val)
  norm_map' u := (configurationUnitary b U n).norm_map u.val

/-- The finite tensor unitary restricted to the original symmetric sector,
using the original scalar-vacuum equivalence at n=0. -/
def sectorUnitary (b : HilbertBasis J ℂ OneBoson) (U : OneBoson ≃ₗᵢ[ℂ] OneBoson) (n : ℕ) :
    Sector n ≃ₗᵢ[ℂ] Sector n :=
  ((ordinarySectorKernel n).trans (kernelConfigurationUnitary b U n)).trans (ordinarySectorKernel n).symm

theorem sectorUnitary_kernel (b : HilbertBasis J ℂ OneBoson)
    (U : OneBoson ≃ₗᵢ[ℂ] OneBoson) (n : ℕ) (u : Sector n) :
    (ordinarySectorKernel n (sectorUnitary b U n u) : AmbientSector n) =
      configurationUnitary b U n (ordinarySectorKernel n u) :=
  congrArg Subtype.val ((ordinarySectorKernel n).apply_symm_apply _)

theorem sectorUnitary_occupation (b : HilbertBasis J ℂ OneBoson)
    (U : OneBoson ≃ₗᵢ[ℂ] OneBoson) (n : ℕ) (m : OccupationSectorIndex J n) :
    sectorUnitary b U n (occupationSectorVector b n m) = occupationSectorVector (unitaryImageBasis b U) n m := by
  apply (ordinarySectorKernel n).injective
  apply Subtype.ext
  rw [sectorUnitary_kernel, occupationSectorVector_kernel,
    occupationSectorVector_kernel, configurationUnitary_occupationKernel]

/-- The occupation construction Γ(U) is exactly the direct sum of the
coordinatewise tensor unitaries on the original symmetric sectors. -/
theorem secondQuantization_sector (b : HilbertBasis J ℂ OneBoson)
    (U : OneBoson ≃ₗᵢ[ℂ] OneBoson) (u : BosonicFockSpace) (n : ℕ) :
    secondQuantization b U u n = sectorUnitary b U n (u n) := by
  have hz : secondQuantization b U u n - sectorUnitary b U n (u n) = 0 := by
    apply occupationSectorVector_total (unitaryImageBasis b U) n
    intro m
    rw [inner_sub_right]
    have hL := occupation_coordinate_sector (unitaryImageBasis b U) n m (secondQuantization b U u)
    rw [secondQuantization_coordinates, occupation_coordinate_sector b n m u] at hL
    have hR := (sectorUnitary b U n).inner_map_map (occupationSectorVector b n m) (u n)
    rw [sectorUnitary_occupation] at hR
    exact sub_eq_zero.mpr (hL.symm.trans hR.symm)
  exact sub_eq_zero.mp hz

theorem secondQuantization_configuration (b : HilbertBasis J ℂ OneBoson)
    (U : OneBoson ≃ₗᵢ[ℂ] OneBoson) (u : BosonicFockSpace) (n : ℕ) :
    (ordinarySectorKernel n (secondQuantization b U u n) : AmbientSector n) =
      configurationUnitary b U n (ordinarySectorKernel n (u n)) := by
  rw [secondQuantization_sector, sectorUnitary_kernel]

/-- Physical Fourier transform in every configuration coordinate, using the
project's already verified one-particle normalization. -/
def configurationPhysicalFourier (b : HilbertBasis J ℂ OneBoson) (n : ℕ) :
    AmbientSector n ≃ₗᵢ[ℂ] AmbientSector n :=
  configurationUnitary b (Spatial.Analysis.physicalFourierUnitary (H := ℂ)) n

theorem configurationPhysicalFourier_rawTensor (b : HilbertBasis J ℂ OneBoson)
    (n : ℕ) (f : Fin n → OneBoson) :
    configurationPhysicalFourier b n (rawTensor n f) =
      rawTensor n (fun i => Spatial.Analysis.physicalFourierUnitary (f i)) :=
  configurationUnitary_rawTensor b _ n f

/-- The actual Fock Fourier transform, preserving the original Fock carrier. -/
def fockPhysicalFourier (b : HilbertBasis J ℂ OneBoson) : BosonicFockSpace ≃ₗᵢ[ℂ] BosonicFockSpace :=
  secondQuantization b (Spatial.Analysis.physicalFourierUnitary (H := ℂ))

theorem fockPhysicalFourier_configuration (b : HilbertBasis J ℂ OneBoson) (u : BosonicFockSpace) (n : ℕ) :
    (ordinarySectorKernel n (fockPhysicalFourier b u n) : AmbientSector n) =
      configurationPhysicalFourier b n (ordinarySectorKernel n (u n)) :=
  secondQuantization_configuration b _ u n

end Spatial.Bosons

end
end
