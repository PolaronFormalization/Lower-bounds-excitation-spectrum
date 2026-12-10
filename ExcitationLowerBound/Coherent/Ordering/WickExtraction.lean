import ExcitationLowerBound.Coherent.Ordering.FiniteCCRCanonicalLabels
import ExcitationLowerBound.Coherent.Ordering.GroupedWickOrdering
import StrongCoupling.Spatial.Fourier.ProductContraction
import StrongCoupling.Spatial.Probability.FiniteCutoffCompression

/-!
# Wick Extraction
-/

section

/-! Reindex each actual native history mode sum into a canonical partial
trace. The two independent tensor-slot symmetries are explicit hypotheses. -/
noncomputable section
open scoped BigOperators InnerProductSpace Classical
namespace Spatial.Analysis
open Spatial.Bosons
variable {J : Type*} {d : ℕ}

/-- Original orthonormal-mode contraction weights are the exact simultaneous
Kronecker constraint, including the empty tuple. -/
theorem pairedRetainedModes_weight (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson)
    (r : ℕ) (a c : Fin r → Fin d) :
    (List.zipWith (fun f g : OneBoson => ⟪f,g⟫_ℂ)
      (List.ofFn (fun j => b (Sum.inl (a j))))
      (List.ofFn (fun j => b (Sum.inl (c j))))).prod = if a=c then (1:ℂ) else 0 := by
  induction r with
  | zero => simp [Subsingleton.elim a c]
  | succ r ih =>
    rw [List.ofFn_succ,List.ofFn_succ,List.zipWith_cons_cons,List.prod_cons,ih]
    have ho := orthonormal_iff_ite.mp b.orthonormal (Sum.inl (a 0)) (Sum.inl (c 0))
    simp only [Sum.inl.injEq] at ho
    rw [ho]
    have he : a=c ↔ a 0=c 0 ∧ (fun j : Fin r => a j.succ)=(fun j : Fin r => c j.succ) := by
      constructor
      · intro h; subst c; exact ⟨rfl,rfl⟩
      · rintro ⟨h0,ht⟩
        funext j
        exact Fin.cases h0 (fun j => congrFun ht j) j
    by_cases h0 : a 0=c 0 <;>
      by_cases ht : (fun j : Fin r => a j.succ)=(fun j : Fin r => c j.succ) <;> simp [h0,ht,he]

/-- Reindex a tuple by an actual original slot permutation. -/
def ccrTuplePermutation {A : Type*} {p : ℕ} (σ : Equiv.Perm (Fin p)) :
    (Fin p → A) ≃ (Fin p → A) where
  toFun F := F ∘ σ.symm
  invFun F := F ∘ σ
  left_inv F := by funext j; exact congrArg F (σ.symm_apply_apply j)
  right_inv F := by funext j; exact congrArg F (σ.apply_symm_apply j)

/-- Actual original-mode term after the history's paired/surviving slot
permutations. Its contraction scalar is exactly the orthonormal constraint. -/
theorem finiteModeHistoryLabelTerm_reindexed
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (n r : ℕ)
    (B : AmbientSector (n+r) →L[ℂ] AmbientSector (n+r))
    (hleft : ∀ (σ : Equiv.Perm (Fin (n+r))) v, permutationL2 (n+r) σ (B v) = B v)
    (hright : ∀ (σ : Equiv.Perm (Fin (n+r))) v, B (permutationL2 (n+r) σ v) = B v)
    (c : FinitePositionalContraction (n+r) (n+r))
    (hr : finitePositionalContractionOrder (n+r) (n+r) c=r)
    (a a' : Fin r → Fin d) (I K : Fin n → Fin d) :
    finiteModeHistoryLabelTerm b (n+r) B c
      (prependModeIndices n r a I ∘ (finiteHistoryCreatorPermutation (n+r) (n+r) c).symm)
      (prependModeIndices n r a' K ∘ (finiteHistoryAnnihilatorPermutation (n+r) (n+r) c).symm) =
      retainedTensorMatrix b (n+r) B (prependModeIndices n r a I) (prependModeIndices n r a' K) •
        ((if a'=a then (1:ℂ) else 0) •
          (finiteParticleCreationWord (List.ofFn (fun j => b (Sum.inl (I j)))) *
            finiteParticleAnnihilationWord (List.ofFn (fun j => b (Sum.inl (K j)))))) := by
  have hc := finiteHistoryCreatorPermutation_split n r c hr a I (fun j => b (Sum.inl j))
  have ha := finiteHistoryAnnihilatorPermutation_split n r c hr a' K (fun j => b (Sum.inl j))
  unfold finiteModeHistoryLabelTerm
  dsimp only
  rw [retainedTensorMatrix_permutation b (n+r) B hleft hright]
  simp only [Function.comp_def] at hc ha ⊢
  rw [hc.1,hc.2,ha.1,ha.2,pairedRetainedModes_weight]

/-- Each actual history mode sum equals the single canonical r-contraction,
prior to alpha scaling. The source matrix and native words are unchanged. -/
theorem finiteModePositionalContraction_eq_canonical
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (n r : ℕ)
    (B : AmbientSector (n+r) →L[ℂ] AmbientSector (n+r))
    (hleft : ∀ (σ : Equiv.Perm (Fin (n+r))) v, permutationL2 (n+r) σ (B v) = B v)
    (hright : ∀ (σ : Equiv.Perm (Fin (n+r))) v, B (permutationL2 (n+r) σ v) = B v)
    (c : FinitePositionalContraction (n+r) (n+r))
    (hr : finitePositionalContractionOrder (n+r) (n+r) c=r) :
    finiteModePositionalContraction b (n+r) B c =
      ∑ I : Fin n → Fin d, ∑ K : Fin n → Fin d, ∑ a : Fin r → Fin d,
        retainedTensorMatrix b (n+r) B (prependModeIndices n r a I) (prependModeIndices n r a K) •
          (finiteParticleCreationWord (List.ofFn (fun j => b (Sum.inl (I j)))) *
            finiteParticleAnnihilationWord (List.ofFn (fun j => b (Sum.inl (K j))))) := by
  rw [finiteModePositionalContraction_eq_label_sum]
  let ec := (prependModeEquiv (d := d) n r).trans
    (ccrTuplePermutation (finiteHistoryCreatorPermutation (n+r) (n+r) c))
  let ea := (prependModeEquiv (d := d) n r).trans
    (ccrTuplePermutation (finiteHistoryAnnihilatorPermutation (n+r) (n+r) c))
  let F := finiteModeHistoryLabelTerm b (n+r) B c
  have hs : (∑ I, ∑ K, F I K) =
      ∑ x : (Fin r → Fin d) × (Fin n → Fin d),
        ∑ y : (Fin r → Fin d) × (Fin n → Fin d), F (ec x) (ea y) := by
    rw [←ec.sum_comp (fun I => ∑ K, F I K)]
    apply Finset.sum_congr rfl
    intro x hx
    exact (ea.sum_comp (fun K => F (ec x) K)).symm
  rw [hs]
  have he (x y : (Fin r → Fin d) × (Fin n → Fin d)) :
      F (ec x) (ea y) =
        retainedTensorMatrix b (n+r) B (prependModeIndices n r x.1 x.2) (prependModeIndices n r y.1 y.2) •
          ((if y.1=x.1 then (1:ℂ) else 0) •
            (finiteParticleCreationWord (List.ofFn (fun j => b (Sum.inl (x.2 j)))) *
              finiteParticleAnnihilationWord (List.ofFn (fun j => b (Sum.inl (y.2 j)))))) :=
    finiteModeHistoryLabelTerm_reindexed b n r B hleft hright c hr x.1 y.1 x.2 y.2
  simp_rw [he,Fintype.sum_prod_type]
  have hsum (a : Fin r → Fin d) (I : Fin n → Fin d) :
      (∑ a' : Fin r → Fin d, ∑ K : Fin n → Fin d,
        retainedTensorMatrix b (n+r) B (prependModeIndices n r a I) (prependModeIndices n r a' K) •
          ((if a'=a then (1:ℂ) else 0) •
            (finiteParticleCreationWord (List.ofFn (fun j => b (Sum.inl (I j)))) *
              finiteParticleAnnihilationWord (List.ofFn (fun j => b (Sum.inl (K j))))))) =
      ∑ K : Fin n → Fin d,
        retainedTensorMatrix b (n+r) B (prependModeIndices n r a I) (prependModeIndices n r a K) •
          (finiteParticleCreationWord (List.ofFn (fun j => b (Sum.inl (I j)))) *
            finiteParticleAnnihilationWord (List.ofFn (fun j => b (Sum.inl (K j))))) := by
    rw [Finset.sum_comm]
    simp only [ite_smul,one_smul,zero_smul,smul_ite,smul_zero,
      Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  simp_rw [hsum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro I hI
  exact Finset.sum_comm

/-- Each source history contributes precisely alpha^{-2r} times the original
partial-trace Wick expression. -/
theorem finiteModePositionalContraction_partialTraceWick
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (α : ℝ) (n r : ℕ)
    (B : AmbientSector (n+r) →L[ℂ] AmbientSector (n+r))
    (hleft : ∀ (σ : Equiv.Perm (Fin (n+r))) v, permutationL2 (n+r) σ (B v) = B v)
    (hright : ∀ (σ : Equiv.Perm (Fin (n+r))) v, B (permutationL2 (n+r) σ v) = B v)
    (c : FinitePositionalContraction (n+r) (n+r))
    (hr : finitePositionalContractionOrder (n+r) (n+r) c=r) :
    ((α:ℂ)⁻¹)^(2*(n+r)) • finiteModePositionalContraction b (n+r) B c =
      ((α:ℂ)⁻¹)^(2*r) • finiteModeWickExpression b α n (retainedConfigurationPartialTrace b n r B) := by
  rw [finiteModePositionalContraction_eq_canonical b n r B hleft hright c hr]
  exact finiteModeCanonicalContraction_eq_partialTraceWick b α n r B

end Spatial.Analysis

end
end

section

/-! Native Wick pairings and their original configuration-sector contractions.
The annihilation words below act on the existing finite-particle domain. -/
noncomputable section
open scoped BigOperators InnerProductSpace Classical
namespace Spatial.Analysis
open Spatial.Bosons
variable {J : Type*} {d : ℕ}

/-- Moving the actual creator word across the inner product leaves precisely
the two original annihilation words, in the source order. -/
theorem finiteParticle_wickWord_pairing (fs gs : List OneBoson)
    (u v : finiteSectorDomain Sector) :
    ⟪u.val,((finiteParticleCreationWord fs * finiteParticleAnnihilationWord gs) v).val⟫_ℂ =
      ⟪(finiteParticleAnnihilationWord fs u).val,
        (finiteParticleAnnihilationWord gs v).val⟫_ℂ := by
  exact (inner_conj_symm _ _).symm.trans
    ((congrArg (starRingEnd ℂ) (finiteParticleCreationWord_pairing fs
      (finiteParticleAnnihilationWord gs v) u)).trans (inner_conj_symm _ _))

/-- Exact mixed quadratic Wick identity before regrouping configuration
coordinates. In particular this applies without a self-adjointness assumption. -/
theorem finiteModeWickExpression_pairing
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (α : ℝ) (k : ℕ)
    (B : AmbientSector k →L[ℂ] AmbientSector k) (u v : finiteSectorDomain Sector) :
    ⟪u.val,(finiteModeWickExpression b α k B v).val⟫_ℂ =
      ((α:ℂ)⁻¹)^(2*k) * ∑ I : Fin k → Fin d, ∑ K : Fin k → Fin d,
        retainedTensorMatrix b k B I K *
          ⟪(finiteParticleAnnihilationWord (List.ofFn (fun j => b (Sum.inl (I j)))) u).val,
            (finiteParticleAnnihilationWord (List.ofFn (fun j => b (Sum.inl (K j)))) v).val⟫_ℂ := by
  unfold finiteModeWickExpression
  simp only [LinearMap.smul_apply,LinearMap.sum_apply,Submodule.coe_smul,Submodule.coe_sum,
    inner_smul_right,inner_sum,finiteParticle_wickWord_pairing]

/-- The native finite-particle annihilator has the original sector action. -/
theorem finiteParticleAnnihilation_sector (f : OneBoson)
    (u : finiteSectorDomain Sector) (n : ℕ) :
    (finiteParticleAnnihilation f u).val n =
      sectorAnnihilation ordinarySectorKernel (ordinaryKernel f) n (u.val (n+1)) := by
  exact maximalSectorAnnihilation_apply _ (ccrFiniteAnnihilationInput f u) n

/-- Its physical configuration action carries the original sqrt(n+1). -/
theorem finiteParticleAnnihilation_physicalSector (f : OneBoson)
    (u : finiteSectorDomain Sector) (n : ℕ) :
    SpatialInteraction.physicalSector n ((finiteParticleAnnihilation f u).val n) =
      (Real.sqrt ((n+1:ℕ):ℝ):ℂ) • kernelAnnihilationRaw (ordinaryKernel f) n
        (SpatialInteraction.physicalSector (n+1) (u.val (n+1))) := by
  rw [finiteParticleAnnihilation_sector]
  rw [←ordinarySectorKernel_physicalSector n]
  change (ordinarySectorKernel n
    ((ordinarySectorKernel n).symm (kernelAnnihilation (ordinaryKernel f) n
      (ordinarySectorKernel (n+1) (u.val (n+1))))) : AmbientSector n) = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  rw [kernelAnnihilation_value,ordinarySectorKernel_physicalSector]

/-- Raw creation and contraction are the actual bounded adjoint pair. -/
theorem kernelAnnihilationRaw_eq_creation_adjoint (f : OneBoson) (n : ℕ) :
    kernelAnnihilationRaw (ordinaryKernel f) n =
      (kernelCreationRaw (ordinaryKernel f) n).adjoint := by
  have h := (ContinuousLinearMap.eq_adjoint_iff
    (kernelCreationRaw (ordinaryKernel f) n)
    (kernelAnnihilationRaw (ordinaryKernel f) n)).mpr (kernelRaw_pairing _ _)
  have hh := congrArg ContinuousLinearMap.adjoint h
  simpa only [ContinuousLinearMap.adjoint_adjoint] using hh.symm

/-- Exact falling-factorial coefficient of every original retained-mode
annihilation word, expressed in the audited raw insertion adjoints. -/
theorem finiteParticleAnnihilationWord_retained_physicalSector
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (n k : ℕ)
    (I : Fin k → Fin d) (u : finiteSectorDomain Sector) :
    SpatialInteraction.physicalSector n
      ((finiteParticleAnnihilationWord (List.ofFn (fun j => b (Sum.inl (I j)))) u).val n) =
      (Real.sqrt ((n+k).descFactorial k:ℝ):ℂ) •
        (retainedTensorInsertion b n k I).adjoint
          (SpatialInteraction.physicalSector (n+k) (u.val (n+k))) := by
  induction k generalizing u with
  | zero => simp [finiteParticleAnnihilationWord,retainedTensorInsertion,ContinuousLinearMap.adjoint_id]
  | succ k ih =>
    simp only [List.ofFn_succ,finiteParticleAnnihilationWord]
    change SpatialInteraction.physicalSector n
      ((finiteParticleAnnihilationWord (List.ofFn (fun j => b (Sum.inl (I j.succ))))
        (finiteParticleAnnihilation (b (Sum.inl (I 0))) u)).val n) = _
    rw [ih,finiteParticleAnnihilation_physicalSector,map_smul,smul_smul]
    have hs : (Real.sqrt ((n+k).descFactorial k:ℝ):ℂ) *
        (Real.sqrt ((n+k+1:ℕ):ℝ):ℂ) =
        (Real.sqrt ((n+(k+1)).descFactorial (k+1):ℝ):ℂ) := by
      conv_rhs => rw [show n+(k+1) = (n+k)+1 by omega,
        Nat.succ_descFactorial_succ,Nat.cast_mul,
        Real.sqrt_mul (Nat.cast_nonneg _),Complex.ofReal_mul]
      exact mul_comm _ _
    rw [hs,retainedTensorInsertion,ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.comp_apply,←kernelAnnihilationRaw_eq_creation_adjoint]
    rfl

/-- Native annihilation preserves each original hard particle cutoff. -/
theorem finiteParticleAnnihilation_cutoff (f : OneBoson) (N : ℕ)
    (u : finiteSectorDomain Sector) (hu : cutoff Sector N u.val = u.val) :
    cutoff Sector N (finiteParticleAnnihilation f u).val =
      (finiteParticleAnnihilation f u).val := by
  ext n
  rw [cutoff_apply]
  split_ifs with hn
  · rfl
  · have hz : u.val (n+1) = 0 := by
      have h := congrArg (fun v : BosonicFockSpace => v (n+1)) hu
      rw [cutoff_apply,ite_eq_right (by omega)] at h
      exact h.symm
    rw [finiteParticleAnnihilation_sector,hz,map_zero]

/-- Every original annihilation word preserves the same hard cutoff. -/
theorem finiteParticleAnnihilationWord_cutoff (fs : List OneBoson) (N : ℕ)
    (u : finiteSectorDomain Sector) (hu : cutoff Sector N u.val = u.val) :
    cutoff Sector N (finiteParticleAnnihilationWord fs u).val =
      (finiteParticleAnnihilationWord fs u).val := by
  induction fs generalizing u with
  | nil => exact hu
  | cons f fs ih => exact ih _ (finiteParticleAnnihilation_cutoff f N u hu)

/-- The annihilation word has exactly the original extraction coefficient
when tested in its actual retained modes. All alpha factors are explicit. -/
theorem finiteParticleAnnihilationWord_retained_extraction
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (α : ℝ) (k N : ℕ)
    (I : Fin k → Fin d) (u : finiteSectorDomain Sector) (m : Fin (N+1)) :
    ((α⁻¹^k:ℝ):ℂ) • SpatialInteraction.physicalSector m.val
      ((finiteParticleAnnihilationWord (List.ofFn (fun j => b (Sum.inl (I j)))) u).val m.val) =
      (retainedTensorInsertion b m.val k I).adjoint (finiteCutoffExtraction α k N u.val m) := by
  rw [finiteParticleAnnihilationWord_retained_physicalSector,
    finiteCutoffExtraction_apply,map_smul,smul_smul]
  rw [finiteExtractionCoefficient,Complex.ofReal_mul]

/-- Finite physical-sector decomposition of the original Fock pairing. -/
theorem cutoff_physicalSector_pairing (N : ℕ) (u v : BosonicFockSpace)
    (hu : cutoff Sector N u = u) :
    ⟪u,v⟫_ℂ = ∑ m : Fin (N+1),
      ⟪SpatialInteraction.physicalSector m.val (u m.val),SpatialInteraction.physicalSector m.val (v m.val)⟫_ℂ := by
  simp only [LinearIsometry.inner_map_map]
  rw [Fin.sum_univ_eq_sum_range (fun n => ⟪u n,v n⟫_ℂ)]
  calc
    _ = ⟪cutoff Sector N u,v⟫_ℂ := congrArg (fun w => ⟪w,v⟫_ℂ) hu.symm
    _ = _ := by rw [cutoff_sum,sum_inner]; simp only [lp.inner_single_left]

/-- The source Wick scaling is precisely the two extraction scalings. -/
theorem extraction_scaling_inner {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (α : ℝ) (k : ℕ) (x y : H) :
    ⟪((α⁻¹^k:ℝ):ℂ) • x,((α⁻¹^k:ℝ):ℂ) • y⟫_ℂ =
      ((α:ℂ)⁻¹)^(2*k) * ⟪x,y⟫_ℂ := by
  rw [inner_smul_left,inner_smul_right,Complex.conj_ofReal,←mul_assoc]
  have ha : (((α⁻¹^k:ℝ):ℂ) * ((α⁻¹^k:ℝ):ℂ)) = ((α:ℂ)⁻¹)^(2*k) := by
    simp only [Complex.ofReal_pow,Complex.ofReal_inv,←pow_add]
    congr 1
    omega
  rw [ha]

/-- Exact scaled annihilation pairing equals the actual finite extraction
pairing in every retained tensor mode, including degree zero and the vacuum. -/
theorem finiteParticleAnnihilationWord_extraction_pairing
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (α : ℝ) (k N : ℕ)
    (I K : Fin k → Fin d) (u v : finiteSectorDomain Sector)
    (hu : cutoff Sector N u.val = u.val) :
    ((α:ℂ)⁻¹)^(2*k) *
      ⟪(finiteParticleAnnihilationWord (List.ofFn (fun j => b (Sum.inl (I j)))) u).val,
        (finiteParticleAnnihilationWord (List.ofFn (fun j => b (Sum.inl (K j)))) v).val⟫_ℂ =
      ∑ m : Fin (N+1),
        ⟪(retainedTensorInsertion b m.val k I).adjoint (finiteCutoffExtraction α k N u.val m),
          (retainedTensorInsertion b m.val k K).adjoint (finiteCutoffExtraction α k N v.val m)⟫_ℂ := by
  rw [cutoff_physicalSector_pairing N _ _ (finiteParticleAnnihilationWord_cutoff _ N u hu),
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  rw [←finiteParticleAnnihilationWord_retained_extraction,
    ←finiteParticleAnnihilationWord_retained_extraction,extraction_scaling_inner]

/-- The native Wick quadratic form is exactly the original finite extraction
quadratic form, written in the retained tensor matrix. No domain or symmetry
hypothesis on B is inserted. -/
theorem finiteModeWickExpression_extraction_pairing
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (α : ℝ) (k N : ℕ)
    (B : AmbientSector k →L[ℂ] AmbientSector k) (u v : finiteSectorDomain Sector)
    (hu : cutoff Sector N u.val = u.val) :
    ⟪u.val,(finiteModeWickExpression b α k B v).val⟫_ℂ =
      ∑ m : Fin (N+1), ∑ I : Fin k → Fin d, ∑ K : Fin k → Fin d,
        retainedTensorMatrix b k B I K *
          ⟪(retainedTensorInsertion b m.val k I).adjoint (finiteCutoffExtraction α k N u.val m),
            (retainedTensorInsertion b m.val k K).adjoint (finiteCutoffExtraction α k N v.val m)⟫_ℂ := by
  rw [finiteModeWickExpression_pairing,Finset.mul_sum,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro I hI
  rw [Finset.mul_sum,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro K hK
  rw [←Finset.mul_sum,←finiteParticleAnnihilationWord_extraction_pairing b α k N I K u v hu]
  ring

/-- The retained tensor modes are an orthonormal family in the original
full configuration space, without symmetrizing or renormalizing them. -/
theorem retainedTensorMode_orthonormal
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (k : ℕ) :
    Orthonormal ℂ (retainedTensorMode b k) := by
  apply (rawTensor_basis_orthonormal b k).comp
    (fun I : Fin k → Fin d => fun j => Sum.inl (I j))
  intro I K h
  funext j
  exact Sum.inl.inj (congrFun h j)

/-- Retained tensor synthesis with the actual residual configuration
functions as coefficients. This is an original Bochner L² vector. -/
def retainedModeTensorLift
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (k m : ℕ)
    (x : (Fin k → Fin d) → AmbientSector m) :
    MeasureTheory.Lp (AmbientSector k) 2 (sectorMeasure m) :=
  ∑ I, tensorEmbedding (sectorMeasure m) (x I) (retainedTensorMode b k I)

theorem retainedModeTensorLift_pairing
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (k m : ℕ)
    (B : AmbientSector k →L[ℂ] AmbientSector k)
    (x y : (Fin k → Fin d) → AmbientSector m) :
    ⟪retainedModeTensorLift b k m x,
      amplify (sectorMeasure m) B (retainedModeTensorLift b k m y)⟫_ℂ =
      ∑ I, ∑ K, retainedTensorMatrix b k B I K * ⟪x I,y K⟫_ℂ := by
  unfold retainedModeTensorLift
  rw [map_sum,sum_inner]
  apply Finset.sum_congr rfl
  intro I hI
  rw [inner_sum]
  apply Finset.sum_congr rfl
  intro K hK
  rw [amplify_tensor,←contraction_pairing,contraction_tensor,inner_smul_right]
  exact mul_comm _ _

theorem retainedModeTensorLift_norm_sq
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (k m : ℕ)
    (x : (Fin k → Fin d) → AmbientSector m) :
    ‖retainedModeTensorLift b k m x‖^2 = ∑ I, ‖x I‖^2 := by
  have h := retainedModeTensorLift_pairing b k m (ContinuousLinearMap.id ℂ _) x x
  have ho := orthonormal_iff_ite.mp (retainedTensorMode_orthonormal b k)
  have hi : amplify (sectorMeasure m) (ContinuousLinearMap.id ℂ (AmbientSector k))
      (retainedModeTensorLift b k m x) = retainedModeTensorLift b k m x := by
    apply MeasureTheory.Lp.ext
    filter_upwards [amplify_ae (sectorMeasure m) (ContinuousLinearMap.id ℂ (AmbientSector k))
      (retainedModeTensorLift b k m x)] with X hX
    exact hX
  rw [hi] at h
  simp [retainedTensorMatrix,ho,inner_self_eq_norm_sq_to_K] at h
  exact_mod_cast h

/-- Sharp matrix quadratic estimate; the coefficient functions remain in
original configuration L², so amplification has norm at most ||B||. -/
theorem retainedTensorMatrix_quadratic_norm_le
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (k m : ℕ)
    (B : AmbientSector k →L[ℂ] AmbientSector k)
    (x : (Fin k → Fin d) → AmbientSector m) :
    ‖∑ I, ∑ K, retainedTensorMatrix b k B I K * ⟪x I,x K⟫_ℂ‖ ≤
      ‖B‖ * ∑ I, ‖x I‖^2 := by
  rw [←retainedModeTensorLift_pairing]
  let w := retainedModeTensorLift b k m x
  calc
    _ ≤ ‖w‖ * ‖amplify (sectorMeasure m) B w‖ := norm_inner_le_norm _ _
    _ ≤ ‖w‖ * (‖B‖ * ‖w‖) := mul_le_mul_of_nonneg_left
      (((amplify (sectorMeasure m) B).le_opNorm w).trans
        (mul_le_mul_of_nonneg_right (amplify_norm_le _ B) (norm_nonneg w))) (norm_nonneg w)
    _ = ‖B‖ * ‖w‖^2 := by ring
    _ = _ := by rw [retainedModeTensorLift_norm_sq]

/-- Bessel bound for all original retained tensor contraction rows. -/
theorem retainedTensorInsertion_adjoint_sum_norm_sq_le
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (n k : ℕ)
    (w : AmbientSector (n+k)) :
    (∑ I : Fin k → Fin d, ‖(retainedTensorInsertion b n k I).adjoint w‖^2) ≤ ‖w‖^2 := by
  induction k with
  | zero => simp [retainedTensorInsertion,ContinuousLinearMap.adjoint_id]
  | succ k ih =>
    rw [←(Fin.consEquiv (fun _ : Fin (k+1) => Fin d)).sum_comp]
    rw [Fintype.sum_prod_type]
    simp only [retainedTensorInsertion,
      ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.comp_apply,
      ←kernelAnnihilationRaw_eq_creation_adjoint]
    calc
      _ ≤ ∑ j : Fin d, ‖kernelAnnihilationRaw (ordinaryKernel (b (Sum.inl j))) (n+k) w‖^2 :=
        Finset.sum_le_sum (fun j _ => ih _)
      _ = ‖configurationRetainedSlots b {0} w‖^2 :=
        (configurationRetainedSlots_first_norm_sq b (n+k) w).symm
      _ ≤ ‖w‖^2 := pow_le_pow_left₀ (norm_nonneg _) (configurationRetainedSlots_norm_le b _ w) 2

/-- The source C₀^k Wick bound on the actual original cutoff vector. -/
theorem finiteModeWickExpression_cutoff_quadratic_norm_le
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (α C : ℝ) (k N : ℕ)
    (hα : 0 < α) (hC : 0 ≤ C) (hN : (N:ℝ) ≤ C*α^2)
    (B : AmbientSector k →L[ℂ] AmbientSector k) (u : finiteSectorDomain Sector)
    (hu : cutoff Sector N u.val = u.val) :
    ‖⟪u.val,(finiteModeWickExpression b α k B u).val⟫_ℂ‖ ≤
      C^k * ‖B‖ * ‖u.val‖^2 := by
  rw [finiteModeWickExpression_extraction_pairing b α k N B u u hu]
  calc
    _ ≤ ∑ m : Fin (N+1), ‖∑ I : Fin k → Fin d, ∑ K : Fin k → Fin d,
        retainedTensorMatrix b k B I K *
          ⟪(retainedTensorInsertion b m.val k I).adjoint (finiteCutoffExtraction α k N u.val m),
            (retainedTensorInsertion b m.val k K).adjoint (finiteCutoffExtraction α k N u.val m)⟫_ℂ‖ :=
      norm_sum_le _ _
    _ ≤ ∑ m : Fin (N+1), ‖B‖ * ‖finiteCutoffExtraction α k N u.val m‖^2 := by
      apply Finset.sum_le_sum
      intro m hm
      exact (retainedTensorMatrix_quadratic_norm_le b k m.val B _).trans
        (mul_le_mul_of_nonneg_left (retainedTensorInsertion_adjoint_sum_norm_sq_le b m.val k _) (norm_nonneg B))
    _ = ‖B‖ * ‖finiteCutoffExtraction α k N u.val‖^2 := by
      rw [PiLp.norm_sq_eq_of_L2,Finset.mul_sum]
    _ ≤ ‖B‖ * (C^k * ‖u.val‖^2) := mul_le_mul_of_nonneg_left
      (finiteCutoffExtraction_norm_sq_le α C k N hα hC hN u.val hu) (norm_nonneg B)
    _ = _ := by ring

end Spatial.Analysis

end
end
