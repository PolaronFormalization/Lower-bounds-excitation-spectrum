import ExcitationLowerBound.Coherent.Ordering.CoherentCreationCovariance
import ExcitationLowerBound.Coherent.Ordering.FiniteParticleFieldAlgebra

/-!
# Grouped Wick Ordering
-/

section

/-! Wick expressions and their classical polynomial on the original tensor
and Fock carriers. Ordered tuples use the source symmetric tensor embedding. -/
noncomputable section
open MeasureTheory Filter
open scoped BigOperators InnerProductSpace ComplexConjugate Classical
namespace Spatial.Analysis
open Spatial.Bosons
variable {J : Type*} {d : ℕ}

/-- The original k-fold product of selected one-particle modes. -/
def retainedTensorMode (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (k : ℕ)
    (I : Fin k → Fin d) : AmbientSector k := rawTensor k (fun j => b (Sum.inl (I j)))

/-- Exact finite tensor expansion of a retained classical field. -/
theorem retainedField_tensor_expansion (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson)
    (k : ℕ) (z : Fin d → ℂ) :
    rawTensor k (fun _ => ∑ j : Fin d, z j • b (Sum.inl j)) =
      ∑ I : Fin k → Fin d, (∏ j, z (I j)) • retainedTensorMode b k I := by
  change rawTensorMultilinear k (fun _ => ∑ j : Fin d, z j • b (Sum.inl j)) = _
  rw [(rawTensorMultilinear k).map_sum]
  apply Finset.sum_congr rfl
  intro I hI
  exact (rawTensorMultilinear k).map_smul_univ (fun j => z (I j)) (fun j => b (Sum.inl (I j)))

/-- Literal tensor matrix coefficient; B acts in the original configuration space. -/
def retainedTensorMatrix (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (k : ℕ)
    (B : AmbientSector k →L[ℂ] AmbientSector k) (I J : Fin k → Fin d) : ℂ :=
  ⟪retainedTensorMode b k I,B (retainedTensorMode b k J)⟫_ℂ

theorem retainedField_quadratic_polynomial (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson)
    (k : ℕ) (B : AmbientSector k →L[ℂ] AmbientSector k) (z : Fin d → ℂ) :
    let f := rawTensor k (fun _ => ∑ j : Fin d, z j • b (Sum.inl j))
    ⟪f,B f⟫_ℂ = ∑ I : Fin k → Fin d, ∑ J : Fin k → Fin d,
      retainedTensorMatrix b k B I J * starRingEnd ℂ (∏ j, z (I j)) * (∏ j, z (J j)) := by
  dsimp only
  rw [retainedField_tensor_expansion,map_sum,sum_inner]
  apply Finset.sum_congr rfl
  intro I hI
  rw [inner_sum]
  apply Finset.sum_congr rfl
  intro J hJ
  rw [map_smul,inner_smul_left,inner_smul_right]
  unfold retainedTensorMatrix
  ring

/-- The exact scaled Wick expression from the source, as an endomorphism of
its invariant original finite-particle domain. No number operator is rescaled. -/
def finiteModeWickExpression (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (α : ℝ) (k : ℕ)
    (B : AmbientSector k →L[ℂ] AmbientSector k) : Module.End ℂ (finiteSectorDomain Sector) :=
  ((α:ℂ)⁻¹)^(2*k) • ∑ I : Fin k → Fin d, ∑ J : Fin k → Fin d,
    retainedTensorMatrix b k B I J •
      (finiteParticleCreationWord (List.ofFn (fun j => b (Sum.inl (I j)))) *
        finiteParticleAnnihilationWord (List.ofFn (fun j => b (Sum.inl (J j)))))

/-- The antinormal expression of the same matrix, prior to the source CCR expansion. -/
def finiteModeAntinormalExpression (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (α : ℝ) (k : ℕ)
    (B : AmbientSector k →L[ℂ] AmbientSector k) : Module.End ℂ (finiteSectorDomain Sector) :=
  ((α:ℂ)⁻¹)^(2*k) • ∑ I : Fin k → Fin d, ∑ J : Fin k → Fin d,
    retainedTensorMatrix b k B I J •
      (finiteParticleAnnihilationWord (List.ofFn (fun j => b (Sum.inl (J j))))) *
        finiteParticleCreationWord (List.ofFn (fun j => b (Sum.inl (I j))))

/-- Full source CCR expansion of the antinormal expression, before symmetric
partial-trace grouping. Every contraction remains in the native expression. -/
theorem finiteModeAntinormalExpression_normal_ordering
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (α : ℝ) (k : ℕ)
    (B : AmbientSector k →L[ℂ] AmbientSector k) :
    finiteModeAntinormalExpression b α k B =
      ((α:ℂ)⁻¹)^(2*k) • ∑ I : Fin k → Fin d, ∑ J : Fin k → Fin d,
        retainedTensorMatrix b k B I J • finiteParticleNormalOrdering
          (List.ofFn (fun j => b (Sum.inl (J j)))) (List.ofFn (fun j => b (Sum.inl (I j)))) := by
  unfold finiteModeAntinormalExpression
  simp only [smul_mul_assoc,finiteParticle_normal_ordering]

private theorem creatorMonomial_ofFn (α : ℝ) (k : ℕ) (I : Fin k → Fin d) (z : Fin d → ℂ) :
    ((List.ofFn I).map (fun j => (α:ℂ)*starRingEnd ℂ (z j))).prod =
      (α:ℂ)^k * starRingEnd ℂ (∏ j, z (I j)) := by
  simp only [List.map_ofFn,List.prod_ofFn,Function.comp_def,Finset.prod_mul_distrib,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin,map_prod]

/-- Every degree-k tensor monomial has its actual alpha^{-2k} antinormal
moment on the original finite-particle domain. -/
theorem retainedTensorMonomial_coherent_moment
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (α : ℝ) (hα : 0 < α)
    (k : ℕ) (I J : Fin k → Fin d) (u : finiteSectorDomain Sector) :
    let F := fun z : Fin d → ℂ => starRingEnd ℂ (∏ j, z (I j)) * (∏ j, z (J j)) *
      (‖finiteModeCoherentEvaluation b α u.val z‖^2:ℂ)
    Integrable F ∧ ((α^2/Real.pi)^d:ℂ)*(∫ z, F z) =
      ((α:ℂ)⁻¹)^(2*k) * ⟪u.val,(finiteParticleNormalOrdering
        (List.ofFn (fun j => b (Sum.inl (J j)))) (List.ofFn (fun j => b (Sum.inl (I j)))) u).val⟫_ℂ := by
  let F := fun z : Fin d → ℂ => starRingEnd ℂ (∏ j, z (I j)) * (∏ j, z (J j)) *
    (‖finiteModeCoherentEvaluation b α u.val z‖^2:ℂ)
  let H := fun z : Fin d → ℂ =>
    starRingEnd ℂ (((List.ofFn J).map (fun j => (α:ℂ)*starRingEnd ℂ (z j))).prod) *
      ((List.ofFn I).map (fun j => (α:ℂ)*starRingEnd ℂ (z j))).prod *
        (‖finiteModeCoherentEvaluation b α u.val z‖^2:ℂ)
  have hm := finiteParticle_coherent_antinormal_moment b α hα (List.ofFn J) (List.ofFn I) u
  have ha : (α:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  have he (z : Fin d → ℂ) : ((α:ℂ)⁻¹)^(2*k)*H z = F z := by
    dsimp only [H,F]
    rw [creatorMonomial_ofFn,creatorMonomial_ofFn]
    simp only [map_mul,map_pow,Complex.conj_ofReal,RingHomCompTriple.comp_apply,RingHom.id_apply]
    have hpow : ((α:ℂ)⁻¹)^(2*k) * ((α:ℂ)^k*(α:ℂ)^k) = 1 := by
      rw [←pow_add,show k+k=2*k by omega,inv_pow]
      exact inv_mul_cancel₀ (pow_ne_zero _ ha)
    calc
      _ = (((α:ℂ)⁻¹)^(2*k)*((α:ℂ)^k*(α:ℂ)^k)) *
          (starRingEnd ℂ (∏ j, z (I j)) * (∏ j, z (J j)) *
            (‖finiteModeCoherentEvaluation b α u.val z‖^2:ℂ)) := by ring
      _ = _ := by rw [hpow,one_mul]
  have hi : Integrable F := (hm.1.const_mul (((α:ℂ)⁻¹)^(2*k))).congr (Eventually.of_forall he)
  refine ⟨hi,?_⟩
  calc
    _ = ((α^2/Real.pi)^d:ℂ)*(∫ z, ((α:ℂ)⁻¹)^(2*k)*H z) := by
      congr 1
      exact integral_congr_ae (Eventually.of_forall (fun z => (he z).symm))
    _ = ((α:ℂ)⁻¹)^(2*k) * (((α^2/Real.pi)^d:ℂ)*(∫ z, H z)) := by
      rw [integral_const_mul]
      ring
    _ = _ := by
      rw [hm.2]
      simp only [List.map_ofFn,Function.comp_def]

/-- The exact original classical tensor polynomial has the antinormal Fock
expectation prescribed by the source Gaussian calculation. -/
theorem retainedField_coherent_antinormal_expectation
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (α : ℝ) (hα : 0 < α)
    (k : ℕ) (B : AmbientSector k →L[ℂ] AmbientSector k) (u : finiteSectorDomain Sector) :
    let H := fun z : Fin d → ℂ =>
      let f := rawTensor k (fun _ => ∑ j : Fin d, z j • b (Sum.inl j))
      ⟪f,B f⟫_ℂ * (‖finiteModeCoherentEvaluation b α u.val z‖^2:ℂ)
    Integrable H ∧ ((α^2/Real.pi)^d:ℂ)*(∫ z, H z) =
      ⟪u.val,(finiteModeAntinormalExpression b α k B u).val⟫_ℂ := by
  let F (I J : Fin k → Fin d) := fun z : Fin d → ℂ =>
    starRingEnd ℂ (∏ j, z (I j)) * (∏ j, z (J j)) *
      (‖finiteModeCoherentEvaluation b α u.val z‖^2:ℂ)
  let H := fun z : Fin d → ℂ =>
    let f := rawTensor k (fun _ => ∑ j : Fin d, z j • b (Sum.inl j))
    ⟪f,B f⟫_ℂ * (‖finiteModeCoherentEvaluation b α u.val z‖^2:ℂ)
  have hm (I J : Fin k → Fin d) := retainedTensorMonomial_coherent_moment b α hα k I J u
  have hi (I J : Fin k → Fin d) : Integrable (fun z => retainedTensorMatrix b k B I J * F I J z) :=
    (hm I J).1.const_mul _
  have he (z : Fin d → ℂ) : H z =
      ∑ I : Fin k → Fin d, ∑ J : Fin k → Fin d, retainedTensorMatrix b k B I J * F I J z := by
    dsimp only [H]
    rw [retainedField_quadratic_polynomial,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro I hI
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro J hJ
    dsimp only [F]
    ring
  have hsum : Integrable (fun z => ∑ I : Fin k → Fin d, ∑ J : Fin k → Fin d,
      retainedTensorMatrix b k B I J * F I J z) :=
    integrable_finsetSum _ (fun I _ => integrable_finsetSum _ (fun J _ => hi I J))
  refine ⟨hsum.congr (Eventually.of_forall (fun z => (he z).symm)),?_⟩
  have hquad : ⟪u.val,(finiteModeAntinormalExpression b α k B u).val⟫_ℂ =
      ((α:ℂ)⁻¹)^(2*k) * ∑ I : Fin k → Fin d, ∑ J : Fin k → Fin d,
        retainedTensorMatrix b k B I J * ⟪u.val,(finiteParticleNormalOrdering
          (List.ofFn (fun j => b (Sum.inl (J j)))) (List.ofFn (fun j => b (Sum.inl (I j)))) u).val⟫_ℂ := by
    rw [finiteModeAntinormalExpression_normal_ordering]
    simp only [LinearMap.smul_apply,LinearMap.sum_apply,Submodule.coe_smul,Submodule.coe_sum,
      inner_smul_right,inner_sum]
  rw [hquad]
  calc
    _ = ((α^2/Real.pi)^d:ℂ) * (∫ z, ∑ I : Fin k → Fin d, ∑ J : Fin k → Fin d,
        retainedTensorMatrix b k B I J * F I J z) := by
      congr 1
      exact integral_congr_ae (Eventually.of_forall he)
    _ = ∑ I : Fin k → Fin d, ∑ J : Fin k → Fin d,
        retainedTensorMatrix b k B I J * (((α^2/Real.pi)^d:ℂ)*(∫ z, F I J z)) := by
      rw [integral_finsetSum _ (fun I _ => integrable_finsetSum _ (fun J _ => hi I J)),Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro I hI
      rw [integral_finsetSum _ (fun J _ => hi I J),Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro J hJ
      rw [integral_const_mul]
      ring
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro I hI
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro J hJ
      have hIJ : ((α^2/Real.pi)^d:ℂ)*(∫ z, F I J z) =
          ((α:ℂ)⁻¹)^(2*k) * ⟪u.val,(finiteParticleNormalOrdering
            (List.ofFn (fun j => b (Sum.inl (J j)))) (List.ofFn (fun j => b (Sum.inl (I j)))) u).val⟫_ℂ := (hm I J).2
      rw [hIJ]
      ring

/-- Exact contraction recursion: the new annihilator is either uncontracted,
or paired with one of q+1 creator positions. This is the source induction count. -/
theorem finiteContractionMultiplicity_recurrence (p q r : ℕ) :
    (p+1).choose (r+1)*(q+1).choose (r+1)*(r+1).factorial =
      p.choose (r+1)*(q+1).choose (r+1)*(r+1).factorial +
        (q+1)*(p.choose r*q.choose r*r.factorial) := by
  rw [Nat.choose_succ_succ,Nat.factorial_succ]
  have hc := Nat.add_one_mul_choose_eq q r
  have h1 := congrArg (fun t : ℕ => p.choose (r+1)*t*r.factorial) hc
  have h2 := congrArg (fun t : ℕ => p.choose r*t*r.factorial) hc
  nlinarith only [h1,h2]

/-- The literal permutation action on the retained original tensor modes. -/
theorem retainedTensorMode_permutation
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (k : ℕ)
    (I : Fin k → Fin d) (σ : Equiv.Perm (Fin k)) :
    retainedTensorMode b k (I ∘ σ) = permutationL2 k σ.symm (retainedTensorMode b k I) := by
  rw [retainedTensorMode,retainedTensorMode,permutationL2_rawTensor]
  rfl

/-- Symmetry of the source symmetric-tensor operator gives independent
symmetry in the two matrix-index groups. These operator hypotheses are
explicit; their concrete symmetric restriction must be supplied at application. -/
theorem retainedTensorMatrix_permutation
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (k : ℕ)
    (B : AmbientSector k →L[ℂ] AmbientSector k)
    (hleft : ∀ (σ : Equiv.Perm (Fin k)) v, permutationL2 k σ (B v) = B v)
    (hright : ∀ (σ : Equiv.Perm (Fin k)) v, B (permutationL2 k σ v) = B v)
    (I J : Fin k → Fin d) (σ τ : Equiv.Perm (Fin k)) :
    retainedTensorMatrix b k B (I ∘ σ) (J ∘ τ) = retainedTensorMatrix b k B I J := by
  unfold retainedTensorMatrix
  rw [retainedTensorMode_permutation,retainedTensorMode_permutation,hright]
  conv_lhs => rw [←hleft σ.symm (retainedTensorMode b k J)]
  exact (permutationL2 k σ.symm).inner_map_map _ _

/-- The r traced mode indices are prepended in the actual raw creation order;
the total carrier remains the original (k+r)-particle configuration space. -/
def prependModeIndices {d : ℕ} (k : ℕ) :
    (r : ℕ) → (Fin r → Fin d) → (Fin k → Fin d) → (Fin (k+r) → Fin d)
  | 0,_a,I => I
  | r+1,a,I => Fin.cons (a 0) (prependModeIndices k r (fun j => a j.succ) I)

/-- The finite partial-trace insertions are EXACTLY the original product
modes, including the scalar vacuum case. -/
theorem retainedTensorInsertion_on_mode
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (k r : ℕ)
    (a : Fin r → Fin d) (I : Fin k → Fin d) :
    retainedTensorInsertion b k r a (retainedTensorMode b k I) =
      retainedTensorMode b (k+r) (prependModeIndices k r a I) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [retainedTensorInsertion_succ_apply,ih]
    change prependProduct (k+r) (b (Sum.inl (a 0)))
      (rawTensor (k+r) (fun j => b (Sum.inl (prependModeIndices k r (fun j => a j.succ) I j)))) =
        rawTensor (k+r+1) (fun j => b (Sum.inl ((Fin.cons (a 0)
          (prependModeIndices k r (fun j => a j.succ) I) : Fin (k+r+1) → Fin d) j)))
    simpa only [Fin.cons_zero,Fin.cons_succ] using ccr_tensor_prepend (k+r)
      (fun j => b (Sum.inl ((Fin.cons (a 0)
        (prependModeIndices k r (fun j => a j.succ) I) : Fin (k+r+1) → Fin d) j)))

/-- Literal coefficient contraction for the actual original-space partial
trace. This is the matrix B^(r) in the source normal-ordering identity. -/
theorem retainedTensorMatrix_partialTrace
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (k r : ℕ)
    (B : AmbientSector (k+r) →L[ℂ] AmbientSector (k+r)) (I J : Fin k → Fin d) :
    retainedTensorMatrix b k (retainedConfigurationPartialTrace b k r B) I J =
      ∑ a : Fin r → Fin d, retainedTensorMatrix b (k+r) B
        (prependModeIndices k r a I) (prependModeIndices k r a J) := by
  simp only [retainedTensorMatrix,retainedConfigurationPartialTrace,sum_apply,
    inner_sum,ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_right,
    retainedTensorInsertion_on_mode]

end Spatial.Analysis

end
end

section

/-! Symmetric partial-trace grouping of the source finite CCR expansion.
All operators and insertions retain the original configuration/Fock carriers. -/
noncomputable section
open scoped BigOperators InnerProductSpace Classical
namespace Spatial.Analysis
open Spatial.Bosons
variable {J : Type*} {d : ℕ}

/-- Splitting off the first traced mode gives the exact finite trace recursion.
This is the contraction branch in the source normal-ordering induction. -/
theorem retainedConfigurationPartialTrace_succ
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (k r : ℕ)
    (B : AmbientSector (k+(r+1)) →L[ℂ] AmbientSector (k+(r+1))) :
    retainedConfigurationPartialTrace b k (r+1) B =
      ∑ j : Fin d, retainedConfigurationPartialTrace b k r
        ((kernelCreationRaw (ordinaryKernel (b (Sum.inl j))) (k+r)).adjoint.comp
          (B.comp (kernelCreationRaw (ordinaryKernel (b (Sum.inl j))) (k+r)))) := by
  let e := Fin.consEquiv (fun _ : Fin (r+1) => Fin d)
  let f := fun a : Fin (r+1) → Fin d =>
    (retainedTensorInsertion b k (r+1) a).adjoint.comp (B.comp (retainedTensorInsertion b k (r+1) a))
  calc
    _ = ∑ p : Fin d × (Fin r → Fin d), f (Fin.cons p.1 p.2) := by
      exact (e.sum_comp f).symm
    _ = ∑ j : Fin d, ∑ a : Fin r → Fin d, f (Fin.cons j a) := by
      rw [Fintype.sum_prod_type]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j hj
      unfold retainedConfigurationPartialTrace
      apply Finset.sum_congr rfl
      intro a ha
      dsimp only [f,retainedTensorInsertion]
      simp only [Fin.cons_zero,Fin.cons_succ,ContinuousLinearMap.adjoint_comp,
        ContinuousLinearMap.comp_assoc]

/-- Extend a remaining-slot permutation by fixing each traced prefix mode. -/
def tracedSlotPermutation (k : ℕ) : (r : ℕ) → Equiv.Perm (Fin k) → Equiv.Perm (Fin (k+r))
  | 0, σ => σ
  | r+1, σ => extendSpectator (k+r) (tracedSlotPermutation k r σ)

theorem prependModeIndices_comp_permutation (k r : ℕ) (a : Fin r → Fin d)
    (I : Fin k → Fin d) (σ : Equiv.Perm (Fin k)) :
    prependModeIndices k r a (I ∘ σ) =
      (prependModeIndices k r a I) ∘ tracedSlotPermutation k r σ := by
  induction r with
  | zero => rfl
  | succ r ih =>
    funext j
    refine Fin.cases ?_ (fun j => ?_) j
    · have hz : (extendSpectator (k+r) (tracedSlotPermutation k r σ) : Equiv.Perm (Fin (k+r+1))) 0 = 0 :=
        (extendSpectator (k+r) (tracedSlotPermutation k r σ)).property
      simp only [prependModeIndices,Function.comp_apply,tracedSlotPermutation,hz,Fin.cons_zero]
    · simp only [prependModeIndices,Function.comp_apply,tracedSlotPermutation,extendSpectator_succ,Fin.cons_succ]
      exact congrFun (ih (fun j => a j.succ)) j

/-- Each contracted matrix retains independent symmetry of its two remaining
index groups, with all operator symmetry hypotheses visible. -/
theorem retainedTensorMatrix_partialTrace_permutation
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (k r : ℕ)
    (B : AmbientSector (k+r) →L[ℂ] AmbientSector (k+r))
    (hleft : ∀ (σ : Equiv.Perm (Fin (k+r))) v, permutationL2 (k+r) σ (B v) = B v)
    (hright : ∀ (σ : Equiv.Perm (Fin (k+r))) v, B (permutationL2 (k+r) σ v) = B v)
    (I J : Fin k → Fin d) (σ τ : Equiv.Perm (Fin k)) :
    retainedTensorMatrix b k (retainedConfigurationPartialTrace b k r B) (I ∘ σ) (J ∘ τ) =
      retainedTensorMatrix b k (retainedConfigurationPartialTrace b k r B) I J := by
  rw [retainedTensorMatrix_partialTrace,retainedTensorMatrix_partialTrace]
  apply Finset.sum_congr rfl
  intro a ha
  rw [prependModeIndices_comp_permutation,prependModeIndices_comp_permutation]
  exact retainedTensorMatrix_permutation b (k+r) B hleft hright _ _ _ _

end Spatial.Analysis

end
end
