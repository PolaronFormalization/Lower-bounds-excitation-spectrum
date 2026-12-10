import ExcitationLowerBound.Coherent.Measure.CoherentFieldEnergyStability
import ExcitationLowerBound.Coherent.Ordering.UnshiftedExtractionRows
import ExcitationLowerBound.Coherent.Ordering.SymmetricWickOperators
import StrongCoupling.Analysis.Sobolev.WeakGraph
import StrongCoupling.Spatial.Basic

/-!
# Coherent Kernel Integrability
-/

section

/-! The source Wick expression depends only on the original symmetric tensor
restriction. This is proved in its native finite-particle endomorphism ring. -/
noncomputable section
open scoped BigOperators InnerProductSpace Classical
namespace Spatial.Analysis
open Spatial.Bosons
variable {J : Type*} {d : ℕ}

theorem finiteModeWickExpression_add
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (α : ℝ) (k : ℕ)
    (B C : AmbientSector k →L[ℂ] AmbientSector k) :
    finiteModeWickExpression b α k (B+C) = finiteModeWickExpression b α k B + finiteModeWickExpression b α k C := by
  simp only [finiteModeWickExpression,retainedTensorMatrix,add_apply,
    inner_add_right,add_smul,Finset.sum_add_distrib,smul_add]

theorem finiteModeWickExpression_smul
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (α : ℝ) (k : ℕ)
    (c : ℂ) (B : AmbientSector k →L[ℂ] AmbientSector k) :
    finiteModeWickExpression b α k (c • B) = c • finiteModeWickExpression b α k B := by
  unfold finiteModeWickExpression
  simp only [retainedTensorMatrix,smul_apply,inner_smul_right,mul_smul]
  simp only [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro I hI
  apply Finset.sum_congr rfl
  intro K hK
  exact smul_comm _ _ _

def finiteModeWickLinear (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (α : ℝ) (k : ℕ) :
    (AmbientSector k →L[ℂ] AmbientSector k) →ₗ[ℂ] Module.End ℂ (finiteSectorDomain Sector) where
  toFun := finiteModeWickExpression b α k
  map_add' := finiteModeWickExpression_add b α k
  map_smul' := finiteModeWickExpression_smul b α k

theorem retainedTensorMatrix_permutation_left
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (k : ℕ)
    (B : AmbientSector k →L[ℂ] AmbientSector k) (I K : Fin k → Fin d) (σ : Equiv.Perm (Fin k)) :
    retainedTensorMatrix b k ((permutationL2 k σ).toContinuousLinearMap.comp B) I K =
      retainedTensorMatrix b k B (I ∘ σ) K := by
  unfold retainedTensorMatrix
  rw [retainedTensorMode_permutation]
  simpa only [ContinuousLinearMap.comp_apply,LinearIsometry.coe_toContinuousLinearMap,Equiv.Perm.inv_def,Equiv.symm_symm] using
    (permutation_pairing k σ.symm (retainedTensorMode b k I) (B (retainedTensorMode b k K))).symm

theorem retainedTensorMatrix_permutation_right
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (k : ℕ)
    (B : AmbientSector k →L[ℂ] AmbientSector k) (I K : Fin k → Fin d) (σ : Equiv.Perm (Fin k)) :
    retainedTensorMatrix b k (B.comp (permutationL2 k σ).toContinuousLinearMap) I K =
      retainedTensorMatrix b k B I (K ∘ σ.symm) := by
  unfold retainedTensorMatrix
  rw [retainedTensorMode_permutation]
  simp only [ContinuousLinearMap.comp_apply,LinearIsometry.coe_toContinuousLinearMap,Equiv.symm_symm]

theorem finiteModeWickExpression_permutation_left
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (α : ℝ) (k : ℕ)
    (B : AmbientSector k →L[ℂ] AmbientSector k) (σ : Equiv.Perm (Fin k)) :
    finiteModeWickExpression b α k ((permutationL2 k σ).toContinuousLinearMap.comp B) =
      finiteModeWickExpression b α k B := by
  unfold finiteModeWickExpression
  simp_rw [retainedTensorMatrix_permutation_left]
  apply congrArg (fun T : Module.End ℂ (finiteSectorDomain Sector) => ((α:ℂ)⁻¹)^(2*k) • T)
  let F (I : Fin k → Fin d) := ∑ K : Fin k → Fin d, retainedTensorMatrix b k B (I ∘ σ) K •
    (finiteParticleCreationWord (List.ofFn (fun j => b (Sum.inl (I j)))) *
      finiteParticleAnnihilationWord (List.ofFn (fun j => b (Sum.inl (K j)))))
  rw [←(ccrTuplePermutation (A := Fin d) σ).sum_comp F]
  apply Finset.sum_congr rfl
  intro I hI
  dsimp only [F,ccrTuplePermutation,Equiv.coe_fn_mk]
  have hw := finiteParticleCreationWord_ofFn_permutation k (fun j => b (Sum.inl (I j))) σ.symm
  simp only [Function.comp_def] at hw ⊢
  simp only [Equiv.symm_apply_apply,hw]

theorem finiteModeWickExpression_permutation_right
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (α : ℝ) (k : ℕ)
    (B : AmbientSector k →L[ℂ] AmbientSector k) (σ : Equiv.Perm (Fin k)) :
    finiteModeWickExpression b α k (B.comp (permutationL2 k σ).toContinuousLinearMap) =
      finiteModeWickExpression b α k B := by
  unfold finiteModeWickExpression
  simp_rw [retainedTensorMatrix_permutation_right]
  apply congrArg (fun T : Module.End ℂ (finiteSectorDomain Sector) => ((α:ℂ)⁻¹)^(2*k) • T)
  apply Finset.sum_congr rfl
  intro I hI
  let F (K : Fin k → Fin d) := retainedTensorMatrix b k B I (K ∘ σ.symm) •
    (finiteParticleCreationWord (List.ofFn (fun j => b (Sum.inl (I j)))) *
      finiteParticleAnnihilationWord (List.ofFn (fun j => b (Sum.inl (K j)))))
  rw [←(ccrTuplePermutation (A := Fin d) σ.symm).sum_comp F]
  apply Finset.sum_congr rfl
  intro K hK
  dsimp only [F,ccrTuplePermutation,Equiv.coe_fn_mk]
  have hw := finiteParticleAnnihilationWord_ofFn_permutation k (fun j => b (Sum.inl (K j))) σ
  simp only [Function.comp_def] at hw ⊢
  simp only [Equiv.symm_symm,Equiv.apply_symm_apply,hw]

theorem finiteModeWickExpression_symmetrizer_left
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (α : ℝ) (k : ℕ)
    (B : AmbientSector k →L[ℂ] AmbientSector k) :
    finiteModeWickExpression b α k ((symmetrizer k).comp B) = finiteModeWickExpression b α k B := by
  have he : (symmetrizer k).comp B = ((k.factorial:ℂ)⁻¹) •
      ∑ σ : Equiv.Perm (Fin k), (permutationL2 k σ).toContinuousLinearMap.comp B := by
    apply ContinuousLinearMap.ext
    intro v
    simp only [symmetrizer,ContinuousLinearMap.comp_apply,smul_apply,
      sum_apply]
  change (finiteModeWickLinear b α k) ((symmetrizer k).comp B) = _
  rw [he,map_smul,map_sum]
  change ((k.factorial:ℂ)⁻¹) • (∑ σ : Equiv.Perm (Fin k),
    finiteModeWickExpression b α k ((permutationL2 k σ).toContinuousLinearMap.comp B)) = _
  simp_rw [finiteModeWickExpression_permutation_left]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_perm,Fintype.card_fin,
    ←Nat.cast_smul_eq_nsmul ℂ,smul_smul,inv_mul_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero k : (k.factorial:ℂ)≠0),one_smul]

theorem finiteModeWickExpression_symmetrizer_right
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (α : ℝ) (k : ℕ)
    (B : AmbientSector k →L[ℂ] AmbientSector k) :
    finiteModeWickExpression b α k (B.comp (symmetrizer k)) = finiteModeWickExpression b α k B := by
  have he : B.comp (symmetrizer k) = ((k.factorial:ℂ)⁻¹) •
      ∑ σ : Equiv.Perm (Fin k), B.comp (permutationL2 k σ).toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro v
    simp only [symmetrizer,ContinuousLinearMap.comp_apply,smul_apply,
      sum_apply,map_smul,map_sum]
  change (finiteModeWickLinear b α k) (B.comp (symmetrizer k)) = _
  rw [he,map_smul,map_sum]
  change ((k.factorial:ℂ)⁻¹) • (∑ σ : Equiv.Perm (Fin k),
    finiteModeWickExpression b α k (B.comp (permutationL2 k σ).toContinuousLinearMap)) = _
  simp_rw [finiteModeWickExpression_permutation_right]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_perm,Fintype.card_fin,
    ←Nat.cast_smul_eq_nsmul ℂ,smul_smul,inv_mul_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero k : (k.factorial:ℂ)≠0),one_smul]

/-- Native Wick already performs the source symmetric restriction. -/
theorem finiteModeWickExpression_symmetricWickOperator
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (α : ℝ) (k : ℕ)
    (B : AmbientSector k →L[ℂ] AmbientSector k) :
    finiteModeWickExpression b α k (symmetricWickOperator k B) = finiteModeWickExpression b α k B := by
  unfold symmetricWickOperator
  rw [finiteModeWickExpression_symmetrizer_left,finiteModeWickExpression_symmetrizer_right]

end Spatial.Analysis

end
end

section

/-! Literal observable dictionary for the source retained and symmetric
compression, with native Wick operators and G_F(|f|^2) on the same modes. -/
noncomputable section
open MeasureTheory Filter
open scoped BigOperators InnerProductSpace Classical
namespace Spatial.Analysis
open Spatial.Bosons
variable {J : Type*} {d : ℕ}

theorem retainedObservableOperator_tensorMatrix
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (k : ℕ)
    (M : AmbientSector k →L[ℂ] AmbientSector k) (I K : Fin k → Fin d) :
    retainedTensorMatrix b k (retainedObservableOperator b k M) I K = retainedTensorMatrix b k M I K := by
  unfold retainedTensorMatrix retainedObservableOperator retainedObservableProjection
  simp only [ContinuousLinearMap.comp_apply]
  rw [←configurationRetainedSlots_inner]
  change ⟪retainedObservableProjection b k (retainedTensorMode b k I),
    M (retainedObservableProjection b k (retainedTensorMode b k K))⟫_ℂ = _
  rw [retainedObservableProjection_mode,retainedObservableProjection_mode]

theorem finiteModeWickExpression_retainedObservableOperator
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (α : ℝ) (k : ℕ)
    (M : AmbientSector k →L[ℂ] AmbientSector k) :
    finiteModeWickExpression b α k (retainedObservableOperator b k M) = finiteModeWickExpression b α k M := by
  unfold finiteModeWickExpression
  simp_rw [retainedObservableOperator_tensorMatrix]

/-- The source's actual retained/symmetric kernel operator gives precisely
the native Wick expression of the literal original multiplier M_F. -/
theorem retainedKernelOperator_nativeWick {k : ℕ}
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (α : ℝ)
    (F : Coordinates k → ℝ) (hF : Measurable F) {A : ℝ} (hbound : ∀ x, |F x| ≤ A) :
    finiteModeWickExpression b α k (symmetricWickOperator k (retainedKernelOperator b F hF hbound)) =
      finiteModeWickExpression b α k (densityKernelMultiplier F hF hbound) := by
  rw [finiteModeWickExpression_symmetricWickOperator]
  exact finiteModeWickExpression_retainedObservableOperator b α k _

theorem retainedKernelOperator_field_polynomial {k : ℕ}
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson)
    (F : Coordinates k → ℝ) (hF : Measurable F) {A : ℝ} (hbound : ∀ x, |F x| ≤ A)
    (z : Fin d → ℂ) :
    let f := ∑ j : Fin d, z j • b (Sum.inl j)
    ⟪rawTensor k (fun _ => f),retainedKernelOperator b F hF hbound (rawTensor k (fun _ => f))⟫_ℂ =
      (fieldDensityPolynomial F f:ℂ) := by
  exact (symmetricWickOperator_repeated_quadratic k (retainedKernelOperator b F hF hbound) _).symm.trans
    (retainedKernelOperator_classical_polynomial b F hF hbound z)

/-- The exact original cutoff coherent ordering estimate for G_F(|f_z|^2)
and the literal M_F native Wick expression; no source symmetry/domain packet. -/
theorem retainedKernelOperator_coherent_ordering_bound {k : ℕ}
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (α C D : ℝ) (N : ℕ)
    (hα : 0 < α) (hC : 0 ≤ C) (hN : (N:ℝ) ≤ C*α^2) (hD : (d:ℝ)*α⁻¹^2 ≤ D)
    (F : Coordinates k → ℝ) (hF : Measurable F) (A : ℝ) (hA : 0 ≤ A) (hbound : ∀ x, |F x| ≤ A)
    (u : BosonicFockSpace) (hu : cutoff Sector N u = u) :
    let v := unshiftedCutoffFiniteVector N u hu
    let H := fun z : Fin d → ℂ =>
      (fieldDensityPolynomial F (∑ j : Fin d, z j • b (Sum.inl j)):ℂ) *
        (‖finiteModeCoherentEvaluation b α u z‖^2:ℂ)
    Integrable H ∧
      ‖((α^2/Real.pi)^d:ℂ)*(∫ z, H z) -
        ⟪u,(finiteModeWickExpression b α k (densityKernelMultiplier F hF hbound) v).val⟫_ℂ‖ ≤
        coherentOrderingErrorConstant k C D * A * ((d:ℝ)*α⁻¹^2) * ‖u‖^2 := by
  have h := symmetricWickOperator_coherent_cutoff_error_norm_le b α C D k N hα hC hN hD
    (retainedKernelOperator b F hF hbound) u hu
  simp only [retainedKernelOperator_field_polynomial,retainedKernelOperator_nativeWick] at h
  refine ⟨h.1,h.2.trans ?_⟩
  have hc := coherentOrderingErrorConstant_nonneg k C D hC
  gcongr
  exact retainedKernelOperator_norm_le b F hF hA hbound

end Spatial.Analysis

end
end

section

/-! Literal quantum kernel/Wick dictionary on the original cutoff Fock space. -/
noncomputable section
open MeasureTheory
open scoped BigOperators InnerProductSpace Classical
namespace Spatial.Analysis
open Spatial.Bosons
variable {J : Type*} {d k : ℕ}

/-- The literal last-coordinate kernel pairing equals the native Wick pairing,
with all extraction coefficients and repeated mode labels unchanged. -/
theorem finiteModeWickExpression_retained_kernel_pairing
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (α : ℝ) (N : ℕ)
    (F : Coordinates k → ℝ) (hF : Measurable F) (A : ℝ) (hbound : ∀ z, |F z| ≤ A)
    (u : finiteSectorDomain Sector) (hu : cutoff Sector N u.val = u.val) :
    ⟪u.val,(finiteModeWickExpression b α k (densityKernelMultiplier F hF hbound) u).val⟫_ℂ =
      ⟪finiteCutoffRetainedExtraction b α k N u.val,
        finiteExtractionKernelMultiplier F hF A hbound N (finiteCutoffRetainedExtraction b α k N u.val)⟫_ℂ := by
  rw [finiteModeWickExpression_extraction_pairing b α k N _ u u hu,PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro m hm
  rw [←retainedModeTensorLift_pairing,
    ←configurationBlockUnitary_retained_extraction,
    ←configurationBlockUnitary_kernelMultiplier,
    LinearIsometryEquiv.inner_map_map,finiteExtractionKernelMultiplier_apply]

/-- The original coherent observable and actual retained-extraction kernel
pairing differ by the audited ordering error, for the same original vector. -/
theorem retainedExtractionKernel_coherent_ordering_bound
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (α C D : ℝ) (N : ℕ)
    (hα : 0 < α) (hC : 0 ≤ C) (hN : (N:ℝ) ≤ C*α^2) (hD : (d:ℝ)*α⁻¹^2 ≤ D)
    (F : Coordinates k → ℝ) (hF : Measurable F) (A : ℝ) (hA : 0 ≤ A) (hbound : ∀ x, |F x| ≤ A)
    (u : BosonicFockSpace) (hu : cutoff Sector N u = u) :
    let H := fun z : Fin d → ℂ =>
      (fieldDensityPolynomial F (∑ j : Fin d, z j • b (Sum.inl j)):ℂ) *
        (‖finiteModeCoherentEvaluation b α u z‖^2:ℂ)
    Integrable H ∧
      ‖((α^2/Real.pi)^d:ℂ)*(∫ z, H z) -
        ⟪finiteCutoffRetainedExtraction b α k N u,
          finiteExtractionKernelMultiplier F hF A hbound N (finiteCutoffRetainedExtraction b α k N u)⟫_ℂ‖ ≤
        coherentOrderingErrorConstant k C D * A * ((d:ℝ)*α⁻¹^2) * ‖u‖^2 := by
  have h := retainedKernelOperator_coherent_ordering_bound b α C D N hα hC hN hD F hF A hA hbound u hu
  have he := finiteModeWickExpression_retained_kernel_pairing b α N F hF A hbound
    (unshiftedCutoffFiniteVector N u hu) hu
  change ⟪u,(finiteModeWickExpression b α k (densityKernelMultiplier F hF hbound)
    (unshiftedCutoffFiniteVector N u hu)).val⟫_ℂ = _ at he
  dsimp only at h ⊢
  rw [he] at h
  exact h

end Spatial.Analysis

end
end

section

/-! Absolute integrability of every literal bounded-kernel observable on the
original electron-valued cutoff coherent section, for arbitrary degree. -/
noncomputable section
open MeasureTheory Filter
open scoped BigOperators InnerProductSpace Classical
namespace Spatial.Analysis
open Spatial.Bosons
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Arbitrary radial degree with the original alpha-scaled finite expansion. -/
theorem finiteCoherentExpansion_scaled_radial_integrable {d : ℕ} (k : ℕ)
    (α : ℝ) (hα : 0 < α) (S : Finset (Fin d → ℕ)) (v : (Fin d → ℕ) → E) :
    Integrable (fun z : Fin d → ℂ => (∑ j, ‖z j‖^2)^k *
      ‖finiteCoherentExpansion S v (α • z)‖^2) := by
  let f (w : Fin d → ℂ) : ℝ := (∑ j, ‖w j‖^2)^k * ‖finiteCoherentExpansion S v w‖^2
  have hi := (integrable_comp_smul_iff volume f hα.ne').mpr
    (finiteCoherentExpansion_radial_moments k S v).1
  have hs (z : Fin d → ℂ) : (∑ j, ‖(α • z) j‖^2) = α^2 * (∑ j, ‖z j‖^2) := by
    simp only [Pi.smul_apply,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
    rw [Finset.mul_sum]
  have hh := hi.const_mul ((α^2)^k)⁻¹
  convert hh using 1
  funext z
  dsimp only [f]
  rw [hs,mul_pow,←mul_assoc,←mul_assoc,inv_mul_cancel₀ (pow_ne_zero k (pow_ne_zero 2 hα.ne')),one_mul]

/-- Exact arbitrary-degree radial moment, with the original alpha scaling. -/
theorem finiteCoherentExpansion_scaled_radial_moment {d : ℕ} (k : ℕ)
    (α : ℝ) (hα : 0 < α) (S : Finset (Fin d → ℕ)) (v : (Fin d → ℕ) → E) :
    (α^2/Real.pi)^d * (∫ z : Fin d → ℂ, (∑ j, ‖z j‖^2)^k *
      ‖finiteCoherentExpansion S v (α • z)‖^2) =
      (α^2)⁻¹^k * ∑ h ∈ S, (∏ l ∈ Finset.range k, (gaussianOccupationMass h+l)) * ‖v h‖^2 := by
  let f (w : Fin d → ℂ) : ℝ := (∑ j, ‖w j‖^2)^k * ‖finiteCoherentExpansion S v w‖^2
  let g (z : Fin d → ℂ) : ℝ := (∑ j, ‖z j‖^2)^k * ‖finiteCoherentExpansion S v (α • z)‖^2
  have hA : α^2 ≠ 0 := pow_ne_zero 2 hα.ne'
  have hs (z : Fin d → ℂ) : (∑ j, ‖(α • z) j‖^2) = α^2 * (∑ j, ‖z j‖^2) := by
    simp only [Pi.smul_apply,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
    rw [Finset.mul_sum]
  have he (z : Fin d → ℂ) : f (α • z) = (α^2)^k * g z := by
    dsimp only [f,g]
    rw [hs,mul_pow,mul_assoc]
  have hd : Module.finrank ℝ (Fin d → ℂ) = 2*d := by
    simp [Module.finrank_pi_fintype,Complex.finrank_real_complex,Nat.mul_comm]
  have hdil := Measure.integral_comp_smul_of_nonneg (volume : Measure (Fin d → ℂ)) f α (hR := hα.le)
  rw [hd,smul_eq_mul] at hdil
  have hres : (α^2/Real.pi)^d * (∫ z : Fin d → ℂ, f (α • z)) =
      ∑ h ∈ S, (∏ l ∈ Finset.range k, (gaussianOccupationMass h+l)) * ‖v h‖^2 := by
    rw [hdil,(finiteCoherentExpansion_radial_moments k S v).2,div_pow,pow_mul]
    have hπ : Real.pi^d ≠ 0 := pow_ne_zero d Real.pi_ne_zero
    have ha : (α^2)^d ≠ 0 := pow_ne_zero d hA
    field_simp
  simp_rw [he] at hres
  rw [integral_const_mul] at hres
  calc
    _ = (α^2)⁻¹^k * ((α^2/Real.pi)^d * ((α^2)^k * ∫ z : Fin d → ℂ, g z)) := by
      rw [inv_pow]
      field_simp
      rfl
    _ = _ := by rw [hres]

variable {J : Type*} {d k : ℕ}

theorem finiteModeCoherentEvaluation_electron_radial_integrable
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (α : ℝ) (hα : 0 < α) (N k : ℕ)
    (Y : ElectronPhononSpace) (hY : (cutoff Sector N).compLpL 2 volume Y = Y) :
    Integrable (fun z : Fin d → ℂ => (∑ j, ‖z j‖^2)^k *
      ‖(finiteModeCoherentEvaluationCLM b α z).compLpL 2 volume Y‖^2) := by
  have hi := finiteCoherentExpansion_scaled_radial_integrable k α hα (finiteModeHardOccupations d N)
    (fun p => (finiteModeElectronCoefficientCLM b p).compLpL 2 volume Y)
  simpa only [←finiteModeCoherentEvaluation_electron_eq_finite b N α _ Y hY] using hi

/-- Actual physical fields and actual residual electron sections; no density
replacement and no removed diagonal values. -/
theorem unshiftedLocalizedCoherentSection_kernel_integrable
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (L α : ℝ) (hα : 0 < α) (N : ℕ)
    (F : Coordinates k → ℝ) (hF : Measurable F) (A : ℝ) (hA : 0 ≤ A) (hbound : ∀ x, |F x| ≤ A)
    (G : ResidualElectronSobolevSpace BosonicFockSpace)
    (hG : (cutoff Sector N).compLp (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) = G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))
    (y : Spatial.EuclideanSpace3) :
    Integrable (fun z : Fin d → ℂ => fieldDensityPolynomial F (coherentClassicalField b (y,z)) *
      ‖unshiftedLocalizedCoherentSection b L α (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) y z‖^2) := by
  let Y := inverseFrameLocalizedElectronState b L (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) y
  have hY := inverseFrameLocalizedElectronState_cutoff b L N _ hG y
  have hi := finiteModeCoherentEvaluation_electron_radial_integrable b α hα N k Y hY
  have hc : Continuous (fun z : Fin d → ℂ => fieldDensityPolynomial F (coherentClassicalField b (y,z)) *
      ‖unshiftedLocalizedCoherentSection b L α (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) y z‖^2) :=
    ((continuous_fieldDensityPolynomial F hF hbound).comp
      ((continuous_coherentClassicalField b).comp (continuous_const.prodMk continuous_id))).mul
      (((continuous_unshiftedLocalizedCoherentSection_on_cutoff b L α N G hG).comp
        (continuous_const.prodMk continuous_id)).norm.pow 2)
  apply (hi.const_mul A).mono' hc.aestronglyMeasurable
  refine Eventually.of_forall (fun z => ?_)
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg ‖unshiftedLocalizedCoherentSection b L α (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) y z‖)]
  have hb := mul_le_mul_of_nonneg_right
    (fieldDensityPolynomial_abs_le F hF hA hbound (coherentClassicalField b (y,z)))
    (sq_nonneg ‖unshiftedLocalizedCoherentSection b L α (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) y z‖)
  rw [pow_mul,coherentClassicalField_norm_sq] at hb
  simpa only [mul_assoc,unshiftedLocalizedCoherentSection,Y] using hb

end Spatial.Analysis

end
end
