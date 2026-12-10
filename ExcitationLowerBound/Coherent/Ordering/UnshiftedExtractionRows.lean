import ExcitationLowerBound.Coherent.Ordering.SymmetricWickOperators
import ExcitationLowerBound.Coherent.Ordering.WickExtraction
import StrongCoupling.Spatial.Probability.DensityKernelProducts
import StrongCoupling.Spatial.Probability.FiniteBoundedLipschitzDistance

/-!
# Extraction Rows
-/

section

/-! The literal retained observable P^tensor M_F P^tensor on the
original configuration space. The Borel kernel and its diagonal values are
kept fixed; both classical and native ordering use this very operator. -/
noncomputable section
open MeasureTheory Filter
open scoped BigOperators InnerProductSpace Classical
namespace Spatial.Analysis
open Spatial.Bosons
variable {J : Type*} {d : ℕ}

/-- Projection in all original tensor slots onto the retained modes. -/
def retainedObservableProjection (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (k : ℕ) :
    AmbientSector k →L[ℂ] AmbientSector k :=
  configurationRetainedSlots b Finset.univ

theorem retainedObservableProjection_mode
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (k : ℕ) (I : Fin k → Fin d) :
    retainedObservableProjection b k (retainedTensorMode b k I) = retainedTensorMode b k I := by
  unfold retainedObservableProjection retainedTensorMode
  rw [configurationRetainedSlots_rawTensor]
  apply congrArg (rawTensor k)
  funext j
  simp only [Finset.mem_univ,ite_true]
  have ho := orthonormal_iff_ite.mp b.orthonormal
  simp only [ho,Sum.inl.injEq,ite_smul,one_smul,zero_smul,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]

/-- The actual retained classical field tensor is fixed by that projection. -/
theorem retainedObservableProjection_field
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (k : ℕ) (z : Fin d → ℂ) :
    retainedObservableProjection b k (rawTensor k (fun _ => ∑ j : Fin d, z j • b (Sum.inl j))) =
      rawTensor k (fun _ => ∑ j : Fin d, z j • b (Sum.inl j)) := by
  rw [retainedField_tensor_expansion,map_sum]
  apply Finset.sum_congr rfl
  intro I hI
  rw [map_smul,retainedObservableProjection_mode]

/-- Literal compression before restriction to the original symmetric tensor. -/
def retainedObservableOperator
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (k : ℕ)
    (M : AmbientSector k →L[ℂ] AmbientSector k) : AmbientSector k →L[ℂ] AmbientSector k :=
  (retainedObservableProjection b k).comp (M.comp (retainedObservableProjection b k))

theorem retainedObservableOperator_norm_le
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (k : ℕ)
    (M : AmbientSector k →L[ℂ] AmbientSector k) : ‖retainedObservableOperator b k M‖ ≤ ‖M‖ := by
  apply ContinuousLinearMap.opNorm_le_bound (retainedObservableOperator b k M) (norm_nonneg M)
  intro v
  change ‖configurationRetainedSlots b (Finset.univ : Finset (Fin k))
    (M (configurationRetainedSlots b Finset.univ v))‖ ≤ ‖M‖ * ‖v‖
  exact (configurationRetainedSlots_norm_le b (Finset.univ : Finset (Fin k))
    (M (configurationRetainedSlots b Finset.univ v))).trans
    ((M.le_opNorm (configurationRetainedSlots b Finset.univ v)).trans
      (mul_le_mul_of_nonneg_left (configurationRetainedSlots_norm_le b Finset.univ v) (norm_nonneg M)))

theorem retainedObservableOperator_field_quadratic
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (k : ℕ)
    (M : AmbientSector k →L[ℂ] AmbientSector k) (z : Fin d → ℂ) :
    let v := rawTensor k (fun _ => ∑ j : Fin d, z j • b (Sum.inl j))
    ⟪v,retainedObservableOperator b k M v⟫_ℂ = ⟪v,M v⟫_ℂ := by
  dsimp only
  unfold retainedObservableOperator retainedObservableProjection
  simp only [ContinuousLinearMap.comp_apply]
  rw [←configurationRetainedSlots_inner]
  change ⟪retainedObservableProjection b k _,M (retainedObservableProjection b k _)⟫_ℂ = _
  rw [retainedObservableProjection_field]

/-- The literal Borel kernel multiplier, compressed in the source retained slots. -/
def retainedKernelOperator {k : ℕ}
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (F : Coordinates k → ℝ)
    (hF : Measurable F) {A : ℝ} (hbound : ∀ x, |F x| ≤ A) :
    AmbientSector k →L[ℂ] AmbientSector k :=
  retainedObservableOperator b k (densityKernelMultiplier F hF hbound)

theorem densityKernelMultiplier_norm_le {k : ℕ} (F : Coordinates k → ℝ)
    (hF : Measurable F) {A : ℝ} (hA : 0 ≤ A) (hbound : ∀ x, |F x| ≤ A) :
    ‖densityKernelMultiplier F hF hbound‖ ≤ A :=
  boundedMultiplier_opNorm_le _ _ hA _

theorem retainedKernelOperator_norm_le {k : ℕ}
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (F : Coordinates k → ℝ)
    (hF : Measurable F) {A : ℝ} (hA : 0 ≤ A) (hbound : ∀ x, |F x| ≤ A) :
    ‖retainedKernelOperator b F hF hbound‖ ≤ A :=
  (retainedObservableOperator_norm_le b k _).trans (densityKernelMultiplier_norm_le F hF hA hbound)

/-- Original real kernel multiplication is symmetric on actual quotient classes. -/
theorem densityKernelMultiplier_pairing {k : ℕ} (F : Coordinates k → ℝ)
    (hF : Measurable F) {A : ℝ} (hbound : ∀ x, |F x| ≤ A) (v w : AmbientSector k) :
    ⟪densityKernelMultiplier F hF hbound v,w⟫_ℂ = ⟪v,densityKernelMultiplier F hF hbound w⟫_ℂ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  have hv := boundedMultiplier_ae (fun x : Coordinates k => (F x:ℂ))
    (Complex.continuous_ofReal.measurable.comp hF)
    (Eventually.of_forall (fun x => by simpa only [Complex.norm_real,Real.norm_eq_abs] using hbound x)) v
  have hw := boundedMultiplier_ae (fun x : Coordinates k => (F x:ℂ))
    (Complex.continuous_ofReal.measurable.comp hF)
    (Eventually.of_forall (fun x => by simpa only [Complex.norm_real,Real.norm_eq_abs] using hbound x)) w
  filter_upwards [hv,hw] with x hx hy
  change (F x:ℂ) • v x = densityKernelMultiplier F hF hbound v x at hx
  change (F x:ℂ) • w x = densityKernelMultiplier F hF hbound w x at hy
  rw [←hx,←hy,inner_smul_left,inner_smul_right,Complex.conj_ofReal]

theorem densityKernelMultiplier_quadratic_real {k : ℕ} (F : Coordinates k → ℝ)
    (hF : Measurable F) {A : ℝ} (hbound : ∀ x, |F x| ≤ A) (v : AmbientSector k) :
    ⟪v,densityKernelMultiplier F hF hbound v⟫_ℂ =
      ((⟪v,densityKernelMultiplier F hF hbound v⟫_ℂ).re:ℂ) := by
  have he := (inner_conj_symm (densityKernelMultiplier F hF hbound v) v).trans
    (densityKernelMultiplier_pairing F hF hbound v v)
  have hi := congrArg Complex.im he
  simp only [Complex.conj_im] at hi
  apply Complex.ext
  · rfl
  · simp only [Complex.ofReal_im]
    linarith

/-- The exact source classical polynomial is G_F(|f_z|^2), for the literal
kernel F and the very operator used in the native ordering estimate. -/
theorem retainedKernelOperator_classical_polynomial {k : ℕ}
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (F : Coordinates k → ℝ)
    (hF : Measurable F) {A : ℝ} (hbound : ∀ x, |F x| ≤ A) (z : Fin d → ℂ) :
    let f := ∑ j : Fin d, z j • b (Sum.inl j)
    ⟪rawTensor k (fun _ => f),symmetricWickOperator k (retainedKernelOperator b F hF hbound)
      (rawTensor k (fun _ => f))⟫_ℂ = (fieldDensityPolynomial F f:ℂ) := by
  dsimp only
  rw [symmetricWickOperator_repeated_quadratic]
  unfold retainedKernelOperator
  rw [retainedObservableOperator_field_quadratic,densityKernelMultiplier_quadratic_real,
    ←fieldDensityPolynomial_eq_pairing F hF hbound]

end Spatial.Analysis

end
end

section

/-! Exact finite mode reconstruction of the original retained extraction
slots under the literal residual/extracted configuration block unitary. -/
noncomputable section
open MeasureTheory Filter
open scoped BigOperators InnerProductSpace Classical
namespace Spatial.Analysis
open Spatial.Bosons
variable {J : Type*} {d : ℕ}

theorem extractedParticleSlots_natAdd (m k : ℕ) (j : Fin k) :
    Fin.natAdd m j ∈ extractedParticleSlots m k :=
  Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩

theorem extractedParticleSlots_castAdd (m k : ℕ) (i : Fin m) :
    Fin.castAdd k i ∉ extractedParticleSlots m k := by
  intro h
  obtain ⟨j,hj,he⟩ := Finset.mem_image.mp h
  have hv := congrArg Fin.val he
  change m+j.val=i.val at hv
  omega

/-- Exact finite expansion after projecting every original tensor slot. -/
theorem retainedObservableProjection_rawTensor
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (k : ℕ) (f : Fin k → OneBoson) :
    retainedObservableProjection b k (rawTensor k f) =
      ∑ I : Fin k → Fin d, ⟪retainedTensorMode b k I,rawTensor k f⟫_ℂ • retainedTensorMode b k I := by
  unfold retainedObservableProjection
  rw [configurationRetainedSlots_rawTensor]
  simp only [Finset.mem_univ,ite_true]
  change rawTensorMultilinear k (fun j => ∑ a : Fin d, ⟪b (Sum.inl a),f j⟫_ℂ • b (Sum.inl a)) = _
  rw [(rawTensorMultilinear k).map_sum]
  apply Finset.sum_congr rfl
  intro I hI
  rw [(rawTensorMultilinear k).map_smul_univ]
  simp only [retainedTensorMode,rawTensor_inner, RingHom.id_apply]
  rfl

/-- The finite retained mode projector, on the original ambient configuration. -/
def retainedTensorModeProjection (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (k : ℕ) :
    AmbientSector k →L[ℂ] AmbientSector k :=
  ∑ I : Fin k → Fin d, (ContinuousLinearMap.toSpanSingleton ℂ (retainedTensorMode b k I)).comp
    (innerSL ℂ (retainedTensorMode b k I))

theorem retainedTensorModeProjection_apply
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (k : ℕ) (v : AmbientSector k) :
    retainedTensorModeProjection b k v =
      ∑ I : Fin k → Fin d, ⟪retainedTensorMode b k I,v⟫_ℂ • retainedTensorMode b k I := by
  simp only [retainedTensorModeProjection,sum_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply,innerSL_apply_apply]

theorem retainedObservableProjection_eq_modeProjection
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (k : ℕ) :
    retainedObservableProjection b k = retainedTensorModeProjection b k := by
  have hd : Dense (Submodule.span ℂ (Set.range (rawTensorHilbertBasis b k)) : Set (AmbientSector k)) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top]
    exact (rawTensorHilbertBasis b k).dense_span
  apply ContinuousLinearMap.ext_on hd
  rintro v ⟨I,rfl⟩
  rw [rawTensorHilbertBasis_apply,retainedObservableProjection_rawTensor,retainedTensorModeProjection_apply]

theorem retainedObservableProjection_expansion
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (k : ℕ) (v : AmbientSector k) :
    retainedObservableProjection b k v =
      ∑ I : Fin k → Fin d, ⟪retainedTensorMode b k I,v⟫_ℂ • retainedTensorMode b k I := by
  rw [retainedObservableProjection_eq_modeProjection,retainedTensorModeProjection_apply]

/-- The actual residual-coordinate row of a selected original tensor mode. -/
def retainedBlockRow {X : Type*} [MeasurableSpace X]
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (k : ℕ) (μ : Measure X)
    (V : Lp (AmbientSector k) 2 μ) (I : Fin k → Fin d) : Lp ℂ 2 μ :=
  amplify μ (innerSL ℂ (retainedTensorMode b k I)) V

/-- Exact original Bochner L² reconstruction, not merely a Bessel bound. -/
theorem retainedObservableProjection_amplify_expansion {X : Type*} [MeasurableSpace X]
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (k : ℕ) (μ : Measure X)
    (V : Lp (AmbientSector k) 2 μ) :
    amplify μ (retainedObservableProjection b k) V =
      ∑ I : Fin k → Fin d, tensorEmbedding μ (retainedBlockRow b k μ V I) (retainedTensorMode b k I) := by
  apply Lp.ext
  have hr (I : Fin k → Fin d) : ∀ᵐ x ∂μ,
      tensorEmbedding μ (retainedBlockRow b k μ V I) (retainedTensorMode b k I) x =
        ⟪retainedTensorMode b k I,V x⟫_ℂ • retainedTensorMode b k I := by
    filter_upwards [tensorEmbedding_ae μ (retainedBlockRow b k μ V I) (retainedTensorMode b k I),
      amplify_ae μ (innerSL ℂ (retainedTensorMode b k I)) V] with x hx hy
    rw [hx]
    change retainedBlockRow b k μ V I x = ⟪retainedTensorMode b k I,V x⟫_ℂ at hy
    rw [hy]
  filter_upwards [amplify_ae μ (retainedObservableProjection b k) V,
    Lp.coeFn_finsetSum Finset.univ (fun I : Fin k → Fin d =>
      tensorEmbedding μ (retainedBlockRow b k μ V I) (retainedTensorMode b k I)),
    ae_all_iff.mpr hr] with x hx hs hr
  rw [hx,hs,retainedObservableProjection_expansion]
  simp only [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro I hI
  exact (hr I).symm

/-- The exact original extracted-slot projection becomes the existing tensor
projection under the literal original residual/extracted block factorization. -/
theorem configurationBlockUnitary_retainedSlots
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (m k : ℕ) (u : AmbientSector (m+k)) :
    configurationBlockUnitary m k (configurationRetainedSlots b (extractedParticleSlots m k) u) =
      amplify (sectorMeasure m) (retainedObservableProjection b k) (configurationBlockUnitary m k u) := by
  let L := (configurationBlockUnitary m k).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (configurationRetainedSlots b (extractedParticleSlots m k))
  let R := (amplify (sectorMeasure m) (retainedObservableProjection b k)).comp
    (configurationBlockUnitary m k).toContinuousLinearEquiv.toContinuousLinearMap
  have hd : Dense (Submodule.span ℂ (Set.range (rawTensorHilbertBasis b (m+k))) : Set (AmbientSector (m+k))) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top]
    exact (rawTensorHilbertBasis b (m+k)).dense_span
  have he : L=R := by
    apply ContinuousLinearMap.ext_on hd
    rintro v ⟨I,rfl⟩
    change configurationBlockUnitary m k
      (configurationRetainedSlots b (extractedParticleSlots m k) (rawTensorHilbertBasis b (m+k) I)) =
        amplify (sectorMeasure m) (retainedObservableProjection b k)
          (configurationBlockUnitary m k (rawTensorHilbertBasis b (m+k) I))
    rw [rawTensorHilbertBasis_apply,configurationRetainedSlots_rawTensor,
      configurationBlockUnitary_rawTensor,configurationBlockUnitary_rawTensor,amplify_tensor]
    unfold retainedObservableProjection
    rw [configurationRetainedSlots_rawTensor]
    simp only [extractedParticleSlots_castAdd,extractedParticleSlots_natAdd,
      Finset.mem_univ,ite_false,ite_true]
  exact congrArg (fun A => A u) he

/-- The actual retained extraction sector has this exact finite original-mode
reconstruction in residual-coordinate Bochner L². -/
theorem configurationBlockUnitary_retained_expansion
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (m k : ℕ) (u : AmbientSector (m+k)) :
    configurationBlockUnitary m k (configurationRetainedSlots b (extractedParticleSlots m k) u) =
      ∑ I : Fin k → Fin d,
        tensorEmbedding (sectorMeasure m)
          (retainedBlockRow b k (sectorMeasure m) (configurationBlockUnitary m k u) I) (retainedTensorMode b k I) := by
  rw [configurationBlockUnitary_retainedSlots,retainedObservableProjection_amplify_expansion]

end Spatial.Analysis

end
end

section

/-! Exact raw annihilation rows of original symmetric extraction sectors,
with the manuscript's residual-first, extracted-last coordinate convention. -/
noncomputable section
open MeasureTheory Filter
open scoped BigOperators InnerProductSpace Classical
namespace Spatial.Analysis
open Spatial.Bosons
variable {J : Type*} {d : ℕ}

/-- Generic tuple prefix in the original raw creation order. -/
def extractionPrependLabels {A : Type*} (m : ℕ) :
    (k : ℕ) → (Fin k → A) → (Fin m → A) → (Fin (m+k) → A)
  | 0, _, f => f
  | k+1, a, f => Fin.cons (a 0) (extractionPrependLabels m k (fun j => a j.succ) f)

theorem extractionPrependLabels_ofFn {A : Type*} (m k : ℕ) (a : Fin k → A) (f : Fin m → A) :
    List.ofFn (extractionPrependLabels m k a f) = List.ofFn a ++ List.ofFn f := by
  induction k with
  | zero => simp [extractionPrependLabels]
  | succ k ih =>
    simp only [extractionPrependLabels,List.ofFn_succ,Fin.cons_zero,Fin.cons_succ,List.cons_append]
    exact congrArg (List.cons (a 0)) (ih (fun j => a j.succ))

theorem extractionPrependLabels_append {A : Type*} (m k : ℕ) (a : Fin k → A) (f : Fin m → A) :
    extractionPrependLabels m k a f = Fin.append a f ∘ finCongr (Nat.add_comm m k) := by
  apply List.ofFn_injective
  rw [extractionPrependLabels_ofFn,ofFn_comp_finCongr,List.ofFn_fin_append]

theorem extractionAppend_flip {A : Type*} (m k : ℕ) (a : Fin k → A) (f : Fin m → A) :
    Fin.append a f ∘ (finAddFlip : Fin (m+k) ≃ Fin (k+m)) = Fin.append f a := by
  funext j
  refine Fin.addCases ?_ ?_ j
  · intro i
    simp only [Function.comp_apply,finAddFlip_apply_castAdd,Fin.append_left,Fin.append_right]
  · intro i
    simp only [Function.comp_apply,finAddFlip_apply_natAdd,Fin.append_left,Fin.append_right]

/-- The actual full-sector rotation taking residual-first to extracted-first. -/
def unshiftedExtractionRotation (m k : ℕ) : Equiv.Perm (Fin (m+k)) :=
  (finAddFlip : Fin (m+k) ≃ Fin (k+m)).trans (finCongr (Nat.add_comm m k)).symm

theorem extractionPrependLabels_rotation {A : Type*} (m k : ℕ) (a : Fin k → A) (f : Fin m → A) :
    extractionPrependLabels m k a f = Fin.append f a ∘ (unshiftedExtractionRotation m k).symm := by
  have he : extractionPrependLabels m k a f ∘ unshiftedExtractionRotation m k = Fin.append f a := by
    rw [extractionPrependLabels_append]
    have h := extractionAppend_flip m k a f
    exact (show (Fin.append a f ∘ finCongr (Nat.add_comm m k)) ∘ unshiftedExtractionRotation m k =
      Fin.append a f ∘ (finAddFlip : Fin (m+k) ≃ Fin (k+m)) by
        funext j
        exact congrArg (Fin.append a f) ((finCongr (Nat.add_comm m k)).apply_symm_apply _)).trans h
  funext j
  have h := congrFun he ((unshiftedExtractionRotation m k).symm j)
  simpa only [Function.comp_apply,Equiv.apply_symm_apply] using h

theorem retainedTensorInsertion_rawTensor
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (m k : ℕ) (I : Fin k → Fin d) (f : Fin m → OneBoson) :
    retainedTensorInsertion b m k I (rawTensor m f) =
      rawTensor (m+k) (extractionPrependLabels m k (fun j => b (Sum.inl (I j))) f) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [retainedTensorInsertion_succ_apply,ih]
    exact creationPrepend_tensor _ _ _

/-- Original sector symmetry makes the raw native prefix pairing equal to the
literal residual-first/extracted-last pairing, without changing either state. -/
theorem retainedTensorInsertion_symmetric_pairing
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (m k : ℕ) (I : Fin k → Fin d)
    (f : Fin m → OneBoson) (u : AmbientSector (m+k))
    (hu : ∀ σ : Equiv.Perm (Fin (m+k)), permutationL2 (m+k) σ u = u) :
    ⟪retainedTensorInsertion b m k I (rawTensor m f),u⟫_ℂ =
      ⟪rawTensor (m+k) (Fin.append f (fun j => b (Sum.inl (I j)))),u⟫_ℂ := by
  rw [retainedTensorInsertion_rawTensor,extractionPrependLabels_rotation]
  have he : rawTensor (m+k) (Fin.append f (fun j => b (Sum.inl (I j))) ∘ (unshiftedExtractionRotation m k).symm) =
      permutationL2 (m+k) (unshiftedExtractionRotation m k)
        (rawTensor (m+k) (Fin.append f (fun j => b (Sum.inl (I j))))) := by
    rw [permutationL2_rawTensor]
    rfl
  rw [he,permutation_pairing,hu]

theorem configurationBlockUnitary_appendTensor (m k : ℕ) (f : Fin m → OneBoson) (g : Fin k → OneBoson) :
    configurationBlockUnitary m k (rawTensor (m+k) (Fin.append f g)) =
      tensorEmbedding (sectorMeasure m) (rawTensor m f) (rawTensor k g) := by
  rw [configurationBlockUnitary_rawTensor]
  simp only [Fin.append_left,Fin.append_right]

/-- Exact adjoint pairing of an original Bochner L² tensor row. -/
theorem retainedBlockRow_pairing {X : Type*} [MeasurableSpace X]
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (k : ℕ) (μ : Measure X)
    (V : Lp (AmbientSector k) 2 μ) (I : Fin k → Fin d) (f : Lp ℂ 2 μ) :
    ⟪f,retainedBlockRow b k μ V I⟫_ℂ =
      ⟪tensorEmbedding μ f (retainedTensorMode b k I),V⟫_ℂ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [amplify_ae μ (innerSL ℂ (retainedTensorMode b k I)) V,
    tensorEmbedding_ae μ f (retainedTensorMode b k I)] with x hx hy
  change retainedBlockRow b k μ V I x = ⟪retainedTensorMode b k I,V x⟫_ℂ at hx
  rw [hx,hy]
  simp only [RCLike.inner_apply,inner_smul_left]
  ring

/-- Actual original block rows equal original raw annihilation-word rows on
every original symmetric sector, including the scalar vacuum. -/
theorem retainedBlockRow_eq_insertionAdjoint
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (m k : ℕ) (I : Fin k → Fin d)
    (u : AmbientSector (m+k))
    (hu : ∀ σ : Equiv.Perm (Fin (m+k)), permutationL2 (m+k) σ u = u) :
    retainedBlockRow b k (sectorMeasure m) (configurationBlockUnitary m k u) I =
      (retainedTensorInsertion b m k I).adjoint u := by
  apply (rawTensorHilbertBasis b m).repr.injective
  apply lp.ext
  funext L
  simp only [HilbertBasis.repr_apply_apply,rawTensorHilbertBasis_apply]
  rw [retainedBlockRow_pairing]
  change ⟪tensorEmbedding (sectorMeasure m) (rawTensor m (fun j => b (L j))) (rawTensor k (fun j => b (Sum.inl (I j)))),
    configurationBlockUnitary m k u⟫_ℂ = _
  rw [←configurationBlockUnitary_appendTensor,LinearIsometryEquiv.inner_map_map]
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact (retainedTensorInsertion_symmetric_pairing b m k I (fun j => b (L j)) u hu).symm

/-- Symmetry is inherited from the original sector carrier, also at vacuum. -/
theorem unshiftedPhysicalSector_fixed (n : ℕ) (v : Sector n) (σ : Equiv.Perm (Fin n)) :
    permutationL2 n σ (SpatialInteraction.physicalSector n v) = SpatialInteraction.physicalSector n v := by
  have h := (ordinaryKernelFixed_iff n _).mp (ordinarySectorKernel n v).property σ
  simpa only [ordinarySectorKernel_physicalSector] using h

theorem finiteCutoffExtraction_symmetric (α : ℝ) (k N : ℕ) (u : BosonicFockSpace)
    (m : Fin (N+1)) (σ : Equiv.Perm (Fin (m.val+k))) :
    permutationL2 (m.val+k) σ (finiteCutoffExtraction α k N u m) =
      finiteCutoffExtraction α k N u m := by
  rw [finiteCutoffExtraction_apply,map_smul,unshiftedPhysicalSector_fixed]

/-- Exact reconstruction of the original retained extraction by native rows. -/
theorem configurationBlockUnitary_retained_extraction
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (α : ℝ) (k N : ℕ)
    (u : BosonicFockSpace) (m : Fin (N+1)) :
    configurationBlockUnitary m.val k (finiteCutoffRetainedExtraction b α k N u m) =
      retainedModeTensorLift b k m.val (fun I =>
        (retainedTensorInsertion b m.val k I).adjoint (finiteCutoffExtraction α k N u m)) := by
  rw [finiteCutoffRetainedExtraction_apply,configurationBlockUnitary_retained_expansion]
  unfold retainedModeTensorLift
  apply Finset.sum_congr rfl
  intro I hI
  rw [retainedBlockRow_eq_insertionAdjoint b m.val k I _ (finiteCutoffExtraction_symmetric α k N u m)]

end Spatial.Analysis

end
end
