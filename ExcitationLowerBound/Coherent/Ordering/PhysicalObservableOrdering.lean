import ExcitationLowerBound.Coherent.Ordering.CoherentElectronOrdering
import ExcitationLowerBound.Coherent.Ordering.CoherentKernelIntegrability
import StrongCoupling.Spatial.Fourier.TensorUnitaries

/-!
# Physical Observable Ordering
-/

section

/-! Exact covariance on the original invariant finite-particle domain, for
physical Fourier/moving-frame quantum observable transport. -/
noncomputable section
open scoped BigOperators InnerProductSpace Classical
namespace Spatial.Bosons
variable {J : Type*}

/-- The original induced unitary preserves the original finite-sector domain. -/
theorem secondQuantization_finite_mem (b : HilbertBasis J ℂ OneBoson)
    (U : OneBoson ≃ₗᵢ[ℂ] OneBoson) (u : finiteSectorDomain Sector) :
    secondQuantization b U u.val ∈ finiteSectorDomain Sector := by
  obtain ⟨N,hN⟩ := (finiteSectorDomain_iff Sector u.val).mp u.property
  apply (finiteSectorDomain_iff Sector _).mpr
  refine ⟨N,fun n hn => ?_⟩
  rw [secondQuantization_sector,hN n hn,map_zero]

/-- Restriction of the actual original Fock unitary, without changing carrier. -/
def secondQuantizationFinite (b : HilbertBasis J ℂ OneBoson)
    (U : OneBoson ≃ₗᵢ[ℂ] OneBoson) : Module.End ℂ (finiteSectorDomain Sector) :=
  ((secondQuantization b U).toContinuousLinearEquiv.toContinuousLinearMap.toLinearMap.comp
    (finiteSectorDomain Sector).subtype).codRestrict _ (secondQuantization_finite_mem b U)

@[simp] theorem secondQuantizationFinite_val (b : HilbertBasis J ℂ OneBoson)
    (U : OneBoson ≃ₗᵢ[ℂ] OneBoson) (u : finiteSectorDomain Sector) :
    (secondQuantizationFinite b U u).val = secondQuantization b U u.val := rfl

/-- The original finite-sector domain supplies its own original number-root input. -/
def finiteParticleNumberRootInput (u : finiteSectorDomain Sector) : (numberPower Sector (1/2)).domain :=
  ⟨u.val,finiteSectorDomain_le Sector (numberPowerCoefficient (1/2)) u.property⟩

theorem finiteParticleCreation_root_value (f : OneBoson) (u : finiteSectorDomain Sector) :
    (finiteParticleCreation f u).val =
      ordinaryCreation f (ordinaryCreationRootInput f (finiteParticleNumberRootInput u)) :=
  (ordinaryCreation f).mem_graph_snd_inj (finiteParticleCreation_graph f u)
    ((ordinaryCreation f).mem_graph (ordinaryCreationRootInput f (finiteParticleNumberRootInput u))) rfl

theorem finiteParticleAnnihilation_root_value (f : OneBoson) (u : finiteSectorDomain Sector) :
    (finiteParticleAnnihilation f u).val =
      ordinaryAnnihilation f (ordinaryAnnihilationRootInput f (finiteParticleNumberRootInput u)) :=
  (ordinaryAnnihilation f).mem_graph_snd_inj (finiteParticleAnnihilation_graph f u)
    ((ordinaryAnnihilation f).mem_graph (ordinaryAnnihilationRootInput f (finiteParticleNumberRootInput u))) rfl

/-- Original creator covariance, restricted with DERIVED domain membership. -/
theorem secondQuantizationFinite_creation (b : HilbertBasis J ℂ OneBoson)
    (U : OneBoson ≃ₗᵢ[ℂ] OneBoson) (j : J) (u : finiteSectorDomain Sector) :
    secondQuantizationFinite b U (finiteParticleCreation (b j) u) =
      finiteParticleCreation (U (b j)) (secondQuantizationFinite b U u) := by
  apply Subtype.ext
  rw [secondQuantizationFinite_val,finiteParticleCreation_root_value,
    secondQuantization_creation_mode,finiteParticleCreation_root_value]
  have he : secondQuantizationNumberInput b U (finiteParticleNumberRootInput u) =
      finiteParticleNumberRootInput (secondQuantizationFinite b U u) := Subtype.ext rfl
  rw [he]

/-- Original annihilator covariance with the same original number normalization. -/
theorem secondQuantizationFinite_annihilation (b : HilbertBasis J ℂ OneBoson)
    (U : OneBoson ≃ₗᵢ[ℂ] OneBoson) (j : J) (u : finiteSectorDomain Sector) :
    secondQuantizationFinite b U (finiteParticleAnnihilation (b j) u) =
      finiteParticleAnnihilation (U (b j)) (secondQuantizationFinite b U u) := by
  apply Subtype.ext
  rw [secondQuantizationFinite_val,finiteParticleAnnihilation_root_value,
    secondQuantization_annihilation_mode,finiteParticleAnnihilation_root_value]
  have he : secondQuantizationNumberInput b U (finiteParticleNumberRootInput u) =
      finiteParticleNumberRootInput (secondQuantizationFinite b U u) := Subtype.ext rfl
  rw [he]

/-- Creator-word covariance with the original word order and normalization. -/
theorem secondQuantizationFinite_creationWord (b : HilbertBasis J ℂ OneBoson)
    (U : OneBoson ≃ₗᵢ[ℂ] OneBoson) (L : List J) (u : finiteSectorDomain Sector) :
    secondQuantizationFinite b U (finiteParticleCreationWord (L.map b) u) =
      finiteParticleCreationWord (L.map (fun j => U (b j))) (secondQuantizationFinite b U u) := by
  induction L generalizing u with
  | nil => rfl
  | cons j L ih =>
    change secondQuantizationFinite b U (finiteParticleCreation (b j) (finiteParticleCreationWord (L.map b) u)) =
      finiteParticleCreation (U (b j)) (finiteParticleCreationWord (L.map (fun j => U (b j))) (secondQuantizationFinite b U u))
    rw [secondQuantizationFinite_creation,ih]

/-- Annihilator-word covariance keeps the original reversed word order. -/
theorem secondQuantizationFinite_annihilationWord (b : HilbertBasis J ℂ OneBoson)
    (U : OneBoson ≃ₗᵢ[ℂ] OneBoson) (L : List J) (u : finiteSectorDomain Sector) :
    secondQuantizationFinite b U (finiteParticleAnnihilationWord (L.map b) u) =
      finiteParticleAnnihilationWord (L.map (fun j => U (b j))) (secondQuantizationFinite b U u) := by
  induction L generalizing u with
  | nil => rfl
  | cons j L ih =>
    change secondQuantizationFinite b U (finiteParticleAnnihilationWord (L.map b) (finiteParticleAnnihilation (b j) u)) =
      finiteParticleAnnihilationWord (L.map (fun j => U (b j))) (finiteParticleAnnihilation (U (b j)) (secondQuantizationFinite b U u))
    rw [ih,secondQuantizationFinite_annihilation]

theorem secondQuantizationFinite_inner (b : HilbertBasis J ℂ OneBoson)
    (U : OneBoson ≃ₗᵢ[ℂ] OneBoson) (u v : finiteSectorDomain Sector) :
    ⟪(secondQuantizationFinite b U u).val,(secondQuantizationFinite b U v).val⟫_ℂ = ⟪u.val,v.val⟫_ℂ :=
  (secondQuantization b U).inner_map_map u.val v.val

end Spatial.Bosons

end
end

section

/-! Exact native Wick transport under the original tensor/Fock unitaries. -/
noncomputable section
open MeasureTheory
open scoped BigOperators InnerProductSpace Classical
namespace Spatial.Analysis
open Spatial.Bosons
variable {J : Type*} {d k : ℕ}

/-- Literal unitary conjugation on the original full configuration tensor. -/
def tensorUnitaryConjugate (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson)
    (U : OneBoson ≃ₗᵢ[ℂ] OneBoson) (k : ℕ) (B : AmbientSector k →L[ℂ] AmbientSector k) :
    AmbientSector k →L[ℂ] AmbientSector k :=
  let T := configurationUnitary b U k
  T.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (B.comp T.toContinuousLinearEquiv.toContinuousLinearMap)

/-- The actual matrix is the same original operator matrix in the image basis. -/
theorem retainedTensorMatrix_tensorUnitaryConjugate
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (U : OneBoson ≃ₗᵢ[ℂ] OneBoson)
    (B : AmbientSector k →L[ℂ] AmbientSector k) (I K : Fin k → Fin d) :
    retainedTensorMatrix b k (tensorUnitaryConjugate b U k B) I K =
      retainedTensorMatrix (unitaryImageBasis b U) k B I K := by
  let T := configurationUnitary b U k
  change ⟪retainedTensorMode b k I,T.symm (B (T (retainedTensorMode b k K)))⟫_ℂ = _
  rw [←T.inner_map_map (retainedTensorMode b k I) (T.symm (B (T (retainedTensorMode b k K)))),T.apply_symm_apply]
  simp only [T,retainedTensorMatrix,retainedTensorMode,configurationUnitary_rawTensor,unitaryImageBasis_apply]

theorem secondQuantizationFinite_creationWord_ofFn
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (U : OneBoson ≃ₗᵢ[ℂ] OneBoson)
    (I : Fin k → Fin d) (u : finiteSectorDomain Sector) :
    secondQuantizationFinite b U (finiteParticleCreationWord (List.ofFn (fun j => b (Sum.inl (I j)))) u) =
      finiteParticleCreationWord (List.ofFn (fun j => unitaryImageBasis b U (Sum.inl (I j))))
        (secondQuantizationFinite b U u) := by
  simpa only [List.map_ofFn,Function.comp_def,unitaryImageBasis_apply] using
    secondQuantizationFinite_creationWord b U (List.ofFn (fun j => Sum.inl (I j))) u

theorem secondQuantizationFinite_annihilationWord_ofFn
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (U : OneBoson ≃ₗᵢ[ℂ] OneBoson)
    (I : Fin k → Fin d) (u : finiteSectorDomain Sector) :
    secondQuantizationFinite b U (finiteParticleAnnihilationWord (List.ofFn (fun j => b (Sum.inl (I j)))) u) =
      finiteParticleAnnihilationWord (List.ofFn (fun j => unitaryImageBasis b U (Sum.inl (I j))))
        (secondQuantizationFinite b U u) := by
  simpa only [List.map_ofFn,Function.comp_def,unitaryImageBasis_apply] using
    secondQuantizationFinite_annihilationWord b U (List.ofFn (fun j => Sum.inl (I j))) u

/-- Native Wick covariance on the original invariant finite-particle domain. -/
theorem secondQuantizationFinite_wick
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (U : OneBoson ≃ₗᵢ[ℂ] OneBoson)
    (α : ℝ) (B : AmbientSector k →L[ℂ] AmbientSector k) (u : finiteSectorDomain Sector) :
    secondQuantizationFinite b U (finiteModeWickExpression b α k (tensorUnitaryConjugate b U k B) u) =
      finiteModeWickExpression (unitaryImageBasis b U) α k B (secondQuantizationFinite b U u) := by
  simp only [finiteModeWickExpression,LinearMap.smul_apply,LinearMap.sum_apply,mul_apply_eq_comp,
    map_smul,map_sum,retainedTensorMatrix_tensorUnitaryConjugate,
    secondQuantizationFinite_creationWord_ofFn,secondQuantizationFinite_annihilationWord_ofFn]

/-- Original quadratic pairing transport, with exact alpha normalization. -/
theorem finiteModeWickExpression_unitary_pairing
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (U : OneBoson ≃ₗᵢ[ℂ] OneBoson)
    (α : ℝ) (B : AmbientSector k →L[ℂ] AmbientSector k) (u : finiteSectorDomain Sector) :
    ⟪u.val,(finiteModeWickExpression b α k (tensorUnitaryConjugate b U k B) u).val⟫_ℂ =
      ⟪(secondQuantizationFinite b U u).val,
        (finiteModeWickExpression (unitaryImageBasis b U) α k B (secondQuantizationFinite b U u)).val⟫_ℂ := by
  rw [←secondQuantizationFinite_inner b U u (finiteModeWickExpression b α k (tensorUnitaryConjugate b U k B) u),
    secondQuantizationFinite_wick]

theorem physicalFrameKernelOperator_eq_tensorConjugate
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (y : Spatial.EuclideanSpace3)
    (F : Coordinates k → ℝ) (hF : Measurable F) {A : ℝ} (hbound : ∀ x, |F x| ≤ A) :
    physicalFrameKernelOperator b y F hF hbound =
      tensorUnitaryConjugate b (physicalObservableFrame y) k (densityKernelMultiplier F hF hbound) := rfl

/-- The transported native physical quantum pairing is the actual original
retained extraction of the transformed physical state, with the same literal F. -/
theorem physicalFrame_retainedExtraction_kernel_pairing
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (y : Spatial.EuclideanSpace3)
    (α : ℝ) (N : ℕ) (F : Coordinates k → ℝ) (hF : Measurable F)
    (A : ℝ) (hbound : ∀ x, |F x| ≤ A) (u : finiteSectorDomain Sector)
    (hu : cutoff Sector N u.val = u.val) :
    let U := physicalObservableFrame y
    let c := unitaryImageBasis b U
    let v := secondQuantization b U u.val
    ⟪u.val,(finiteModeWickExpression b α k (physicalFrameKernelOperator b y F hF hbound) u).val⟫_ℂ =
      ⟪finiteCutoffRetainedExtraction c α k N v,
        finiteExtractionKernelMultiplier F hF A hbound N (finiteCutoffRetainedExtraction c α k N v)⟫_ℂ := by
  dsimp only
  rw [physicalFrameKernelOperator_eq_tensorConjugate,finiteModeWickExpression_unitary_pairing]
  have hcut : cutoff Sector N (secondQuantizationFinite b (physicalObservableFrame y) u).val =
      (secondQuantizationFinite b (physicalObservableFrame y) u).val := by
    rw [secondQuantizationFinite_val,←secondQuantization_cutoff,hu]
  have h := finiteModeWickExpression_retained_kernel_pairing
    (unitaryImageBasis b (physicalObservableFrame y)) α N F hF A hbound
    (secondQuantizationFinite b (physicalObservableFrame y) u) hcut
  simpa only [secondQuantizationFinite_val] using h

end Spatial.Analysis

end
end

section

/-! Exact physical quantum extraction pairing on the original electron space. -/
noncomputable section
open MeasureTheory Filter
open scoped BigOperators InnerProductSpace Classical
namespace Spatial.Analysis
open Spatial.Bosons
variable {J : Type*} {d k : ℕ}

def physicalFrameElectronState (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson)
    (y : Spatial.EuclideanSpace3) (Y : ElectronPhononSpace) : ElectronPhononSpace :=
  (secondQuantization b (physicalObservableFrame y)).toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 volume Y

/-- The same literal physical kernel/extraction pairing, obtained from native
Wick covariance; no new frame equality or domain hypothesis is assumed. -/
theorem retainedExtractionElectronPairing_physical_kernel
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (y : Spatial.EuclideanSpace3)
    (α : ℝ) (N : ℕ) (F : Coordinates k → ℝ) (hF : Measurable F)
    (A : ℝ) (hbound : ∀ x, |F x| ≤ A) (Y : ElectronPhononSpace)
    (hY : (cutoff Sector N).compLpL 2 volume Y = Y) :
    let c := unitaryImageBasis b (physicalObservableFrame y)
    let V := physicalFrameElectronState b y Y
    let p := (finiteCutoffRetainedExtraction c α k N).compLpL 2 volume V
    retainedExtractionElectronPairing b α N (physicalFrameKernelOperator b y F hF hbound) Y =
      ⟪p,(finiteExtractionKernelMultiplier F hF A hbound N).compLpL 2 volume p⟫_ℂ := by
  let c := unitaryImageBasis b (physicalObservableFrame y)
  let V := physicalFrameElectronState b y Y
  let p := (finiteCutoffRetainedExtraction c α k N).compLpL 2 volume V
  let M := finiteExtractionKernelMultiplier F hF A hbound N
  have hQ := retainedExtractionElectronPairing_integral b α N (physicalFrameKernelOperator b y F hF hbound) Y
  have hcut := (cutoff Sector N).coeFn_compLpL Y
  rw [hY] at hcut
  have he : (fun x : Spatial.EuclideanSpace3 => ∑ m : Fin (N+1),
      ⟪retainedExtractionBlockMap b α k N m (Y x),
        amplify (sectorMeasure m.val) (physicalFrameKernelOperator b y F hF hbound)
          (retainedExtractionBlockMap b α k N m (Y x))⟫_ℂ) =ᵐ[volume]
      (fun x => ⟪p x,(M.compLpL 2 volume p) x⟫_ℂ) := by
    have hv := (secondQuantization b (physicalObservableFrame y)).toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLpL Y
    have hp := (finiteCutoffRetainedExtraction c α k N).coeFn_compLpL V
    have hm := M.coeFn_compLpL p
    filter_upwards [hcut,hv,hp,hm] with x hx hxv hxp hxm
    change V x = secondQuantization b (physicalObservableFrame y) (Y x) at hxv
    rw [hxm,hxp,hxv]
    simp only [retainedExtractionBlockMap_apply]
    let u := unshiftedCutoffFiniteVector N (Y x) hx.symm
    have hl := finiteModeWickExpression_retained_operator_pairing b α N
      (physicalFrameKernelOperator b y F hF hbound) u hx.symm
    have hr := physicalFrame_retainedExtraction_kernel_pairing b y α N F hF A hbound u hx.symm
    change ⟪Y x,(finiteModeWickExpression b α k (physicalFrameKernelOperator b y F hF hbound) u).val⟫_ℂ = _ at hl
    change ⟪Y x,(finiteModeWickExpression b α k (physicalFrameKernelOperator b y F hF hbound) u).val⟫_ℂ = _ at hr
    exact hl.symm.trans hr
  calc
    _ = ∫ x : Spatial.EuclideanSpace3, ∑ m : Fin (N+1),
        ⟪retainedExtractionBlockMap b α k N m (Y x),
          amplify (sectorMeasure m.val) (physicalFrameKernelOperator b y F hF hbound)
            (retainedExtractionBlockMap b α k N m (Y x))⟫_ℂ := hQ.2.symm
    _ = ∫ x : Spatial.EuclideanSpace3, ⟪p x,(M.compLpL 2 volume p) x⟫_ℂ := integral_congr_ae he
    _ = _ := by rw [L2.inner_def]

end Spatial.Analysis

end
end

section

/-! Physical observable ordering with the literal original kernel pairing. -/
noncomputable section
open MeasureTheory Filter
open scoped BigOperators InnerProductSpace Classical
namespace Spatial.Analysis
open Spatial.Bosons
variable {J : Type*} {d k : ℕ}

/-- Actual physical retained-extraction kernel, same physical coherent field. -/
theorem physicalFrame_extractionElectron_coherent_bound
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (y : Spatial.EuclideanSpace3)
    (α C D : ℝ) (N : ℕ)
    (hα : 0 < α) (hC : 0 ≤ C) (hN : (N:ℝ) ≤ C*α^2) (hD : (d:ℝ)*α⁻¹^2 ≤ D)
    (F : Coordinates k → ℝ) (hF : Measurable F) (A : ℝ) (hA : 0 ≤ A) (hbound : ∀ x, |F x| ≤ A)
    (Y : ElectronPhononSpace) (hY : (cutoff Sector N).compLpL 2 volume Y = Y) :
    let c := unitaryImageBasis b (physicalObservableFrame y)
    let p := (finiteCutoffRetainedExtraction c α k N).compLpL 2 volume (physicalFrameElectronState b y Y)
    let H := fun z : Fin d → ℂ =>
      (fieldDensityPolynomial F (coherentClassicalField b (y,z)):ℂ) *
        (‖(finiteModeCoherentEvaluationCLM b α z).compLpL 2 volume Y‖^2:ℂ)
    ‖((α^2/Real.pi)^d:ℂ)*(∫ z, H z) -
      ⟪p,(finiteExtractionKernelMultiplier F hF A hbound N).compLpL 2 volume p⟫_ℂ‖ ≤
        coherentOrderingErrorConstant k C D * A * ((d:ℝ)*α⁻¹^2) * ‖Y‖^2 := by
  have h := physicalFrame_retainedExtraction_electron_ordering_bound b y α C D N hα hC hN hD F hF A hA hbound Y hY
  rw [retainedExtractionElectronPairing_physical_kernel b y α N F hF A hbound Y hY] at h
  exact h

/-- Exact cancellation of the original moving frame; physical Fourier inverse
is kept explicit, without assuming any state transformation equality. -/
theorem physicalFrameElectronState_inverseFrame
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (L : ℝ)
    (Y : ElectronPhononSpace) (y : Spatial.EuclideanSpace3) :
    physicalFrameElectronState b y (inverseFrameLocalizedElectronState b L Y y) =
      (secondQuantization b (physicalFourierUnitary (H := ℂ)).symm).toContinuousLinearEquiv.toContinuousLinearMap.compLpL
        2 volume (electronLocalization L y Y) := by
  let V := electronLocalization L y Y
  let T := (secondQuantization b (oneBosonModulation y)).symm
  let S := secondQuantization b (physicalObservableFrame y)
  let R := secondQuantization b (physicalFourierUnitary (H := ℂ)).symm
  have he (v : BosonicFockSpace) : S (T v) = R v := by
    dsimp only [S,T,R]
    rw [physicalObservableFrame,secondQuantization_trans]
    change secondQuantization b (physicalFourierUnitary (H := ℂ)).symm
      (secondQuantization b (oneBosonModulation y) ((secondQuantization b (oneBosonModulation y)).symm v)) = _
    rw [LinearIsometryEquiv.apply_symm_apply]
  change S.toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 volume
    (T.toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 volume V) =
      R.toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 volume V
  apply Lp.ext
  filter_upwards [S.toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLpL
    (T.toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 volume V),
    T.toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLpL V,
    R.toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLpL V] with x hx hy hz
  rw [hx,hy,hz]
  exact he (V x)

end Spatial.Analysis

end
end
