import StrongCoupling.Analysis.Sobolev.Test
import StrongCoupling.Spatial.Analysis.SmoothTestDensity
import StrongCoupling.Spatial.Analysis.TestFunctions
import StrongCoupling.Spatial.Energy.ConfigurationCutoffs
import StrongCoupling.Spatial.Energy.FullSpaceFormGraphEquivalence
import StrongCoupling.Spatial.Operators.UniformFormLimit

/-!
# Weighted Full Space Form Graph
-/

section

/-! Bounded adapters from the original complete full form domain to its
physical number graph and coordinate kinetic actions. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace ENNReal Classical
namespace Spatial.Bosons
open Spatial.Analysis

private theorem freeForm_shiftedNumber_bound (u : FreeFormDomain) :
    ∃ hN : (show freeFormOperator.domain from u).val ∈ (physicalShiftedNumberPower (1/2)).domain,
      ‖physicalShiftedNumberPower (1/2) ⟨(show freeFormOperator.domain from u).val,hN⟩‖ ≤ ‖u‖ := by
  rw [physicalShiftedNumberHalf_eq_sectorMultiplier,freeFormDomain_norm]
  change ∃ hN : (show freeFormOperator.domain from u).val ∈
    (physicalSectorMultiplier (fun n _ => Real.sqrt ((n:ℝ)+1))).domain,
    ‖physicalSectorMultiplier (fun n _ => Real.sqrt ((n:ℝ)+1)) ⟨(show freeFormOperator.domain from u).val,hN⟩‖ ≤
      ‖physicalSectorMultiplier freeFormWeight (show freeFormOperator.domain from u)‖
  simpa only [one_mul] using physicalSectorMultiplier_domination
    (fun n _ => Real.sqrt ((n:ℝ)+1)) freeFormWeight (fun _ => measurable_const)
    (C := 1) zero_le_one (fun n p => by
      rw [abs_of_nonneg (Real.sqrt_nonneg _),one_mul,
        abs_of_nonneg (zero_le_one.trans (freeFormWeight_one n p))]
      apply Real.sqrt_le_sqrt
      change (n:ℝ)+1 ≤ 1+(‖p‖^2+(n:ℝ))
      nlinarith [sq_nonneg ‖p‖]) (show freeFormOperator.domain from u)

def freeFormNumberLinear : FreeFormDomain →ₗ[ℂ]
    PhysicalNumberWeightedDomain (volume : Measure Spatial.EuclideanSpace3) Sector (1/2) (by norm_num) where
  toFun u := ⟨(show freeFormOperator.domain from u).val,(freeForm_shiftedNumber_bound u).choose⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

theorem freeFormNumberLinear_bound (u : FreeFormDomain) : ‖freeFormNumberLinear u‖ ≤ ‖u‖ := by
  rw [Spatial.HilbertSpace.weightedDomain_norm]
  exact (freeForm_shiftedNumber_bound u).choose_spec

def freeFormNumberMap : FreeFormDomain →L[ℂ]
    PhysicalNumberWeightedDomain (volume : Measure Spatial.EuclideanSpace3) Sector (1/2) (by norm_num) :=
  freeFormNumberLinear.mkContinuous 1 (fun u => by simpa only [one_mul] using freeFormNumberLinear_bound u)

theorem freeFormNumberMap_ambient (u : FreeFormDomain) :
    (show (physicalShiftedNumberPower (1/2)).domain from freeFormNumberMap u).val = freeFormDomainInclusion u :=
  (freeFormDomainInclusion_apply u).symm

private theorem freeForm_coordinate_bound (u : FreeFormDomain) (j : Fin 3) :
    ∃ hj : (show freeFormOperator.domain from u).val ∈ (electronMomentumCoordinate j).domain,
      ‖electronMomentumCoordinate j ⟨(show freeFormOperator.domain from u).val,hj⟩‖ ≤ ‖u‖ := by
  let v : freeFormOperator.domain := u
  obtain ⟨hj,hb⟩ := electronMomentumCoordinate_modulus_bound j ⟨v.val,freeForm_momentum_mem v⟩
  refine ⟨hj,hb.trans ?_⟩
  have h := freeForm_norm_identity u
  change ‖u‖^2 = ‖v.val‖^2+‖freeMomentumModulus ⟨v.val,freeForm_momentum_mem v⟩‖^2+
    ‖freeRootNumber ⟨v.val,freeForm_rootNumber_mem v⟩‖^2 at h
  nlinarith [sq_nonneg ‖v.val‖,sq_nonneg ‖freeRootNumber ⟨v.val,freeForm_rootNumber_mem v⟩‖,
    norm_nonneg u,norm_nonneg (freeMomentumModulus ⟨v.val,freeForm_momentum_mem v⟩)]

def freeFormMomentumInputLinear (j : Fin 3) : FreeFormDomain →ₗ[ℂ] (electronMomentumCoordinate j).domain where
  toFun u := ⟨(show freeFormOperator.domain from u).val,(freeForm_coordinate_bound u j).choose⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

def freeFormMomentumLinear (j : Fin 3) : FreeFormDomain →ₗ[ℂ] ElectronPhononSpace :=
  (electronMomentumCoordinate j).toFun.comp (freeFormMomentumInputLinear j)

theorem freeFormMomentumLinear_bound (j : Fin 3) (u : FreeFormDomain) :
    ‖freeFormMomentumLinear j u‖ ≤ ‖u‖ := (freeForm_coordinate_bound u j).choose_spec

def freeFormMomentumMap (j : Fin 3) : FreeFormDomain →L[ℂ] ElectronPhononSpace :=
  (freeFormMomentumLinear j).mkContinuous 1 (fun u => by simpa only [one_mul] using freeFormMomentumLinear_bound j u)

/-- The existing smooth product core, lifted to the original form domain. -/
def smoothProductFormInput (φ : SmoothScalarTest) (v : BosonicFockSpace)
    (hv : v ∈ finiteSectorDomain Sector) : FreeFormDomain :=
  smoothProductGraphToFormMap (smoothProductSmoothInput φ v hv)

theorem smoothProductFormInput_ambient (φ : SmoothScalarTest) (v : BosonicFockSpace)
    (hv : v ∈ finiteSectorDomain Sector) :
    freeFormDomainInclusion (smoothProductFormInput φ v hv) =
      (ContinuousLinearMap.toSpanSingleton ℂ v).compLp φ.toL2 := by
  rw [smoothProductFormInput,smoothProductGraphToForm_inclusion,smoothProductSmoothInput_ambient]

def smoothProductFormInputs : Set FreeFormDomain :=
  {u | ∃ (φ : SmoothScalarTest) (v : BosonicFockSpace) (hv : v ∈ finiteSectorDomain Sector),
    u = smoothProductFormInput φ v hv}

/-- The already verified common core gives density of the span of these
concrete form inputs; no additional completion or regularity is assumed. -/
theorem dense_span_smoothProductFormInputs :
    Dense ((Submodule.span ℂ smoothProductFormInputs : Submodule ℂ FreeFormDomain) : Set FreeFormDomain) := by
  let V : Submodule ℂ FreeFormDomain := Submodule.span ℂ smoothProductFormInputs
  have hmap : smoothFiniteProductCore ≤ V.map freeFormDomainInclusion.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨φ,v,hv,rfl⟩
    exact ⟨smoothProductFormInput φ v hv,Submodule.subset_span ⟨φ,v,hv,rfl⟩,
      smoothProductFormInput_ambient φ v hv⟩
  have hcore : smoothFiniteFormCore ≤ V := by
    intro u hu
    obtain ⟨v,hv,he⟩ := hmap hu
    have he' : v = u := by
      apply Subtype.ext
      exact (freeFormDomainInclusion_apply v).symm.trans
        (he.trans (freeFormDomainInclusion_apply u))
    exact he' ▸ hv
  exact smoothFiniteFormCore_dense.mono hcore

variable (m : ∀ n, Coordinates (n+1) → ℂ) (hm : ∀ n, Measurable (m n))
  {r : ℝ} (hr : 0 ≤ r) (hb : ∀ n, ∀ᵐ K ∂sectorMeasure (n+1), ‖m n K‖ ≤ r)
  (hp : ∀ n (τ : Equiv.Perm (Fin n)) K,
    m n (coordinatePermutation (n+1) (extendSpectator n τ) K) = m n K)

/-- The actual full-space pairing as a bounded form on its original graph. -/
def weightedFullAnnihilationForm (g : OneBoson) : BoundedForm FreeFormDomain :=
  Spatial.Operators.operatorBoundedForm
    (freeFormDomainInclusion.adjoint.comp
      ((configurationWeightedTranslatedAnnihilation m hm hr hb hp g).comp freeFormNumberMap))

@[simp] theorem weightedFullAnnihilationForm_apply (g : OneBoson) (s t : FreeFormDomain) :
    weightedFullAnnihilationForm m hm hr hb hp g s t =
      ⟪freeFormDomainInclusion s,
        configurationWeightedTranslatedAnnihilation m hm hr hb hp g (freeFormNumberMap t)⟫_ℂ := by
  rw [weightedFullAnnihilationForm,Spatial.Operators.operatorBoundedForm_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_right]
  rfl

/-- The two mixed electron terms, already continuous on the complete form
space before the smooth-core identity is extended. -/
def weightedFullMomentumForm (g : OneBoson) (j : Fin 3) : BoundedForm FreeFormDomain :=
  Spatial.Operators.operatorBoundedForm
    ((freeFormMomentumMap j).adjoint.comp
      ((configurationWeightedTranslatedAnnihilation m hm hr hb hp g).comp freeFormNumberMap) -
    ((configurationWeightedTranslatedCreation m hm hr hb hp g).comp freeFormNumberMap).adjoint.comp
      (freeFormMomentumMap j))

@[simp] theorem weightedFullMomentumForm_apply (g : OneBoson) (j : Fin 3) (s t : FreeFormDomain) :
    weightedFullMomentumForm m hm hr hb hp g j s t =
      ⟪freeFormMomentumMap j s,configurationWeightedTranslatedAnnihilation m hm hr hb hp g (freeFormNumberMap t)⟫_ℂ-
      ⟪configurationWeightedTranslatedCreation m hm hr hb hp g (freeFormNumberMap s),freeFormMomentumMap j t⟫_ℂ := by
  rw [weightedFullMomentumForm,Spatial.Operators.operatorBoundedForm_apply,
    sub_apply,inner_sub_right]
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_right]

private def finiteSectorNumberFormInput (v : BosonicFockSpace)
    (hv : v ∈ finiteSectorDomain Sector) : PhononNumberFormGraph :=
  ⟨v,(finiteSectorDomain_le Sector (fun n => ((n:ℝ)+1)^(1/2:ℝ))) hv⟩

private theorem finiteSectorNumberFormInput_embedding (v : BosonicFockSpace)
    (hv : v ∈ finiteSectorDomain Sector) :
    numberDomainEmbedding (1/2) (by norm_num) (finiteSectorNumberFormInput v hv) = v := by
  rw [numberDomainEmbedding_apply]
  rfl

private theorem freeFormNumberMap_product (φ : SmoothScalarTest) (v : BosonicFockSpace)
    (hv : v ∈ finiteSectorDomain Sector) :
    freeFormNumberMap (smoothProductFormInput φ v hv) =
      numberGraphProductInput φ.toL2 (finiteSectorNumberFormInput v hv) := by
  apply Subtype.ext
  rw [freeFormNumberMap_ambient,smoothProductFormInput_ambient,numberGraphProductInput_ambient,
    finiteSectorNumberFormInput_embedding]

private theorem freeFormMomentumMap_product (φ : SmoothScalarTest) (v : BosonicFockSpace)
    (hv : v ∈ finiteSectorDomain Sector) (j : Fin 3) :
    freeFormMomentumMap j (smoothProductFormInput φ v hv) =
      electronMomentumCoordinate j (numberGraphProductMomentumInput
        (StrongCoupling.Analysis.Sobolev.Test.ofSmoothScalarTest φ) (finiteSectorNumberFormInput v hv) j) := by
  change electronMomentumCoordinate j (freeFormMomentumInputLinear j (smoothProductFormInput φ v hv)) = _
  congr 1
  apply Subtype.ext
  change (show freeFormOperator.domain from smoothProductFormInput φ v hv).val =
    (show (physicalShiftedNumberPower (1/2)).domain from numberGraphProductInput
      (StrongCoupling.Analysis.Sobolev.Test.toLp 2 (StrongCoupling.Analysis.Sobolev.Test.ofSmoothScalarTest φ)) (finiteSectorNumberFormInput v hv)).val
  rw [← freeFormDomainInclusion_apply,smoothProductFormInput_ambient,numberGraphProductInput_ambient,
    finiteSectorNumberFormInput_embedding,StrongCoupling.Analysis.Sobolev.Test.ofSmoothScalarTest_toLp_two]

private theorem weightedFullAnnihilationForm_band_product
    (c L M : ℝ) (hL : 0 < L) (hLM : L ≤ M)
    (φ ψ : SmoothScalarTest) (v w : BosonicFockSpace)
    (hv : v ∈ finiteSectorDomain Sector) (hw : w ∈ finiteSectorDomain Sector) :
    weightedFullAnnihilationForm m hm hr hb hp
      (physicalInverseNormCutoffSmearing c M (hL.trans_le hLM)-physicalInverseNormCutoffSmearing c L hL)
      (smoothProductFormInput φ v hv) (smoothProductFormInput ψ w hw) =
    ((-Complex.I) • ∑ j : Fin 3, weightedFullMomentumForm m hm hr hb hp
      (inverseNormCutoffDivergenceField c L M hL j) j)
      (smoothProductFormInput φ v hv) (smoothProductFormInput ψ w hw) := by
  have h := configurationWeightedTranslatedAnnihilation_band_momentum_product m hm hr hb hp c L M hL hLM
    (StrongCoupling.Analysis.Sobolev.Test.ofSmoothScalarTest φ) (StrongCoupling.Analysis.Sobolev.Test.ofSmoothScalarTest ψ)
    (finiteSectorNumberFormInput v hv) (finiteSectorNumberFormInput w hw)
  simp only [StrongCoupling.Analysis.Sobolev.Test.ofSmoothScalarTest_toLp_two] at h
  rw [← freeFormNumberMap_product φ v hv,← freeFormNumberMap_product ψ w hw,freeFormNumberMap_ambient] at h
  simp_rw [← freeFormMomentumMap_product φ v hv,← freeFormMomentumMap_product ψ w hw] at h
  simpa only [weightedFullAnnihilationForm_apply,weightedFullMomentumForm_apply,
    smul_apply,sum_apply,smul_eq_mul] using h

/-- Weak electron integration by parts extends to the ENTIRE original
complete form domain. No number-domain assumption is imposed on P_x t. -/
theorem weightedFullAnnihilationForm_band
    (c L M : ℝ) (hL : 0 < L) (hLM : L ≤ M) :
    weightedFullAnnihilationForm m hm hr hb hp
      (physicalInverseNormCutoffSmearing c M (hL.trans_le hLM)-physicalInverseNormCutoffSmearing c L hL) =
    (-Complex.I) • ∑ j : Fin 3, weightedFullMomentumForm m hm hr hb hp
      (inverseNormCutoffDivergenceField c L M hL j) j := by
  let B := weightedFullAnnihilationForm m hm hr hb hp
    (physicalInverseNormCutoffSmearing c M (hL.trans_le hLM)-physicalInverseNormCutoffSmearing c L hL)
  let C := (-Complex.I) • ∑ j : Fin 3, weightedFullMomentumForm m hm hr hb hp
    (inverseNormCutoffDivergenceField c L M hL j) j
  let d : BoundedForm FreeFormDomain := B-C
  have hgen (s : FreeFormDomain) (hs : s ∈ smoothProductFormInputs)
      (t : FreeFormDomain) (ht : t ∈ smoothProductFormInputs) : d s t = 0 := by
    rcases hs with ⟨φ,v,hv,rfl⟩
    rcases ht with ⟨ψ,w,hw,rfl⟩
    change B _ _-C _ _ = 0
    exact sub_eq_zero.mpr (weightedFullAnnihilationForm_band_product m hm hr hb hp c L M hL hLM φ ψ v w hv hw)
  have hsgen (s : FreeFormDomain) (hs : s ∈ smoothProductFormInputs) :
      Submodule.span ℂ smoothProductFormInputs ≤ (d s).toLinearMap.ker := by
    apply Submodule.span_le.mpr
    intro t ht
    exact hgen s hs t ht
  apply form_dense_determination B C _ dense_span_smoothProductFormInputs
  intro s hs t ht
  have houter : Submodule.span ℂ smoothProductFormInputs ≤ (d.flip t).toLinearMap.ker := by
    apply Submodule.span_le.mpr
    intro v hv
    change d v t = 0
    have hh := hsgen v hv ht
    change d v t = 0 at hh
    exact hh
  have hzero := houter hs
  change d s t = 0 at hzero
  change B s t = C s t
  exact sub_eq_zero.mp hzero

private theorem freeFormTranslatedAnnihilation_bound (g : OneBoson) (u : FreeFormDomain) :
    ‖configurationWeightedTranslatedAnnihilation m hm hr hb hp g (freeFormNumberMap u)‖ ≤
      (‖g‖*r)*‖u‖ := by
  exact (((configurationWeightedTranslatedAnnihilation m hm hr hb hp g).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (configurationWeightedTranslatedAnnihilation_norm m hm hr hb hp g) (norm_nonneg _))).trans
      (mul_le_mul_of_nonneg_left (freeFormNumberLinear_bound u) (mul_nonneg (norm_nonneg g) hr))

private theorem freeFormTranslatedCreation_bound (g : OneBoson) (u : FreeFormDomain) :
    ‖configurationWeightedTranslatedCreation m hm hr hb hp g (freeFormNumberMap u)‖ ≤
      (‖g‖*r)*‖u‖ := by
  exact (((configurationWeightedTranslatedCreation m hm hr hb hp g).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (configurationWeightedTranslatedCreation_norm m hm hr hb hp g) (norm_nonneg _))).trans
      (mul_le_mul_of_nonneg_left (freeFormNumberLinear_bound u) (mul_nonneg (norm_nonneg g) hr))

theorem weightedFullMomentumForm_norm (g : OneBoson) (j : Fin 3) :
    ‖weightedFullMomentumForm m hm hr hb hp g j‖ ≤ 2*‖g‖*r := by
  apply (form_norm_le_iff _ (by positivity)).mpr
  intro s t
  rw [weightedFullMomentumForm_apply]
  calc
    _ ≤ ‖⟪freeFormMomentumMap j s,configurationWeightedTranslatedAnnihilation m hm hr hb hp g (freeFormNumberMap t)⟫_ℂ‖+
        ‖⟪configurationWeightedTranslatedCreation m hm hr hb hp g (freeFormNumberMap s),freeFormMomentumMap j t⟫_ℂ‖ := norm_sub_le _ _
    _ ≤ ‖freeFormMomentumMap j s‖*‖configurationWeightedTranslatedAnnihilation m hm hr hb hp g (freeFormNumberMap t)‖+
        ‖configurationWeightedTranslatedCreation m hm hr hb hp g (freeFormNumberMap s)‖*‖freeFormMomentumMap j t‖ :=
      add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
    _ ≤ ‖s‖*((‖g‖*r)*‖t‖)+((‖g‖*r)*‖s‖)*‖t‖ := add_le_add
      (mul_le_mul (freeFormMomentumLinear_bound j s) (freeFormTranslatedAnnihilation_bound m hm hr hb hp g t)
        (norm_nonneg _) (norm_nonneg s))
      (mul_le_mul (freeFormTranslatedCreation_bound m hm hr hb hp g s) (freeFormMomentumLinear_bound j t)
        (norm_nonneg _) (by positivity))
    _ = _ := by ring

private theorem divergenceField_norm_bound (c L M : ℝ) (hL : 0 < L) (j : Fin 3) :
    ‖inverseNormCutoffDivergenceField c L M hL j‖ ≤ Real.sqrt (14*unitBallVolume)*|c|/Real.sqrt L := by
  have hc : 0 ≤ 14*unitBallVolume := mul_nonneg (by norm_num) unitBallVolume_pos.le
  have h := Real.sqrt_le_sqrt (inverseNormCutoffDivergenceField_norm_sq c L M hL j)
  simpa only [Real.sqrt_sq_eq_abs,abs_norm,Real.sqrt_div (mul_nonneg hc (sq_nonneg c)),
    Real.sqrt_mul hc] using h

/-- Uniform two-cutoff tail bound on the original complete full form domain. -/
theorem weightedFullAnnihilationForm_band_norm
    (c L M : ℝ) (hL : 0 < L) (hLM : L ≤ M) :
    ‖weightedFullAnnihilationForm m hm hr hb hp
      (physicalInverseNormCutoffSmearing c M (hL.trans_le hLM)-physicalInverseNormCutoffSmearing c L hL)‖ ≤
      6*r*(Real.sqrt (14*unitBallVolume)*|c|/Real.sqrt L) := by
  apply (form_norm_le_iff _ (by positivity)).mpr
  intro s t
  have he := congrArg (fun B : BoundedForm FreeFormDomain => B s t)
    (weightedFullAnnihilationForm_band m hm hr hb hp c L M hL hLM)
  change weightedFullAnnihilationForm m hm hr hb hp
      (physicalInverseNormCutoffSmearing c M (hL.trans_le hLM)-physicalInverseNormCutoffSmearing c L hL) s t =
    -Complex.I * ∑ j : Fin 3, weightedFullMomentumForm m hm hr hb hp
      (inverseNormCutoffDivergenceField c L M hL j) j s t at he
  rw [he,norm_mul,norm_neg,Complex.norm_I,one_mul]
  have hbnd (j : Fin 3) :
      ‖weightedFullMomentumForm m hm hr hb hp (inverseNormCutoffDivergenceField c L M hL j) j s t‖ ≤
        (2*‖inverseNormCutoffDivergenceField c L M hL j‖*r)*‖s‖*‖t‖ :=
    (form_bound _ s t).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (weightedFullMomentumForm_norm m hm hr hb hp _ j) (norm_nonneg s)) (norm_nonneg t))
  calc
    _ ≤ ∑ j : Fin 3, ‖weightedFullMomentumForm m hm hr hb hp (inverseNormCutoffDivergenceField c L M hL j) j s t‖ := norm_sum_le _ _
    _ ≤ ∑ j : Fin 3, (2*‖inverseNormCutoffDivergenceField c L M hL j‖*r)*‖s‖*‖t‖ :=
      Finset.sum_le_sum (fun j _ => hbnd j)
    _ ≤ ∑ _j : Fin 3, (2*(Real.sqrt (14*unitBallVolume)*|c|/Real.sqrt L)*r)*‖s‖*‖t‖ :=
      Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (divergenceField_norm_bound c L M hL j) (by norm_num)) hr)
          (norm_nonneg s)) (norm_nonneg t))
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; ring

end Spatial.Bosons

end
end
