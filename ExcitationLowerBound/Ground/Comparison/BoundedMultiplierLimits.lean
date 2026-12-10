import ExcitationLowerBound.Coherent.Ordering.ConstantWeylNumberEnergy
import ExcitationLowerBound.Ground.Comparison.PhysicalConstantFieldProducts
import ExcitationLowerBound.Ground.Displacement.PekarResidualElectronGap
import ExcitationLowerBound.Ground.Displacement.PekarTranslationDensityMoment
import ExcitationLowerBound.Projection.HilbertSumBoundedForms
import StrongCoupling.Analysis.Riesz.Duality
import StrongCoupling.Analysis.Riesz.Interpolation
import StrongCoupling.Analysis.Sobolev.Mollification
import StrongCoupling.Analysis.Sobolev.WeakGraph
import StrongCoupling.Classical.Electron.EnergySpace
import StrongCoupling.Classical.Electron.Response
import StrongCoupling.Classical.Functional.Basic
import StrongCoupling.Classical.Hessian.Operator.Definition
import StrongCoupling.Classical.Hessian.Operator.RealFields
import StrongCoupling.Classical.Hessian.Operator.SpatialFactor
import StrongCoupling.Classical.Minimizers.Centered
import StrongCoupling.Spatial.Analysis.SmoothTestDensity
import StrongCoupling.Spatial.Energy.FiniteConfigurationCutoffs
import StrongCoupling.Spatial.Energy.UltravioletCutoffNorms
import StrongCoupling.Spatial.Fourier.SecondQuantizationNaturality

/-!
# Bounded Multiplier Limits
-/

section

noncomputable section
open scoped InnerProductSpace
namespace Spatial.Bosons

lemma ordinaryAnnihilationHalfMap_coherent (f g : OneBoson) :
    ordinaryAnnihilationHalfMap f (coherentExponentialWeighted (1/2) (by norm_num) g)=
      ⟪f,g⟫_ℂ • exponentialVector g := by
  rw [ordinaryAnnihilationHalfMap_apply]
  have hi : ordinaryAnnihilationRootInput f (numberHalfWeightedInput
      (coherentExponentialWeighted (1/2) (by norm_num) g))=
      ordinaryAnnihilationAllInput f (coherentExponentialAll g) := by
    apply Subtype.ext
    change numberDomainEmbedding (1/2) (by norm_num)
      (coherentExponentialWeighted (1/2) (by norm_num) g)=exponentialVector g
    rw [numberDomainEmbedding_apply,coherentExponentialWeighted_ambient]
  rw [hi]
  exact exponentialVector_annihilation f g

lemma ordinaryAnnihilationHalfMap_add (f g : OneBoson) :
    ordinaryAnnihilationHalfMap (f+g)=ordinaryAnnihilationHalfMap f+ordinaryAnnihilationHalfMap g := by
  apply ContinuousLinearMap.ext_on numberHalfCore_dense
  rintro u ⟨h,rfl⟩
  simp only [add_apply,ordinaryAnnihilationHalfMap_coherent,inner_add_left,add_smul]

lemma ordinaryAnnihilationHalfMap_smul (c : ℂ) (f : OneBoson) :
    ordinaryAnnihilationHalfMap (c • f)=(starRingEnd ℂ c) • ordinaryAnnihilationHalfMap f := by
  apply ContinuousLinearMap.ext_on numberHalfCore_dense
  rintro u ⟨h,rfl⟩
  simp only [smul_apply,ordinaryAnnihilationHalfMap_coherent,inner_smul_left,smul_smul]

def ordinaryAnnihilationParameterLinear (u : PhononNumberFormGraph) : OneBoson →ₗ⋆[ℂ] BosonicFockSpace where
  toFun f := ordinaryAnnihilationHalfMap f u
  map_add' f g := by rw [ordinaryAnnihilationHalfMap_add]; rfl
  map_smul' c f := by rw [ordinaryAnnihilationHalfMap_smul]; rfl

/-- Bounded conjugate-linear dependence of the original annihilator on its
field parameter, on the whole original complete number graph. -/
def ordinaryAnnihilationParameterMap (u : PhononNumberFormGraph) : OneBoson →L⋆[ℂ] BosonicFockSpace := by
  let L := ordinaryAnnihilationParameterLinear u
  refine LinearMap.mkContinuous (𝕜 := ℂ) (𝕜₂ := ℂ) (E := OneBoson) (F := BosonicFockSpace) L ‖u‖ ?_
  intro f
  have h := ordinaryAnnihilationHalfLinear_norm f u
  change ‖L f‖ ≤ ‖f‖*‖u‖ at h
  exact h.trans_eq (mul_comm _ _)

@[simp] lemma ordinaryAnnihilationParameterMap_apply (u : PhononNumberFormGraph) (f : OneBoson) :
    ordinaryAnnihilationParameterMap u f=ordinaryAnnihilationHalfMap f u := rfl

end Spatial.Bosons

end
end

section

noncomputable section
namespace Spatial.Bosons

/-- Original annihilation is real-linear in its smearing on the WHOLE
original number graph; the complex anti-linearity is retained explicitly. -/
lemma ordinaryAnnihilationHalfMap_real_smul (r : ℝ) (f : OneBoson) (u : PhononNumberFormGraph) :
    ordinaryAnnihilationHalfMap ((r:ℂ) • f) u=(r:ℂ) • ordinaryAnnihilationHalfMap f u := by
  have h := congrArg (fun L : PhononNumberFormGraph →L[ℂ] BosonicFockSpace => L u)
    (ordinaryAnnihilationHalfMap_smul (r:ℂ) f)
  have hr : starRingEnd ℂ (r:ℂ)=(r:ℂ) := Complex.conj_ofReal r
  change ordinaryAnnihilationHalfMap ((r:ℂ) • f) u=
    (starRingEnd ℂ (r:ℂ)) • ordinaryAnnihilationHalfMap f u at h
  exact h.trans (congrArg (fun c : ℂ => c • ordinaryAnnihilationHalfMap f u) hr)

end Spatial.Bosons

end
end

section

noncomputable section
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons

lemma physicalConstantAnnihilationMap_scaled_ground_pairing
    (α : ℝ) (φ : OneBoson) (s t : PhononNumberFormGraph) :
    inner ℂ (pekarProductFormInput StrongCoupling.Pekar.centeredMinimizer s).val
      (physicalConstantAnnihilationMap ((α:ℂ) • φ) (pekarProductFormInput StrongCoupling.Pekar.centeredMinimizer t))=
      (α:ℂ)*inner ℂ (numberDomainEmbedding (1/2) (by norm_num) s) (ordinaryAnnihilationHalfMap φ t) :=
  (physicalConstantAnnihilationMap_ground_pairing ((α:ℂ) • φ) s t).trans
    ((congrArg (fun v : BosonicFockSpace => inner ℂ (numberDomainEmbedding (1/2) (by norm_num) s) v)
      (ordinaryAnnihilationHalfMap_real_smul α φ t)).trans (inner_smul_right _ _ _))

/-- Literal original shifted interaction in the same actual original field
maps, keeping the original outside alpha inverse and number prefactor. -/
lemma physicalShiftedInteraction_fieldMaps (α : ℝ) (ha : 1 ≤ α) (φ : OneBoson) (U : FreeFormDomain) :
    physicalShiftedInteraction α ha φ U=
      -2*(weightedFullAlphaSingularAnnihilationForm unitConfigurationWeight unitConfigurationWeight_measurable
        (by norm_num : (0:ℝ) ≤ 1) unitConfigurationWeight_bound unitConfigurationWeight_permutation
        α ha (dilationAmplitude (2*Real.pi)) (alphaFullFormGraphMap α (by linarith) U)
          (alphaFullFormGraphMap α (by linarith) U)).re+
      2*α⁻¹^2*(inner ℂ U.val (physicalConstantAnnihilationMap ((α:ℂ) • φ) U)).re := rfl

lemma shiftedGround_pairing_scalar_cancel (α : ℝ) (ha : 1 ≤ α) (z : ℂ) :
    -2*(((α⁻¹:ℝ):ℂ)*z).re+2*α⁻¹^2*((α:ℂ)*z).re=0 := by
  have hn : α ≠ 0 := by linarith
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  field_simp [hn]; ring

end Spatial.Analysis

end
end

section

noncomputable section
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons

lemma boundedForm_diagonal_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (B : BoundedForm E) (u v : E) :
    B (u+v) (u+v)=B u u+B u v+B v u+B v v := by
  simp only [map_add,add_apply]
  ring

lemma continuousLinearMaps_inner_diagonal_add {X H : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (I A : X →L[ℂ] H) (u v : X) :
    inner ℂ (I (u+v)) (A (u+v))=
      inner ℂ (I u) (A u)+inner ℂ (I u) (A v)+inner ℂ (I v) (A u)+inner ℂ (I v) (A v) := by
  simp only [map_add,inner_add_left,inner_add_right]
  ring

lemma physicalConstantAnnihilation_diagonal_add (f : OneBoson) (U V : FreeFormDomain) :
    inner ℂ (U+V).val (physicalConstantAnnihilationMap f (U+V))=
      inner ℂ U.val (physicalConstantAnnihilationMap f U)+inner ℂ U.val (physicalConstantAnnihilationMap f V)+
      inner ℂ V.val (physicalConstantAnnihilationMap f U)+inner ℂ V.val (physicalConstantAnnihilationMap f V) := by
  simpa only [freeFormDomainInclusion_apply] using
    continuousLinearMaps_inner_diagonal_add freeFormDomainInclusion (physicalConstantAnnihilationMap f) U V

local notation "m" => unitConfigurationWeight
local notation "hm" => unitConfigurationWeight_measurable
local notation "hb" => unitConfigurationWeight_bound
local notation "hp" => unitConfigurationWeight_permutation
local notation "hr" => (by norm_num : (0:ℝ) ≤ 1)
local notation "cv" => dilationAmplitude (2*Real.pi)

lemma physicalSingularAnnihilation_diagonal_add (α : ℝ) (ha : 1 ≤ α) (U V : FreeFormDomain) :
    let T := alphaFullFormGraphMap α (by linarith : α ≠ 0)
    let S := weightedFullAlphaSingularAnnihilationForm m hm hr hb hp α ha cv
    S (T (U+V)) (T (U+V))=S (T U) (T U)+S (T U) (T V)+S (T V) (T U)+S (T V) (T V) := by
  let T := alphaFullFormGraphMap α (by linarith : α ≠ 0)
  let S := weightedFullAlphaSingularAnnihilationForm m hm hr hb hp α ha cv
  exact (congrArg (fun u : AlphaFullFormDomain α => S u u) (T.map_add U V)).trans
    (boundedForm_diagonal_add S (T U) (T V))

lemma shiftedInteraction_diagonal_scalar (r : ℝ) (sU sUV sVU sV aU aUV aVU aV : ℂ) :
    -2*(sU+sUV+sVU+sV).re+2*r*(aU+aUV+aVU+aV).re=
      (-2*sU.re+2*r*aU.re)+(-2*sV.re+2*r*aV.re)-2*(sVU+star sUV).re+2*r*(aUV+aVU).re := by
  simp only [Complex.add_re,Complex.star_def,Complex.conj_re]
  ring

/-- Polarization of the original shifted interaction, using the same
singular Hermitian offdiagonal form and original regular field maps. -/
theorem physicalShiftedInteraction_add (α : ℝ) (ha : 1 ≤ α) (φ : OneBoson) (U V : FreeFormDomain) :
    physicalShiftedInteraction α ha φ (U+V)=
      physicalShiftedInteraction α ha φ U+physicalShiftedInteraction α ha φ V-
      2*(weightedFullAlphaSingularHermitianForm m hm hr hb hp α ha cv
        (alphaFullFormGraphMap α (by linarith) V) (alphaFullFormGraphMap α (by linarith) U)).re+
      2*α⁻¹^2*(inner ℂ U.val (physicalConstantAnnihilationMap ((α:ℂ) • φ) V)+
        inner ℂ V.val (physicalConstantAnnihilationMap ((α:ℂ) • φ) U)).re := by
  let T := alphaFullFormGraphMap α (by linarith : α ≠ 0)
  let S := weightedFullAlphaSingularAnnihilationForm m hm hr hb hp α ha cv
  let H := weightedFullAlphaSingularHermitianForm m hm hr hb hp α ha cv (T V) (T U)
  let R : FreeFormDomain → FreeFormDomain → ℂ := fun X Y =>
    inner ℂ X.val (physicalConstantAnnihilationMap ((α:ℂ) • φ) Y)
  have hdiag := (physicalShiftedInteraction_fieldMaps α ha φ (U+V)).trans
    (congrArg₂ (fun x y : ℂ => -2*x.re+2*α⁻¹^2*y.re)
      (physicalSingularAnnihilation_diagonal_add α ha U V)
      (physicalConstantAnnihilation_diagonal_add ((α:ℂ) • φ) U V))
  have hscalar := shiftedInteraction_diagonal_scalar (α⁻¹^2)
    (S (T U) (T U)) (S (T U) (T V)) (S (T V) (T U)) (S (T V) (T V))
    (R U U) (R U V) (R V U) (R V V)
  have hback := congrArg₂ (fun p q : ℝ => p+q-2*H.re+2*α⁻¹^2*(R U V+R V U).re)
    (physicalShiftedInteraction_fieldMaps α ha φ U) (physicalShiftedInteraction_fieldMaps α ha φ V)
  have hH := weightedFullAlphaSingularHermitianForm_apply_annihilation m hm hr hb hp α ha cv (T V) (T U)
  have hform := congrArg (fun z : ℂ =>
    (-2*(S (T U) (T U)).re+2*α⁻¹^2*(R U U).re)+
    (-2*(S (T V) (T V)).re+2*α⁻¹^2*(R V V).re)-2*z.re+2*α⁻¹^2*(R U V+R V U).re) hH
  exact hdiag.trans (hscalar.trans (hback.trans hform).symm)

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons

/-- The actual adjoint of the original bounded product psi I1, evaluated on
an original electron H1 coefficient. Identification with I1(psi h) is a
separate duality identity, not an assumption in this construction. -/
def pekarElectronOffDiagonalField (h : StrongCoupling.Analysis.Sobolev.WeakSpace 1) : Spatial.OnePhonon :=
  (StrongCoupling.Pekar.hessianRieszProduct StrongCoupling.Pekar.centeredRepresentative StrongCoupling.Pekar.centeredRepresentative_memLp_three).adjoint
    (h.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))

/-- Literal conjugate-first energy coefficient from the original Riesz equation. -/
theorem pekarElectronResponse_pairing (h : StrongCoupling.Pekar.electronOrthogonal StrongCoupling.Pekar.centeredMinimizer)
    (η : Lp ℝ 2 (volume : Measure Spatial.EuclideanSpace3)) :
    StrongCoupling.Pekar.electronSesq StrongCoupling.Pekar.centeredMinimizer StrongCoupling.Pekar.centeredMinimizer_mass StrongCoupling.Pekar.centeredMinimizer_energy
      h.val (StrongCoupling.Pekar.electronResponse η)=
      (-2:ℂ)*star (inner ℂ (StrongCoupling.Pekar.hessianRealFieldInclusion η) (pekarElectronOffDiagonalField h.val)) := by
  let P := StrongCoupling.Pekar.hessianRieszProduct StrongCoupling.Pekar.centeredRepresentative StrongCoupling.Pekar.centeredRepresentative_memLp_three
  have hs := StrongCoupling.Pekar.reducedInverseH1_spec StrongCoupling.Pekar.centeredMinimizer StrongCoupling.Pekar.centeredMinimizer_mass
    StrongCoupling.Pekar.centeredMinimizer_energy StrongCoupling.Pekar.hessianRealProfile StrongCoupling.Pekar.hessianRealProfile_contDiff
    StrongCoupling.Pekar.hessianRealProfile_pos StrongCoupling.Pekar.hessianRealProfile_ae (StrongCoupling.Pekar.hessianForcing η) h.val h.property
  change StrongCoupling.Pekar.electronSesq _ _ _ h.val (StrongCoupling.Pekar.electronResponse η)=
    inner ℂ (h.val.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) ((-2:ℂ) • P (StrongCoupling.Pekar.hessianRealFieldInclusion η)) at hs
  rw [inner_smul_right] at hs
  have hi : inner ℂ (h.val.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) (P (StrongCoupling.Pekar.hessianRealFieldInclusion η))=
      star (inner ℂ (StrongCoupling.Pekar.hessianRealFieldInclusion η) (pekarElectronOffDiagonalField h.val)) :=
    (P.adjoint_inner_left _ _).symm.trans
      (inner_conj_symm (𝕜 := ℂ) (P.adjoint (h.val.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)))
        (StrongCoupling.Pekar.hessianRealFieldInclusion η)).symm
  exact hs.trans (congrArg (fun z : ℂ => (-2:ℂ)*z) hi)

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped ENNReal NNReal InnerProductSpace
namespace Spatial.Analysis
private lemma densitySixFifths_ofReal : ENNReal.ofReal (6 / 5 : ℝ) = (6 / 5 : ENNReal) := by
  rw [ENNReal.ofReal_div_of_pos (by norm_num)]
  norm_num
private local instance densityFactSixFifths : Fact (1 ≤ (6 / 5 : ENNReal)) := ⟨by
  rw [← densitySixFifths_ofReal]
  simpa only [ENNReal.ofReal_one] using
    ENNReal.ofReal_le_ofReal (show (1 : ℝ) ≤ 6 / 5 by norm_num)⟩
private local instance densityFactThree : Fact (1 ≤ (3 : ENNReal)) := ⟨by norm_num⟩
private local instance densityHolderThreeTwoSixFifths : ENNReal.HolderTriple 3 2 (6 / 5) := ⟨by
  have h3 : ENNReal.ofReal 3 = (3 : ENNReal) := by norm_num
  have h2 : ENNReal.ofReal 2 = (2 : ENNReal) := by norm_num
  rw [← h3, ← h2, ← densitySixFifths_ofReal,
    ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 3),
    ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2),
    ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 6 / 5),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  norm_num⟩

/-- The literal original complex transition density psi h in L^(6/5).
Its membership follows from the proved L3 profile and the actual H1 value. -/
def pekarElectronTransitionDensity : StrongCoupling.Analysis.Sobolev.WeakSpace 1 →L[ℂ]
    Lp ℂ (6/5) (volume : Measure Spatial.EuclideanSpace3) :=
  (((ContinuousLinearMap.mul ℂ ℂ).holderL volume 3 2 (6/5))
    (StrongCoupling.Pekar.centeredRepresentative_memLp_three.toLp StrongCoupling.Pekar.centeredRepresentative)).comp
      (StrongCoupling.Analysis.Sobolev.coordinate 1 (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))

lemma pekarElectronTransitionDensity_ae (h : StrongCoupling.Analysis.Sobolev.WeakSpace 1) :
    pekarElectronTransitionDensity h =ᵐ[volume]
      (fun x => StrongCoupling.Pekar.centeredRepresentative x*h.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1) x) := by
  have hm := (ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := (6/5:ℝ≥0∞))
    (StrongCoupling.Pekar.centeredRepresentative_memLp_three.toLp StrongCoupling.Pekar.centeredRepresentative)
    (h.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))
  filter_upwards [hm,StrongCoupling.Pekar.centeredRepresentative_memLp_three.coeFn_toLp] with x hx hp
  change pekarElectronTransitionDensity h x=
    (StrongCoupling.Pekar.centeredRepresentative_memLp_three.toLp StrongCoupling.Pekar.centeredRepresentative x)*
      h.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1) x at hx
  exact hx.trans (congrArg (fun z : ℂ => z*h.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1) x) hp)

/-- source b=I1(psi h), derived from original Riesz duality and original
real psi. The adjoint field introduced in the energy pairing is exactly
this same physical smearing, not a replacement field. -/
theorem pekarElectronOffDiagonalField_eq_riesz (h : StrongCoupling.Analysis.Sobolev.WeakSpace 1) :
    pekarElectronOffDiagonalField h=StrongCoupling.Analysis.Riesz.dualSobolevOperator (pekarElectronTransitionDensity h) := by
  apply ext_inner_right ℂ
  intro η
  unfold pekarElectronOffDiagonalField
  rw [ContinuousLinearMap.adjoint_inner_left,StrongCoupling.Analysis.Riesz.dualSobolevOperator_pairing,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [StrongCoupling.Pekar.hessianRieszProduct_ae StrongCoupling.Pekar.centeredRepresentative StrongCoupling.Pekar.centeredRepresentative_memLp_three η,
    pekarElectronTransitionDensity_ae h] with x hp hd
  rw [hp,hd,RCLike.inner_apply']
  have hr : star (StrongCoupling.Pekar.centeredRepresentative x)=StrongCoupling.Pekar.centeredRepresentative x := by
    apply Complex.ext <;> simp [StrongCoupling.Pekar.centeredRepresentative_im]
  rw [star_mul,hr]
  simp only [starRingEnd_apply]
  ring

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis

/-- The ground transition smearing is EXACTLY the original chosen Pekar
field, with the original Riesz normalization and the same real minimizer. -/
theorem pekarElectronOffDiagonalField_ground :
    pekarElectronOffDiagonalField StrongCoupling.Pekar.centeredMinimizer=StrongCoupling.Pekar.centeredField := by
  let hρ := (StrongCoupling.Analysis.Riesz.memLp_sixFifths_of_one_three
    (StrongCoupling.Pekar.memLp_electronDensity_one StrongCoupling.Pekar.centeredMinimizer)
    (StrongCoupling.Pekar.memLp_electronDensity_three StrongCoupling.Pekar.centeredMinimizer)).ofReal (K := ℂ)
  have hden : pekarElectronTransitionDensity StrongCoupling.Pekar.centeredMinimizer=
      hρ.toLp (fun x => (StrongCoupling.Pekar.electronDensity StrongCoupling.Pekar.centeredMinimizer x:ℂ)) := by
    apply Lp.ext
    filter_upwards [pekarElectronTransitionDensity_ae StrongCoupling.Pekar.centeredMinimizer,hρ.coeFn_toLp,
      StrongCoupling.Pekar.centeredRepresentative_ae,StrongCoupling.Pekar.hessianRealProfile_ae] with x ht hr hp hreal
    have hpoint : StrongCoupling.Pekar.centeredRepresentative x*StrongCoupling.Pekar.centeredMinimizer.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1) x=
        (StrongCoupling.Pekar.electronDensity StrongCoupling.Pekar.centeredMinimizer x:ℂ) := by
      change StrongCoupling.Pekar.centeredRepresentative x*StrongCoupling.Pekar.centeredMinimizer.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1) x=
        ((‖StrongCoupling.Pekar.centeredMinimizer.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1) x‖^2:ℝ):ℂ)
      rw [←hp,hreal,Complex.norm_real,Real.norm_eq_abs,sq_abs,Complex.ofReal_pow,pow_two]
    exact ht.trans (hpoint.trans hr.symm)
  exact (pekarElectronOffDiagonalField_eq_riesz StrongCoupling.Pekar.centeredMinimizer).trans
    ((congrArg StrongCoupling.Analysis.Riesz.dualSobolevOperator hden).trans
      (StrongCoupling.Pekar.optimalField_eq_densityValue StrongCoupling.Pekar.centeredMinimizer).symm)

lemma pekarChosenField_conjugation : StrongCoupling.Analysis.Sobolev.l2Conjugation StrongCoupling.Pekar.centeredField=StrongCoupling.Pekar.centeredField :=
  sobolevL2Conjugation_eq_self_of_real _ pekarChosenField_real_ae

end Spatial.Analysis

end
end

section

/-! Strong dominated limits of the original L2 bounded multipliers. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace
namespace Spatial.Analysis

theorem boundedMultiplier_tendsto {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {l : Filter ℝ} [l.IsCountablyGenerated]
    (m : ℝ → X → ℂ) (m₀ : X → ℂ) (hm : ∀ t, Measurable (m t)) (hm₀ : Measurable m₀)
    {B : ℝ} (hb : ∀ t, ∀ᵐ x ∂μ, ‖m t x‖ ≤ B) (hb₀ : ∀ᵐ x ∂μ, ‖m₀ x‖ ≤ B)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun t => m t x) l (𝓝 (m₀ x))) (u : Lp ℂ 2 μ) :
    Tendsto (fun t => Spatial.Analysis.boundedMultiplier (m t) (hm t) (hb t) u) l
      (𝓝 (Spatial.Analysis.boundedMultiplier m₀ hm₀ hb₀ u)) := by
  let z (t : ℝ) := Spatial.Analysis.boundedMultiplier (m t) (hm t) (hb t) u
  let v := Spatial.Analysis.boundedMultiplier m₀ hm₀ hb₀ u
  let F (t : ℝ) (x : X) : ℝ := ‖(m t x-m₀ x) • u x‖ ^ 2
  have hmeas (t : ℝ) : AEStronglyMeasurable (F t) μ :=
    (((hm t).sub hm₀).aestronglyMeasurable.smul (Lp.aestronglyMeasurable u)).norm.pow 2
  have hbound (t : ℝ) : ∀ᵐ x ∂μ, ‖F t x‖ ≤ 4*B^2*‖u x‖^2 := by
    filter_upwards [hb t,hb₀] with x hx hx₀
    have hc := (norm_sub_le (m t x) (m₀ x)).trans (add_le_add hx hx₀)
    have hp := pow_le_pow_left₀ (norm_nonneg (m t x-m₀ x)) hc 2
    have hs : ‖m t x-m₀ x‖^2 ≤ 4*B^2 := by nlinarith
    change ‖‖(m t x-m₀ x) • u x‖ ^ 2‖ ≤ 4*B^2*‖u x‖^2
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (‖(m t x-m₀ x) • u x‖)),norm_smul,mul_pow]
    exact mul_le_mul_of_nonneg_right hs (sq_nonneg (‖u x‖))
  have hpoint : ∀ᵐ x ∂μ, Tendsto (fun t => F t x) l (𝓝 (0 : ℝ)) := by
    filter_upwards [ht] with x hx
    simpa only [F,sub_self,zero_smul,norm_zero,zero_pow,OfNat.ofNat_ne_zero,ne_eq,not_false_eq_true] using
      (((hx.sub_const (m₀ x)).smul_const (u x)).norm.pow 2)
  have hi := ((Lp.memLp u).integrable_norm_pow (p := 2) (by norm_num)).const_mul (4*B^2)
  have hlim := tendsto_integral_filter_of_dominated_convergence (fun x => 4*B^2*‖u x‖^2)
    (Eventually.of_forall hmeas) (Eventually.of_forall hbound) hi hpoint
  have hnorm (t : ℝ) : ‖z t-v‖^2 = ∫ x, F t x ∂μ := by
    rw [Spatial.Analysis.l2_norm_sq (𝕜 := ℂ)]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (z t) v,
      Spatial.Analysis.boundedMultiplier_ae (m t) (hm t) (hb t) u,
      Spatial.Analysis.boundedMultiplier_ae m₀ hm₀ hb₀ u] with x hs hz hv
    simp only [Pi.sub_apply] at hs
    change ‖(z t-v : Lp ℂ 2 μ) x‖^2 = ‖(m t x-m₀ x) • u x‖^2
    rw [hs,← hz,← hv,sub_smul]
  have hsq : Tendsto (fun t => ‖z t-v‖^2) l (𝓝 (0 : ℝ)) := by
    simpa only [hnorm,integral_zero] using hlim
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hroot := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  simpa only [Function.comp_def,Real.sqrt_sq_eq_abs,abs_norm,Real.sqrt_zero] using hroot

end Spatial.Analysis

end
end
