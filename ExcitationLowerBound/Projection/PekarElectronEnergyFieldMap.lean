import ExcitationLowerBound.Coherent.Measure.PekarResidualWeakGraph
import ExcitationLowerBound.Electron.Cutoff.HilbertSquareSums
import ExcitationLowerBound.Projection.HilbertSumBoundedForms
import StrongCoupling.Analysis.Spectral.DiagonalTrace
import StrongCoupling.Classical.Electron.EnergySpace
import StrongCoupling.Classical.Electron.GroundState
import StrongCoupling.Classical.Electron.Response
import StrongCoupling.Classical.Hessian.Eigenbasis
import StrongCoupling.Classical.Hessian.Operator.Definition
import StrongCoupling.Classical.Hessian.SquareRoot
import StrongCoupling.Classical.Hessian.Trace
import StrongCoupling.Classical.Minimizers.Centered

/-!
# Pekar Electron Energy Field Map
-/

section

noncomputable section
open MeasureTheory
open scoped InnerProductSpace ENNReal
namespace Spatial.Analysis
open Spatial.Bosons
local notation "E" => StrongCoupling.Pekar.electronOrthogonal StrongCoupling.Pekar.centeredMinimizer

private abbrev chosenElectronEnergyNorm :=
  StrongCoupling.Pekar.electronEnergyNormedGroup StrongCoupling.Pekar.centeredMinimizer StrongCoupling.Pekar.centeredMinimizer_mass
    StrongCoupling.Pekar.centeredMinimizer_energy StrongCoupling.Pekar.hessianRealProfile StrongCoupling.Pekar.hessianRealProfile_contDiff
    StrongCoupling.Pekar.hessianRealProfile_pos StrongCoupling.Pekar.hessianRealProfile_ae
private abbrev chosenElectronEnergyInner :=
  StrongCoupling.Pekar.electronEnergyInner StrongCoupling.Pekar.centeredMinimizer StrongCoupling.Pekar.centeredMinimizer_mass
    StrongCoupling.Pekar.centeredMinimizer_energy StrongCoupling.Pekar.hessianRealProfile StrongCoupling.Pekar.hessianRealProfile_contDiff
    StrongCoupling.Pekar.hessianRealProfile_pos StrongCoupling.Pekar.hessianRealProfile_ae
local instance : NormedAddCommGroup E := chosenElectronEnergyNorm
local instance : SeminormedAddCommGroup E := chosenElectronEnergyNorm.toSeminormedAddCommGroup
local instance : Norm E := chosenElectronEnergyNorm.toNorm
local instance : UniformSpace E := chosenElectronEnergyNorm.toMetricSpace.toUniformSpace
local instance : Inner ℂ E := chosenElectronEnergyInner.toInner
local instance : InnerProductSpace ℂ E := chosenElectronEnergyInner
local instance : CompleteSpace E :=
  StrongCoupling.Pekar.electronEnergy_complete StrongCoupling.Pekar.centeredMinimizer StrongCoupling.Pekar.centeredMinimizer_mass
    StrongCoupling.Pekar.centeredMinimizer_energy StrongCoupling.Pekar.hessianRealProfile StrongCoupling.Pekar.hessianRealProfile_contDiff
    StrongCoupling.Pekar.hessianRealProfile_pos StrongCoupling.Pekar.hessianRealProfile_ae

/-- source specified complete electron-Fock energy space: coefficient
families in the original QH1 energy space, along the fixed Fock basis.
The existing lp completion carries the actual energy norm of each column. -/
abbrev PekarElectronFockEnergySpace (J : Type*) := lp (fun _ : J => E) 2

/-- Explicit coefficient-space structures export the energy norm without
changing any global structure on the original orthogonal H1 subtype. -/
instance pekarElectronFockEnergySpace_module (J : Type*) : Module ℂ (PekarElectronFockEnergySpace J) :=
  inferInstance
instance pekarElectronFockEnergySpace_normedSpace (J : Type*) : NormedSpace ℂ (PekarElectronFockEnergySpace J) :=
  inferInstance
instance pekarElectronFockEnergySpace_inner (J : Type*) : Inner ℂ (PekarElectronFockEnergySpace J) :=
  inferInstance
instance pekarElectronFockEnergySpace_innerProductSpace (J : Type*) :
    InnerProductSpace ℂ (PekarElectronFockEnergySpace J) := inferInstance
instance pekarElectronFockEnergySpace_completeSpace (J : Type*) : CompleteSpace (PekarElectronFockEnergySpace J) :=
  inferInstance

lemma pekarElectronFockEnergySpace_complete (J : Type*) : CompleteSpace (PekarElectronFockEnergySpace J) :=
  inferInstance

lemma pekarElectronFockEnergySpace_norm_sq {J : Type*} (U : PekarElectronFockEnergySpace J) :
    ‖U‖^2=∑' j, StrongCoupling.Pekar.electronForm StrongCoupling.Pekar.centeredMinimizer (U j).val := by
  have h := lp.hasSum_norm (by norm_num : 0 < (2:ℝ≥0∞).toReal) U
  have he (j : J) : ‖U j‖^2=StrongCoupling.Pekar.electronForm StrongCoupling.Pekar.centeredMinimizer (U j).val :=
    StrongCoupling.Pekar.electronEnergy_norm_sq StrongCoupling.Pekar.centeredMinimizer StrongCoupling.Pekar.centeredMinimizer_mass
      StrongCoupling.Pekar.centeredMinimizer_energy StrongCoupling.Pekar.hessianRealProfile StrongCoupling.Pekar.hessianRealProfile_contDiff
      StrongCoupling.Pekar.hessianRealProfile_pos StrongCoupling.Pekar.hessianRealProfile_ae (U j)
  have h' : HasSum (fun j => StrongCoupling.Pekar.electronForm StrongCoupling.Pekar.centeredMinimizer (U j).val) (‖U‖^2) := by
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two,he] using h
  exact h'.tsum_eq.symm

/-- Actual inclusion into the original electron-Fock Hilbert space through
its existing residual-basis isometry, not a postulated tensor embedding. -/
def pekarElectronFockEnergyInclusion {J : Type*} (b : HilbertBasis J ℂ BosonicFockSpace) :
    PekarElectronFockEnergySpace J →L[ℂ] ElectronPhononSpace :=
  (residualElectronCoordinateIsometry b.orthonormal).toContinuousLinearMap.comp
    (hilbertSumMap (StrongCoupling.Pekar.electronEnergyInclusion StrongCoupling.Pekar.centeredMinimizer))

/-- Source elementary energy tensor in its actual coefficient space. -/
def pekarElectronFockEnergyTensor {J : Type*} (b : HilbertBasis J ℂ BosonicFockSpace)
    (h : E) (v : BosonicFockSpace) : PekarElectronFockEnergySpace J :=
  ⟨fun j => (b.repr v j) • h,by
    apply (memℓp_gen_iff (by norm_num : 0 < (2:ℝ≥0∞).toReal)).mpr
    have hs := (lp.hasSum_norm (by norm_num : 0 < (2:ℝ≥0∞).toReal) (b.repr v)).summable.mul_right (‖h‖^2)
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two,norm_smul,mul_pow] using hs⟩

lemma pekarElectronFockEnergyTensor_inner {J : Type*} (b : HilbertBasis J ℂ BosonicFockSpace)
    (h k : E) (v w : BosonicFockSpace) :
    ⟪pekarElectronFockEnergyTensor b h v,pekarElectronFockEnergyTensor b k w⟫_ℂ=
      ⟪h,k⟫_ℂ*⟪v,w⟫_ℂ := by
  have hs := (lp.hasSum_inner (𝕜 := ℂ) (b.repr v) (b.repr w)).mul_left (inner ℂ h k)
  rw [b.repr.inner_map_map] at hs
  have ht := lp.hasSum_inner (𝕜 := ℂ) (pekarElectronFockEnergyTensor b h v)
    (pekarElectronFockEnergyTensor b k w)
  apply ht.unique
  apply hs.congr_fun
  intro j
  change inner ℂ ((b.repr v j) • h) ((b.repr w j) • k)=_
  simp only [inner_smul_left,inner_smul_right,RCLike.inner_apply']
  ring

/-- Literal source a(h,h) times the original Fock mass. -/
lemma pekarElectronFockEnergyTensor_norm_sq {J : Type*} (b : HilbertBasis J ℂ BosonicFockSpace)
    (h : E) (v : BosonicFockSpace) :
    ‖pekarElectronFockEnergyTensor b h v‖^2=StrongCoupling.Pekar.electronForm StrongCoupling.Pekar.centeredMinimizer h.val*‖v‖^2 := by
  have hi := pekarElectronFockEnergyTensor_inner b h h v v
  change inner ℂ (pekarElectronFockEnergyTensor b h v) (pekarElectronFockEnergyTensor b h v)=
    StrongCoupling.Pekar.electronSesq StrongCoupling.Pekar.centeredMinimizer StrongCoupling.Pekar.centeredMinimizer_mass StrongCoupling.Pekar.centeredMinimizer_energy h.val h.val*
      inner ℂ v v at hi
  rw [StrongCoupling.Pekar.electronSesq_self] at hi
  simp only [inner_self_eq_norm_sq_to_K] at hi
  have hre := congrArg (RCLike.re : ℂ → ℝ) hi
  simpa [pow_two,RCLike.mul_re,RCLike.mul_im] using hre

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons

lemma pekarElectronFockEnergyTensor_norm {J : Type*} (b : HilbertBasis J ℂ BosonicFockSpace)
    (h : StrongCoupling.Pekar.electronOrthogonal StrongCoupling.Pekar.centeredMinimizer) (v : BosonicFockSpace) :
    ‖pekarElectronFockEnergyTensor b h v‖=Real.sqrt (StrongCoupling.Pekar.electronForm StrongCoupling.Pekar.centeredMinimizer h.val)*‖v‖ := by
  have hq := StrongCoupling.Pekar.electronForm_nonneg StrongCoupling.Pekar.centeredMinimizer StrongCoupling.Pekar.centeredMinimizer_mass
    StrongCoupling.Pekar.centeredMinimizer_energy h.val
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [pekarElectronFockEnergyTensor_norm_sq,mul_pow,Real.sq_sqrt hq]

/-- Tensoring a Fock vector with a fixed actual energy column, as a bounded
complex-linear map into the specified complete coefficient energy space. -/
def pekarElectronFockEnergyTensorMap {J : Type*} (b : HilbertBasis J ℂ BosonicFockSpace)
    (h : StrongCoupling.Pekar.electronOrthogonal StrongCoupling.Pekar.centeredMinimizer) :
    BosonicFockSpace →L[ℂ] PekarElectronFockEnergySpace J :=
  ({ toFun := pekarElectronFockEnergyTensor b h
     map_add' := fun v w => by
       apply Subtype.ext
       funext j
       change (b.repr (v+w) j) • h=(b.repr v j) • h+(b.repr w j) • h
       rw [map_add]
       change (b.repr v j+b.repr w j) • h=_
       exact add_smul _ _ _
     map_smul' := fun c v => by
       apply Subtype.ext
       funext j
       change (b.repr (c • v) j) • h=c • ((b.repr v j) • h)
       rw [map_smul]
       change (c*b.repr v j) • h=_
       exact mul_smul _ _ _ } : BosonicFockSpace →ₗ[ℂ] PekarElectronFockEnergySpace J).mkContinuous
    (Real.sqrt (StrongCoupling.Pekar.electronForm StrongCoupling.Pekar.centeredMinimizer h.val))
    (fun v => (pekarElectronFockEnergyTensor_norm b h v).le)

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons
local notation "E" => StrongCoupling.Pekar.electronOrthogonal StrongCoupling.Pekar.centeredMinimizer

private local instance energyCoefficientNormedAddCommGroup : NormedAddCommGroup E := chosenElectronEnergyNorm
private local instance energyCoefficientSeminormedAddCommGroup : SeminormedAddCommGroup E := chosenElectronEnergyNorm.toSeminormedAddCommGroup
private local instance energyCoefficientNorm : Norm E := chosenElectronEnergyNorm.toNorm
private local instance energyCoefficientUniformSpace : UniformSpace E := chosenElectronEnergyNorm.toMetricSpace.toUniformSpace
private local instance energyCoefficientInner : Inner ℂ E := chosenElectronEnergyInner.toInner
private local instance energyCoefficientInnerProductSpace : InnerProductSpace ℂ E := chosenElectronEnergyInner
private local instance energyCoefficientCompleteSpace : CompleteSpace E :=
  StrongCoupling.Pekar.electronEnergy_complete StrongCoupling.Pekar.centeredMinimizer StrongCoupling.Pekar.centeredMinimizer_mass
    StrongCoupling.Pekar.centeredMinimizer_energy StrongCoupling.Pekar.hessianRealProfile StrongCoupling.Pekar.hessianRealProfile_contDiff
    StrongCoupling.Pekar.hessianRealProfile_pos StrongCoupling.Pekar.hessianRealProfile_ae

/-- Export the coefficient-space normed group directly, so generic series
and scalar lemmas do not reconstruct an incompatible global H1 norm on its
energy coefficients. These instances affect only the specified lp space. -/
instance (priority := 1100) pekarEnergyCoefficientsNormedGroup (J : Type*) :
    NormedAddCommGroup (PekarElectronFockEnergySpace J) := inferInstance
instance (priority := 1100) pekarEnergyCoefficientsAddGroup (J : Type*) :
    AddCommGroup (PekarElectronFockEnergySpace J) :=
  (pekarEnergyCoefficientsNormedGroup J).toAddCommGroup
instance (priority := 1100) pekarEnergyCoefficientsAddMonoid (J : Type*) :
    AddCommMonoid (PekarElectronFockEnergySpace J) :=
  (pekarEnergyCoefficientsNormedGroup J).toAddCommGroup.toAddCommMonoid
instance (priority := 1100) pekarEnergyCoefficientsTopology (J : Type*) :
    TopologicalSpace (PekarElectronFockEnergySpace J) :=
  (pekarEnergyCoefficientsNormedGroup J).toMetricSpace.toUniformSpace.toTopologicalSpace

lemma pekarEnergyCoefficients_smul_smul {J : Type*} (c d : ℂ) (U : PekarElectronFockEnergySpace J) :
    c • (d • U)=(c*d) • U := smul_smul c d U

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis

/-- Actual source response columns Te_j, in the original orthogonal H1 domain. -/
def pekarHessianResponseColumn (i : Fin 3 ⊕ ℕ) : StrongCoupling.Pekar.electronOrthogonal StrongCoupling.Pekar.centeredMinimizer :=
  ⟨StrongCoupling.Pekar.electronResponse (StrongCoupling.Pekar.hessianRealBasis i),
    StrongCoupling.Pekar.electronResponse_mem (StrongCoupling.Pekar.hessianRealBasis i)⟩

/-- Exact complex energy orthogonality of the actual original response columns. -/
theorem pekarHessianResponseColumn_gram (i j : Fin 3 ⊕ ℕ) :
    StrongCoupling.Pekar.electronSesq StrongCoupling.Pekar.centeredMinimizer StrongCoupling.Pekar.centeredMinimizer_mass StrongCoupling.Pekar.centeredMinimizer_energy
      (pekarHessianResponseColumn i).val (pekarHessianResponseColumn j).val=
      if i=j then (StrongCoupling.Pekar.responseEigenvalueWeight j:ℂ) else 0 := by
  change StrongCoupling.Pekar.electronSesq _ _ _ (StrongCoupling.Pekar.electronResponse (StrongCoupling.Pekar.hessianRealBasis i))
    (StrongCoupling.Pekar.electronResponse (StrongCoupling.Pekar.hessianRealBasis j))=_
  rw [pekarChosenElectronResponse_complex_gram,StrongCoupling.Pekar.responseOperator_realBasis,inner_smul_right]
  by_cases hij : i=j
  · subst j
    rw [ite_eq_left rfl,inner_self_eq_norm_sq_to_K,StrongCoupling.Pekar.hessianRealBasis.orthonormal.norm_eq_one]
    norm_num
  · rw [ite_eq_right hij,StrongCoupling.Pekar.hessianRealBasis.orthonormal.inner_eq_zero hij,mul_zero,Complex.ofReal_zero]

lemma pekarResponseEigenvalueWeight_pos (i : Fin 3 ⊕ ℕ) : 0 < StrongCoupling.Pekar.responseEigenvalueWeight i := by
  rcases i with j|n
  · exact zero_lt_one
  · exact StrongCoupling.Pekar.internalResponseEigenvalue_pos n

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons

lemma pekarHessianResponseColumn_energy (i : Fin 3 ⊕ ℕ) :
    StrongCoupling.Pekar.electronForm StrongCoupling.Pekar.centeredMinimizer (pekarHessianResponseColumn i).val=StrongCoupling.Pekar.responseEigenvalueWeight i := by
  have h := congrArg Complex.re (pekarHessianResponseColumn_gram i i)
  simpa only [ite_eq_left rfl,ite_true,StrongCoupling.Pekar.electronSesq_re_self,Complex.ofReal_re] using h

/-- Tensor Gram in the literal original electron energy form. -/
lemma pekarElectronFockEnergyTensor_inner_form {J : Type*} (b : HilbertBasis J ℂ BosonicFockSpace)
    (h k : StrongCoupling.Pekar.electronOrthogonal StrongCoupling.Pekar.centeredMinimizer) (v w : BosonicFockSpace) :
    ⟪pekarElectronFockEnergyTensor b h v,pekarElectronFockEnergyTensor b k w⟫_ℂ=
      StrongCoupling.Pekar.electronSesq StrongCoupling.Pekar.centeredMinimizer StrongCoupling.Pekar.centeredMinimizer_mass StrongCoupling.Pekar.centeredMinimizer_energy
        h.val k.val*⟪v,w⟫_ℂ := by
  have he := StrongCoupling.Pekar.electronEnergy_inner StrongCoupling.Pekar.centeredMinimizer StrongCoupling.Pekar.centeredMinimizer_mass
    StrongCoupling.Pekar.centeredMinimizer_energy StrongCoupling.Pekar.hessianRealProfile StrongCoupling.Pekar.hessianRealProfile_contDiff
    StrongCoupling.Pekar.hessianRealProfile_pos StrongCoupling.Pekar.hessianRealProfile_ae h k
  exact (pekarElectronFockEnergyTensor_inner b h k v w).trans
    (congrArg (fun z : ℂ => z*inner ℂ v w) he)

/-- Normalized actual response columns give isometric Fock copies in the
specified energy space. The strictly positive original eigenvalues justify
the normalization, including the translation modes with eigenvalue one. -/
def pekarResponseTensorIsometry {J : Type*} (b : HilbertBasis J ℂ BosonicFockSpace)
    (i : Fin 3 ⊕ ℕ) : BosonicFockSpace →ₗᵢ[ℂ] PekarElectronFockEnergySpace J where
  toLinearMap :=
    ((((Real.sqrt (StrongCoupling.Pekar.responseEigenvalueWeight i))⁻¹:ℝ):ℂ) •
      pekarElectronFockEnergyTensorMap b (pekarHessianResponseColumn i)).toLinearMap
  norm_map' v := by
    change ‖(((Real.sqrt (StrongCoupling.Pekar.responseEigenvalueWeight i))⁻¹:ℝ):ℂ) •
      pekarElectronFockEnergyTensor b (pekarHessianResponseColumn i) v‖ = ‖v‖
    rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (by positivity),
      pekarElectronFockEnergyTensor_norm,pekarHessianResponseColumn_energy]
    have hp := Real.sqrt_pos.2 (pekarResponseEigenvalueWeight_pos i)
    rw [←mul_assoc,inv_mul_cancel₀ hp.ne',one_mul]

/-- Different true response columns remain orthogonal even when their
Fock factors are not orthogonal, exactly as required by the source series. -/
theorem pekarResponseTensorIsometry_orthogonal {J : Type*} (b : HilbertBasis J ℂ BosonicFockSpace) :
    OrthogonalFamily ℂ (fun _ : Fin 3 ⊕ ℕ => BosonicFockSpace) (pekarResponseTensorIsometry b) := by
  intro i j hij v w
  change inner ℂ
    (((((Real.sqrt (StrongCoupling.Pekar.responseEigenvalueWeight i))⁻¹:ℝ):ℂ)) •
      pekarElectronFockEnergyTensor b (pekarHessianResponseColumn i) v)
    (((((Real.sqrt (StrongCoupling.Pekar.responseEigenvalueWeight j))⁻¹:ℝ):ℂ)) •
      pekarElectronFockEnergyTensor b (pekarHessianResponseColumn j) w)=0
  rw [inner_smul_left,inner_smul_right,pekarElectronFockEnergyTensor_inner_form,
    pekarHessianResponseColumn_gram,ite_eq_right hij]
  simp

end Spatial.Analysis

end
end

section

noncomputable section
open scoped InnerProductSpace ENNReal
namespace Spatial.Bosons
variable {I : Type*}

private lemma weightedFieldCoordinate_norm_sq (b : HilbertBasis I ℂ OneBoson)
    (t : I → ℝ) (ht : ∀ i, 0 ≤ t i) (u : PhononNumberFormGraph) (i : I) :
    ‖((Real.sqrt (t i):ℝ):ℂ) • ordinaryFieldHalfMap (b i) u‖^2=
      t i*‖ordinaryFieldHalfMap (b i) u‖^2 := by
  rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),mul_pow,Real.sq_sqrt (ht i)]

/-- Actual weighted original field columns on the whole original number
graph, in the existing Hilbert sum. Trace summability proves membership. -/
def weightedFieldVector (b : HilbertBasis I ℂ OneBoson) (t : I → ℝ)
    (ht : ∀ i, 0 ≤ t i) (hs : Summable t) (u : PhononNumberFormGraph) :
    lp (fun _ : I => BosonicFockSpace) 2 :=
  ⟨fun i => ((Real.sqrt (t i):ℝ):ℂ) • ordinaryFieldHalfMap (b i) u,by
    apply (memℓp_gen_iff (by norm_num : 0 < (2:ℝ≥0∞).toReal)).mpr
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two,weightedFieldCoordinate_norm_sq b t ht u] using
      (weightedFieldEnergy_hasSum b t ht hs u).summable⟩

lemma weightedFieldVector_norm_sq (b : HilbertBasis I ℂ OneBoson) (t : I → ℝ)
    (ht : ∀ i, 0 ≤ t i) (hs : Summable t) (u : PhononNumberFormGraph) :
    ‖weightedFieldVector b t ht hs u‖^2=weightedFieldEnergy b t u := by
  have h := lp.hasSum_norm (by norm_num : 0 < (2:ℝ≥0∞).toReal) (weightedFieldVector b t ht hs u)
  have hv : HasSum (fun i => t i*‖ordinaryFieldHalfMap (b i) u‖^2)
      (‖weightedFieldVector b t ht hs u‖^2) := by
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two,weightedFieldVector,weightedFieldCoordinate_norm_sq b t ht u] using h
  exact hv.unique (weightedFieldEnergy_hasSum b t ht hs u)

lemma weightedFieldVector_norm_le (b : HilbertBasis I ℂ OneBoson) (t : I → ℝ)
    (ht : ∀ i, 0 ≤ t i) (hs : Summable t) (u : PhononNumberFormGraph) :
    ‖weightedFieldVector b t ht hs u‖ ≤ Real.sqrt (4*∑' i, t i)*‖u‖ := by
  have hb := Spatial.Analysis.form_bound (weightedFieldForm b t) u u
  have hB := weightedFieldForm_norm_le b t ht hs
  have he : weightedFieldEnergy b t u ≤ (4*∑' i, t i)*‖u‖^2 := by
    have hr := (Complex.re_le_norm (weightedFieldForm b t u u)).trans hb
    have hm := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hB (norm_nonneg u)) (norm_nonneg u)
    change weightedFieldEnergy b t u ≤ _ at hr
    nlinarith only [hr,hm]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg u))).mp
  rw [weightedFieldVector_norm_sq,mul_pow,Real.sq_sqrt (mul_nonneg (by norm_num) (tsum_nonneg ht))]
  exact he

/-- The source weighted field series is graph-continuous and complex-linear,
with its norm identity proved rather than supplied as a packet. -/
def weightedFieldVectorMap (b : HilbertBasis I ℂ OneBoson) (t : I → ℝ)
    (ht : ∀ i, 0 ≤ t i) (hs : Summable t) :
    PhononNumberFormGraph →L[ℂ] lp (fun _ : I => BosonicFockSpace) 2 :=
  ({ toFun := weightedFieldVector b t ht hs
     map_add' := fun u v => by
       apply Subtype.ext
       funext i
       change ((Real.sqrt (t i):ℝ):ℂ) • ordinaryFieldHalfMap (b i) (u+v)=_
       rw [map_add,smul_add]
       rfl
     map_smul' := fun c u => by
       apply Subtype.ext
       funext i
       change ((Real.sqrt (t i):ℝ):ℂ) • ordinaryFieldHalfMap (b i) (c • u)=
         c • (((Real.sqrt (t i):ℝ):ℂ) • ordinaryFieldHalfMap (b i) u)
       rw [map_smul,smul_comm] } : PhononNumberFormGraph →ₗ[ℂ] lp (fun _ : I => BosonicFockSpace) 2).mkContinuous
    (Real.sqrt (4*∑' i, t i)) (weightedFieldVector_norm_le b t ht hs)

end Spatial.Bosons

end
end

section

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons

/-- Actual source energy-column embedding, using the FIXED original Fock
occupation basis associated with the fixed original Hessian field basis. -/
def pekarResponseEnergyEmbedding :
    lp (fun _ : Fin 3 ⊕ ℕ => BosonicFockSpace) 2 →ₗᵢ[ℂ]
      PekarElectronFockEnergySpace ((Fin 3 ⊕ ℕ) →₀ ℕ) :=
  (pekarResponseTensorIsometry_orthogonal (occupationFockHilbertBasis StrongCoupling.Pekar.hessianComplexBasis)).linearIsometry

/-- source Rcal=-1/2 sum Te_j tensor Phi(e_j), as an actual complex-linear
continuous map from the original complete number graph to the specified
complete original electron-energy coefficient Hilbert sum. -/
def pekarElectronEnergyFieldMap : PhononNumberFormGraph →L[ℂ]
    PekarElectronFockEnergySpace ((Fin 3 ⊕ ℕ) →₀ ℕ) :=
  (-1/2:ℂ) • (pekarResponseEnergyEmbedding.toContinuousLinearMap.comp
    (weightedFieldVectorMap StrongCoupling.Pekar.hessianComplexBasis StrongCoupling.Pekar.responseEigenvalueWeight
      (fun i => (pekarResponseEigenvalueWeight_pos i).le) StrongCoupling.Pekar.responseEigenvalueWeight_hasSum.summable))

/-- Exact source norm identity; neither a truncation nor a norm-bound packet. -/
theorem pekarElectronEnergyFieldMap_norm_sq (u : PhononNumberFormGraph) :
    ‖pekarElectronEnergyFieldMap u‖^2=
      (1/4:ℝ)*weightedFieldEnergy StrongCoupling.Pekar.hessianComplexBasis StrongCoupling.Pekar.responseEigenvalueWeight u := by
  change ‖(-1/2:ℂ) • pekarResponseEnergyEmbedding
    (weightedFieldVector StrongCoupling.Pekar.hessianComplexBasis StrongCoupling.Pekar.responseEigenvalueWeight
      (fun i => (pekarResponseEigenvalueWeight_pos i).le) StrongCoupling.Pekar.responseEigenvalueWeight_hasSum.summable u)‖^2=_
  rw [norm_smul,mul_pow,pekarResponseEnergyEmbedding.norm_map,weightedFieldVector_norm_sq]
  norm_num

end Spatial.Analysis

end
end
