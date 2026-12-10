import ExcitationLowerBound.Center.Measure.CenterResponseCovariance
import ExcitationLowerBound.Comparison.CenteredComparisonTransport
import ExcitationLowerBound.Gaussian.Energy.ExpNegativeQuadraticRemainder
import ExcitationLowerBound.Gaussian.Energy.GaussianLiftDisplacedControl
import ExcitationLowerBound.Gaussian.Energy.SharpGaussianLiftBound
import ExcitationLowerBound.Ground.Displacement.NumberProfileMultiplier
import ExcitationLowerBound.Ground.Quadrature.DensityQuadratureDensityBound
import ExcitationLowerBound.Projection.ResidualElectronH1ReconstructionNorm
import ExcitationLowerBound.Response.CenterResponseEstimate
import ExcitationLowerBound.Tube.FixedTubeCutoff
import ExcitationLowerBound.Tube.Gap.FiberExteriorGap
import ExcitationLowerBound.Tube.Partition.ConfigurationFiberNumberInputs
import ExcitationLowerBound.Tube.Partition.FiberConfigurationLaw
import StrongCoupling.Classical.Functional.Basic
import StrongCoupling.Classical.Hessian.Covariance
import StrongCoupling.Classical.Minimizers.Centered

/-!
# Fiber Localized Trial Preparation
-/

section

noncomputable section
namespace Spatial.Analysis

lemma scaled_sharp_lift_energy {α F E e Cl r ρ : ℝ} (hα : α ≠ 0)
    (h : F-E-3/(4*α^2) ≤ Cl*r) (hpow : α^2*r=ρ) :
    α^2*(F-e) ≤ α^2*(E-e)+3/4+Cl*ρ := by
  have hs := mul_le_mul_of_nonneg_left h (sq_nonneg α)
  have hlead : α^2*(3/(4*α^2))=3/4 := by field_simp
  have he : α^2*(Cl*r)=Cl*ρ := by
    calc
      _ = Cl*(α^2*r) := by ring
      _ = _ := by rw [hpow]
  rw [he] at hs
  nlinarith only [hs,hlead]

lemma sharp_lift_rayleigh_comparison {R t s Cq Cl δ ρ : ℝ}
    (hR : R ≤ t+3/4+Cq*δ) (ht : t ≤ s+3/4+Cl*ρ)
    (hfast : δ ≤ ρ) (hCq : 0 ≤ Cq) (hρ : 0 ≤ ρ) :
    R ≤ s+3/2+(Cl+Cq+1)*ρ := by
  have h := mul_le_mul_of_nonneg_left hfast hCq
  nlinarith only [hR,ht,h,hρ]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

/-- The coercive comparison and Gaussian lift each contribute 3/4 to the
Rayleigh shift. Their error terms have the common exponent 1/58. -/
theorem sharpLiftedComparisonTransport {J : Type*} (b : HilbertBasis J ℂ OneBoson) (D0 : ℝ) :
    ∃ ε A C : ℝ, 0 < ε ∧ ε ≤ centerLiftTubeRadius ∧ 1 ≤ A ∧ 0 < C ∧
      ∀ (α δ : ℝ) (ha : 1 ≤ α), A ≤ α → (hδ : δ ≤ centerLiftTubeRadius) → δ ≤ ε →
      ∀ (u : centerTubeFockSpace α δ) (hu : u.val ∈ (jointMomentumNumber b).domain),
      ‖u.val‖=1 →
      (zeroMomentumPhysicalForm b α ha ⟨u.val,hu⟩ ⟨u.val,hu⟩).re ≤ StrongCoupling.Pekar.massEnergy 1+D0*α⁻¹^2 →
      let Ψ := gaussianLiftFormInput b α δ (lt_of_lt_of_le zero_lt_one ha) hδ u hu
      let X := numberProfileFormInput smoothNumberPartitionFirst smoothNumberPartitionFirst_abs_le
        (sharpQuadratureNumberScale α) (pekarDisplacedFormInput α Ψ)
      1/2 ≤ ‖(pekarGroundNumberDomainCoefficient X).val‖^2 ∧
      SpatialVariational.energy pekarQuadraticForm (pekarGroundNumberDomainCoefficient X)/
        ‖(pekarGroundNumberDomainCoefficient X).val‖^2 ≤
      α^2*((zeroMomentumPhysicalForm b α ha ⟨u.val,hu⟩ ⟨u.val,hu⟩).re-StrongCoupling.Pekar.massEnergy 1)+
        3/2+C*α^(-(1:ℝ)/58) := by
  let lam := condensationPolynomialLambdaThreshold
  have hlam : 0 < lam := condensationPolynomialLambdaThreshold_pos
  obtain ⟨εd,Ad,C0,D,hεd,hεdt,hAd,hC0,hD,hdensity⟩ :=
    liftedDensityControl_condensationInputs b D0 lam condensationPolynomialGamma hlam.le condensationPolynomialGamma_pos
  obtain ⟨εs,As,Cs,hεs,hεst,hAs,hCs,hscore⟩ := centerResponse_sharpDensity b D0
  obtain ⟨εl,Al,Cl,hεl,hεlt,hAl,hCl,hlift⟩ := sharpGaussianLiftBound b D0
  obtain ⟨Ac,Cc,hAc,hCc,hcompare⟩ := centeredComparisonTransport C0 D lam Cs hC0 hD hlam le_rfl hCs.le
  let ε := min εd (min εs εl)
  let A := max Ad (max As (max Al Ac))
  refine ⟨ε,A,Cl+Cc+1,lt_min hεd (lt_min hεs hεl),
    (min_le_left _ _).trans hεdt,hAd.trans (le_max_left _ _),by positivity,?_⟩
  intro α δ ha hlarge hδ hδε u hu hunit henergy
  have hAd' : Ad ≤ α := (le_max_left _ _).trans hlarge
  have hAs' : As ≤ α := (le_max_left _ _).trans ((le_max_right _ _).trans hlarge)
  have hAl' : Al ≤ α := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hlarge))
  have hAc' : Ac ≤ α := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hlarge))
  have hδd : δ ≤ εd := hδε.trans (min_le_left _ _)
  have hδs : δ ≤ εs := hδε.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδl : δ ≤ εl := hδε.trans ((min_le_right _ _).trans (min_le_right _ _))
  let Ψ := gaussianLiftFormInput b α δ (lt_of_lt_of_le zero_lt_one ha) hδ u hu
  obtain ⟨hΨ,hcut,hE,hInt,hpoly⟩ := hdensity α δ ha hAd' hδ hδd u hu hunit henergy
  have hs := (abs_le.mp (hscore α δ ha hAs' hδ hδs u hu hunit henergy)).2
  change (∫ c, jointConfigurationScoreSquared α c ∂jointConfigurationMeasure Ψ.val)-
    3/(4*StrongCoupling.Pekar.fieldTranslationGramConstant*α^2) ≤ Cs*α^(-(2:ℝ)-1/29) at hs
  have hscore' : (∫ c, jointConfigurationScoreSquared α c ∂jointConfigurationMeasure Ψ.val) ≤
      3/(4*StrongCoupling.Pekar.fieldTranslationGramConstant*α^2)+Cs*α^(-(2:ℝ)-1/29) := by linarith only [hs]
  obtain ⟨hmass,hquot⟩ := hcompare α ha hAc' Ψ hΨ hcut hE hpoly hscore'
  have hl := (abs_le.mp (hlift α δ ha hAl' hδ hδl u hu hunit henergy)).2
  have hp : 0 < α := lt_of_lt_of_le zero_lt_one ha
  have herr : α^2*α^(-(2:ℝ)-(1:ℝ)/58)=α^(-(1:ℝ)/58) := by
    rw [←Real.rpow_two,←Real.rpow_add hp]
    congr 1
    ring
  have hElift := scaled_sharp_lift_energy (e := StrongCoupling.Pekar.massEnergy 1) hp.ne' hl herr
  refine ⟨hmass,?_⟩
  exact sharp_lift_rayleigh_comparison hquot hElift le_rfl hCc.le
    (Real.rpow_nonneg hp.le (-(1:ℝ)/58))

end Spatial.Analysis

end
end

section

noncomputable section
namespace Spatial.Analysis

def smoothNumberLocalizationInner (C0 α : ℝ) (n : ℕ) : ℝ :=
  smoothNumberPartitionFirst ((n:ℝ)/(2*C0*α^2))
def smoothNumberLocalizationOuter (C0 α : ℝ) (n : ℕ) : ℝ :=
  smoothNumberPartitionSecond ((n:ℝ)/(2*C0*α^2))

lemma smoothNumberLocalization_identity (C0 α : ℝ) (n : ℕ) :
    smoothNumberLocalizationInner C0 α n^2+smoothNumberLocalizationOuter C0 α n^2=1 :=
  smoothNumberPartition_identity _
lemma smoothNumberLocalizationInner_above (C0 α : ℝ) (hC0 : 0 < C0) (hα : 0 < α)
    (n : ℕ) (hn : 2*C0*α^2 ≤ (n:ℝ)) : smoothNumberLocalizationInner C0 α n=0 :=
  smoothNumberPartition_above _ ((le_div_iff₀ (by positivity : 0 < 2*C0*α^2)).mpr
    (by simpa only [one_mul] using hn))
lemma smoothNumberLocalizationOuter_below (C0 α : ℝ) (hC0 : 0 < C0) (hα : 0 < α)
    (n : ℕ) (hn : (n:ℝ) ≤ C0*α^2) : smoothNumberLocalizationOuter C0 α n=0 :=
  (smoothNumberPartition_below _ ((div_le_iff₀ (by positivity : 0 < 2*C0*α^2)).mpr
    (by linarith only [hn]))).2

/-- The source smooth number cutoff has its actual squared increment budget. -/
theorem exists_smoothNumberLocalization_increment :
    ∃ K : ℝ, 0 < K ∧ ∀ C0 α : ℝ, 0 < C0 → 0 < α → ∀ n : ℕ,
      |smoothNumberLocalizationInner C0 α (n+1)-smoothNumberLocalizationInner C0 α n|^2+
      |smoothNumberLocalizationOuter C0 α (n+1)-smoothNumberLocalizationOuter C0 α n|^2 ≤
      K*(2*C0)⁻¹^2*α⁻¹^4 := by
  obtain ⟨Lχ,Lη,hχ,hη⟩ := exists_smoothNumberPartition_lipschitz
  refine ⟨(Lχ:ℝ)^2+(Lη:ℝ)^2+1,by positivity,?_⟩
  intro C0 α hC0 hα n
  let M := 2*C0*α^2
  have hM : 0 < M := by dsimp only [M]; positivity
  have he : |((n+1:ℕ):ℝ)/M-(n:ℝ)/M|=M⁻¹ := by
    rw [←sub_div,Nat.cast_add,Nat.cast_one,add_sub_cancel_left,one_div,abs_of_pos (inv_pos.mpr hM)]
  have hχ' := hχ.dist_le_mul (((n+1:ℕ):ℝ)/M) ((n:ℝ)/M)
  have hη' := hη.dist_le_mul (((n+1:ℕ):ℝ)/M) ((n:ℝ)/M)
  rw [Real.dist_eq,Real.dist_eq,he] at hχ' hη'
  have hχs := pow_le_pow_left₀ (abs_nonneg _) hχ' 2
  have hηs := pow_le_pow_left₀ (abs_nonneg _) hη' 2
  have hmajor : ((Lχ:ℝ)*M⁻¹)^2+((Lη:ℝ)*M⁻¹)^2 ≤
      ((Lχ:ℝ)^2+(Lη:ℝ)^2+1)*M⁻¹^2 := by
    nlinarith only [sq_nonneg M⁻¹]
  have h := (add_le_add hχs hηs).trans hmajor
  have hpow : M⁻¹^2=(2*C0)⁻¹^2*α⁻¹^4 := by
    dsimp only [M]
    rw [mul_inv_rev,inv_pow]
    ring
  rw [hpow] at h
  simpa only [mul_assoc,smoothNumberLocalizationInner,smoothNumberLocalizationOuter,M] using h

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons
variable {J : Type*}

/-- Literal sector support for a configuration multiplier which vanishes
on that sector, on the original Fock carrier including its scalar vacuum. -/
theorem realConfigurationMultiplier_sector_zero (a : ∀ n, Coordinates n → ℝ)
    (ha : ∀ n, Measurable (a n)) (hb : ∀ n Y, |a n Y| ≤ 1)
    (hp : ∀ n (τ : Equiv.Perm (Fin n)) Y, a n (fun i => Y (τ i))=a n Y)
    (u : BosonicFockSpace) (n : ℕ) (hz : ∀ Y, a n Y=0) :
    realConfigurationMultiplier a ha hb hp u n=0 := by
  apply (SpatialInteraction.physicalSector n).injective
  rw [map_zero]
  apply Lp.ext
  filter_upwards [realConfigurationMultiplier_kernel a ha hb hp u n,
    (Lp.coeFn_zero ℂ 2 (sectorMeasure n))] with Y hY hzero
  simpa only [hz Y,Complex.ofReal_zero,zero_smul,hzero,Pi.zero_apply] using hY

def fiberNumberLocalizationInnerInput (b : HilbertBasis J ℂ OneBoson)
    (C0 α : ℝ) (u : (jointMomentumNumber b).domain) : (jointMomentumNumber b).domain :=
  realConfigurationFiberInput (fun n _ => smoothNumberLocalizationInner C0 α n)
    (fun _ => measurable_const)
    (fun n _ => (configuration_partition_component_bound _ _ (smoothNumberLocalization_identity C0 α n)).1)
    (fun _ _ _ => rfl) b (fun _ _ _ => rfl) u

def fiberNumberLocalizationOuterInput (b : HilbertBasis J ℂ OneBoson)
    (C0 α : ℝ) (u : (jointMomentumNumber b).domain) : (jointMomentumNumber b).domain :=
  realConfigurationFiberInput (fun n _ => smoothNumberLocalizationOuter C0 α n)
    (fun _ => measurable_const)
    (fun n _ => (configuration_partition_component_bound _ _ (smoothNumberLocalization_identity C0 α n)).2)
    (fun _ _ _ => rfl) b (fun _ _ _ => rfl) u

theorem fiberNumberLocalizationInputs_norm (b : HilbertBasis J ℂ OneBoson)
    (C0 α : ℝ) (u : (jointMomentumNumber b).domain) :
    ‖(fiberNumberLocalizationInnerInput b C0 α u).val‖^2+
      ‖(fiberNumberLocalizationOuterInput b C0 α u).val‖^2=‖u.val‖^2 :=
  realConfigurationMultiplier_partition_norm _ _ (fun _ => measurable_const) (fun _ => measurable_const)
    (fun n _ => smoothNumberLocalization_identity C0 α n) (fun _ _ _ => rfl) (fun _ _ _ => rfl) u.val

theorem fiberNumberLocalizationInnerInput_window (b : HilbertBasis J ℂ OneBoson)
    (C0 α : ℝ) (hC0 : 0 < C0) (hα : 0 < α) (u : (jointMomentumNumber b).domain)
    (n : ℕ) (hn : 2*C0*α^2 < (n:ℝ)) :
    (fiberNumberLocalizationInnerInput b C0 α u).val n=0 :=
  realConfigurationMultiplier_sector_zero _ _ _ _ u.val n
    (fun _ => smoothNumberLocalizationInner_above C0 α hC0 hα n hn.le)

theorem fiberNumberLocalizationOuterInput_exterior (b : HilbertBasis J ℂ OneBoson)
    (C0 α : ℝ) (hC0 : 0 < C0) (hα : 0 < α) (u : (jointMomentumNumber b).domain)
    (n : ℕ) (hn : (n:ℝ) < C0*α^2) :
    (fiberNumberLocalizationOuterInput b C0 α u).val n=0 :=
  realConfigurationMultiplier_sector_zero _ _ _ _ u.val n
    (fun _ => smoothNumberLocalizationOuter_below C0 α hC0 hα n hn.le)

theorem fiberNumberLocalizationInnerInput_cutoff (b : HilbertBasis J ℂ OneBoson)
    (C0 α : ℝ) (hC0 : 0 < C0) (hα : 0 < α) (u : (jointMomentumNumber b).domain) :
    cutoff Sector ⌊2*C0*α^2⌋₊ (fiberNumberLocalizationInnerInput b C0 α u).val=
      (fiberNumberLocalizationInnerInput b C0 α u).val := by
  ext n
  rw [cutoff_apply]
  by_cases hn : n ≤ ⌊2*C0*α^2⌋₊
  · rw [ite_eq_left hn]
  · rw [ite_eq_right hn]
    exact (fiberNumberLocalizationInnerInput_window b C0 α hC0 hα u n
      ((Nat.floor_lt (by positivity : 0 ≤ 2*C0*α^2)).mp (Nat.lt_of_not_ge hn))).symm

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons
variable {J : Type*}

def realConfigurationFiberLinearMap (a : ∀ n, Coordinates n → ℝ)
    (ha : ∀ n, Measurable (a n)) (hb : ∀ n Y, |a n Y| ≤ 1)
    (hp : ∀ n (τ : Equiv.Perm (Fin n)) Y, a n (fun i => Y (τ i))=a n Y)
    (b : HilbertBasis J ℂ OneBoson)
    (hInv : ∀ n q Y, a n (configurationShift n q Y)=a n Y) :
    (jointMomentumNumber b).domain →ₗ[ℂ] (jointMomentumNumber b).domain where
  toFun := realConfigurationFiberInput a ha hb hp b hInv
  map_add' u v := Subtype.ext ((realConfigurationMultiplier a ha hb hp).map_add u.val v.val)
  map_smul' c u := Subtype.ext ((realConfigurationMultiplier a ha hb hp).map_smul c u.val)

def fiberNumberLocalizationLinearMap (b : HilbertBasis J ℂ OneBoson) (C0 α : ℝ) :
    (jointMomentumNumber b).domain →ₗ[ℂ] (jointMomentumNumber b).domain :=
  realConfigurationFiberLinearMap (fun n _ => smoothNumberLocalizationInner C0 α n)
    (fun _ => measurable_const)
    (fun n _ => (configuration_partition_component_bound _ _ (smoothNumberLocalization_identity C0 α n)).1)
    (fun _ _ _ => rfl) b (fun _ _ _ => rfl)

@[simp] lemma fiberNumberLocalizationLinearMap_apply (b : HilbertBasis J ℂ OneBoson)
    (C0 α : ℝ) (u : (jointMomentumNumber b).domain) :
    fiberNumberLocalizationLinearMap b C0 α u=fiberNumberLocalizationInnerInput b C0 α u := rfl

def smoothFiberDensityPartitionLinearMap (b : HilbertBasis J ℂ OneBoson) (α δ : ℝ) :
    (jointMomentumNumber b).domain →ₗ[ℂ] (jointMomentumNumber b).domain :=
  realConfigurationFiberLinearMap (smoothDensityPartitionInner α δ)
    (smoothDensityPartitionInner_measurable α δ)
    (fun n Y => (configuration_partition_component_bound _ _ (smoothDensityPartition_identity α δ n Y)).1)
    (smoothDensityPartitionInner_permutation α δ) b (smoothDensityPartitionInner_shift α δ)

@[simp] lemma smoothFiberDensityPartitionLinearMap_apply (b : HilbertBasis J ℂ OneBoson)
    (α δ : ℝ) (u : (jointMomentumNumber b).domain) :
    smoothFiberDensityPartitionLinearMap b α δ u=smoothFiberDensityPartitionInnerInput b α δ u := rfl

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons
variable {J : Type*}

/-- The original joint graph restricted to the original center tube. -/
abbrev CenterTubeJointDomain (b : HilbertBasis J ℂ OneBoson) (α δ : ℝ) :=
  (jointMomentumNumber b).domain ⊓ centerTubeFockSpace α δ

def smoothFiberTubeLinearMap (b : HilbertBasis J ℂ OneBoson) (α δ : ℝ) (hδ : 0 < δ) :
    (jointMomentumNumber b).domain →ₗ[ℂ] CenterTubeJointDomain b α δ where
  toFun u := ⟨(smoothFiberDensityPartitionInnerInput b α δ u).val,
    (smoothFiberDensityPartitionInnerInput b α δ u).property,
    (mem_centerTubeFockSpace_iff_supported α δ _).mpr
      (smoothFiberDensityPartitionInnerInput_supported b α δ hδ u)⟩
  map_add' u v := Subtype.ext (congrArg (fun w : (jointMomentumNumber b).domain => w.val) ((smoothFiberDensityPartitionLinearMap b α δ).map_add u v))
  map_smul' c u := Subtype.ext (congrArg (fun w : (jointMomentumNumber b).domain => w.val) ((smoothFiberDensityPartitionLinearMap b α δ).map_smul c u))

def gaussianLiftJointFormLinearMap (b : HilbertBasis J ℂ OneBoson)
    (α δ : ℝ) (hα : 0 < α) (hδ : δ ≤ centerLiftTubeRadius) :
    CenterTubeJointDomain b α δ →ₗ[ℂ] FreeFormDomain where
  toFun u := gaussianLiftFormInput b α δ hα hδ ⟨u.val,u.property.2⟩ u.property.1
  map_add' u v := Subtype.ext ((centerGaussianLiftAlpha α hα δ).map_add
    ⟨u.val,u.property.2⟩ ⟨v.val,v.property.2⟩)
  map_smul' c u := Subtype.ext ((centerGaussianLiftAlpha α hα δ).map_smul c ⟨u.val,u.property.2⟩)

def pekarDisplacedFormLinearMap (α : ℝ) : FreeFormDomain →ₗ[ℂ] FreeFormDomain where
  toFun := pekarDisplacedFormInput α
  map_add' u v := Subtype.ext ((fiberWeylUnitary
    (fun _ => -((α:ℂ) • StrongCoupling.Pekar.centeredField)) stronglyMeasurable_const).map_add u.val v.val)
  map_smul' c u := Subtype.ext ((fiberWeylUnitary
    (fun _ => -((α:ℂ) • StrongCoupling.Pekar.centeredField)) stronglyMeasurable_const).map_smul c u.val)

def numberProfileFormLinearMap (χ : ℝ → ℝ) (hχ : ∀ t, |χ t| ≤ 1) (M : ℝ) :
    FreeFormDomain →ₗ[ℂ] FreeFormDomain where
  toFun := numberProfileFormInput χ hχ M
  map_add' u v := Subtype.ext ((amplify volume (numberProfileMultiplier χ hχ M)).map_add u.val v.val)
  map_smul' c u := Subtype.ext ((amplify volume (numberProfileMultiplier χ hχ M)).map_smul c u.val)

/-- The source final linear map BEFORE normalization. -/
def shiftedGroundTrialLinearMap (α : ℝ) : FreeFormDomain →ₗ[ℂ] (numberPower Sector (1/2)).domain :=
  pekarGroundNumberDomainCoefficient.comp
    ((numberProfileFormLinearMap smoothNumberPartitionFirst smoothNumberPartitionFirst_abs_le
      (sharpQuadratureNumberScale α)).comp (pekarDisplacedFormLinearMap α))

end Spatial.Analysis

end
end

section

noncomputable section
namespace SpatialVariational
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

lemma rayleighQuotient_smul (q : Spatial.Operators.AlgebraicForm E)
    (c : ℂ) (hc : c ≠ 0) (u : E) :
    energy q (c • u)/‖c • u‖^2=energy q u/‖u‖^2 := by
  rw [energy_smul,norm_smul,mul_pow]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hc))

/-- An estimate on unit vectors of the original trial space extends to
every nonzero vector of that space by the original quadratic homogeneity. -/
theorem rayleigh_transport_of_unit_bound (q : Spatial.Operators.AlgebraicForm E)
    (b : Spatial.Operators.AlgebraicForm F) (T : E →ₗ[ℂ] F) (a c : ℝ)
    (hunit : ∀ u : E, ‖u‖=1 → energy b (T u)/‖T u‖^2 ≤ a*energy q u+c)
    (u : E) (hu : u ≠ 0) :
    energy b (T u)/‖T u‖^2 ≤ a*(energy q u/‖u‖^2)+c := by
  let z := ((‖u‖:ℂ)⁻¹) • u
  have hz : ‖z‖=1 := norm_smul_inv_norm hu
  have hc : ((‖u‖:ℂ)⁻¹) ≠ 0 := inv_ne_zero (by exact_mod_cast norm_ne_zero_iff.mpr hu)
  have h := hunit z hz
  change energy b (T (((‖u‖:ℂ)⁻¹) • u))/‖T (((‖u‖:ℂ)⁻¹) • u)‖^2 ≤ _ at h
  rw [map_smul,rayleighQuotient_smul b _ hc,energy_normalize q hu] at h
  exact h

end SpatialVariational

end
end

section

noncomputable section
namespace Spatial.Analysis
open Spatial.Bosons
variable {J : Type*}

lemma zeroMomentumPhysicalForm_normalized_energy (b : HilbertBasis J ℂ OneBoson)
    (α : ℝ) (ha : 1 ≤ α) (u : (jointMomentumNumber b).domain) :
    (zeroMomentumPhysicalForm b α ha (((‖u.val‖⁻¹:ℝ):ℂ) • u)
      (((‖u.val‖⁻¹:ℝ):ℂ) • u)).re=
      (zeroMomentumPhysicalForm b α ha u u).re/‖u.val‖^2 := by
  rw [zeroMomentumPhysicalForm_real_smul]
  simp only [div_eq_mul_inv,inv_pow]
  ring

end Spatial.Analysis

end
end
