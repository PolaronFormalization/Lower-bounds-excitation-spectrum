import ExcitationLowerBound.Center.Partition.CenterPartitionGraphContinuity
import ExcitationLowerBound.Electron.Localization.PhysicalFullSpaceLocalization
import ExcitationLowerBound.Tube.Partition.ConfigurationFiberNumberInputs
import ExcitationLowerBound.Tube.Partition.FiberConfigurationLaw
import StrongCoupling.Spatial.Analysis.L2Quotient
import StrongCoupling.Spatial.Analysis.SmoothTestDensity
import StrongCoupling.Spatial.Energy.ConfigurationWeightedFieldDomains
import StrongCoupling.Spatial.Occupation.OccupationActions

/-!
# Configuration Multiplier Operator Difference
-/

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis

theorem profileSquare_average {X Q : Type*} [MeasurableSpace X] [MeasurableSpace Q]
    (μ : Measure X) [IsFiniteMeasure μ] (ν : Measure Q) [SFinite ν]
    (h : Q → X → ℝ) (hm : Measurable (fun p : Q × X => h p.1 p.2))
    (hi : ∀ x, Integrable (fun q => (h q x)^2) ν)
    (hn : ∀ x, (∫ q, (h q x)^2 ∂ν)=1) :
    Integrable (fun q => ∫ x, (h q x)^2 ∂μ) ν ∧
      (∫ q, ∫ x, (h q x)^2 ∂μ ∂ν)=μ.real Set.univ := by
  have hJ : Integrable (fun p : Q × X => (h p.1 p.2)^2) (ν.prod μ) := by
    apply (integrable_prod_iff' (hm.pow_const 2).aestronglyMeasurable).mpr
    refine ⟨ae_of_all μ hi,?_⟩
    have he : (fun x => ∫ q, ‖(h q x)^2‖ ∂ν) = fun _ : X => (1:ℝ) := by
      funext x
      simp only [Real.norm_eq_abs,abs_pow,sq_abs,hn]
    rw [he]
    exact integrable_const 1
  refine ⟨hJ.integral_prod_left,?_⟩
  calc
    _ = ∫ p : Q × X, (h p.1 p.2)^2 ∂ν.prod μ := (integral_prod _ hJ).symm
    _ = ∫ x, ∫ q, (h q x)^2 ∂ν ∂μ := integral_prod_symm _ hJ
    _ = μ.real Set.univ := by simp only [hn,integral_const,smul_eq_mul,mul_one]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

theorem centerPartitionMultiplier_norm_average (α L : ℝ) (hL : 0 < L) (U : ElectronPhononSpace) :
    Integrable (fun q => ‖centerPartitionMultiplier α L q U‖^2) volume ∧
      (∫ q : Spatial.EuclideanSpace3, ‖centerPartitionMultiplier α L q U‖^2)=‖U‖^2 := by
  let B : JointConfiguration → Spatial.EuclideanSpace3 := fun c =>
    collectiveCenter (scaledEmpiricalConfigurationMeasure α c.2)
  have hB : Measurable B := by
    unfold B scaledEmpiricalConfigurationMeasure
    exact jointConfiguration_measurable _ (fun n => measurable_canonicalEmpiricalCenter α n)
  let h : Spatial.EuclideanSpace3 → JointConfiguration → ℝ := fun q c => centerPartitionCoefficient α L q c.1 c.2
  have hm : Measurable (fun p : Spatial.EuclideanSpace3 × JointConfiguration => h p.1 p.2) := by
    change Measurable (fun p : Spatial.EuclideanSpace3 × JointConfiguration =>
      dilationAmplitude L*electronLocalizationProfile (L⁻¹ • (B p.2-p.1)))
    have hshift : Measurable (fun p : Spatial.EuclideanSpace3 × JointConfiguration => L⁻¹ • (B p.2-p.1)) :=
      ((hB.comp measurable_snd).sub measurable_fst).const_smul L⁻¹
    exact measurable_const.mul (electronLocalizationProfile_contDiff.continuous.measurable.comp hshift)
  have hn (c : JointConfiguration) : (∫ q, (h q c)^2)=1 := centerPartitionCoefficient_integral_sq α L hL c.1 c.2
  have hi (c : JointConfiguration) : Integrable (fun q => (h q c)^2) volume :=
    Integrable.of_integral_ne_zero (by rw [hn]; exact one_ne_zero)
  have hAvg := profileSquare_average (jointConfigurationMeasure U) (volume : Measure Spatial.EuclideanSpace3) h hm hi hn
  have he (q : Spatial.EuclideanSpace3) : ‖centerPartitionMultiplier α L q U‖^2 =
      ∫ c, (h q c)^2 ∂jointConfigurationMeasure U :=
    fockSpatialMultiplier_real_norm_sq_law (centerPartitionCoefficient α L q)
      (centerPartitionCoefficient_measurable α L q) (centerPartitionUniformBound α L)
      (centerPartition_bounds α L).1 ((centerPartition_bounds α L).2.2.1 q)
      (centerPartitionCoefficient_permutation α L q) U
  refine ⟨hAvg.1.congr (ae_of_all _ (fun q => (he q).symm)),?_⟩
  calc
    _ = ∫ q, ∫ c, (h q c)^2 ∂jointConfigurationMeasure U := integral_congr_ae (ae_of_all _ he)
    _ = (jointConfigurationMeasure U).real Set.univ := hAvg.2
    _ = ‖U‖^2 := by
      rw [measureReal_def,jointConfigurationMeasure_univ,ENNReal.toReal_ofReal (sq_nonneg _)]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons SpatialInteraction.GrossTransform

theorem centerPartitionFormInput_momentum (α L : ℝ) (q : Spatial.EuclideanSpace3) (u : FreeFormDomain) :
    freeMomentumModulus ⟨(centerPartitionFormInput α L q u).val,
      freeForm_momentum_mem (show freeFormOperator.domain from centerPartitionFormInput α L q u)⟩ =
      centerPartitionMultiplier α L q
        (freeMomentumModulus ⟨u.val,freeForm_momentum_mem (show freeFormOperator.domain from u)⟩) := by
  unfold centerPartitionFormInput centerPartitionMultiplier
  exact configurationMultiplierFormInput_momentum _ _ _ _ _ _ u

theorem centerPartitionFormInput_numberHalf (α L : ℝ) (q : Spatial.EuclideanSpace3) (u : FreeFormDomain) :
    physicalNumberPower (1/2) (uniformRootInput (centerPartitionFormInput α L q u)) =
      centerPartitionMultiplier α L q (physicalNumberPower (1/2) (uniformRootInput u)) := by
  unfold centerPartitionFormInput centerPartitionMultiplier
  exact configurationMultiplierFormInput_numberHalf _ _ _ _ _ _ u

theorem centerPartitionFormInput_mass_average (α L : ℝ) (hL : 0 < L) (u : FreeFormDomain) :
    Integrable (fun q => ‖(centerPartitionFormInput α L q u).val‖^2) volume ∧
      (∫ q : Spatial.EuclideanSpace3, ‖(centerPartitionFormInput α L q u).val‖^2)=‖u.val‖^2 := by
  simpa only [centerPartitionFormInput_val] using centerPartitionMultiplier_norm_average α L hL u.val

theorem centerPartitionFormInput_momentum_average (α L : ℝ) (hL : 0 < L) (u : FreeFormDomain) :
    Integrable (fun q => ‖freeMomentumModulus ⟨(centerPartitionFormInput α L q u).val,
      freeForm_momentum_mem (show freeFormOperator.domain from centerPartitionFormInput α L q u)⟩‖^2) volume ∧
      (∫ q : Spatial.EuclideanSpace3, ‖freeMomentumModulus ⟨(centerPartitionFormInput α L q u).val,
        freeForm_momentum_mem (show freeFormOperator.domain from centerPartitionFormInput α L q u)⟩‖^2)=
      ‖freeMomentumModulus ⟨u.val,freeForm_momentum_mem (show freeFormOperator.domain from u)⟩‖^2 := by
  simpa only [centerPartitionFormInput_momentum] using centerPartitionMultiplier_norm_average α L hL
    (freeMomentumModulus ⟨u.val,freeForm_momentum_mem (show freeFormOperator.domain from u)⟩)

theorem centerPartitionFormInput_numberHalf_average (α L : ℝ) (hL : 0 < L) (u : FreeFormDomain) :
    Integrable (fun q => ‖physicalNumberPower (1/2) (uniformRootInput (centerPartitionFormInput α L q u))‖^2) volume ∧
      (∫ q : Spatial.EuclideanSpace3,
        ‖physicalNumberPower (1/2) (uniformRootInput (centerPartitionFormInput α L q u))‖^2)=
      ‖physicalNumberPower (1/2) (uniformRootInput u)‖^2 := by
  simpa only [centerPartitionFormInput_numberHalf] using centerPartitionMultiplier_norm_average α L hL
    (physicalNumberPower (1/2) (uniformRootInput u))

theorem centerPartitionFormInput_graphNorm_average (α L : ℝ) (hL : 0 < L) (u : FreeFormDomain) :
    Integrable (fun q => ‖centerPartitionFormInput α L q u‖^2) volume ∧
      (∫ q : Spatial.EuclideanSpace3, ‖centerPartitionFormInput α L q u‖^2)=‖u‖^2 := by
  have hM := centerPartitionFormInput_mass_average α L hL u
  have hP := centerPartitionFormInput_momentum_average α L hL u
  have hN := centerPartitionFormInput_numberHalf_average α L hL u
  have he (q : Spatial.EuclideanSpace3) :
      ‖centerPartitionFormInput α L q u‖^2 = ‖(centerPartitionFormInput α L q u).val‖^2+
        ‖freeMomentumModulus ⟨(centerPartitionFormInput α L q u).val,
          freeForm_momentum_mem (show freeFormOperator.domain from centerPartitionFormInput α L q u)⟩‖^2+
        ‖physicalNumberPower (1/2) (uniformRootInput (centerPartitionFormInput α L q u))‖^2 := by
    have hn := freeForm_norm_identity (centerPartitionFormInput α L q u)
    dsimp only at hn
    rw [←uniformRootInput_action (centerPartitionFormInput α L q u)] at hn
    exact hn
  have hi := (hM.1.add hP.1).add hN.1
  refine ⟨hi.congr (ae_of_all _ (fun q => (he q).symm)),?_⟩
  have hu := freeForm_norm_identity u
  dsimp only at hu
  rw [←uniformRootInput_action u] at hu
  calc
    _ = ∫ q : Spatial.EuclideanSpace3, ‖(centerPartitionFormInput α L q u).val‖^2+
        ‖freeMomentumModulus ⟨(centerPartitionFormInput α L q u).val,
          freeForm_momentum_mem (show freeFormOperator.domain from centerPartitionFormInput α L q u)⟩‖^2+
        ‖physicalNumberPower (1/2) (uniformRootInput (centerPartitionFormInput α L q u))‖^2 :=
      integral_congr_ae (ae_of_all _ he)
    _ = ‖u‖^2 := by
      have hadd := integral_add (hM.1.add hP.1) hN.1
      have hadd₂ := integral_add hM.1 hP.1
      simp only [Pi.add_apply] at hadd hadd₂
      rw [hadd,hadd₂,hM.2,hP.2,hN.2]
      exact hu.symm

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons Spatial.Operators SpatialInteraction.GrossTransform

theorem centerPartition_freeAction_average (α : ℝ) (hα : 1 ≤ α) (L : ℝ) (hL : 0 < L) (u : FreeFormDomain) :
    let T := alphaFullFormGraphMap α (by linarith)
    let K := graphAction (alphaFullFormOperator α) (alphaFullFormOperator_closed α)
    Integrable (fun q : Spatial.EuclideanSpace3 => ‖K (T (centerPartitionFormInput α L q u))‖^2) volume ∧
      (∫ q : Spatial.EuclideanSpace3, ‖K (T (centerPartitionFormInput α L q u))‖^2)=‖K (T u)‖^2 := by
  let T := alphaFullFormGraphMap α (by linarith)
  let K := graphAction (alphaFullFormOperator α) (alphaFullFormOperator_closed α)
  let a : ℝ := α⁻¹^2-1
  have hG := centerPartitionFormInput_graphNorm_average α L hL u
  have hM := centerPartitionFormInput_mass_average α L hL u
  have hN := centerPartitionFormInput_numberHalf_average α L hL u
  have he (v : FreeFormDomain) : ‖K (T v)‖^2=‖v‖^2-‖v.val‖^2+
      a*‖physicalNumberPower (1/2) (uniformRootInput v)‖^2 := alphaFullGraphAction_norm_sq α hα v
  have hi := (hG.1.sub hM.1).add (hN.1.const_mul a)
  refine ⟨hi.congr (ae_of_all _ (fun q => (he (centerPartitionFormInput α L q u)).symm)),?_⟩
  calc
    _ = ∫ q : Spatial.EuclideanSpace3, ‖centerPartitionFormInput α L q u‖^2-
        ‖(centerPartitionFormInput α L q u).val‖^2+
        a*‖physicalNumberPower (1/2) (uniformRootInput (centerPartitionFormInput α L q u))‖^2 :=
      integral_congr_ae (ae_of_all _ (fun q => he (centerPartitionFormInput α L q u)))
    _ = ((∫ q : Spatial.EuclideanSpace3, ‖centerPartitionFormInput α L q u‖^2)-
        (∫ q : Spatial.EuclideanSpace3, ‖(centerPartitionFormInput α L q u).val‖^2))+
        a*(∫ q : Spatial.EuclideanSpace3,
          ‖physicalNumberPower (1/2) (uniformRootInput (centerPartitionFormInput α L q u))‖^2) :=
      (integral_add (hG.1.sub hM.1) (hN.1.const_mul a)).trans
        (congrArg₂ (fun x y : ℝ => x+y) (integral_sub hG.1 hM.1) (integral_const_mul _ _))
    _ = ‖u‖^2-‖u.val‖^2+a*‖physicalNumberPower (1/2) (uniformRootInput u)‖^2 := by rw [hG.2,hM.2,hN.2]
    _ = ‖K (T u)‖^2 := (he u).symm

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

theorem lpProduct_memLp_two {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    (μ : Measure X) (ν : Measure Z) [SFinite μ] [SFinite ν]
    (f : Lp ℂ 2 μ) (g : Lp ℂ 2 ν) :
    MemLp (fun p : X × Z => f p.1*g p.2) 2 (μ.prod ν) := by
  have hm : StronglyMeasurable (fun p : X × Z => f p.1*g p.2) :=
    ((Lp.stronglyMeasurable f).comp_measurable measurable_fst).mul
      ((Lp.stronglyMeasurable g).comp_measurable measurable_snd)
  have hI := ((Lp.memLp f).integrable_norm_pow (p := 2) (by norm_num)).mul_prod
    ((Lp.memLp g).integrable_norm_pow (p := 2) (by norm_num))
  apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
  convert hI using 1
  funext p
  rw [norm_mul,mul_pow]

def configurationSectorPairKernel (g : OneBoson) (n : ℕ) (u : Sector n) (v : Sector (n+1))
    (p : Coordinates n × Spatial.EuclideanSpace3) : ℂ :=
  star ((SpatialInteraction.physicalSector n u) p.1*g p.2)*
    (SpatialInteraction.physicalSector (n+1) v) ((splitCoordinates n 0).symm (p.2,p.1))

theorem configurationSectorPairKernel_integrable (g : OneBoson) (n : ℕ) (u : Sector n) (v : Sector (n+1)) :
    Integrable (configurationSectorPairKernel g n u v) ((sectorMeasure n).prod (volume : Measure Spatial.EuclideanSpace3)) := by
  have hfg := lpProduct_memLp_two (sectorMeasure n) (volume : Measure Spatial.EuclideanSpace3)
    (SpatialInteraction.physicalSector n u) g
  have hmp : MeasurePreserving
      (fun p : Coordinates n × Spatial.EuclideanSpace3 => (splitCoordinates n 0).symm (p.2,p.1))
      ((sectorMeasure n).prod (volume : Measure Spatial.EuclideanSpace3)) (sectorMeasure (n+1)) :=
    (splitCoordinates_inverse_preserving n 0).comp (Measure.measurePreserving_swap)
  have hv := (Lp.memLp (SpatialInteraction.physicalSector (n+1) v)).comp_measurePreserving hmp
  exact hfg.star.integrable_mul hv

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

def centerPartitionSectorMultiplier (α L : ℝ) (q : Spatial.EuclideanSpace3) (n : ℕ) : Sector n →L[ℂ] Sector n :=
  sectorSpatialMultiplier (fun k Y => (centerPartitionCoefficient α L q k Y:ℂ))
    (fun k => Complex.continuous_ofReal.measurable.comp (centerPartitionCoefficient_measurable α L q k))
    (fun k Y => by simpa only [Complex.norm_real,Real.norm_eq_abs] using (centerPartition_bounds α L).2.2.1 q k Y)
    (fun k τ Y => congrArg Complex.ofReal (centerPartitionCoefficient_permutation α L q k τ Y)) n

theorem centerPartitionSectorMultiplier_ae (α L : ℝ) (q : Spatial.EuclideanSpace3) (n : ℕ) (u : Sector n) :
    SpatialInteraction.physicalSector n (centerPartitionSectorMultiplier α L q n u) =ᵐ[sectorMeasure n]
      fun Y => (centerPartitionCoefficient α L q n Y:ℂ) • (SpatialInteraction.physicalSector n u) Y :=
  (sectorSpatialMultiplier_ae _ _ _ _ n u).symm

theorem configurationInsertion_eq_empiricalInsertCoordinates (n : ℕ)
    (p : Coordinates n × Spatial.EuclideanSpace3) :
    (splitCoordinates n 0).symm (p.2,p.1)=empiricalInsertCoordinates n p := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [empiricalInsertCoordinates,Fin.cons_zero]
    exact insertCoordinate_same n 0 p.2 p.1
  · simp only [empiricalInsertCoordinates,Fin.cons_succ]
    simpa only [Fin.zero_succAbove] using insertCoordinate_succAbove n 0 p.2 p.1 j

theorem centerPartitionSectorMultiplier_pairKernel (α L : ℝ) (q : Spatial.EuclideanSpace3)
    (g : OneBoson) (n : ℕ) (u : Sector n) (v : Sector (n+1)) :
    configurationSectorPairKernel g n (centerPartitionSectorMultiplier α L q n u)
      (centerPartitionSectorMultiplier α L q (n+1) v) =ᵐ[(sectorMeasure n).prod (volume : Measure Spatial.EuclideanSpace3)]
    fun p => ((centerPartitionCoefficient α L q n p.1*
      centerPartitionCoefficient α L q (n+1) (empiricalInsertCoordinates n p):ℝ):ℂ)*
        configurationSectorPairKernel g n u v p := by
  have hmp : MeasurePreserving
      (fun p : Coordinates n × Spatial.EuclideanSpace3 => (splitCoordinates n 0).symm (p.2,p.1))
      ((sectorMeasure n).prod (volume : Measure Spatial.EuclideanSpace3)) (sectorMeasure (n+1)) :=
    (splitCoordinates_inverse_preserving n 0).comp (Measure.measurePreserving_swap)
  have hLower := (Measure.quasiMeasurePreserving_fst (μ := sectorMeasure n)
    (ν := (volume : Measure Spatial.EuclideanSpace3))).ae (centerPartitionSectorMultiplier_ae α L q n u)
  have hUpper := hmp.quasiMeasurePreserving.ae (centerPartitionSectorMultiplier_ae α L q (n+1) v)
  filter_upwards [hLower,hUpper] with p h₀ h₁
  have hreal (r : ℝ) : star (r:ℂ)=(r:ℂ) := by simp
  unfold configurationSectorPairKernel
  rw [h₀,h₁]
  simp only [smul_eq_mul,star_mul,hreal,Complex.ofReal_mul]
  rw [configurationInsertion_eq_empiricalInsertCoordinates]
  ring

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

theorem fockSpatialMultiplier_scalarDiagonal
    (m : ∀ n, Coordinates n → ℂ) (hm : ∀ n, Measurable (m n))
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ n Y, ‖m n Y‖ ≤ C)
    (hp : ∀ n (τ : Equiv.Perm (Fin n)) Y, m n (fun i => Y (τ i))=m n Y)
    (c : ℕ → ℝ) (u : (scalarDiagonal Sector c).domain) :
    ∃ hM : fockSpatialMultiplier m hm hC hb hp u.val ∈ (scalarDiagonal Sector c).domain,
      scalarDiagonal Sector c ⟨fockSpatialMultiplier m hm hC hb hp u.val,hM⟩=
        fockSpatialMultiplier m hm hC hb hp (scalarDiagonal Sector c u) := by
  let M := fockSpatialMultiplier m hm hC hb hp
  let v := M (scalarDiagonal Sector c u)
  have hv (n : ℕ) : (c n:ℂ) • M u.val n=v n := by
    change (c n:ℂ) • sectorSpatialMultiplier m hm hb hp n (u.val n)=
      sectorSpatialMultiplier m hm hb hp n ((c n:ℂ) • u.val n)
    exact (map_smul _ _ _).symm
  have hM : M u.val ∈ (scalarDiagonal Sector c).domain := by
    change Memℓp (fun n => (c n:ℂ) • M u.val n) 2
    have he : (fun n => (c n:ℂ) • M u.val n)=(v : ∀ n, Sector n) := funext hv
    rw [he]
    exact v.property
  refine ⟨hM,?_⟩
  apply lp.ext
  funext n
  exact hv n

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

def centerPartitionFockMultiplier (α L : ℝ) (q : Spatial.EuclideanSpace3) : BosonicFockSpace →L[ℂ] BosonicFockSpace :=
  fockSpatialMultiplier (fun n Y => (centerPartitionCoefficient α L q n Y:ℂ))
    (fun n => Complex.continuous_ofReal.measurable.comp (centerPartitionCoefficient_measurable α L q n))
    (centerPartition_bounds α L).1
    (fun n Y => by simpa only [Complex.norm_real,Real.norm_eq_abs] using (centerPartition_bounds α L).2.2.1 q n Y)
    (fun n τ Y => congrArg Complex.ofReal (centerPartitionCoefficient_permutation α L q n τ Y))

theorem centerPartitionFockMultiplier_sector (α L : ℝ) (q : Spatial.EuclideanSpace3)
    (u : BosonicFockSpace) (n : ℕ) :
    centerPartitionFockMultiplier α L q u n=centerPartitionSectorMultiplier α L q n (u n) := rfl

theorem centerPartitionFockMultiplier_amplify (α L : ℝ) (q : Spatial.EuclideanSpace3) :
    amplify (volume : Measure Spatial.EuclideanSpace3) (centerPartitionFockMultiplier α L q)=centerPartitionMultiplier α L q := rfl

theorem centerPartitionFockMultiplier_phononForm_mem (α L : ℝ) (q : Spatial.EuclideanSpace3)
    (u : PhononNumberFormGraph) :
    centerPartitionFockMultiplier α L q u.val ∈ (shiftedNumberPower Sector (1/2)).domain := by
  exact (fockSpatialMultiplier_scalarDiagonal _ _ _ _ _ _ (fun n => ((n:ℝ)+1)^(1/2:ℝ))
    (show (shiftedNumberPower Sector (1/2)).domain from u)).choose

def centerPartitionPhononFormInput (α L : ℝ) (q : Spatial.EuclideanSpace3)
    (u : PhononNumberFormGraph) : PhononNumberFormGraph :=
  ⟨centerPartitionFockMultiplier α L q u.val,centerPartitionFockMultiplier_phononForm_mem α L q u⟩

theorem centerPartitionPhononFormInput_embedding (α L : ℝ) (q : Spatial.EuclideanSpace3)
    (u : PhononNumberFormGraph) :
    numberDomainEmbedding (1/2) (by norm_num) (centerPartitionPhononFormInput α L q u)=
      centerPartitionFockMultiplier α L q (numberDomainEmbedding (1/2) (by norm_num) u) := by
  rw [numberDomainEmbedding_apply,numberDomainEmbedding_apply]
  rfl

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

theorem fockSpatialMultiplier_sub_norm_le
    (m₁ m₂ : ∀ n, Coordinates n → ℂ)
    (hm₁ : ∀ n, Measurable (m₁ n)) (hm₂ : ∀ n, Measurable (m₂ n))
    (C₁ C₂ D : ℝ) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hD : 0 ≤ D)
    (hb₁ : ∀ n Y, ‖m₁ n Y‖ ≤ C₁) (hb₂ : ∀ n Y, ‖m₂ n Y‖ ≤ C₂)
    (hp₁ : ∀ n (τ : Equiv.Perm (Fin n)) Y, m₁ n (fun i => Y (τ i))=m₁ n Y)
    (hp₂ : ∀ n (τ : Equiv.Perm (Fin n)) Y, m₂ n (fun i => Y (τ i))=m₂ n Y)
    (hd : ∀ n Y, ‖m₁ n Y-m₂ n Y‖ ≤ D) :
    ‖fockSpatialMultiplier m₁ hm₁ hC₁ hb₁ hp₁-fockSpatialMultiplier m₂ hm₂ hC₂ hb₂ hp₂‖ ≤ D := by
  let m₃ : ∀ n, Coordinates n → ℂ := fun n Y => m₁ n Y-m₂ n Y
  have hm₃ : ∀ n, Measurable (m₃ n) := fun n => (hm₁ n).sub (hm₂ n)
  have hp₃ : ∀ n (τ : Equiv.Perm (Fin n)) Y, m₃ n (fun i => Y (τ i))=m₃ n Y := by
    intro n τ Y
    dsimp only [m₃]
    rw [hp₁,hp₂]
  have he : fockSpatialMultiplier m₁ hm₁ hC₁ hb₁ hp₁-fockSpatialMultiplier m₂ hm₂ hC₂ hb₂ hp₂=
      fockSpatialMultiplier m₃ hm₃ hD hd hp₃ := by
    apply ContinuousLinearMap.ext
    intro u
    exact (fockSpatialMultiplier_sub m₁ m₂ m₃ hm₁ hm₂ hm₃ C₁ C₂ D hC₁ hC₂ hD hb₁ hb₂ hd
      hp₁ hp₂ hp₃ (fun _ _ => rfl) u).symm
  rw [he]
  exact fockSpatialMultiplier_norm m₃ hm₃ hD hd hp₃

end Spatial.Analysis

end
end
