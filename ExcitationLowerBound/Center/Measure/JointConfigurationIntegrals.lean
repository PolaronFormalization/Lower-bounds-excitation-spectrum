import ExcitationLowerBound.Center.Geometry.CenterFixedPointMap
import ExcitationLowerBound.Center.Geometry.CollectiveCenterCovariance
import StrongCoupling.Classical.Minimizers.Centered
import StrongCoupling.Spatial.Analysis.L2Quotient
import StrongCoupling.Spatial.Analysis.SmoothTestDensity
import StrongCoupling.Spatial.Fock.Bochner
import StrongCoupling.Spatial.Fock.HilbertValuedSectors

/-!
# Joint Configuration Integrals
-/

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis

theorem centerScoreMap_taylor_constant :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (ν : Measure Spatial.EuclideanSpace3) [IsFiniteMeasure ν]
      (q h : Spatial.EuclideanSpace3),
      ‖centerScoreMap ν (q+h)-centerScoreMap ν q+centerResponseOperator ν q h‖ ≤
        K*ν.real Set.univ*‖h‖^2 := by
  obtain ⟨K,hK,hbound⟩ := centerResponseOperator_parameter_constant
  refine ⟨K,hK,?_⟩
  intro ν hν q h
  let := hν
  let L : ℝ := K*ν.real Set.univ
  have hL : 0 ≤ L := mul_nonneg hK ENNReal.toReal_nonneg
  let R : Spatial.EuclideanSpace3 → Spatial.EuclideanSpace3 := fun x =>
    (centerScoreMap ν x-centerScoreMap ν q+centerResponseOperator ν q x)-centerResponseOperator ν q q
  have hD (x : Spatial.EuclideanSpace3) :
      HasFDerivAt R (-centerResponseOperator ν x+centerResponseOperator ν q) x := by
    convert (((centerScoreMap_hasFDerivAt ν x).sub_const (centerScoreMap ν q)).add
      (centerResponseOperator ν q).hasFDerivAt).sub_const (centerResponseOperator ν q q) using 1
  have hDb (x : Spatial.EuclideanSpace3) (hx : x ∈ Metric.closedBall q ‖h‖) :
      ‖-centerResponseOperator ν x+centerResponseOperator ν q‖ ≤ L*‖h‖ := by
    have he : -centerResponseOperator ν x+centerResponseOperator ν q =
        centerResponseOperator ν q-centerResponseOperator ν x := by abel
    rw [he]
    have hb := hbound ν q x
    rw [dist_comm q x] at hb
    have hd : dist x q ≤ ‖h‖ := hx
    exact hb.trans (mul_le_mul_of_nonneg_left hd hL)
  have hq : q ∈ Metric.closedBall q ‖h‖ := by simp only [Metric.mem_closedBall,dist_self]; exact norm_nonneg h
  have hqh : q+h ∈ Metric.closedBall q ‖h‖ := by
    rw [Metric.mem_closedBall,dist_eq_norm]
    have he : q+h-q=h := by abel
    rw [he]
  have hm := (convex_closedBall q ‖h‖).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun x _ => (hD x).hasFDerivWithinAt) hDb hq hqh
  have hR₀ : R q=0 := by dsimp only [R]; abel
  have hRh : R (q+h)=centerScoreMap ν (q+h)-centerScoreMap ν q+centerResponseOperator ν q h := by
    dsimp only [R]
    rw [map_add]
    abel
  have he : q+h-q=h := by abel
  rw [hR₀,sub_zero,hRh,he] at hm
  dsimp only [L] at hm
  simpa only [pow_two,mul_assoc] using hm

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis

theorem centerScoreMap_translate_origin (ν : Measure Spatial.EuclideanSpace3) [IsFiniteMeasure ν]
    (q : Spatial.EuclideanSpace3) : centerScoreMap (translatedProbabilityMeasure q ν) 0=centerScoreMap ν (-q) := by
  have h := centerScoreMap_translate ν q (-q)
  simpa only [neg_add_cancel] using h

theorem centeredMeasure_score_translation_quadratic :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (ν : Measure Spatial.EuclideanSpace3) [IsFiniteMeasure ν]
      (q : Spatial.EuclideanSpace3), centerScoreMap ν 0=0 →
      ‖centerScoreMap (translatedProbabilityMeasure q ν) 0-centerResponseOperator ν 0 q‖ ≤
        K*ν.real Set.univ*‖q‖^2 := by
  obtain ⟨K,hK,hTaylor⟩ := centerScoreMap_taylor_constant
  refine ⟨K,hK,?_⟩
  intro ν hν q hzero
  let := hν
  have ht := hTaylor ν 0 (-q)
  have he : centerResponseOperator ν 0 (-q) = -(centerResponseOperator ν 0 q) :=
    (centerResponseOperator ν 0).map_neg q
  rw [zero_add,hzero,sub_zero,he,norm_neg] at ht
  rw [centerScoreMap_translate_origin]
  simpa only [sub_eq_add_neg] using ht

theorem collectiveCenter_zero_score (ν : Measure Spatial.EuclideanSpace3) [IsFiniteMeasure ν]
    (hTube : boundedLipschitzOrbitDistance (fieldDensityMeasure StrongCoupling.Pekar.centeredField) ν < collectiveCenterTubeRadius)
    (hB : collectiveCenter ν=0) : centerScoreMap ν 0=0 := by
  have hz := collectiveCenter_score_zero ν ⟨inferInstance,hTube⟩
  rw [hB] at hz
  exact hz

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis

theorem boundedLipschitzOrbitDistance_mass_finite
    (ref ν : Measure Spatial.EuclideanSpace3) [IsFiniteMeasure ref] [IsFiniteMeasure ν] :
    |ν.real Set.univ-ref.real Set.univ| ≤ boundedLipschitzOrbitDistance ref ν := by
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨q,rfl⟩
  have h := boundedLipschitzDistance_mass_finite ν (translatedProbabilityMeasure q ref)
  rw [translatedProbabilityMeasure_real_univ] at h
  exact h

end Spatial.Analysis

end
end

section

noncomputable section
namespace Spatial.Analysis

abbrev RationalCenterCoordinates := Fin 3 → ℚ

def rationalCenterEmbedding (q : RationalCenterCoordinates) : Spatial.EuclideanSpace3 :=
  WithLp.toLp 2 (fun i => (q i:ℝ))

def rationalCenterEnumeration : ℕ → RationalCenterCoordinates :=
  Classical.choose (exists_surjective_nat RationalCenterCoordinates)

theorem rationalCenterEnumeration_surjective : Function.Surjective rationalCenterEnumeration :=
  Classical.choose_spec (exists_surjective_nat RationalCenterCoordinates)

def rationalCenterPoint (n : ℕ) : Spatial.EuclideanSpace3 :=
  rationalCenterEmbedding (rationalCenterEnumeration n)

theorem rationalCenterEmbedding_denseRange : DenseRange rationalCenterEmbedding := by
  have hd : DenseRange (Pi.map (fun _ : Fin 3 => ((↑) : ℚ → ℝ))) :=
    DenseRange.piMap (fun _ => Rat.denseRange_cast)
  let hh := (PiLp.homeomorph 2 (fun _ : Fin 3 => ℝ)).symm
  have he : rationalCenterEmbedding=hh ∘ Pi.map (fun _ : Fin 3 => ((↑) : ℚ → ℝ)) := by
    funext q
    ext i
    rfl
  rw [he]
  exact hh.surjective.denseRange.comp hd hh.continuous

theorem rationalCenterPoint_denseRange : DenseRange rationalCenterPoint := by
  have he : Set.range rationalCenterPoint=Set.range rationalCenterEmbedding := by
    ext x
    constructor
    · rintro ⟨n,rfl⟩
      exact ⟨rationalCenterEnumeration n,rfl⟩
    · rintro ⟨q,rfl⟩
      obtain ⟨n,rfl⟩ := rationalCenterEnumeration_surjective q
      exact ⟨n,rfl⟩
  change Dense (Set.range rationalCenterPoint)
  rw [he]
  exact rationalCenterEmbedding_denseRange

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis

theorem exists_rational_center_reference
    (ν : Measure Spatial.EuclideanSpace3) [IsFiniteMeasure ν] (δ : ℝ) (hδ : 0 < δ)
    (hd : boundedLipschitzOrbitDistance (fieldDensityMeasure StrongCoupling.Pekar.centeredField) ν < δ) :
    ∃ j : ℕ, boundedLipschitzDistance ν
      (translatedProbabilityMeasure (rationalCenterPoint j) (fieldDensityMeasure StrongCoupling.Pekar.centeredField)) < 2*δ := by
  obtain ⟨q,hq⟩ := exists_near_translate_of_orbit_lt (fieldDensityMeasure StrongCoupling.Pekar.centeredField) ν δ hδ hd
  let D := boundedLipschitzDistance ν (translatedProbabilityMeasure q (fieldDensityMeasure StrongCoupling.Pekar.centeredField))
  let M : ℝ := ‖StrongCoupling.Pekar.centeredField‖^2
  have hM : 0 ≤ M := sq_nonneg _
  let η := (2*δ-D)/(M+1)
  have hη : 0 < η := div_pos (by change 0 < 2*δ-D; linarith only [hq]) (by positivity)
  have he : η*(M+1)=2*δ-D := div_mul_cancel₀ _ (by positivity : M+1 ≠ 0)
  obtain ⟨j,hj⟩ := rationalCenterPoint_denseRange.exists_dist_lt q hη
  refine ⟨j,?_⟩
  have htri := boundedLipschitzDistance_triangle_finite ν
    (translatedProbabilityMeasure q (fieldDensityMeasure StrongCoupling.Pekar.centeredField))
    (translatedProbabilityMeasure (rationalCenterPoint j) (fieldDensityMeasure StrongCoupling.Pekar.centeredField))
  have ht := boundedLipschitzDistance_translates_bound (fieldDensityMeasure StrongCoupling.Pekar.centeredField) q (rationalCenterPoint j)
  rw [fieldDensityMeasure_mass] at ht
  have hm := mul_le_mul_of_nonneg_left hj.le hM
  change M*dist q (rationalCenterPoint j) ≤ M*η at hm
  change boundedLipschitzDistance ν (translatedProbabilityMeasure (rationalCenterPoint j) (fieldDensityMeasure StrongCoupling.Pekar.centeredField)) ≤ D+
    boundedLipschitzDistance (translatedProbabilityMeasure q (fieldDensityMeasure StrongCoupling.Pekar.centeredField))
      (translatedProbabilityMeasure (rationalCenterPoint j) (fieldDensityMeasure StrongCoupling.Pekar.centeredField)) at htri
  change boundedLipschitzDistance (translatedProbabilityMeasure q (fieldDensityMeasure StrongCoupling.Pekar.centeredField))
    (translatedProbabilityMeasure (rationalCenterPoint j) (fieldDensityMeasure StrongCoupling.Pekar.centeredField)) ≤ M*dist q (rationalCenterPoint j) at ht
  nlinarith only [htri,ht,hm,he,hη]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace Spatial.Analysis
variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Born density of an actual L2 vector, allowing the electron Hilbert space
as the coefficient space. -/
def l2DensityMeasure (μ : Measure X) (v : Lp E 2 μ) : Measure X :=
  μ.withDensity (fun x => ENNReal.ofReal (‖v x‖^2))

theorem l2DensityMeasure_univ (μ : Measure X) (v : Lp E 2 μ) :
    l2DensityMeasure μ v univ = ENNReal.ofReal (‖v‖^2) := by
  have hi := (Lp.memLp v).integrable_norm_pow (p := 2) (by norm_num)
  have he := ofReal_integral_eq_lintegral_ofReal hi (ae_of_all μ (fun x => sq_nonneg ‖v x‖))
  unfold l2DensityMeasure
  rw [withDensity_apply _ MeasurableSet.univ]
  simp only [Measure.restrict_univ]
  rw [← he,← l2_norm_sq (𝕜 := ℂ) v]

instance (μ : Measure X) (v : Lp E 2 μ) : IsFiniteMeasure (l2DensityMeasure μ v) where
  measure_univ_lt_top := by rw [l2DensityMeasure_univ]; exact ENNReal.ofReal_lt_top

theorem l2DensityMeasure_mass (μ : Measure X) (v : Lp E 2 μ) :
    (l2DensityMeasure μ v).real univ = ‖v‖^2 := by
  rw [Measure.real,l2DensityMeasure_univ,ENNReal.toReal_ofReal (sq_nonneg _)]

theorem l2DensityMeasure_zero (μ : Measure X) : l2DensityMeasure μ (0 : Lp E 2 μ) = 0 := by
  apply Measure.ext
  intro s hs
  change l2DensityMeasure μ (0 : Lp E 2 μ) s = 0
  apply le_antisymm _ (by positivity)
  calc
    _ ≤ l2DensityMeasure μ (0 : Lp E 2 μ) univ := measure_mono (subset_univ s)
    _ = 0 := by rw [l2DensityMeasure_univ,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),ENNReal.ofReal_zero]

theorem integral_l2DensityMeasure (μ : Measure X) (v : Lp E 2 μ) (f : X → ℝ) :
    (∫ x, f x ∂l2DensityMeasure μ v) = ∫ x, ‖v x‖^2*f x ∂μ := by
  have hm : AEMeasurable (fun x => ENNReal.ofReal (‖v x‖^2)) μ :=
    ENNReal.continuous_ofReal.measurable.comp_aemeasurable ((Lp.aestronglyMeasurable v).norm.aemeasurable.pow_const 2)
  have he := integral_withDensity_eq_integral_toReal_smul₀ hm
    (ae_of_all μ (fun _ => ENNReal.ofReal_lt_top)) f
  simpa only [l2DensityMeasure,ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul] using he

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory Set
open scoped ENNReal InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons

/-- The original particle-configuration carrier, including its empty product. -/
abbrev JointConfiguration := Sigma Coordinates

theorem jointConfiguration_sigmaMk_measurable (n : ℕ) :
    Measurable (Sigma.mk n : Coordinates n → JointConfiguration) := by
  apply Measurable.of_le_map
  exact iInf_le _ n

/-- The previously verified physical-sector / Fubini unitary; no new Fock
carrier or domain is introduced. The coefficient is the original electron L2. -/
def jointConfigurationKernel (u : ElectronPhononSpace) (n : ℕ) : KernelSector ElectronL2 n :=
  (physicalSectorKernel n ((electronBosonUnitary.symm u) n) : KernelSector ElectronL2 n)

theorem jointConfigurationKernel_norm (u : ElectronPhononSpace) (n : ℕ) :
    ‖jointConfigurationKernel u n‖ = ‖(electronBosonUnitary.symm u) n‖ :=
  (physicalSectorKernel n).norm_map _

theorem jointConfigurationKernel_sq_summable (u : ElectronPhononSpace) :
    Summable (fun n => ‖jointConfigurationKernel u n‖^2) := by
  have hs := (memℓp_two_iff_sq _).mp (lp.memℓp (electronBosonUnitary.symm u))
  simpa only [jointConfigurationKernel_norm] using hs

theorem jointConfigurationKernel_sq_sum (u : ElectronPhononSpace) :
    (∑' n, ‖jointConfigurationKernel u n‖^2) = ‖u‖^2 := by
  calc
    _ = ∑' n, ‖(electronBosonUnitary.symm u) n‖^2 :=
      tsum_congr (fun n => by rw [jointConfigurationKernel_norm])
    _ = ‖electronBosonUnitary.symm u‖^2 := (lp_norm_sq _).symm
    _ = ‖u‖^2 := by rw [LinearIsometryEquiv.norm_map]

def jointConfigurationSectorMeasure (u : ElectronPhononSpace) (n : ℕ) : Measure (Coordinates n) :=
  l2DensityMeasure (sectorMeasure n) (jointConfigurationKernel u n)

def jointConfigurationMeasure (u : ElectronPhononSpace) : Measure JointConfiguration :=
  Measure.sum (fun n => Measure.map (Sigma.mk n) (jointConfigurationSectorMeasure u n))

theorem jointConfigurationSectorMap_univ (u : ElectronPhononSpace) (n : ℕ) :
    (Measure.map (Sigma.mk n : Coordinates n → JointConfiguration)
      (jointConfigurationSectorMeasure u n)) univ = ENNReal.ofReal (‖jointConfigurationKernel u n‖^2) := by
  rw [Measure.map_apply (jointConfiguration_sigmaMk_measurable n) MeasurableSet.univ,preimage_univ]
  exact l2DensityMeasure_univ _ _

theorem jointConfigurationMeasure_univ (u : ElectronPhononSpace) :
    jointConfigurationMeasure u univ = ENNReal.ofReal (‖u‖^2) := by
  rw [jointConfigurationMeasure,Measure.sum_apply _ MeasurableSet.univ]
  simp_rw [jointConfigurationSectorMap_univ]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => sq_nonneg ‖jointConfigurationKernel u n‖)
    (jointConfigurationKernel_sq_summable u),jointConfigurationKernel_sq_sum]

instance (u : ElectronPhononSpace) : IsFiniteMeasure (jointConfigurationMeasure u) where
  measure_univ_lt_top := by rw [jointConfigurationMeasure_univ]; exact ENNReal.ofReal_lt_top

theorem jointConfigurationMeasure_isProbability (u : ElectronPhononSpace) (hu : ‖u‖ = 1) :
    IsProbabilityMeasure (jointConfigurationMeasure u) where
  measure_univ := by rw [jointConfigurationMeasure_univ,hu,one_pow,ENNReal.ofReal_one]

theorem jointConfigurationKernel_of_cutoff (u : ElectronPhononSpace) (N : ℕ)
    (hu : (cutoff Sector N).compLp u = u) (n : ℕ) (hn : N < n) : jointConfigurationKernel u n = 0 := by
  have he := congrArg (bochnerCoordinate volume Sector n) hu
  rw [bochnerCoordinate_cutoff,ite_eq_right (Nat.not_le.mpr hn)] at he
  have hγ : (electronBosonUnitary.symm u) n = 0 :=
    (bochnerUnitary_symm_coordinate volume Sector u n).trans he.symm
  simp only [jointConfigurationKernel,hγ,map_zero,ZeroMemClass.coe_zero]

theorem jointConfigurationMeasure_cutoff (u : ElectronPhononSpace) (N : ℕ)
    (hu : (cutoff Sector N).compLp u = u) :
    jointConfigurationMeasure u {c | N < c.1} = 0 := by
  have hs : MeasurableSet {c : JointConfiguration | N < c.1} := by
    apply MeasurableSpace.measurableSet_iInf.mpr
    intro n
    change MeasurableSet {Y : Coordinates n | N < n}
    by_cases hn : N < n <;> simp [hn]
  rw [jointConfigurationMeasure,Measure.sum_apply _ hs]
  apply tsum_eq_zero_iff.mpr
  intro n
  rw [Measure.map_apply (jointConfiguration_sigmaMk_measurable n) hs]
  by_cases hn : N < n
  · rw [jointConfigurationSectorMeasure,jointConfigurationKernel_of_cutoff u N hu n hn,
      l2DensityMeasure_zero]
    rfl
  · have he : (Sigma.mk n : Coordinates n → JointConfiguration) ⁻¹' {c | N < c.1} = ∅ := by
      ext Y
      simp [hn]
    rw [he,measure_empty]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace Spatial.Analysis
open Spatial.Bosons

/-- A concrete configuration event/function is measurable exactly sectorwise. -/
theorem jointConfiguration_measurable {Z : Type*} [MeasurableSpace Z]
    (f : JointConfiguration → Z) (hf : ∀ n, Measurable (fun Y : Coordinates n => f ⟨n,Y⟩)) :
    Measurable f := by
  intro s hs
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro n
  exact hf n hs

theorem jointConfigurationMeasure_ae_cutoff (u : ElectronPhononSpace) (N : ℕ)
    (hu : (cutoff Sector N).compLp u = u) :
    ∀ᵐ c ∂jointConfigurationMeasure u, c.1 ≤ N := by
  rw [ae_iff]
  simpa only [not_le] using jointConfigurationMeasure_cutoff u N hu

theorem jointConfigurationMeasure_integrable (u : ElectronPhononSpace)
    (f : JointConfiguration → ℝ) (hf : Measurable f) (A : ℝ) (hbound : ∀ c, |f c| ≤ A) :
    Integrable f (jointConfigurationMeasure u) := by
  apply (integrable_const A).mono' hf.aestronglyMeasurable
  exact ae_of_all _ (fun c => by simpa only [Real.norm_eq_abs] using hbound c)

/-- Exact integral against the DERIVED original Born law. This is the density
formula; the physical multiplier expectation bridge is proved separately. -/
theorem jointConfigurationMeasure_integral (u : ElectronPhononSpace)
    (f : JointConfiguration → ℝ) (hf : Measurable f) (A : ℝ) (hbound : ∀ c, |f c| ≤ A) :
    (∫ c, f c ∂jointConfigurationMeasure u) =
      ∑' n, ∫ Y : Coordinates n, ‖jointConfigurationKernel u n Y‖^2*f ⟨n,Y⟩ ∂sectorMeasure n := by
  have hi := jointConfigurationMeasure_integrable u f hf A hbound
  calc
    _ = ∑' n, ∫ c, f c ∂Measure.map (Sigma.mk n : Coordinates n → JointConfiguration)
        (jointConfigurationSectorMeasure u n) := integral_sum_measure hi
    _ = _ := tsum_congr (fun n => by
      rw [integral_map (jointConfiguration_sigmaMk_measurable n).aemeasurable hf.aestronglyMeasurable]
      exact integral_l2DensityMeasure (sectorMeasure n) (jointConfigurationKernel u n) (fun Y => f ⟨n,Y⟩))

end Spatial.Analysis

end
end
