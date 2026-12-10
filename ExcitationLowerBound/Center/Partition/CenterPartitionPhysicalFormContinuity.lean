import ExcitationLowerBound.Center.Partition.CenterPartitionAlphaAnnihilationAverage
import ExcitationLowerBound.Center.Partition.CenterPartitionGraphContinuity
import ExcitationLowerBound.Center.Partition.ConfigurationMultiplierOperatorDifference
import ExcitationLowerBound.Electron.Localization.ElectronLocalizationCrudeTail
import ExcitationLowerBound.Electron.Localization.PhysicalFullSpaceLocalization
import ExcitationLowerBound.Envelope.BroadEnvelopeLowerTransfer
import ExcitationLowerBound.Ground.Preparation.ApproximateGroundStatePreparation
import ExcitationLowerBound.Ground.Preparation.PhysicalSingularInteractionDecay
import ExcitationLowerBound.Tube.Gap.FiberExteriorGap
import StrongCoupling.Classical.Functional.Basic
import StrongCoupling.Classical.Minimizers.Centered
import StrongCoupling.Spatial.Analysis.SmoothTestDensity
import StrongCoupling.Spatial.Energy.PhysicalVariationalInputs
import StrongCoupling.Spatial.Energy.WeightedFullSpaceFormGraph
import StrongCoupling.Spatial.Energy.WeightedFullSpaceSingularLimit

/-!
# Center Partition Physical Form Continuity
-/

section

noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons

theorem centerPartition_operator_average_integrable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T : FreeFormDomain →L[ℂ] E) (Q : E →L[ℂ] E)
    (α L : ℝ) (hL : 0 < L) (u : FreeFormDomain) :
    Integrable (fun q : Spatial.EuclideanSpace3 =>
      ⟪T (centerPartitionFormInput α L q u),Q (T (centerPartitionFormInput α L q u))⟫_ℂ) volume := by
  have hc := T.continuous.comp (centerPartitionFormInput_graph_continuous α L u)
  have hmeas : AEStronglyMeasurable (fun q : Spatial.EuclideanSpace3 =>
      ⟪T (centerPartitionFormInput α L q u),Q (T (centerPartitionFormInput α L q u))⟫_ℂ) volume :=
    (hc.inner (𝕜 := ℂ) (Q.continuous.comp hc)).aestronglyMeasurable
  have hD := (centerPartitionFormInput_graphNorm_average α L hL u).1.const_mul (‖Q‖*‖T‖^2)
  apply hD.mono' hmeas
  apply ae_of_all
  intro q
  let v := centerPartitionFormInput α L q u
  calc
    _ ≤ ‖T v‖*‖Q (T v)‖ := norm_inner_le_norm _ _
    _ ≤ ‖T v‖*(‖Q‖*‖T v‖) := mul_le_mul_of_nonneg_left (Q.le_opNorm _) (norm_nonneg _)
    _ = ‖Q‖*‖T v‖^2 := by ring
    _ ≤ ‖Q‖*(‖T‖*‖v‖)^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm v) 2) (norm_nonneg Q)
    _ = _ := by ring

theorem centerPartition_operator_average_tendsto
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T : FreeFormDomain →L[ℂ] E) (Qn : ℕ → E →L[ℂ] E) (Qlim : E →L[ℂ] E)
    (hop : Tendsto Qn atTop (𝓝 Qlim)) (α L : ℝ) (hL : 0 < L) (u : FreeFormDomain) :
    Tendsto (fun n => ∫ q : Spatial.EuclideanSpace3,
      ⟪T (centerPartitionFormInput α L q u),Qn n (T (centerPartitionFormInput α L q u))⟫_ℂ) atTop
      (𝓝 (∫ q : Spatial.EuclideanSpace3,
        ⟪T (centerPartitionFormInput α L q u),Qlim (T (centerPartitionFormInput α L q u))⟫_ℂ)) := by
  let F : ℕ → Spatial.EuclideanSpace3 → ℂ := fun n q =>
    ⟪T (centerPartitionFormInput α L q u),Qn n (T (centerPartitionFormInput α L q u))⟫_ℂ
  let f : Spatial.EuclideanSpace3 → ℂ := fun q =>
    ⟪T (centerPartitionFormInput α L q u),Qlim (T (centerPartitionFormInput α L q u))⟫_ℂ
  obtain ⟨B,hB,hbound⟩ := (Metric.isBounded_range_of_tendsto Qn hop).exists_pos_norm_le
  have hBn (n : ℕ) : ‖Qn n‖ ≤ B := hbound _ ⟨n,rfl⟩
  have hlim (q : Spatial.EuclideanSpace3) : Tendsto (fun n => F n q) atTop (𝓝 (f q)) := by
    let v := T (centerPartitionFormInput α L q u)
    have hc : Continuous (fun A : E →L[ℂ] E => ⟪v,A v⟫_ℂ) :=
      continuous_const.inner (𝕜 := ℂ) (ContinuousLinearMap.apply ℂ E v).continuous
    exact (hc.tendsto Qlim).comp hop
  let D : ℝ := B*‖T‖^2
  have hdom (n : ℕ) (q : Spatial.EuclideanSpace3) : ‖F n q‖ ≤ D*‖centerPartitionFormInput α L q u‖^2 := by
    let v := centerPartitionFormInput α L q u
    calc
      _ ≤ ‖T v‖*‖Qn n (T v)‖ := norm_inner_le_norm _ _
      _ ≤ ‖T v‖*(B*‖T v‖) := mul_le_mul_of_nonneg_left
        (((Qn n).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hBn n) (norm_nonneg _))) (norm_nonneg _)
      _ = B*‖T v‖^2 := by ring
      _ ≤ B*(‖T‖*‖v‖)^2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm v) 2) hB.le
      _ = _ := by dsimp only [D]; ring
  have hDi := (centerPartitionFormInput_graphNorm_average α L hL u).1.const_mul D
  exact tendsto_integral_filter_of_dominated_convergence
    (fun q => D*‖centerPartitionFormInput α L q u‖^2)
    (Eventually.of_forall (fun n => (centerPartition_operator_average_integrable T (Qn n) α L hL u).1))
    (Eventually.of_forall fun n => ae_of_all volume (hdom n)) hDi (ae_of_all volume hlim)

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace Spatial.Analysis
open Spatial.Bosons Spatial.Operators

theorem centerPartition_weighted_singular_average_limit
    (m : ∀ n, Coordinates (n+1) → ℂ) (hm : ∀ n, Measurable (m n))
    (r : ℝ) (hr : 0 ≤ r) (hb : ∀ n, ∀ᵐ K ∂sectorMeasure (n+1), ‖m n K‖ ≤ r)
    (hp : ∀ n (τ : Equiv.Perm (Fin n)) K,
      m n (coordinatePermutation (n+1) (extendSpectator n τ) K)=m n K)
    (α : ℝ) (hα : 1 ≤ α) (c L : ℝ) (hL : 0 < L) (u : FreeFormDomain) :
    let T := alphaFullFormGraphMap α (by linarith)
    Integrable (fun q : Spatial.EuclideanSpace3 =>
      weightedFullAlphaSingularAnnihilationForm m hm hr hb hp α hα c
        (T (centerPartitionFormInput α L q u)) (T (centerPartitionFormInput α L q u))) volume ∧
    Tendsto (fun n => ∫ q : Spatial.EuclideanSpace3,
      weightedFullAlphaAnnihilationForm m hm hr hb hp α hα
        (physicalInverseNormCutoffSmearing c (positiveNatCutoff n).val (positiveNatCutoff n).property)
        (T (centerPartitionFormInput α L q u)) (T (centerPartitionFormInput α L q u))) atTop
      (𝓝 (∫ q : Spatial.EuclideanSpace3,
        weightedFullAlphaSingularAnnihilationForm m hm hr hb hp α hα c
          (T (centerPartitionFormInput α L q u)) (T (centerPartitionFormInput α L q u)))) := by
  let T := alphaFullFormGraphMap α (by linarith)
  let Qn : ℕ → AlphaFullFormDomain α →L[ℂ] AlphaFullFormDomain α := fun n =>
    weightedFullAlphaCutoffOperator m hm hr hb hp α hα c (positiveNatCutoff n)
  let Qlim : AlphaFullFormDomain α →L[ℂ] AlphaFullFormDomain α :=
    weightedFullAlphaSingularAnnihilationOperator m hm hr hb hp α hα c
  have hop : Tendsto Qn atTop (𝓝 Qlim) :=
    weightedFullAlphaSingularAnnihilationOperator_nat_tendsto m hm hr hb hp α hα c
  have hi := centerPartition_operator_average_integrable (E := AlphaFullFormDomain α) T Qlim α L hL u
  have ht := centerPartition_operator_average_tendsto (E := AlphaFullFormDomain α) T Qn Qlim hop α L hL u
  exact ⟨hi,ht⟩

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace Spatial.Analysis
open Spatial.Bosons Spatial.Operators

theorem centerPartition_singular_annihilation_average (α : ℝ) (hα : 1 ≤ α) (δ L : ℝ) (hL : 0 < L)
    (hδ : δ ≤ collectiveCenterWorkingRadius/4) (hsmall : α⁻¹^2 < collectiveCenterWorkingRadius/4)
    (N : ℕ) (c : ℝ) (u : FreeFormDomain)
    (hu : JointConfigurationSupported u.val
      {x | empiricalOrbitDistance α (fieldDensityMeasure StrongCoupling.Pekar.centeredField) x < δ})
    (hcut : amplify (volume : Measure Spatial.EuclideanSpace3) (cutoff Sector N) u.val=u.val) :
    let T := alphaFullFormGraphMap α (by linarith)
    let S₀ := weightedFullAlphaSingularAnnihilationForm unitConfigurationWeight unitConfigurationWeight_measurable
      (by norm_num : (0:ℝ) ≤ 1) unitConfigurationWeight_bound unitConfigurationWeight_permutation α hα c
    let SR := weightedFullAlphaSingularAnnihilationForm (centerPartitionFieldWeight α δ L)
      (centerPartitionFieldWeight_measurable α δ L hL) (centerPartitionFieldWeight_magnitude_nonneg α L)
      (centerPartitionFieldWeight_bound α δ L hL hδ hsmall) (centerPartitionFieldWeight_permutation α δ L) α hα c
    Integrable (fun q : Spatial.EuclideanSpace3 =>
      S₀ (T (centerPartitionFormInput α L q u)) (T (centerPartitionFormInput α L q u))) volume ∧
      (∫ q : Spatial.EuclideanSpace3,
        S₀ (T (centerPartitionFormInput α L q u)) (T (centerPartitionFormInput α L q u)))=
        S₀ (T u) (T u)-SR (T u) (T u) := by
  let T := alphaFullFormGraphMap α (by linarith)
  have hAvg := centerPartition_weighted_singular_average_limit unitConfigurationWeight unitConfigurationWeight_measurable
    1 (by norm_num) unitConfigurationWeight_bound unitConfigurationWeight_permutation α hα c L hL u
  have hFinite (n : ℕ) := (centerPartition_alpha_annihilation_average α hα δ L hL hδ hsmall N
    (physicalInverseNormCutoffSmearing c (positiveNatCutoff n).val (positiveNatCutoff n).property) u hu hcut).2
  have hBase := weightedFullAlphaAnnihilationForm_diagonal_nat_tendsto unitConfigurationWeight unitConfigurationWeight_measurable
    1 (by norm_num) unitConfigurationWeight_bound unitConfigurationWeight_permutation α hα c (T u)
  have hR := weightedFullAlphaAnnihilationForm_diagonal_nat_tendsto (centerPartitionFieldWeight α δ L)
    (centerPartitionFieldWeight_measurable α δ L hL) (centerPartitionWeightConstant*L⁻¹^2*α⁻¹^4)
    (centerPartitionFieldWeight_magnitude_nonneg α L)
    (centerPartitionFieldWeight_bound α δ L hL hδ hsmall) (centerPartitionFieldWeight_permutation α δ L) α hα c (T u)
  exact ⟨hAvg.1,tendsto_nhds_unique (hAvg.2.congr' (Eventually.of_forall hFinite)) (hBase.sub hR)⟩

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory Filter
namespace Spatial.Analysis
open Spatial.Bosons Spatial.Operators SpatialInteraction.GrossTransform

/-- Exact original physical form average, after uniform ultraviolet removal.
The correction has the positive sign from the negative physical interaction. -/
theorem centerPartition_physicalForm_average (α : ℝ) (hα : 1 ≤ α) (δ L : ℝ) (hL : 0 < L)
    (hδ : δ ≤ collectiveCenterWorkingRadius/4) (hsmall : α⁻¹^2 < collectiveCenterWorkingRadius/4)
    (N : ℕ) (u : FreeFormDomain)
    (hu : JointConfigurationSupported u.val
      {x | empiricalOrbitDistance α (fieldDensityMeasure StrongCoupling.Pekar.centeredField) x < δ})
    (hcut : amplify (volume : Measure Spatial.EuclideanSpace3) (cutoff Sector N) u.val=u.val) :
    let T := alphaFullFormGraphMap α (by linarith)
    let SR := weightedFullAlphaSingularAnnihilationForm (centerPartitionFieldWeight α δ L)
      (centerPartitionFieldWeight_measurable α δ L hL) (centerPartitionFieldWeight_magnitude_nonneg α L)
      (centerPartitionFieldWeight_bound α δ L hL hδ hsmall) (centerPartitionFieldWeight_permutation α δ L)
      α hα (dilationAmplitude (2*Real.pi))
    Integrable (fun q : Spatial.EuclideanSpace3 =>
      (fullSpacePhysicalForm α hα (show freeFormOperator.domain from centerPartitionFormInput α L q u)
        (show freeFormOperator.domain from centerPartitionFormInput α L q u)).re) volume ∧
    (∫ q : Spatial.EuclideanSpace3,
      (fullSpacePhysicalForm α hα (show freeFormOperator.domain from centerPartitionFormInput α L q u)
        (show freeFormOperator.domain from centerPartitionFormInput α L q u)).re) =
      (fullSpacePhysicalForm α hα (show freeFormOperator.domain from u)
        (show freeFormOperator.domain from u)).re + 2*(SR (T u) (T u)).re := by
  let T := alphaFullFormGraphMap α (by linarith)
  let K := graphAction (alphaFullFormOperator α) (alphaFullFormOperator_closed α)
  let U := fun q : Spatial.EuclideanSpace3 => centerPartitionFormInput α L q u
  let s : FreeFormDomain → ℂ := fun v => weightedFullAlphaSingularAnnihilationForm
    unitConfigurationWeight unitConfigurationWeight_measurable (by norm_num : (0:ℝ) ≤ 1)
    unitConfigurationWeight_bound unitConfigurationWeight_permutation α hα
    (dilationAmplitude (2*Real.pi)) (T v) (T v)
  have hp (v : FreeFormDomain) :
      (fullSpacePhysicalForm α hα (show freeFormOperator.domain from v)
        (show freeFormOperator.domain from v)).re = ‖K (T v)‖^2-2*(s v).re :=
    weightedFullAlphaHamiltonianForm_negative_coupling unitConfigurationWeight
      unitConfigurationWeight_measurable (by norm_num : (0:ℝ) ≤ 1)
      unitConfigurationWeight_bound unitConfigurationWeight_permutation α hα
      (dilationAmplitude (2*Real.pi)) (T v)
  have hk := centerPartition_freeAction_average α hα L hL u
  have hs := centerPartition_singular_annihilation_average α hα δ L hL hδ hsmall N
    (dilationAmplitude (2*Real.pi)) u hu hcut
  have hsr : Integrable (fun q : Spatial.EuclideanSpace3 => (s (U q)).re) volume := hs.1.re
  let R := weightedFullAlphaSingularAnnihilationForm (centerPartitionFieldWeight α δ L)
    (centerPartitionFieldWeight_measurable α δ L hL) (centerPartitionFieldWeight_magnitude_nonneg α L)
    (centerPartitionFieldWeight_bound α δ L hL hδ hsmall) (centerPartitionFieldWeight_permutation α δ L)
    α hα (dilationAmplitude (2*Real.pi))
  have hse : (∫ q : Spatial.EuclideanSpace3, (s (U q)).re) =
      (s u).re-(R (T u) (T u)).re := by
    exact (integral_re hs.1).trans ((congrArg Complex.re hs.2).trans (Complex.sub_re _ _))
  constructor
  · exact (hk.1.sub (hsr.const_mul 2)).congr (Eventually.of_forall fun q => (hp (U q)).symm)
  · calc
      _ = ∫ q : Spatial.EuclideanSpace3, ‖K (T (U q))‖^2-2*(s (U q)).re :=
        integral_congr_ae (Eventually.of_forall fun q => hp (U q))
      _ = _ := by
        have he : (∫ q : Spatial.EuclideanSpace3, ‖K (T (U q))‖^2-2*(s (U q)).re) =
            ‖K (T u)‖^2-2*((s u).re-(R (T u) (T u)).re) :=
          (integral_sub hk.1 (hsr.const_mul 2)).trans
            ((congrArg₂ (fun x y : ℝ => x-y) rfl (integral_const_mul 2 _)).trans
            (congrArg₂ (fun x y : ℝ => x-2*y) hk.2 hse))
        exact he.trans (by linarith only [hp u])

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons Spatial.Operators

/-- Selection from an actual graph-valued resolution of the identity.
The selected component is nonzero before normalization. -/
theorem physicalForm_exists_normalized_component (α : ℝ) (hα : 1 ≤ α)
    (V : Spatial.EuclideanSpace3 → FreeFormDomain)
    (hm : Integrable (fun q => ‖(V q).val‖^2) volume)
    (hmass : (∫ q, ‖(V q).val‖^2)=1)
    (hE : Integrable (fun q => (fullSpacePhysicalForm α hα
      (show freeFormOperator.domain from V q) (show freeFormOperator.domain from V q)).re) volume)
    (η : ℝ) (hη : 0 < η) :
    ∃ q : Spatial.EuclideanSpace3, (V q).val ≠ 0 ∧
      ‖((((‖(V q).val‖⁻¹:ℝ):ℂ) • V q)).val‖=1 ∧
      (fullSpacePhysicalForm α hα
        (show freeFormOperator.domain from (((‖(V q).val‖⁻¹:ℝ):ℂ) • V q))
        (show freeFormOperator.domain from (((‖(V q).val‖⁻¹:ℝ):ℂ) • V q))).re ≤
      (∫ r, (fullSpacePhysicalForm α hα (show freeFormOperator.domain from V r)
        (show freeFormOperator.domain from V r)).re)+η := by
  let E : Spatial.EuclideanSpace3 → ℝ := fun q => (fullSpacePhysicalForm α hα
    (show freeFormOperator.domain from V q) (show freeFormOperator.domain from V q)).re
  let A := ∫ q, E q
  have hi := hE.sub (hm.const_mul (A+η))
  have hav : (∫ q, E q-(A+η)*‖(V q).val‖^2) = -η := by
    calc
      _ = A-(A+η)*(∫ q, ‖(V q).val‖^2) :=
        (integral_sub hE (hm.const_mul (A+η))).trans
          (congrArg (fun x : ℝ => A-x) (integral_const_mul _ _))
      _ = -η := by rw [hmass]; ring
  have hx : ∃ q, E q-(A+η)*‖(V q).val‖^2 < 0 := by
    by_contra! hn
    have hz := integral_nonneg (μ := (volume : Measure Spatial.EuclideanSpace3)) hn
    rw [hav] at hz
    linarith
  obtain ⟨q,hq⟩ := hx
  have hq0 : (V q).val ≠ 0 := by
    intro hz
    have hv : V q=0 := Subtype.ext hz
    have he : E q=0 := by
      change (fullSpacePhysicalForm α hα (show freeFormOperator.domain from V q)
        (show freeFormOperator.domain from V q)).re=0
      rw [hv]
      simpa only [Complex.ofReal_zero,zero_smul,zero_pow (by norm_num : (2:ℕ) ≠ 0),zero_mul] using
        fullSpacePhysicalForm_real_smul α hα 0 (V q)
    rw [he,hz,norm_zero,zero_pow (by norm_num : (2:ℕ) ≠ 0),mul_zero,sub_zero] at hq
    exact (lt_irrefl 0 hq)
  refine ⟨q,hq0,freeFormDomain_normalized_val_norm (V q) hq0,?_⟩
  have he := fullSpacePhysicalForm_normalization α hα (V q) hq0
  have hp : 0 < ‖(V q).val‖^2 := sq_pos_of_pos (norm_pos_iff.mpr hq0)
  change E q = _ at he
  have hlt : E q < ‖(V q).val‖^2*(A+η) := by nlinarith only [hq]
  rw [he] at hlt
  exact (lt_of_mul_lt_mul_left hlt hp.le).le

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons Spatial.Operators SpatialInteraction.GrossTransform

/-- Source error estimate with its physical shifted-number and momentum factors.
The constant precedes coupling, scale, cutoff and state. -/
theorem exists_centerPartition_physicalForm_error_constant :
    ∃ C : ℝ, 0 < C ∧ ∀ (α : ℝ) (hα : 1 ≤ α) (δ L : ℝ) (hL : 0 < L),
    δ ≤ collectiveCenterWorkingRadius/4 → α⁻¹^2 < collectiveCenterWorkingRadius/4 →
    ∀ (N : ℕ) (u : FreeFormDomain),
    JointConfigurationSupported u.val
      {x | empiricalOrbitDistance α (fieldDensityMeasure StrongCoupling.Pekar.centeredField) x < δ} →
    amplify (volume : Measure Spatial.EuclideanSpace3) (cutoff Sector N) u.val=u.val →
    |(∫ q : Spatial.EuclideanSpace3,
      (fullSpacePhysicalForm α hα (show freeFormOperator.domain from centerPartitionFormInput α L q u)
        (show freeFormOperator.domain from centerPartitionFormInput α L q u)).re) -
      (fullSpacePhysicalForm α hα (show freeFormOperator.domain from u)
        (show freeFormOperator.domain from u)).re| ≤
      C*L⁻¹^2*α⁻¹^4*(α⁻¹*‖freeFormNumberMap u‖)*
        (‖freeMomentumModulus (freeFormMomentumModulusInput u)‖+‖u.val‖) := by
  let c := dilationAmplitude (2*Real.pi)
  let C := 2*weightedPhysicalFieldConstant c*centerPartitionWeightConstant
  have hc : 0 < weightedPhysicalFieldConstant c := by
    unfold weightedPhysicalFieldConstant
    positivity
  refine ⟨C,mul_pos (mul_pos (by norm_num) hc) centerPartitionWeightConstant_pos,?_⟩
  intro α hα δ L hL hδ hsmall N u hu hcut
  let T := alphaFullFormGraphMap α (by linarith)
  let S := weightedFullAlphaSingularAnnihilationForm (centerPartitionFieldWeight α δ L)
    (centerPartitionFieldWeight_measurable α δ L hL) (centerPartitionFieldWeight_magnitude_nonneg α L)
    (centerPartitionFieldWeight_bound α δ L hL hδ hsmall) (centerPartitionFieldWeight_permutation α δ L) α hα c
  have hav := (centerPartition_physicalForm_average α hα δ L hL hδ hsmall N u hu hcut).2
  have hb := centerPartition_singular_weighted_field_bound α δ L hα hL hδ hsmall c (T u)
  have hn : alphaFullNumberMap α hα (T u)=freeFormNumberMap u := by
    change freeFormNumberMap (alphaFullToFreeForm α hα (T u))=_
    rw [alphaFullToFreeForm_graphMap]
  have ha : alphaFullPhysicalInclusion α (T u)=u.val := by
    exact (alphaFullToFreeForm_ambient α hα (T u)).symm.trans
      (congrArg freeFormDomainInclusion (alphaFullToFreeForm_graphMap α hα u) |>.trans
        (freeFormDomainInclusion_apply u))
  rw [hn,ha,alphaFullToFreeForm_graphMap] at hb
  have hr : |(S (T u) (T u)).re| ≤ ‖S (T u) (T u)‖ := Complex.abs_re_le_norm _
  calc
    _ = 2*|(S (T u) (T u)).re| := by
      rw [hav,add_sub_cancel_left,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    _ ≤ 2*(weightedPhysicalFieldConstant c*(centerPartitionWeightConstant*L⁻¹^2*α⁻¹^4)*
        (α⁻¹*‖freeFormNumberMap u‖)*
        (‖freeMomentumModulus (freeFormMomentumModulusInput u)‖+‖u.val‖)) :=
      mul_le_mul_of_nonneg_left (hr.trans hb) (by norm_num)
    _ = _ := by dsimp [C]; ring

end Spatial.Analysis

end
end

section

noncomputable section
namespace Spatial.Analysis
open Spatial.Bosons SpatialInteraction.GrossTransform

/-- Uniform bound for the two exact physical factors at any fixed prepared
energy cap. No cutoff or localization hypotheses are needed here. -/
theorem fullSpacePhysical_energy_budget_mixed (D : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (α : ℝ) (hα : 1 ≤ α) (u : FreeFormDomain),
    ‖u.val‖=1 →
    (fullSpacePhysicalForm α hα (show freeFormOperator.domain from u)
      (show freeFormOperator.domain from u)).re ≤ StrongCoupling.Pekar.massEnergy 1+D →
    (α⁻¹*‖freeFormNumberMap u‖)*
      (‖freeMomentumModulus (freeFormMomentumModulusInput u)‖+‖u.val‖) ≤ B := by
  obtain ⟨K,hK,hbudget⟩ := fullSpacePhysical_energy_budget D
  refine ⟨(K+2)*(K+2),by positivity,?_⟩
  intro α hα u hu hE
  have hb := hbudget α hα u hu hE
  have hn := freeFormNumberMap_norm_sq u
  rw [hu,one_pow] at hn
  have hi : 0 ≤ α⁻¹ := inv_nonneg.mpr (by linarith)
  have hi1 : α⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hα
  have hi2 : α⁻¹^2 ≤ 1 := by nlinarith
  let p := ‖freeMomentumModulus (freeFormMomentumModulusInput u)‖
  let r := α⁻¹*‖freeFormNumberMap u‖
  have hp : 0 ≤ p := norm_nonneg _
  have hr : 0 ≤ r := mul_nonneg hi (norm_nonneg _)
  change p^2+α⁻¹^2*‖physicalNumberPower (1/2) (uniformRootInput u)‖^2 ≤ K at hb
  have hr2 : r^2 ≤ K+1 := by
    have he := congrArg (fun x : ℝ => α⁻¹^2*x) hn
    dsimp only [r]
    nlinarith [sq_nonneg p]
  have hp2 : p^2 ≤ K := by
    have hn0 := mul_nonneg (sq_nonneg α⁻¹) (sq_nonneg ‖physicalNumberPower (1/2) (uniformRootInput u)‖)
    nlinarith only [hb,hn0]
  have hpB : p+1 ≤ K+2 := by nlinarith [sq_nonneg (p-1)]
  have hrB : r ≤ K+2 := by nlinarith [sq_nonneg (r-1)]
  rw [hu]
  exact mul_le_mul hrB hpB (by positivity) (by positivity)

end Spatial.Analysis

end
end

section

noncomputable section
namespace Spatial.Analysis
open Spatial.Bosons

theorem centerPartition_physicalForm_continuous (α : ℝ) (hα : 1 ≤ α) (L : ℝ) (u : FreeFormDomain) :
    Continuous (fun q : Spatial.EuclideanSpace3 =>
      fullSpacePhysicalForm α hα (show freeFormOperator.domain from centerPartitionFormInput α L q u)
        (show freeFormOperator.domain from centerPartitionFormInput α L q u)) := by
  let T := alphaFullFormGraphMap α (by linarith)
  have hc := T.continuous.comp (centerPartitionFormInput_graph_continuous α L u)
  have hQ := (weightedFullAlphaHamiltonianForm_continuous unitConfigurationWeight unitConfigurationWeight_measurable
    (by norm_num : (0:ℝ) ≤ 1) unitConfigurationWeight_bound unitConfigurationWeight_permutation
    α hα (-dilationAmplitude (2*Real.pi))).comp (hc.prodMk hc)
  exact hQ

end Spatial.Analysis

end
end
