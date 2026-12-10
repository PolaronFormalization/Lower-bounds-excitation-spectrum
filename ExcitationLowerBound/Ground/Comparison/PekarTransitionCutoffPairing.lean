import ExcitationLowerBound.Ground.Comparison.BoundedMultiplierLimits
import ExcitationLowerBound.Ground.Comparison.PhysicalConstantFieldProducts
import ExcitationLowerBound.Ground.Preparation.PekarBandApproximation
import StrongCoupling.Analysis.Riesz.Approximation
import StrongCoupling.Analysis.Riesz.Duality
import StrongCoupling.Analysis.Sobolev.Convolution
import StrongCoupling.Analysis.Sobolev.Test
import StrongCoupling.Analysis.Sobolev.WeakGraph
import StrongCoupling.Classical.Hessian.Operator.Definition
import StrongCoupling.Classical.Minimizers.Centered
import StrongCoupling.Spatial.Analysis.SmoothTestDensity
import StrongCoupling.Spatial.Basic

/-!
# Pekar Transition Cutoff Pairing
-/

section

noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace
namespace Spatial.Analysis

/-- The original radial ultraviolet ball, including its boundary. -/
def radialCutoffSymbol (Λ : ℝ) (k : Spatial.EuclideanSpace3) : ℂ :=
  if ‖k‖ ≤ Λ then 1 else 0

lemma radialCutoffSymbol_measurable (Λ : ℝ) : Measurable (radialCutoffSymbol Λ) :=
  Measurable.ite (measurableSet_le measurable_norm measurable_const) measurable_const measurable_const

lemma radialCutoffSymbol_norm_le (Λ : ℝ) (k : Spatial.EuclideanSpace3) :
    ‖radialCutoffSymbol Λ k‖ ≤ 1 := by
  unfold radialCutoffSymbol
  split_ifs <;> norm_num

/-- Literal Fourier-ball multiplier on the original one-phonon space. -/
def radialMomentumCutoff (Λ : ℝ) : Spatial.OnePhonon →L[ℂ] Spatial.OnePhonon :=
  boundedMultiplier (radialCutoffSymbol Λ) (radialCutoffSymbol_measurable Λ)
    (Filter.Eventually.of_forall (radialCutoffSymbol_norm_le Λ))

lemma radialMomentumCutoff_ae (Λ : ℝ) (f : Spatial.OnePhonon) :
    (fun k => radialCutoffSymbol Λ k • f k) =ᵐ[volume] radialMomentumCutoff Λ f :=
  boundedMultiplier_ae _ _ _ f

lemma radialMomentumCutoff_inner (Λ : ℝ) (f g : Spatial.OnePhonon) :
    inner ℂ (radialMomentumCutoff Λ f) g=inner ℂ f (radialMomentumCutoff Λ g) := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [radialMomentumCutoff_ae Λ f,radialMomentumCutoff_ae Λ g] with k hf hg
  rw [←hf,←hg,inner_smul_left,inner_smul_right]
  unfold radialCutoffSymbol
  split_ifs <;> simp

lemma radialMomentumCutoff_tendsto (f : Spatial.OnePhonon) :
    Tendsto (fun Λ : ℝ => radialMomentumCutoff Λ f) atTop (𝓝 f) := by
  have h := boundedMultiplier_tendsto (μ := (volume : Measure Spatial.EuclideanSpace3))
    (l := atTop) radialCutoffSymbol (fun _ => (1:ℂ)) radialCutoffSymbol_measurable measurable_const
    (fun Λ => Filter.Eventually.of_forall (radialCutoffSymbol_norm_le Λ))
    (Filter.Eventually.of_forall (fun _ => (by norm_num : ‖(1:ℂ)‖ ≤ 1)))
    (Filter.Eventually.of_forall (fun k => by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop ‖k‖] with Λ hΛ
      simp [radialCutoffSymbol,hΛ])) f
  have hid : boundedMultiplier (fun _ : Spatial.EuclideanSpace3 => (1:ℂ)) measurable_const
      (Filter.Eventually.of_forall (fun _ => (by norm_num : ‖(1:ℂ)‖ ≤ 1))) f=f := by
    apply Lp.ext
    filter_upwards [boundedMultiplier_ae (fun _ : Spatial.EuclideanSpace3 => (1:ℂ)) measurable_const
      (Filter.Eventually.of_forall (fun _ => (by norm_num : ‖(1:ℂ)‖ ≤ 1))) f] with k hk
    simpa only [one_smul] using hk.symm
  rw [hid] at h
  exact h

/-- The same physical one-phonon cutoff, transported by the pinned Fourier unitary. -/
def radialFourierCutoff (Λ : ℝ) : Spatial.OnePhonon →L[ℂ] Spatial.OnePhonon :=
  (physicalFourierUnitary (H := ℂ)).symm.toLinearIsometry.toContinuousLinearMap.comp
    ((radialMomentumCutoff Λ).comp (physicalFourierUnitary (H := ℂ)).toLinearIsometry.toContinuousLinearMap)

lemma radialFourierCutoff_tendsto (f : Spatial.OnePhonon) :
    Tendsto (fun Λ : ℝ => radialFourierCutoff Λ f) atTop (𝓝 f) := by
  have h := (physicalFourierUnitary (H := ℂ)).symm.continuous.continuousAt.tendsto.comp
    (radialMomentumCutoff_tendsto (physicalFourierUnitary f))
  change Tendsto (fun Λ => (physicalFourierUnitary (H := ℂ)).symm
    (radialMomentumCutoff Λ (physicalFourierUnitary f))) atTop
    (𝓝 ((physicalFourierUnitary (H := ℂ)).symm (physicalFourierUnitary f))) at h
  rw [LinearIsometryEquiv.symm_apply_apply] at h
  exact h

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace ENNReal NNReal
namespace Spatial.Analysis
local notation "cv" => dilationAmplitude (2*Real.pi)
private lemma sixFifths_coe : ((6/5:ℝ≥0):ℝ≥0∞) = (6/5:ℝ≥0∞) := by
  rw [ENNReal.coe_div (by norm_num : (5:ℝ≥0) ≠ 0)]
  norm_num
private local instance : Fact (1 ≤ (6/5:ℝ≥0∞)) := ⟨by
  rw [← sixFifths_coe]
  exact_mod_cast (show (1:ℝ≥0) ≤ 6/5 by
    exact_mod_cast (show (1:ℝ) ≤ 6/5 by norm_num))⟩

private theorem complexCutoffPacketDensity_integrable (Λ : ℝ) (hΛ : 0 < Λ) (χ : Spatial.OnePhonon)
    (u : Lp ℂ 1 (volume : Measure Spatial.EuclideanSpace3)) :
    Integrable (fun x : Spatial.EuclideanSpace3 => u x*cutoffPacketPotential Λ hΛ χ x) :=
  (memLp_one_iff_integrable.mp (Lp.memLp u)).mul_bdd
    (cutoffPacketPotential_continuous Λ hΛ χ).aestronglyMeasurable
    (Eventually.of_forall (cutoffPacketPotential_norm_le Λ hΛ χ))

/-- Only the concrete bounded packet-density functional needed for the
simultaneous L1/L^(6/5) approximation step. -/
private def complexCutoffPacketDensityFunctional (Λ : ℝ) (hΛ : 0 < Λ) (χ : Spatial.OnePhonon) :
    Lp ℂ 1 (volume : Measure Spatial.EuclideanSpace3) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun u => ∫ x : Spatial.EuclideanSpace3, u x*cutoffPacketPotential Λ hΛ χ x
      map_add' := fun u v => by
        rw [← integral_add (complexCutoffPacketDensity_integrable Λ hΛ χ u) (complexCutoffPacketDensity_integrable Λ hΛ χ v)]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_add u v] with x hx
        rw [hx]
        simp only [Pi.add_apply]
        ring
      map_smul' := fun c u => by
        change (∫ x : Spatial.EuclideanSpace3, (c • u) x*cutoffPacketPotential Λ hΛ χ x) =
          c*(∫ x : Spatial.EuclideanSpace3, u x*cutoffPacketPotential Λ hΛ χ x)
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_smul c u] with x hx
        simp only [Pi.smul_apply,smul_eq_mul] at hx
        rw [hx]
        ring }
    (|cv| * ‖SpatialInteraction.Model.cutoffL2 1 Λ (by norm_num) hΛ‖*‖χ‖)
    (fun u => by
      change ‖∫ x : Spatial.EuclideanSpace3, u x*cutoffPacketPotential Λ hΛ χ x‖ ≤ _
      calc
        _ ≤ ∫ x : Spatial.EuclideanSpace3,
            (|cv| * ‖SpatialInteraction.Model.cutoffL2 1 Λ (by norm_num) hΛ‖*‖χ‖)*‖u x‖ := by
          apply norm_integral_le_of_norm_le ((memLp_one_iff_integrable.mp (Lp.memLp u)).norm.const_mul _)
          exact Eventually.of_forall (fun x => by
            rw [norm_mul]
            exact (mul_le_mul_of_nonneg_left (cutoffPacketPotential_norm_le Λ hΛ χ x) (norm_nonneg _)).trans_eq (mul_comm _ _))
        _ = _ := by rw [integral_const_mul,← L1.norm_eq_integral_norm u])

/-- The original compact-test packet identity extends to every complex
transition density in both L1 and L^(6/5), with the actual conjugation. -/
theorem rieszComplexDensity_inner_eq_cutoffPacketPotential
    (ρ : Spatial.EuclideanSpace3 → ℂ) (h1 : MemLp ρ 1 volume) (h6 : MemLp ρ (6/5) volume)
    (Λ : ℝ) (hΛ : 0 < Λ) (χ : Spatial.OnePhonon)
    (hχ : ∀ᵐ k ∂(volume : Measure Spatial.EuclideanSpace3),
      ((‖k‖⁻¹:ℝ):ℂ)*χ k=(SpatialInteraction.Model.cutoff 1 Λ k:ℂ)*χ k) :
    inner ℂ (StrongCoupling.Analysis.Riesz.dualSobolevOperator (h6.toLp ρ)) ((physicalFourierUnitary (H := ℂ)).symm χ)=
      ∫ x, star (ρ x)*cutoffPacketPotential Λ hΛ χ x := by
  let p : Bool → ℝ≥0∞ := fun b => if b then 6/5 else 1
  let (b : Bool) : Fact (1 ≤ p b) := by cases b <;> dsimp [p] <;> infer_instance
  have hp : ∀ b, p b ≠ ⊤ := by
    intro b
    cases b
    · norm_num [p]
    · change (6/5:ℝ≥0∞) ≠ ⊤
      rw [←sixFifths_coe]
      exact ENNReal.coe_ne_top
  have hu : ∀ b, MemLp ρ (p b) volume := by intro b; cases b; exact h1; exact h6
  obtain ⟨f,hf⟩ := StrongCoupling.Analysis.Riesz.exists_simultaneous_compactSchwartzTest_approximation p hp ρ hu
  let C : Lp ℂ 1 (volume : Measure Spatial.EuclideanSpace3) →L[ℝ]
      Lp ℂ 1 (volume : Measure Spatial.EuclideanSpace3) :=
    Complex.conjCLE.toContinuousLinearMap.compLpL 1 volume
  let B := complexCutoffPacketDensityFunctional Λ hΛ χ
  have hlc : Continuous (fun g : Lp ℂ (6/5) (volume : Measure Spatial.EuclideanSpace3) =>
      inner ℂ (StrongCoupling.Analysis.Riesz.dualSobolevOperator g) ((physicalFourierUnitary (H := ℂ)).symm χ)) :=
    Continuous.inner (𝕜 := ℂ) StrongCoupling.Analysis.Riesz.dualSobolevOperator.continuous continuous_const
  have hl := (hlc.tendsto (h6.toLp ρ)).comp (hf true)
  have hr := (B.continuous.tendsto (C (h1.toLp ρ))).comp
    ((C.continuous.tendsto (h1.toLp ρ)).comp (hf false))
  have he (n : ℕ) :
      inner ℂ (StrongCoupling.Analysis.Riesz.dualSobolevOperator (StrongCoupling.Analysis.Sobolev.Test.toLp (6/5) (f n)))
        ((physicalFourierUnitary (H := ℂ)).symm χ)=B (C (StrongCoupling.Analysis.Sobolev.Test.toLp 1 (f n))) := by
    rw [rieszDualTest_inner_eq_packet (f n) Λ hΛ χ hχ]
    change _=∫ x, C (StrongCoupling.Analysis.Sobolev.Test.toLp 1 (f n)) x*cutoffPacketPotential Λ hΛ χ x
    apply integral_congr_ae
    filter_upwards [Complex.conjCLE.toContinuousLinearMap.coeFn_compLpL
      (StrongCoupling.Analysis.Sobolev.Test.toLp 1 (f n)),StrongCoupling.Analysis.Sobolev.Test.toLp_ae 1 (f n)] with x hc hx
    change C (StrongCoupling.Analysis.Sobolev.Test.toLp 1 (f n)) x=star ((StrongCoupling.Analysis.Sobolev.Test.toLp 1 (f n)) x) at hc
    rw [hc,hx]
    rfl
  have hv := tendsto_nhds_unique (hl.congr (fun n => he n)) hr
  refine hv.trans ?_
  change (∫ x, C (h1.toLp ρ) x*cutoffPacketPotential Λ hΛ χ x)=_
  apply integral_congr_ae
  filter_upwards [Complex.conjCLE.toContinuousLinearMap.coeFn_compLpL (h1.toLp ρ),h1.coeFn_toLp] with x hc hx
  change C (h1.toLp ρ) x=star (h1.toLp ρ x) at hc
  rw [hc,hx]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace Spatial.Analysis

lemma radialMomentumCutoff_pairing_condition (Λ : ℝ) (f : Spatial.OnePhonon) :
    ∀ᵐ k ∂(volume : Measure Spatial.EuclideanSpace3),
      ((‖k‖⁻¹:ℝ):ℂ)*radialMomentumCutoff Λ f k=
        (SpatialInteraction.Model.cutoff 1 Λ k:ℂ)*radialMomentumCutoff Λ f k := by
  filter_upwards [radialMomentumCutoff_ae Λ f] with k hk
  rw [←hk]
  unfold radialCutoffSymbol SpatialInteraction.Model.cutoff SpatialInteraction.Model.v
  split_ifs <;> simp [div_eq_mul_inv]

lemma radialMomentumCutoff_packet (Λ : ℝ) (hΛ : 0 < Λ) (x : Spatial.EuclideanSpace3) :
    radialMomentumCutoff Λ (momentumCubeCutoffPacket Λ hΛ x)=momentumCubeCutoffPacket Λ hΛ x := by
  apply Lp.ext
  filter_upwards [radialMomentumCutoff_ae Λ (momentumCubeCutoffPacket Λ hΛ x),
    momentumCubeCutoffPacket_ae Λ hΛ x] with k hm hp
  rw [←hm,hp]
  unfold radialCutoffSymbol SpatialInteraction.Model.cutoff
  split_ifs <;> simp

lemma cutoffPacketPotential_radialCutoff (Λ : ℝ) (hΛ : 0 < Λ)
    (f : Spatial.OnePhonon) (x : Spatial.EuclideanSpace3) :
    cutoffPacketPotential Λ hΛ (radialMomentumCutoff Λ f) x=cutoffPacketPotential Λ hΛ f x := by
  unfold cutoffPacketPotential
  rw [←radialMomentumCutoff_inner,radialMomentumCutoff_packet]

lemma radialFourierCutoff_inner (Λ : ℝ) (f g : Spatial.OnePhonon) :
    inner ℂ (radialFourierCutoff Λ f) g=inner ℂ f (radialFourierCutoff Λ g) := by
  rw [←(physicalFourierUnitary (H := ℂ)).inner_map_map]
  change inner ℂ (physicalFourierUnitary ((physicalFourierUnitary (H := ℂ)).symm
    (radialMomentumCutoff Λ (physicalFourierUnitary f)))) (physicalFourierUnitary g)=_
  rw [LinearIsometryEquiv.apply_symm_apply,radialMomentumCutoff_inner]
  rw [←(physicalFourierUnitary (H := ℂ)).inner_map_map f (radialFourierCutoff Λ g)]
  change _=inner ℂ (physicalFourierUnitary f)
    (physicalFourierUnitary ((physicalFourierUnitary (H := ℂ)).symm
      (radialMomentumCutoff Λ (physicalFourierUnitary g))))
  rw [LinearIsometryEquiv.apply_symm_apply]

/-- The exact physical UV smearing is the Fourier cutoff of the original
Riesz field, for arbitrary complex L1/L^(6/5) transition density. -/
theorem radialCutoffRieszDensity_pairing
    (ρ : Spatial.EuclideanSpace3 → ℂ) (h1 : MemLp ρ 1 volume) (h6 : MemLp ρ (6/5) volume)
    (Λ : ℝ) (hΛ : 0 < Λ) (η : Spatial.OnePhonon) :
    inner ℂ (radialFourierCutoff Λ (StrongCoupling.Analysis.Riesz.dualSobolevOperator (h6.toLp ρ))) η=
      ∫ x, star (ρ x)*inner ℂ
        (StrongCoupling.Analysis.Sobolev.lpTranslation 2 x (Spatial.Bosons.physicalInverseNormCutoffSmearing
          (dilationAmplitude (2*Real.pi)) Λ hΛ)) η := by
  rw [radialFourierCutoff_inner]
  have h := rieszComplexDensity_inner_eq_cutoffPacketPotential ρ h1 h6 Λ hΛ
    (radialMomentumCutoff Λ (physicalFourierUnitary η))
    (radialMomentumCutoff_pairing_condition Λ (physicalFourierUnitary η))
  refine h.trans ?_
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x => by
    dsimp only
    rw [cutoffPacketPotential_radialCutoff,pekarCutoffSmearing_inner])

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace Spatial.Analysis

/-- Absolutely integrable original field-valued UV smearing. -/
lemma integrable_cutoffRieszSmearing
    (ρ : Spatial.EuclideanSpace3 → ℂ) (h1 : MemLp ρ 1 volume)
    (Λ : ℝ) (hΛ : 0 < Λ) :
    Integrable (fun x => ρ x • StrongCoupling.Analysis.Sobolev.lpTranslation 2 x
      (Spatial.Bosons.physicalInverseNormCutoffSmearing (dilationAmplitude (2*Real.pi)) Λ hΛ)) volume := by
  have h := StrongCoupling.Analysis.Sobolev.integrable_translationConvolution 2 (by norm_num) (h1.toLp ρ)
    (Spatial.Bosons.physicalInverseNormCutoffSmearing (dilationAmplitude (2*Real.pi)) Λ hΛ)
  apply h.congr
  filter_upwards [h1.coeFn_toLp] with x hx
  rw [hx]

/-- The vector-valued finite radial UV integral equals the Fourier cutoff
of the same original Riesz smearing. -/
theorem cutoffRieszSmearing_eq_radialFourierCutoff
    (ρ : Spatial.EuclideanSpace3 → ℂ) (h1 : MemLp ρ 1 volume) (h6 : MemLp ρ (6/5) volume)
    (Λ : ℝ) (hΛ : 0 < Λ) :
    (∫ x, ρ x • StrongCoupling.Analysis.Sobolev.lpTranslation 2 x
      (Spatial.Bosons.physicalInverseNormCutoffSmearing (dilationAmplitude (2*Real.pi)) Λ hΛ))=
      radialFourierCutoff Λ (StrongCoupling.Analysis.Riesz.dualSobolevOperator (h6.toLp ρ)) := by
  apply ext_inner_left ℂ
  intro η
  rw [←integral_inner (integrable_cutoffRieszSmearing ρ h1 Λ hΛ) η]
  have h := congrArg (fun z : ℂ => star z) (radialCutoffRieszDensity_pairing ρ h1 h6 Λ hΛ η)
  simp only [←starRingEnd_apply] at h
  rw [inner_conj_symm,←integral_conj] at h
  rw [h]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x => by
    dsimp only
    rw [inner_smul_right,map_mul,starRingEnd_self_apply,inner_conj_symm])

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Bosons
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Fubini for the original annihilator, on the whole original number graph.
The parameter map is conjugate-linear; Bochner integration is real-linear. -/
theorem ordinaryAnnihilationHalfMap_integral (u : PhononNumberFormGraph)
    (f : X → OneBoson) (hf : Integrable f μ) :
    ordinaryAnnihilationHalfMap (∫ x, f x ∂μ) u=
      ∫ x, ordinaryAnnihilationHalfMap (f x) u ∂μ := by
  exact (ContinuousLinearMap.integral_comp_commSL (by simp)
    (ordinaryAnnihilationParameterMap u) hf).symm

/-- Fubini for the same original creation map. -/
theorem ordinaryCreationHalfMap_integral (u : PhononNumberFormGraph)
    (f : X → OneBoson) (hf : Integrable f μ) :
    ordinaryCreationHalfMap (∫ x, f x ∂μ) u=
      ∫ x, ordinaryCreationHalfMap (f x) u ∂μ :=
  ((ordinaryCreationParameterMap u).integral_comp_comm hf).symm

end Spatial.Bosons

end
end

section

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons

/-- Native finite-UV annihilation Fubini on the original number graph.
The complex density is conjugated because annihilation is anti-linear. -/
theorem cutoffAnnihilationSmearing_pairing
    (ρ : Spatial.EuclideanSpace3 → ℂ) (h1 : MemLp ρ 1 volume) (h6 : MemLp ρ (6/5) volume)
    (Λ : ℝ) (hΛ : 0 < Λ) (v : BosonicFockSpace) (u : PhononNumberFormGraph) :
    inner ℂ v (ordinaryAnnihilationHalfMap
      (radialFourierCutoff Λ (StrongCoupling.Analysis.Riesz.dualSobolevOperator (h6.toLp ρ))) u)=
      ∫ x, star (ρ x)*inner ℂ v (ordinaryAnnihilationHalfMap
        (StrongCoupling.Analysis.Sobolev.lpTranslation 2 x (physicalInverseNormCutoffSmearing (dilationAmplitude (2*Real.pi)) Λ hΛ)) u) := by
  let L : OneBoson →L⋆[ℂ] ℂ := (innerSL ℂ v).comp (ordinaryAnnihilationParameterMap u)
  have hs := ContinuousLinearMap.integral_comp_commSL (by simp) L
    (integrable_cutoffRieszSmearing ρ h1 Λ hΛ)
  rw [cutoffRieszSmearing_eq_radialFourierCutoff ρ h1 h6 Λ hΛ] at hs
  simpa only [L,ContinuousLinearMap.comp_apply,innerSL_apply_apply,
    ordinaryAnnihilationParameterMap_apply,ordinaryAnnihilationHalfMap_smul,
    smul_apply,inner_smul_right,starRingEnd_apply] using hs.symm

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace Topology
namespace Spatial.Analysis
open Spatial.Bosons
local notation "V" => weightedFullAnnihilationForm unitConfigurationWeight
  unitConfigurationWeight_measurable (r := 1) (by norm_num)
  unitConfigurationWeight_bound unitConfigurationWeight_permutation

lemma pekarElectronTransitionDensity_memLp_one (h : StrongCoupling.Analysis.Sobolev.WeakSpace 1) :
    MemLp (pekarElectronTransitionDensity h) 1 volume :=
  (StrongCoupling.Pekar.centeredRepresentative_memLp_two.mul (Lp.memLp (h.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)))).ae_eq
    (pekarElectronTransitionDensity_ae h).symm

/-- original full-space product annihilation form at finite radial UV
cutoff, with the same original Riesz transition field. -/
theorem pekarTransition_cutoff_annihilation_pairing
    (h : StrongCoupling.Analysis.Sobolev.WeakSpace 1) (s t : PhononNumberFormGraph)
    (Λ : ℝ) (hΛ : 0 < Λ) :
    V (physicalInverseNormCutoffSmearing (dilationAmplitude (2*Real.pi)) Λ hΛ)
      (pekarProductFormInput h s) (pekarProductFormInput StrongCoupling.Pekar.centeredMinimizer t)=
      inner ℂ (numberDomainEmbedding (1/2) (by norm_num) s)
        (ordinaryAnnihilationHalfMap (radialFourierCutoff Λ (pekarElectronOffDiagonalField h)) t) := by
  rw [pekarMixedProductFormInput_field_pairing]
  rw [pekarElectronOffDiagonalField_eq_riesz]
  have he := cutoffAnnihilationSmearing_pairing (pekarElectronTransitionDensity h)
    (pekarElectronTransitionDensity_memLp_one h) (Lp.memLp (pekarElectronTransitionDensity h))
    Λ hΛ (numberDomainEmbedding (1/2) (by norm_num) s) t
  rw [Lp.toLp_coeFn] at he
  rw [he]
  apply integral_congr_ae
  filter_upwards [StrongCoupling.Pekar.centeredRepresentative_ae,pekarElectronTransitionDensity_ae h] with x hψ hρ
  rw [hψ,hρ,star_mul]
  have hr : star (StrongCoupling.Pekar.centeredRepresentative x)=StrongCoupling.Pekar.centeredRepresentative x := by
    apply Complex.ext <;> simp [StrongCoupling.Pekar.centeredRepresentative_im]
  rw [hr]

/-- The actual cutoff product form converges to the native original
annihilator with smearing b=I1(psi h), on the whole number graph. -/
theorem pekarTransition_cutoff_annihilation_tendsto
    (h : StrongCoupling.Analysis.Sobolev.WeakSpace 1) (s t : PhononNumberFormGraph) :
    Tendsto (fun Λ : ℝ => inner ℂ (numberDomainEmbedding (1/2) (by norm_num) s)
      (ordinaryAnnihilationHalfMap (radialFourierCutoff Λ (pekarElectronOffDiagonalField h)) t))
      atTop (𝓝 (inner ℂ (numberDomainEmbedding (1/2) (by norm_num) s)
        (ordinaryAnnihilationHalfMap (pekarElectronOffDiagonalField h) t))) :=
  ((innerSL ℂ (numberDomainEmbedding (1/2) (by norm_num) s)).continuous.continuousAt.tendsto).comp
    ((ordinaryAnnihilationParameterMap t).continuous.continuousAt.tendsto.comp
      (radialFourierCutoff_tendsto (pekarElectronOffDiagonalField h)))

end Spatial.Analysis

end
end
