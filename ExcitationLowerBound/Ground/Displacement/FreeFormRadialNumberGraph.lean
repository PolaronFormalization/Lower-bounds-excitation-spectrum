import ExcitationLowerBound.Coherent.Measure.PekarPhysicalResidualDensityField
import ExcitationLowerBound.Coherent.Measure.PhysicalElectronSobolevGraph
import ExcitationLowerBound.Coherent.Ordering.ConstantWeylNumberEnergy
import ExcitationLowerBound.Envelope.ConfigurationFullFieldSlices
import ExcitationLowerBound.Ground.Preparation.PekarBandApproximation
import ExcitationLowerBound.Ground.Preparation.PhysicalAlphaGraphNorms
import ExcitationLowerBound.Ground.Preparation.PhysicalSingularInteractionDecay
import StrongCoupling.Analysis.Sobolev.Test
import StrongCoupling.Analysis.Sobolev.WeakGraph
import StrongCoupling.Spatial.Analysis.SmoothTestDensity
import StrongCoupling.Spatial.Energy.BoundedFormEvaluation

/-!
# Free Form Radial Number Graph
-/

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

/-- original constant fiber Weyl action, with actual full form membership. -/
def constantWeylFreeInput (f : OneBoson) (u : FreeFormDomain) : freeFormOperator.domain :=
  ⟨fiberWeylUnitary (fun _ => f) stronglyMeasurable_const u.val,
    fiberWeyl_const_freeForm_mem f u⟩

theorem constantWeylFreeInput_value (f : OneBoson) (u : FreeFormDomain) :
    (constantWeylFreeInput f u).val =
      fiberWeylUnitary (fun _ => f) stronglyMeasurable_const u.val := rfl

/-- Exact original electron kinetic action; no photon regularity of f is
required and no momentum/electron-domain packet is supplied. -/
theorem constantWeylFreeInput_momentum (f : OneBoson) (u : FreeFormDomain) :
    freeMomentumModulus ⟨(constantWeylFreeInput f u).val,
      freeForm_momentum_mem (constantWeylFreeInput f u)⟩ =
      fiberWeylUnitary (fun _ => f) stronglyMeasurable_const
        (freeMomentumModulus ⟨u.val, freeForm_momentum_mem (show freeFormOperator.domain from u)⟩) := by
  have h := fiberWeyl_const_radial_graph f
    ⟨u.val, freeForm_momentum_mem (show freeFormOperator.domain from u)⟩
  exact freeMomentumModulus.mem_graph_snd_inj
    (freeMomentumModulus.mem_graph ⟨(constantWeylFreeInput f u).val,
      freeForm_momentum_mem (constantWeylFreeInput f u)⟩) h rfl

theorem constantWeylFreeInput_momentum_norm (f : OneBoson) (u : FreeFormDomain) :
    ‖freeMomentumModulus ⟨(constantWeylFreeInput f u).val,
      freeForm_momentum_mem (constantWeylFreeInput f u)⟩‖ =
      ‖freeMomentumModulus ⟨u.val, freeForm_momentum_mem (show freeFormOperator.domain from u)⟩‖ := by
  rw [constantWeylFreeInput_momentum, LinearIsometryEquiv.norm_map]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

/-- The actual displaced state in the original complete full form domain. -/
def constantWeylFormInput (f : OneBoson) (u : FreeFormDomain) : FreeFormDomain :=
  ⟨fiberWeylUnitary (fun _ => f) stronglyMeasurable_const u.val,
    fiberWeyl_const_freeForm_mem f u⟩

@[simp] theorem constantWeylFormInput_value (f : OneBoson) (u : FreeFormDomain) :
    (constantWeylFormInput f u).val =
      fiberWeylUnitary (fun _ => f) stronglyMeasurable_const u.val := rfl

/-- Exact covariance of the original constructed number-graph slices. -/
theorem unshiftedNumberGraphFamily_weyl_ae (f : OneBoson) (u : FreeFormDomain) :
    unshiftedNumberGraphFamily (constantWeylFormInput f u) =ᵐ[volume]
      (fun x => weylWeightedMap (1 / 2) (by norm_num) (by norm_num) f
        (unshiftedNumberGraphFamily u x)) := by
  have hu := unshiftedNumberGraphFamily_embedding_ae u
  have hv := unshiftedNumberGraphFamily_embedding_ae (constantWeylFormInput f u)
  have hw := fiberWeylUnitary_ae (fun _ => f) stronglyMeasurable_const u.val
  filter_upwards [hu, hv, hw] with x hux hvx hwx
  apply Subtype.ext
  have he : numberDomainEmbedding (1 / 2) (by norm_num)
      (unshiftedNumberGraphFamily (constantWeylFormInput f u) x) =
      numberDomainEmbedding (1 / 2) (by norm_num)
        (weylWeightedMap (1 / 2) (by norm_num) (by norm_num) f (unshiftedNumberGraphFamily u x)) := by
    calc
      _ = (constantWeylFormInput f u).val x := hvx
      _ = weylUnitary f (u.val x) := hwx
      _ = weylUnitary f (numberDomainEmbedding (1 / 2) (by norm_num)
          (unshiftedNumberGraphFamily u x)) := congrArg (weylUnitary f) hux.symm
      _ = _ := (weylWeightedInput_embedding (1 / 2) (by norm_num) (by norm_num) f
          (unshiftedNumberGraphFamily u x)).symm
  rw [numberDomainEmbedding_apply, numberDomainEmbedding_apply] at he
  exact he

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons

local notation "A" => configurationWeightedTranslatedAnnihilation unitConfigurationWeight
  unitConfigurationWeight_measurable (r := 1) (by norm_num)
  unitConfigurationWeight_bound unitConfigurationWeight_permutation
local notation "V" => weightedFullAnnihilationForm unitConfigurationWeight
  unitConfigurationWeight_measurable (r := 1) (by norm_num)
  unitConfigurationWeight_bound unitConfigurationWeight_permutation

/-- Actual original annihilation kernel on the canonical form-state slices. -/
theorem unitTranslatedAnnihilation_original_ae (g : OneBoson) (u : FreeFormDomain) :
    A g (freeFormNumberMap u) =ᵐ[volume]
      (fun x => ordinaryAnnihilationHalfMap (StrongCoupling.Analysis.Sobolev.lpTranslation 2 x g) (unshiftedNumberGraphFamily u x)) := by
  have hg : AEStronglyMeasurable (fun x : Spatial.EuclideanSpace3 => StrongCoupling.Analysis.Sobolev.lpTranslation 2 x g) volume :=
    ((StrongCoupling.Analysis.Sobolev.continuous_lpTranslation 2 (by norm_num)).comp
      (continuous_id.prodMk continuous_const)).aestronglyMeasurable
  have hb : ∀ᵐ x ∂(volume : Measure Spatial.EuclideanSpace3), ‖StrongCoupling.Analysis.Sobolev.lpTranslation 2 x g‖ ≤ ‖g‖ :=
    Eventually.of_forall (fun x => ((StrongCoupling.Analysis.Sobolev.lpTranslation 2 x).norm_map g).le)
  have h := configurationWeightedFullAnnihilation_ae unitConfigurationWeight unitConfigurationWeight_measurable
    (r := 1) (by norm_num) unitConfigurationWeight_bound unitConfigurationWeight_permutation
    (fun x => StrongCoupling.Analysis.Sobolev.lpTranslation 2 x g) hg hb (freeFormNumberMap u)
  change A g (freeFormNumberMap u) =ᵐ[volume]
    (fun x => configurationWeightedAnnihilationHalfMap unitConfigurationWeight
      unitConfigurationWeight_measurable (r := 1) (by norm_num)
      unitConfigurationWeight_bound unitConfigurationWeight_permutation
      (StrongCoupling.Analysis.Sobolev.lpTranslation 2 x g) (unshiftedNumberGraphFamily u x)) at h
  filter_upwards [h] with x hx
  rw [hx, unitConfigurationAnnihilationHalfMap_apply]
  rfl

/-- Literal finite-smearing Weyl computation on the original full form
state, before any ultraviolet limit or Pekar-field specialization. -/
theorem unitFullAnnihilationForm_weyl (f g : OneBoson) (u : FreeFormDomain) :
    V g (constantWeylFormInput f u) (constantWeylFormInput f u) = V g u u +
      ∫ x : Spatial.EuclideanSpace3, inner ℂ (StrongCoupling.Analysis.Sobolev.lpTranslation 2 x g) f * ((‖u.val x‖ ^ 2 : ℝ) : ℂ) := by
  let v := constantWeylFormInput f u
  have hiw := L2.integrable_inner (𝕜 := ℂ) v.val (A g (freeFormNumberMap v))
  have hiu := L2.integrable_inner (𝕜 := ℂ) u.val (A g (freeFormNumberMap u))
  have he : (fun x => inner ℂ (v.val x) (A g (freeFormNumberMap v) x) -
      inner ℂ (u.val x) (A g (freeFormNumberMap u) x)) =ᵐ[volume]
      (fun x => inner ℂ (StrongCoupling.Analysis.Sobolev.lpTranslation 2 x g) f * ((‖u.val x‖ ^ 2 : ℝ) : ℂ)) := by
    filter_upwards [unitTranslatedAnnihilation_original_ae g v,
      unitTranslatedAnnihilation_original_ae g u, unshiftedNumberGraphFamily_weyl_ae f u,
      unshiftedNumberGraphFamily_embedding_ae u,
      fiberWeylUnitary_ae (fun _ => f) stronglyMeasurable_const u.val] with x hv hu hW hE hval
    change inner ℂ ((fiberWeylUnitary (fun _ => f) stronglyMeasurable_const u.val) x)
      (A g (freeFormNumberMap v) x) - inner ℂ (u.val x) (A g (freeFormNumberMap u) x) = _
    have hin : inner ℂ (u.val x) (u.val x) = ((‖u.val x‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_pow]
      exact inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (u.val x)
    rw [hval, hv, hW, weylWeightedMap_annihilation_intertwine, LinearIsometryEquiv.inner_map_map,
      inner_add_right, inner_smul_right, hE, hu, hin]
    ring
  have h := integral_congr_ae he
  rw [integral_sub hiw hiu] at h
  rw [weightedFullAnnihilationForm_apply, weightedFullAnnihilationForm_apply,
    freeFormDomainInclusion_apply, freeFormDomainInclusion_apply, L2.inner_def, L2.inner_def]
  change (∫ x, inner ℂ (v.val x) (A g (freeFormNumberMap v) x)) = _
  linear_combination h

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons

/-- The original physical weak-graph density has the same literal cutoff
pairing as the scalar Riesz density, with no product-state hypothesis. -/
theorem pekarPhysicalDensityField_cutoff_pairing {I R : Type*} [Countable I]
    [NormedAddCommGroup R] [InnerProductSpace ℂ R] [CompleteSpace R]
    (b : HilbertBasis I ℂ R) (G : ResidualElectronSobolevSpace R)
    (η : Spatial.OnePhonon) (Λ : ℝ) (hΛ : 0 < Λ)
    (hη : ∀ᵐ k ∂(volume : Measure Spatial.EuclideanSpace3),
      ((‖k‖⁻¹ : ℝ) : ℂ) * physicalFourierUnitary η k =
        (SpatialInteraction.Model.cutoff 1 Λ k : ℂ) * physicalFourierUnitary η k) :
    inner ℂ (pekarPhysicalResidualDensityField b G) η =
      ∫ x, ((‖G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1) x‖ ^ 2 : ℝ) : ℂ) *
        inner ℂ (StrongCoupling.Analysis.Sobolev.lpTranslation 2 x (physicalInverseNormCutoffSmearing
          (dilationAmplitude (2 * Real.pi)) Λ hΛ)) η := by
  obtain ⟨h1, h3, he⟩ := pekarPhysicalResidualDensityField_eq_riesz b G
  rw [he]
  have h := rieszRealDensity_inner_eq_cutoffPacketPotential
    (residualElectronDensity (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))) h1 h3
    Λ hΛ (physicalFourierUnitary η) hη
  rw [LinearIsometryEquiv.symm_apply_apply] at h
  exact h.trans (integral_congr_ae (Filter.Eventually.of_forall (fun x => by
    dsimp only
    rw [pekarCutoffSmearing_inner]
    rfl)))

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons Spatial.Operators
local notation "S" => weightedFullAlphaSingularAnnihilationForm unitConfigurationWeight
  unitConfigurationWeight_measurable (r := 1) (by norm_num)
  unitConfigurationWeight_bound unitConfigurationWeight_permutation
local notation "C" => weightedFullAlphaAnnihilationForm unitConfigurationWeight
  unitConfigurationWeight_measurable (r := 1) (by norm_num)
  unitConfigurationWeight_bound unitConfigurationWeight_permutation

/-- Actual singular Weyl covariance for a band-limited displacement, obtained
by the original ultraviolet form limit and original correlated-state density. -/
theorem physicalSingularInteraction_weyl_band {I : Type*} [Countable I]
    (b : HilbertBasis I ℂ BosonicFockSpace) (α : ℝ) (ha : 1 ≤ α) (u : FreeFormDomain)
    (G : ResidualElectronSobolevSpace BosonicFockSpace)
    (hG : G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1) = u.val) (f : OneBoson) (L : ℝ) (hL : 0 < L)
    (hf : ∀ Λ : ℝ, L ≤ Λ → ∀ᵐ k ∂(volume : Measure Spatial.EuclideanSpace3),
      ((‖k‖⁻¹ : ℝ) : ℂ) * physicalFourierUnitary f k =
        (SpatialInteraction.Model.cutoff 1 Λ k : ℂ) * physicalFourierUnitary f k) :
    S α ha (dilationAmplitude (2 * Real.pi))
      (alphaFullFormGraphMap α (by linarith) (constantWeylFormInput f u))
      (alphaFullFormGraphMap α (by linarith) (constantWeylFormInput f u)) =
    S α ha (dilationAmplitude (2 * Real.pi))
      (alphaFullFormGraphMap α (by linarith) u) (alphaFullFormGraphMap α (by linarith) u) +
      ((α⁻¹ : ℝ) : ℂ) * inner ℂ (pekarPhysicalResidualDensityField b G) f := by
  have hu := weightedFullAlphaSingularAnnihilationForm_value_tendsto unitConfigurationWeight
    unitConfigurationWeight_measurable (r := 1) (by norm_num) unitConfigurationWeight_bound
    unitConfigurationWeight_permutation α ha (dilationAmplitude (2 * Real.pi)) u
  have hv := weightedFullAlphaSingularAnnihilationForm_value_tendsto unitConfigurationWeight
    unitConfigurationWeight_measurable (r := 1) (by norm_num) unitConfigurationWeight_bound
    unitConfigurationWeight_permutation α ha (dilationAmplitude (2 * Real.pi)) (constantWeylFormInput f u)
  have he : ∀ᶠ ℓ : PositiveCutoff in atTop,
      C α ha (physicalInverseNormCutoffSmearing (dilationAmplitude (2 * Real.pi)) ℓ.val ℓ.property)
        (alphaFullFormGraphMap α (by linarith) (constantWeylFormInput f u))
        (alphaFullFormGraphMap α (by linarith) (constantWeylFormInput f u)) =
      C α ha (physicalInverseNormCutoffSmearing (dilationAmplitude (2 * Real.pi)) ℓ.val ℓ.property)
        (alphaFullFormGraphMap α (by linarith) u) (alphaFullFormGraphMap α (by linarith) u) +
      ((α⁻¹ : ℝ) : ℂ) * inner ℂ (pekarPhysicalResidualDensityField b G) f := by
    filter_upwards [eventually_ge_atTop (⟨L, hL⟩ : PositiveCutoff)] with ℓ hℓ
    have hp := pekarPhysicalDensityField_cutoff_pairing b G f ℓ.val ℓ.property (hf ℓ.val hℓ)
    rw [hG] at hp
    have hI : (∫ x : Spatial.EuclideanSpace3,
        inner ℂ (StrongCoupling.Analysis.Sobolev.lpTranslation 2 x (physicalInverseNormCutoffSmearing
          (dilationAmplitude (2 * Real.pi)) ℓ.val ℓ.property)) f * ((‖u.val x‖ ^ 2 : ℝ) : ℂ)) =
        inner ℂ (pekarPhysicalResidualDensityField b G) f := by
      rw [hp]
      apply integral_congr_ae
      filter_upwards [] with x
      exact mul_comm _ _
    rw [weightedFullAlphaAnnihilationForm_original, weightedFullAlphaAnnihilationForm_original,
      unitFullAnnihilationForm_weyl, hI, mul_add]
  exact tendsto_nhds_unique hv
    ((hu.add_const (((α⁻¹ : ℝ) : ℂ) * inner ℂ (pekarPhysicalResidualDensityField b G) f)).congr'
      (Filter.EventuallyEq.symm he))

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace
namespace Spatial.Analysis
variable {P E F : Type*} [PseudoMetricSpace P]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- Strong continuity and a local uniform bound lift the same bounded maps
to original electron Bochner L2. All bounds are discharged for native Weyl
maps in the application. -/
theorem continuous_electron_compLp_strong_family (T : P → E →L[ℂ] F)
    (hT : ∀ u : E, Continuous (fun p => T p u))
    (hB : ∀ p₀ : P, ∃ B : ℝ, 0 ≤ B ∧ ∀ p, dist p p₀ < 1 → ∀ u, ‖T p u‖ ≤ B * ‖u‖)
    (U : Lp E 2 (volume : Measure Spatial.EuclideanSpace3)) :
    Continuous (fun p => (T p).compLpL 2 volume U) := by
  apply continuous_iff_continuousAt.mpr
  intro p₀
  obtain ⟨B, hBpos, hbound⟩ := hB p₀
  let A (p : P) := (T p).compLpL 2 volume U
  change Tendsto A (𝓝 p₀) (𝓝 (A p₀))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  let f (p : P) (x : Spatial.EuclideanSpace3) : ℝ := ‖T p (U x) - T p₀ (U x)‖ ^ 2
  have hf (p) : AEStronglyMeasurable (f p) volume :=
    (((T p).continuous.comp_aestronglyMeasurable (Lp.memLp U).aestronglyMeasurable).sub
      ((T p₀).continuous.comp_aestronglyMeasurable (Lp.memLp U).aestronglyMeasurable)).norm.pow 2
  have hb : ∀ᶠ p in 𝓝 p₀, ∀ᵐ x ∂volume, ‖f p x‖ ≤ 4 * B ^ 2 * ‖U x‖ ^ 2 := by
    filter_upwards [Metric.ball_mem_nhds p₀ (by norm_num : (0 : ℝ) < 1)] with p hp
    filter_upwards [] with x
    have h := (norm_sub_le (T p (U x)) (T p₀ (U x))).trans
      (add_le_add (hbound p hp (U x)) (hbound p₀ (by simp) (U x)))
    change ‖‖T p (U x) - T p₀ (U x)‖ ^ 2‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hsquare := pow_le_pow_left₀ (norm_nonneg (T p (U x) - T p₀ (U x))) h 2
    nlinarith only [hsquare]
  have hlim : ∀ᵐ x ∂volume, Tendsto (fun p => f p x) (𝓝 p₀) (𝓝 (0 : ℝ)) := by
    filter_upwards [] with x
    have hc : Tendsto (fun _ : P => T p₀ (U x)) (𝓝 p₀) (𝓝 (T p₀ (U x))) := tendsto_const_nhds
    simpa only [f, sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
      (((hT (U x)).tendsto p₀).sub hc).norm.pow 2
  have hint := tendsto_integral_filter_of_dominated_convergence (fun x => 4 * B ^ 2 * ‖U x‖ ^ 2)
    (Eventually.of_forall hf) hb
    (((memLp_two_iff_integrable_sq_norm (Lp.memLp U).aestronglyMeasurable).mp (Lp.memLp U)).const_mul _)
    hlim
  have he (p) : ‖A p - A p₀‖ ^ 2 = ∫ x, f p x ∂volume := by
    rw [l2_norm_sq (𝕜 := ℂ)]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (A p) (A p₀), (T p).coeFn_compLpL U,
      (T p₀).coeFn_compLpL U] with x hs hp h₀
    change (A p - A p₀) x = A p x - A p₀ x at hs
    change A p x = T p (U x) at hp
    change A p₀ x = T p₀ (U x) at h₀
    rw [hs, hp, h₀]
  have hs : Tendsto (fun p => ‖A p - A p₀‖ ^ 2) (𝓝 p₀) (𝓝 (0 : ℝ)) := by
    simpa only [he, integral_zero] using hint
  simpa only [Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using hs.sqrt

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons SpatialInteraction.GrossTransform

def freeFormRadialInputLinear : FreeFormDomain →ₗ[ℂ] freeMomentumModulus.domain where
  toFun u := ⟨u.val, freeForm_momentum_mem (show freeFormOperator.domain from u)⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

def freeFormRadialLinear : FreeFormDomain →ₗ[ℂ] ElectronPhononSpace :=
  freeMomentumModulus.toFun.comp freeFormRadialInputLinear

theorem freeFormRadialLinear_bound (u : FreeFormDomain) : ‖freeFormRadialLinear u‖ ≤ ‖u‖ := by
  have h := freeForm_norm_identity u
  change ‖u‖ ^ 2 = ‖u.val‖ ^ 2 + ‖freeFormRadialLinear u‖ ^ 2 +
    ‖freeRootNumber ⟨u.val, freeForm_rootNumber_mem (show freeFormOperator.domain from u)⟩‖ ^ 2 at h
  nlinarith [sq_nonneg ‖u.val‖,
    sq_nonneg ‖freeRootNumber ⟨u.val, freeForm_rootNumber_mem (show freeFormOperator.domain from u)⟩‖,
    norm_nonneg u, norm_nonneg (freeFormRadialLinear u)]

def freeFormRadialMap : FreeFormDomain →L[ℂ] ElectronPhononSpace :=
  freeFormRadialLinear.mkContinuous 1 (fun u => by
    simpa only [one_mul] using freeFormRadialLinear_bound u)

def unshiftedNumberGraphFamilyCLM : FreeFormDomain →L[ℂ]
    Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3) :=
  (numberGraphBochnerUnitary volume Sector (1 / 2) (by norm_num)).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    freeFormNumberMap

@[simp] theorem unshiftedNumberGraphFamilyCLM_apply (u : FreeFormDomain) :
    unshiftedNumberGraphFamilyCLM u = unshiftedNumberGraphFamily u := rfl

/-- Exact norm of the original full form graph in its original kinetic and
shifted-number components. -/
theorem freeForm_radial_number_norm_sq (u : FreeFormDomain) :
    ‖u‖ ^ 2 = ‖freeFormRadialMap u‖ ^ 2 + ‖unshiftedNumberGraphFamilyCLM u‖ ^ 2 := by
  have hf := freeForm_norm_identity u
  change ‖u‖ ^ 2 = ‖u.val‖ ^ 2 + ‖freeFormRadialMap u‖ ^ 2 +
    ‖freeRootNumber ⟨u.val, freeForm_rootNumber_mem (show freeFormOperator.domain from u)⟩‖ ^ 2 at hf
  have hn := freeFormNumberMap_norm_sq u
  rw [uniformRootInput_action] at hn
  have hg : ‖unshiftedNumberGraphFamilyCLM u‖ = ‖freeFormNumberMap u‖ := by
    change ‖(numberGraphBochnerUnitary volume Sector (1 / 2) (by norm_num)).symm
      (freeFormNumberMap u)‖ = ‖freeFormNumberMap u‖
    exact LinearIsometryEquiv.norm_map _ _
  rw [hg]
  linarith

theorem freeForm_radial_number_dist_bound (u v : FreeFormDomain) :
    ‖u - v‖ ≤ ‖freeFormRadialMap u - freeFormRadialMap v‖ +
      ‖unshiftedNumberGraphFamilyCLM u - unshiftedNumberGraphFamilyCLM v‖ := by
  have h := freeForm_radial_number_norm_sq (u - v)
  rw [map_sub, map_sub] at h
  have hp := mul_nonneg (norm_nonneg (freeFormRadialMap u - freeFormRadialMap v))
    (norm_nonneg (unshiftedNumberGraphFamilyCLM u - unshiftedNumberGraphFamilyCLM v))
  nlinarith [norm_nonneg (u - v), norm_nonneg (freeFormRadialMap u - freeFormRadialMap v),
    norm_nonneg (unshiftedNumberGraphFamilyCLM u - unshiftedNumberGraphFamilyCLM v)]

end Spatial.Analysis

end
end
