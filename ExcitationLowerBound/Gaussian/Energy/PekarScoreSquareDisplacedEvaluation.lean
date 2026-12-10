import ExcitationLowerBound.Center.Geometry.CenterScoreMap
import ExcitationLowerBound.Envelope.BroadEnvelopeLowerTransfer
import ExcitationLowerBound.Gaussian.Energy.AddedWeightCutoffWeyl
import ExcitationLowerBound.Gaussian.Energy.GaussianLiftSingularLimit
import ExcitationLowerBound.Gaussian.Energy.PekarScoreSquareCutoffWeyl
import ExcitationLowerBound.Ground.Comparison.EnergyHilbertSquareCompletion
import ExcitationLowerBound.Ground.Displacement.FreeFormRadialNumberGraph
import ExcitationLowerBound.Ground.Displacement.NumberProfileMultiplier
import ExcitationLowerBound.Ground.Displacement.PhysicalElectronExcitationDecay
import ExcitationLowerBound.Ground.Preparation.InverseFourthThreshold
import ExcitationLowerBound.Ground.Preparation.PekarBandApproximation
import ExcitationLowerBound.Ground.Preparation.PekarProductFormDomain
import StrongCoupling.Analysis.Sobolev.Test
import StrongCoupling.Analysis.Sobolev.WeakGraph
import StrongCoupling.Classical.Functional.Basic
import StrongCoupling.Classical.Hessian.Covariance
import StrongCoupling.Classical.Minimizers.Centered
import StrongCoupling.Spatial.Analysis.SmoothTestDensity
import StrongCoupling.Spatial.Basic

/-!
# Pekar Score Square Displaced Evaluation
-/

section

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis

/-- Mixed-state continuity of the expectation of an actual bounded operator. -/
theorem boundedOperator_expectation_difference {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (A : H →L[ℂ] H) (C : ℝ) (hC : 0 ≤ C) (hA : ‖A‖ ≤ C)
    (u v : H) :
    ‖inner ℂ u (A u)-inner ℂ v (A v)‖ ≤ C*(‖u‖+‖v‖)*‖u-v‖ := by
  have he : inner ℂ u (A u)-inner ℂ v (A v)=inner ℂ (u-v) (A u)+inner ℂ v (A (u-v)) := by
    rw [inner_sub_left,map_sub,inner_sub_right]
    ring
  have hu : ‖A u‖ ≤ C*‖u‖ := (A.le_opNorm u).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
  have hd : ‖A (u-v)‖ ≤ C*‖u-v‖ := (A.le_opNorm _).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
  rw [he]
  calc
    _ ≤ ‖inner ℂ (u-v) (A u)‖+‖inner ℂ v (A (u-v))‖ := norm_add_le _ _
    _ ≤ ‖u-v‖*(C*‖u‖)+‖v‖*(C*‖u-v‖) := add_le_add
      ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hu (norm_nonneg _)))
      ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hd (norm_nonneg _)))
    _ = _ := by ring

/-- The original scalar multiplication operator realizes its literal potential expectation. -/
theorem boundedMultiplier_potential_expectation {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (V : Spatial.EuclideanSpace3 → ℂ)
    (hV : Measurable V) (C : ℝ) (hb : ∀ x, ‖V x‖ ≤ C)
    (u : Lp H 2 (volume : Measure Spatial.EuclideanSpace3)) :
    inner ℂ u (boundedMultiplier V hV (ae_of_all _ hb) u)=
      ∫ x, V x*((‖u x‖^2:ℝ):ℂ) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [boundedMultiplier_ae V hV (ae_of_all _ hb) u] with x hx
  rw [← hx,inner_smul_right,inner_self_eq_norm_sq_to_K,Complex.ofReal_pow]
  rfl

/-- Source state-continuity estimate for the same bounded scalar potential,
valid for arbitrary original Hilbert-valued L2 states. -/
theorem boundedPotentialExpectation_state_difference {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (V : Spatial.EuclideanSpace3 → ℂ)
    (hV : Measurable V) (C : ℝ) (hC : 0 ≤ C) (hb : ∀ x, ‖V x‖ ≤ C)
    (u v : Lp H 2 (volume : Measure Spatial.EuclideanSpace3)) :
    ‖(∫ x, V x*((‖u x‖^2:ℝ):ℂ))-(∫ x, V x*((‖v x‖^2:ℝ):ℂ))‖ ≤ C*(‖u‖+‖v‖)*‖u-v‖ := by
  rw [← boundedMultiplier_potential_expectation V hV C hb u,
    ← boundedMultiplier_potential_expectation V hV C hb v]
  let A : Lp H 2 (volume : Measure Spatial.EuclideanSpace3) →L[ℂ] Lp H 2 volume :=
    boundedMultiplier V hV (ae_of_all _ hb)
  have hA : ‖A‖ ≤ C := boundedMultiplier_opNorm_le V hV hC (ae_of_all _ hb)
  exact boundedOperator_expectation_difference A C hC hA u v

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis
variable {R : Type*} [NormedAddCommGroup R] [InnerProductSpace ℂ R] [CompleteSpace R]

theorem physicalElectronGround_norm_decomposition (φ : Spatial.OnePhonon) (hm : ‖φ‖^2=1)
    (u : Lp R 2 (volume : Measure Spatial.EuclideanSpace3)) :
    let P := electronGroundProductLift φ ((electronGroundProductLift φ).adjoint u)
    ‖u‖^2=‖P‖^2+‖physicalElectronExcitationProjection φ u‖^2 := by
  let z := (electronGroundProductLift φ).adjoint u
  let P := electronGroundProductLift φ z
  let Q := physicalElectronExcitationProjection φ u
  have he : u=P+Q := by change u=electronGroundProductLift φ z+(u-electronGroundProductLift φ z); abel
  have ho : inner ℂ P Q=0 := physicalElectronExcitationProjection_orthogonal φ hm u z
  change ‖u‖^2=‖P‖^2+‖Q‖^2
  rw [he,norm_add_sq (𝕜 := ℂ),ho]
  simp

/-- Source bounded-potential projection estimate, for the original physical
electron projection and arbitrary original correlated Hilbert-valued states. -/
theorem boundedPotentialExpectation_projection (V : Spatial.EuclideanSpace3 → ℂ)
    (hV : Measurable V) (C : ℝ) (hC : 0 ≤ C) (hb : ∀ x, ‖V x‖ ≤ C)
    (φ : Spatial.OnePhonon) (hm : ‖φ‖^2=1)
    (u : Lp R 2 (volume : Measure Spatial.EuclideanSpace3)) (hu : ‖u‖=1) :
    ‖(∫ x, V x*((‖u x‖^2:ℝ):ℂ))-(∫ x, V x*((‖φ x‖^2:ℝ):ℂ))‖ ≤
      3*C*‖physicalElectronExcitationProjection φ u‖ := by
  let z := (electronGroundProductLift φ).adjoint u
  let P := electronGroundProductLift φ z
  let Q := physicalElectronExcitationProjection φ u
  let J := ∫ x, V x*((‖φ x‖^2:ℝ):ℂ)
  have hd := physicalElectronGround_norm_decomposition φ hm u
  change ‖u‖^2=‖P‖^2+‖Q‖^2 at hd
  rw [hu,one_pow] at hd
  have hP : ‖P‖ ≤ 1 := by nlinarith only [hd,sq_nonneg ‖Q‖,norm_nonneg P]
  have hQ : ‖Q‖ ≤ 1 := by nlinarith only [hd,sq_nonneg ‖P‖,norm_nonneg Q]
  have hPN : ‖P‖^2=‖z‖^2 := by
    change ‖residualElectronBasisLift z φ‖^2=‖z‖^2
    simpa only [hm,mul_one] using residualElectronBasisLift_norm_sq z φ
  have hEP : (∫ x, V x*((‖P x‖^2:ℝ):ℂ))=((‖z‖^2:ℝ):ℂ)*J := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [residualElectronBasisLift_ae z φ] with x hx
    change V x*((‖residualElectronBasisLift z φ x‖^2:ℝ):ℂ)=_
    rw [hx,norm_smul,mul_pow,Complex.ofReal_mul]
    ring
  have hJ : ‖J‖ ≤ C := by
    simpa only [hm,mul_one] using boundedPotentialExpectation_norm_le V C hb φ
  have hdiff := boundedPotentialExpectation_state_difference V hV C hC hb u P
  have hUP : u-P=Q := rfl
  rw [hu,hUP] at hdiff
  have hdiff' : ‖(∫ x, V x*((‖u x‖^2:ℝ):ℂ))-(∫ x, V x*((‖P x‖^2:ℝ):ℂ))‖ ≤ 2*C*‖Q‖ :=
    hdiff.trans (by nlinarith only [mul_le_mul_of_nonneg_right hP (mul_nonneg hC (norm_nonneg Q))])
  have hreal : ‖z‖^2-1= -‖Q‖^2 := by linarith only [hPN,hd]
  have href : ‖(∫ x, V x*((‖P x‖^2:ℝ):ℂ))-J‖ ≤ C*‖Q‖ := by
    rw [hEP]
    have he : ((‖z‖^2:ℝ):ℂ)*J-J=(((‖z‖^2-1:ℝ):ℂ))*J := by simp only [Complex.ofReal_sub,Complex.ofReal_one]; ring
    rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,hreal,abs_neg,abs_of_nonneg (sq_nonneg ‖Q‖)]
    have hsq : ‖Q‖^2 ≤ ‖Q‖ := by nlinarith only [hQ,norm_nonneg Q]
    exact (mul_le_mul_of_nonneg_left hJ (sq_nonneg ‖Q‖)).trans
      (by nlinarith only [mul_le_mul_of_nonneg_left hsq hC])
  have he : (∫ x, V x*((‖u x‖^2:ℝ):ℂ))-J=
      ((∫ x, V x*((‖u x‖^2:ℝ):ℂ))-(∫ x, V x*((‖P x‖^2:ℝ):ℂ)))+
        ((∫ x, V x*((‖P x‖^2:ℝ):ℂ))-J) := by ring
  change ‖(∫ x, V x*((‖u x‖^2:ℝ):ℂ))-J‖ ≤ 3*C*‖Q‖
  rw [he]
  exact (norm_add_le _ _).trans ((add_le_add hdiff' href).trans_eq (by ring))

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

/-- The native constant Weyl map on the original vacuum product is the
original coherent product, as an equality in the same full form domain. -/
theorem constantWeyl_pekarVacuumProduct (α : ℝ) (ψ : StrongCoupling.Analysis.Sobolev.WeakSpace 1) (η : OneBoson) :
    constantWeylFormInput ((α : ℂ) • η) (pekarProductFormInput ψ pekarVacuumNumberInput) =
      pekarCoherentProductFormInput α ψ η := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [fiberWeylUnitary_ae (fun _ => ((α : ℂ) • η)) stronglyMeasurable_const
      (pekarProductFormInput ψ pekarVacuumNumberInput).val,
    residualElectronBasisLift_ae
      (numberDomainEmbedding (1/2) (by norm_num) pekarVacuumNumberInput)
      (ψ.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)),
    pekarCoherentProductFormInput_ae α ψ η] with x hw hv hc
  change (fiberWeylUnitary (fun _ => ((α : ℂ) • η)) stronglyMeasurable_const
      (pekarProductFormInput ψ pekarVacuumNumberInput).val) x = _
  rw [hw, hc]
  change weylUnitary ((α : ℂ) • η)
    (residualElectronBasisLift (numberDomainEmbedding (1/2) (by norm_num) pekarVacuumNumberInput)
      (ψ.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) x) = _
  rw [hv,pekarVacuumNumberInput_embedding,map_smul]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons Spatial.Operators

/-- Actual original weighted product-state pairing, using the retained number graph. -/
theorem pekarProductFormInput_weighted_field_pairing
    (m : ∀ n, Coordinates (n+1) → ℂ) (hm : ∀ n, Measurable (m n))
    (r : ℝ) (hr : 0 ≤ r) (hb : ∀ n, ∀ᵐ K ∂sectorMeasure (n+1), ‖m n K‖ ≤ r)
    (hp : ∀ n (τ : Equiv.Perm (Fin n)) K,
      m n (coordinatePermutation (n+1) (extendSpectator n τ) K)=m n K)
    (ψ : StrongCoupling.Analysis.Sobolev.WeakSpace 1) (t : PhononNumberFormGraph) (g : OneBoson) :
    weightedFullAnnihilationForm m hm hr hb hp g (pekarProductFormInput ψ t) (pekarProductFormInput ψ t)=
      ∫ x, (star (ψ.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1) x)*ψ.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1) x)*
        inner ℂ (numberDomainEmbedding (1/2) (by norm_num) t)
          (configurationWeightedAnnihilationHalfMap m hm hr hb hp (StrongCoupling.Analysis.Sobolev.lpTranslation 2 x g) t) := by
  rw [weightedFullAnnihilationForm_apply,pekarProductFormInput_numberMap,
    ← freeFormNumberMap_ambient,pekarProductFormInput_numberMap,
    configurationWeightedTranslatedAnnihilation_product_pairing]

/-- The exact finite added-coordinate weighted coherent pairing is the
ordinary original pairing with the actual bounded multiplier applied to eta. -/
theorem pekarCoherentProduct_addedWeight_pairing (b : Spatial.EuclideanSpace3 → ℝ)
    (hm : Measurable b) (r : ℝ) (hr : 0 ≤ r) (hb : ∀ y, |b y| ≤ r)
    (α : ℝ) (ψ : StrongCoupling.Analysis.Sobolev.WeakSpace 1) (η g : OneBoson) :
    weightedFullAnnihilationForm (addedCoordinateRealWeight b) (addedCoordinateRealWeight_measurable b hm)
      hr (addedCoordinateRealWeight_bound b hb) (addedCoordinateRealWeight_permutation b) g
      (pekarCoherentProductFormInput α ψ η) (pekarCoherentProductFormInput α ψ η)=
    weightedFullAnnihilationForm unitConfigurationWeight unitConfigurationWeight_measurable
      (by norm_num : (0:ℝ) ≤ 1) unitConfigurationWeight_bound unitConfigurationWeight_permutation g
      (pekarCoherentProductFormInput α ψ (realWeightedSmearing b hm hb η))
      (pekarCoherentProductFormInput α ψ (realWeightedSmearing b hm hb η)) := by
  rw [pekarCoherentProductFormInput_field_pairing]
  change weightedFullAnnihilationForm _ _ _ _ _ g
    (pekarProductFormInput ψ (pekarCoherentNumberInput ((α:ℂ) • η)))
    (pekarProductFormInput ψ (pekarCoherentNumberInput ((α:ℂ) • η)))=_
  rw [pekarProductFormInput_weighted_field_pairing]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [addedCoordinateRealWeight_halfMap b hm hr hb,pekarCoherentNumberInput_annihilation]
  simp only [inner_smul_right,inner_self_eq_norm_sq_to_K,pekarCoherentNumberInput_norm,
    one_pow,map_one,mul_one]
  rw [realWeightedSmearing_inner b hm hb]

/-- same native singular limits preserve that exact original pairing. -/
theorem pekarCoherentProduct_addedWeight_singular (b : Spatial.EuclideanSpace3 → ℝ)
    (hm : Measurable b) (r : ℝ) (hr : 0 ≤ r) (hb : ∀ y, |b y| ≤ r)
    (α : ℝ) (ha : 1 ≤ α) (ψ : StrongCoupling.Analysis.Sobolev.WeakSpace 1) (η : OneBoson) :
    let V := alphaFullFormGraphMap α (by linarith) (pekarCoherentProductFormInput α ψ η)
    weightedFullAlphaSingularAnnihilationForm (addedCoordinateRealWeight b)
      (addedCoordinateRealWeight_measurable b hm) hr (addedCoordinateRealWeight_bound b hb)
      (addedCoordinateRealWeight_permutation b) α ha (dilationAmplitude (2*Real.pi)) V V =
      inner ℂ (StrongCoupling.Pekar.optimalField ψ) (realWeightedSmearing b hm hb η) := by
  let cv := dilationAmplitude (2*Real.pi)
  let w := pekarCoherentProductFormInput α ψ η
  let z := pekarCoherentProductFormInput α ψ (realWeightedSmearing b hm hb η)
  let T := alphaFullFormGraphMap α (by linarith : α ≠ 0)
  have hw := weightedFullAlphaAnnihilationForm_diagonal_nat_tendsto (addedCoordinateRealWeight b)
    (addedCoordinateRealWeight_measurable b hm) r hr (addedCoordinateRealWeight_bound b hb)
    (addedCoordinateRealWeight_permutation b) α ha cv (T w)
  have hz := weightedFullAlphaAnnihilationForm_diagonal_nat_tendsto unitConfigurationWeight
    unitConfigurationWeight_measurable 1 (by norm_num : (0:ℝ) ≤ 1)
    unitConfigurationWeight_bound unitConfigurationWeight_permutation α ha cv (T z)
  have hfinite (n : ℕ) : weightedFullAlphaAnnihilationForm (addedCoordinateRealWeight b)
      (addedCoordinateRealWeight_measurable b hm) hr (addedCoordinateRealWeight_bound b hb)
      (addedCoordinateRealWeight_permutation b) α ha
      (physicalInverseNormCutoffSmearing cv (positiveNatCutoff n).val (positiveNatCutoff n).property) (T w) (T w)=
      weightedFullAlphaAnnihilationForm unitConfigurationWeight unitConfigurationWeight_measurable
      (by norm_num : (0:ℝ) ≤ 1) unitConfigurationWeight_bound unitConfigurationWeight_permutation α ha
      (physicalInverseNormCutoffSmearing cv (positiveNatCutoff n).val (positiveNatCutoff n).property) (T z) (T z) := by
    rw [weightedFullAlphaAnnihilationForm_original_input,weightedFullAlphaAnnihilationForm_original_input]
    exact congrArg (fun v : ℂ => ((α⁻¹:ℝ):ℂ)*v)
      (pekarCoherentProduct_addedWeight_pairing b hm r hr hb α ψ η _)
  have hlim := tendsto_nhds_unique (hw.congr' (Eventually.of_forall hfinite)) hz
  exact hlim.trans (pekarCoherentSingularValue_eq α ha ψ (realWeightedSmearing b hm hb η))

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons Spatial.Operators

/-- The original weighted singular annihilator vanishes on the original
vacuum product, by its own finite-cutoff limits. -/
theorem pekarVacuumProduct_addedWeight_singular (b : Spatial.EuclideanSpace3 → ℝ)
    (hm : Measurable b) (r : ℝ) (hr : 0 ≤ r) (hb : ∀ y, |b y| ≤ r)
    (α : ℝ) (ha : 1 ≤ α) (c : ℝ) (ψ : StrongCoupling.Analysis.Sobolev.WeakSpace 1) :
    let T := alphaFullFormGraphMap α (by linarith : α ≠ 0)
    let u := pekarProductFormInput ψ pekarVacuumNumberInput
    weightedFullAlphaSingularAnnihilationForm (addedCoordinateRealWeight b)
      (addedCoordinateRealWeight_measurable b hm) hr (addedCoordinateRealWeight_bound b hb)
      (addedCoordinateRealWeight_permutation b) α ha c (T u) (T u)=0 := by
  let T := alphaFullFormGraphMap α (by linarith : α ≠ 0)
  let u := pekarProductFormInput ψ pekarVacuumNumberInput
  have hf (g : OneBoson) : weightedFullAnnihilationForm (addedCoordinateRealWeight b)
      (addedCoordinateRealWeight_measurable b hm) hr (addedCoordinateRealWeight_bound b hb)
      (addedCoordinateRealWeight_permutation b) g u u=0 := by
    rw [pekarProductFormInput_weighted_field_pairing]
    simp only [addedCoordinateRealWeight_halfMap b hm hr hb,
      pekarVacuumNumberInput_annihilation,inner_zero_right,mul_zero,integral_zero]
  have ht := weightedFullAlphaAnnihilationForm_diagonal_nat_tendsto (addedCoordinateRealWeight b)
    (addedCoordinateRealWeight_measurable b hm) r hr (addedCoordinateRealWeight_bound b hb)
    (addedCoordinateRealWeight_permutation b) α ha c (T u)
  have he (n : ℕ) : weightedFullAlphaAnnihilationForm (addedCoordinateRealWeight b)
      (addedCoordinateRealWeight_measurable b hm) hr (addedCoordinateRealWeight_bound b hb)
      (addedCoordinateRealWeight_permutation b) α ha
      (physicalInverseNormCutoffSmearing c (positiveNatCutoff n).val (positiveNatCutoff n).property)
      (T u) (T u)=0 := by
    rw [weightedFullAlphaAnnihilationForm_original_input,hf,mul_zero]
  exact tendsto_nhds_unique (ht.congr' (Eventually.of_forall he)) tendsto_const_nhds

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons

/-- The native weighted one-boson pairing equals the literal reference score
integral, hence the source's exact three-dimensional calibration. -/
theorem pekarScoreSquare_inner_calibration :
    inner ℂ StrongCoupling.Pekar.centeredField (realWeightedSmearing pekarScoreSquare
      pekarScoreSquare_measurable pekarScoreSquare_bound StrongCoupling.Pekar.centeredField) =
      ((3/(4*StrongCoupling.Pekar.fieldTranslationGramConstant) : ℝ) : ℂ) := by
  rw [L2.inner_def]
  have hi := (integrable_pekarReferenceMeasure_iff
    (fun y => ‖pekarTranslationScoreVector y‖^2)).mp
      integrable_pekarTranslationScoreVector_sq_reference
  have he : (∫ y, inner ℂ (StrongCoupling.Pekar.centeredField y)
      ((realWeightedSmearing pekarScoreSquare pekarScoreSquare_measurable
        pekarScoreSquare_bound StrongCoupling.Pekar.centeredField) y)) =
      ∫ y, ((‖pekarTranslationScoreVector y‖^2 *
        (pekarFieldConvolutionRepresentative y)^2 : ℝ) : ℂ) := by
    apply integral_congr_ae
    filter_upwards [realWeightedSmearing_ae pekarScoreSquare pekarScoreSquare_measurable
      pekarScoreSquare_bound StrongCoupling.Pekar.centeredField,pekarChosenField_ae_convolution] with y hw hf
    rw [hw,hf]
    simp only [RCLike.inner_apply,pekarScoreSquare,Complex.conj_ofReal,
      Complex.ofReal_mul,Complex.ofReal_pow]
    ring
  rw [he,integral_complex_ofReal]
  congr 1
  rw [← integral_pekarReferenceMeasure]
  exact integral_pekarTranslationScoreVector_sq_reference

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons Spatial.Operators

/-- The scalar potential is calibrated using the original vacuum product,
original coherent pairing and the same singular Weyl identity. -/
theorem pekarScoreSquareScalarPotential_reference :
    (∫ x, pekarScoreSquareScalarPotential (dilationAmplitude (2*Real.pi)) x *
      ((‖StrongCoupling.Pekar.centeredMinimizer.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1) x‖^2 : ℝ) : ℂ)) =
      ((3/(4*StrongCoupling.Pekar.fieldTranslationGramConstant) : ℝ) : ℂ) := by
  let ψ := StrongCoupling.Pekar.centeredMinimizer
  let u := pekarProductFormInput ψ pekarVacuumNumberInput
  have hw := pekarScoreSquareFullAlphaSingular_weyl 1 (by norm_num)
    (dilationAmplitude (2*Real.pi)) u
  rw [constantWeyl_pekarVacuumProduct] at hw
  have hz := pekarVacuumProduct_addedWeight_singular pekarScoreSquare pekarScoreSquare_measurable
    pekarScoreSquareBound pekarScoreSquareBound_nonneg pekarScoreSquare_bound
    1 (by norm_num) (dilationAmplitude (2*Real.pi)) ψ
  have hc := pekarCoherentProduct_addedWeight_singular pekarScoreSquare pekarScoreSquare_measurable
    pekarScoreSquareBound pekarScoreSquareBound_nonneg pekarScoreSquare_bound
    1 (by norm_num) ψ StrongCoupling.Pekar.centeredField
  change _ = _ + _ at hw
  rw [hz,zero_add] at hw
  have he : (∫ x, pekarScoreSquareScalarPotential (dilationAmplitude (2*Real.pi)) x *
      ((‖u.val x‖^2 : ℝ) : ℂ)) =
      ∫ x, pekarScoreSquareScalarPotential (dilationAmplitude (2*Real.pi)) x *
        ((‖ψ.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1) x‖^2 : ℝ) : ℂ) := by
    apply integral_congr_ae
    filter_upwards [residualElectronBasisLift_ae
      (numberDomainEmbedding (1/2) (by norm_num) pekarVacuumNumberInput)
      (ψ.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))] with x hx
    change _ * ((‖residualElectronBasisLift _ _ x‖^2 : ℝ) : ℂ) = _
    rw [hx,pekarVacuumNumberInput_embedding,norm_smul,vacuum_norm,mul_one]
  rw [he] at hw
  exact hw.symm.trans (hc.trans pekarScoreSquare_inner_calibration)

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons Spatial.Operators

/-- Exact displaced evaluation on the same original physical form domain. -/
theorem pekarScoreSquareFullSingular_displaced (α : ℝ) (ha : 1 ≤ α) (c : ℝ)
    (Ψ : FreeFormDomain) :
    let T := alphaFullFormGraphMap α (by linarith : α ≠ 0)
    let w := pekarDisplacedFormInput α Ψ
    weightedFullAlphaSingularAnnihilationForm (addedCoordinateRealWeight pekarScoreSquare)
      (addedCoordinateRealWeight_measurable pekarScoreSquare pekarScoreSquare_measurable)
      pekarScoreSquareBound_nonneg (addedCoordinateRealWeight_bound pekarScoreSquare pekarScoreSquare_bound)
      (addedCoordinateRealWeight_permutation pekarScoreSquare) α ha c (T Ψ) (T Ψ) =
    weightedFullAlphaSingularAnnihilationForm (addedCoordinateRealWeight pekarScoreSquare)
      (addedCoordinateRealWeight_measurable pekarScoreSquare pekarScoreSquare_measurable)
      pekarScoreSquareBound_nonneg (addedCoordinateRealWeight_bound pekarScoreSquare pekarScoreSquare_bound)
      (addedCoordinateRealWeight_permutation pekarScoreSquare) α ha c (T w) (T w) +
      ∫ x, pekarScoreSquareScalarPotential c x*((‖w.val x‖^2 : ℝ) : ℂ) := by
  have h := pekarScoreSquareFullAlphaSingular_weyl α ha c (pekarDisplacedFormInput α Ψ)
  rw [pekarDisplacedFormInput_inverse] at h
  exact h

end Spatial.Analysis

end
end
