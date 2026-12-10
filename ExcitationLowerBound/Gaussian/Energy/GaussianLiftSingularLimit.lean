import ExcitationLowerBound.Envelope.BroadEnvelopeLowerTransfer
import ExcitationLowerBound.Gaussian.Energy.AddedWeightCutoffWeyl
import ExcitationLowerBound.Gaussian.Energy.GaussianLiftWeightedPairing
import ExcitationLowerBound.Gaussian.Energy.PekarScoreSquareCutoffWeyl
import StrongCoupling.Analysis.Sobolev.FiniteMeasure
import StrongCoupling.Analysis.Sobolev.Test
import StrongCoupling.Analysis.Sobolev.WeakGraph
import StrongCoupling.Classical.Minimizers.Centered
import StrongCoupling.Spatial.Analysis.L2Quotient
import StrongCoupling.Spatial.Analysis.SmoothTestDensity
import StrongCoupling.Spatial.Energy.UltravioletCutoffNorms
import StrongCoupling.Spatial.Energy.WeightedFiberCutoffForms
import StrongCoupling.Spatial.Energy.WeightedFullSpaceSingularLimit

/-!
# Gaussian Lift Singular Limit
-/

section

noncomputable section
open MeasureTheory Filter
namespace Spatial.Analysis
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma boundedPotentialExpectation_integrable (V : Spatial.EuclideanSpace3 → ℂ)
    (hV : Measurable V) (C : ℝ) (hb : ∀ x, ‖V x‖ ≤ C)
    (U : Lp H 2 (volume : Measure Spatial.EuclideanSpace3)) :
    Integrable (fun x => V x * ((‖U x‖ ^ 2 : ℝ) : ℂ)) volume := by
  have hU : Integrable (fun x => ‖U x‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp U).aestronglyMeasurable).mp (Lp.memLp U)
  have hm : AEStronglyMeasurable (fun x => V x * ((‖U x‖ ^ 2 : ℝ) : ℂ)) volume :=
    hV.aestronglyMeasurable.mul (Complex.continuous_ofReal.comp_aestronglyMeasurable
      ((Lp.memLp U).aestronglyMeasurable.norm.pow 2))
  have hbound : ∀ᵐ x ∂(volume : Measure Spatial.EuclideanSpace3),
      ‖V x * ((‖U x‖ ^ 2 : ℝ) : ℂ)‖ ≤ C * ‖U x‖ ^ 2 := by
    apply Eventually.of_forall
    intro x
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_right (hb x) (sq_nonneg _)
  exact (hU.const_mul C).mono' hm hbound

lemma boundedPotentialExpectation_norm_le (V : Spatial.EuclideanSpace3 → ℂ)
    (C : ℝ) (hb : ∀ x, ‖V x‖ ≤ C)
    (U : Lp H 2 (volume : Measure Spatial.EuclideanSpace3)) :
    ‖∫ x, V x * ((‖U x‖ ^ 2 : ℝ) : ℂ) ∂volume‖ ≤ C * ‖U‖ ^ 2 := by
  have hU : Integrable (fun x => ‖U x‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp U).aestronglyMeasurable).mp (Lp.memLp U)
  calc
    _ ≤ ∫ x, C * ‖U x‖ ^ 2 ∂volume :=
      norm_integral_le_of_norm_le (hU.const_mul C) (Eventually.of_forall (fun x => by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
        exact mul_le_mul_of_nonneg_right (hb x) (sq_nonneg _)))
    _ = C * ‖U‖ ^ 2 := by rw [integral_const_mul, ← l2_norm_sq (𝕜 := ℂ)]

lemma boundedPotentialExpectation_sub_norm_le (V W : Spatial.EuclideanSpace3 → ℂ)
    (hV : Measurable V) (hW : Measurable W) (CV CW ε : ℝ)
    (hbV : ∀ x, ‖V x‖ ≤ CV) (hbW : ∀ x, ‖W x‖ ≤ CW)
    (hb : ∀ x, ‖V x - W x‖ ≤ ε)
    (U : Lp H 2 (volume : Measure Spatial.EuclideanSpace3)) :
    ‖(∫ x, V x * ((‖U x‖ ^ 2 : ℝ) : ℂ) ∂volume) -
      (∫ x, W x * ((‖U x‖ ^ 2 : ℝ) : ℂ) ∂volume)‖ ≤ ε * ‖U‖ ^ 2 := by
  rw [← integral_sub (boundedPotentialExpectation_integrable V hV CV hbV U)
    (boundedPotentialExpectation_integrable W hW CW hbW U)]
  simp_rw [← sub_mul]
  exact boundedPotentialExpectation_norm_le (fun x => V x - W x) ε hb U

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma pekarScoreSquareScalarCutoff_continuous (c L : ℝ) (hL : 0 < L) :
    Continuous (pekarScoreSquareScalarCutoff c L hL) := by
  have he : pekarScoreSquareScalarCutoff c L hL =
      (fun x => (c : ℂ) * sobolevInverseRadiusCutoffPotential L pekarScoreSquareH2 x) := by
    funext x
    exact sobolevInverseRadiusCutoffPotential_original_pairing c L hL pekarScoreSquareH2 x
  rw [he]
  exact continuous_const.mul (inverseFourierPairingPotential_continuous _
    (inverseRadiusFourierCutoffSymbol_integrable L pekarScoreSquareH2))

lemma pekarScoreSquareScalarCutoff_bounded (c L : ℝ) (hL : 0 < L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖pekarScoreSquareScalarCutoff c L hL x‖ ≤ C := by
  refine ⟨‖physicalInverseNormCutoffSmearing c L hL‖ *
    ‖pekarScoreSquareH2.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 2)‖, by positivity, ?_⟩
  intro x
  simpa only [pekarScoreSquareScalarCutoff, LinearIsometry.norm_map] using
    norm_inner_le_norm (StrongCoupling.Analysis.Sobolev.lpTranslation 2 x (physicalInverseNormCutoffSmearing c L hL))
      (pekarScoreSquareH2.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 2))

lemma pekarScoreSquareScalarPotential_expectation_integrable (c : ℝ)
    (U : Lp H 2 (volume : Measure Spatial.EuclideanSpace3)) :
    Integrable (fun x => pekarScoreSquareScalarPotential c x * ((‖U x‖ ^ 2 : ℝ) : ℂ)) volume := by
  obtain ⟨C, hC, hb⟩ := pekarScoreSquareScalarPotential_bounded c
  exact boundedPotentialExpectation_integrable _ (pekarScoreSquareScalarPotential_continuous c).measurable C hb U

lemma pekarScoreSquareScalarCutoff_expectation_integrable (c L : ℝ) (hL : 0 < L)
    (U : Lp H 2 (volume : Measure Spatial.EuclideanSpace3)) :
    Integrable (fun x => pekarScoreSquareScalarCutoff c L hL x * ((‖U x‖ ^ 2 : ℝ) : ℂ)) volume := by
  obtain ⟨C, hC, hb⟩ := pekarScoreSquareScalarCutoff_bounded c L hL
  exact boundedPotentialExpectation_integrable _ (pekarScoreSquareScalarCutoff_continuous c L hL).measurable C hb U

/-- Scalar cutoff convergence controls every original electron/Fock L2 state. -/
theorem exists_pekarScoreSquareScalarExpectation_error_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c L : ℝ) (hL : 0 < L)
      (U : Lp H 2 (volume : Measure Spatial.EuclideanSpace3)),
      ‖(∫ x, pekarScoreSquareScalarCutoff c L hL x * ((‖U x‖ ^ 2 : ℝ) : ℂ) ∂volume) -
        (∫ x, pekarScoreSquareScalarPotential c x * ((‖U x‖ ^ 2 : ℝ) : ℂ) ∂volume)‖ ≤
        (C * |c| * L ^ (-(3 : ℝ) / 2)) * ‖U‖ ^ 2 := by
  obtain ⟨C, hC, hb⟩ := exists_pekarScoreSquareScalarCutoff_error_bound
  refine ⟨C, hC, ?_⟩
  intro c L hL U
  obtain ⟨CV, _, hV⟩ := pekarScoreSquareScalarCutoff_bounded c L hL
  obtain ⟨CW, _, hW⟩ := pekarScoreSquareScalarPotential_bounded c
  exact boundedPotentialExpectation_sub_norm_le _ _
    (pekarScoreSquareScalarCutoff_continuous c L hL).measurable
    (pekarScoreSquareScalarPotential_continuous c).measurable CV CW _ hV hW (hb c L hL) U

lemma pekarScoreSquareScalarExpectation_tendsto {ι : Type*} {l : Filter ι}
    (c : ℝ) (L : ι → ℝ) (hL : ∀ i, 0 < L i) (ht : Tendsto L l atTop)
    (U : Lp H 2 (volume : Measure Spatial.EuclideanSpace3)) :
    Tendsto (fun i => ∫ x, pekarScoreSquareScalarCutoff c (L i) (hL i) x *
      ((‖U x‖ ^ 2 : ℝ) : ℂ) ∂volume) l
      (𝓝 (∫ x, pekarScoreSquareScalarPotential c x * ((‖U x‖ ^ 2 : ℝ) : ℂ) ∂volume)) := by
  obtain ⟨C, hC, hb⟩ := exists_pekarScoreSquareScalarExpectation_error_bound (H := H)
  have hp : Tendsto (fun i => (L i) ^ (-(3 : ℝ) / 2)) l (𝓝 0) := by
    simpa only [Function.comp_def, neg_div] using
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 2)).comp ht
  have hz : Tendsto (fun i => C * |c| * (L i) ^ (-(3 : ℝ) / 2) * ‖U‖ ^ 2) l (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using (hp.const_mul (C * |c|)).mul_const (‖U‖ ^ 2)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero (fun i => norm_nonneg _) (fun i => hb c (L i) (hL i) U) hz

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons Spatial.Operators
local notation "m" => addedCoordinateRealWeight pekarScoreSquare
local notation "hm" => addedCoordinateRealWeight_measurable pekarScoreSquare pekarScoreSquare_measurable
local notation "hb" => addedCoordinateRealWeight_bound pekarScoreSquare pekarScoreSquare_bound
local notation "hp" => addedCoordinateRealWeight_permutation pekarScoreSquare
local notation "hr" => pekarScoreSquareBound_nonneg

/-- Literal singular weighted Weyl identity with the actual fixed bounded scalar
potential, proved by native form limits and uniform regularized scalar convergence. -/
theorem pekarScoreSquareFullAlphaSingular_weyl (α : ℝ) (ha : 1 ≤ α)
    (c : ℝ) (u : FreeFormDomain) :
    let T := alphaFullFormGraphMap α (by linarith : α ≠ 0)
    let v := constantWeylFormInput ((α : ℂ) • StrongCoupling.Pekar.centeredField) u
    weightedFullAlphaSingularAnnihilationForm m hm hr hb hp α ha c (T v) (T v) =
      weightedFullAlphaSingularAnnihilationForm m hm hr hb hp α ha c (T u) (T u) +
        ∫ x : Spatial.EuclideanSpace3,
          pekarScoreSquareScalarPotential c x * ((‖u.val x‖ ^ 2 : ℝ) : ℂ) := by
  let T := alphaFullFormGraphMap α (by linarith : α ≠ 0)
  let v := constantWeylFormInput ((α : ℂ) • StrongCoupling.Pekar.centeredField) u
  have hv := weightedFullAlphaAnnihilationForm_diagonal_nat_tendsto m hm
    pekarScoreSquareBound hr hb hp α ha c (T v)
  have hu := weightedFullAlphaAnnihilationForm_diagonal_nat_tendsto m hm
    pekarScoreSquareBound hr hb hp α ha c (T u)
  have ht : Tendsto (fun n : ℕ => (positiveNatCutoff n).val) atTop atTop := by
    change Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop
    exact tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hs := pekarScoreSquareScalarExpectation_tendsto c
    (fun n : ℕ => (positiveNatCutoff n).val) (fun n => (positiveNatCutoff n).property) ht u.val
  have he (n : ℕ) := pekarScoreSquareFullAlphaCutoff_weyl α ha c
    (positiveNatCutoff n).val (positiveNatCutoff n).property u
  exact tendsto_nhds_unique (hv.congr' (Eventually.of_forall he)) (hu.add hs)

end Spatial.Analysis

end
end

section

/-! Ordinary inverse-integral representatives of the actual sharp ultraviolet
cutoff, with the physical Fourier normalization. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace ENNReal Classical ComplexConjugate
namespace Spatial.Analysis

/-- Finite Fourier support upgrades the existing cutoff L² class to L¹. -/
theorem inverseNormCutoff_integrable (c L : ℝ) (hL : 0 < L) :
    Integrable (fun k : Spatial.EuclideanSpace3 => (SpatialInteraction.cutoffFormFactor c L k : ℂ)) volume := by
  let s := Metric.closedBall (0 : Spatial.EuclideanSpace3) L
  let : IsFiniteMeasure ((volume : Measure Spatial.EuclideanSpace3).restrict s) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
  have hi : IntegrableOn (fun k => (SpatialInteraction.cutoffFormFactor c L k : ℂ)) s volume :=
    (Lp.integrableOn_of_finiteMeasureRestriction volume 2 (by norm_num) s
      (SpatialInteraction.cutoffFormFactorL2 c L hL)).congr
      (ae_restrict_of_ae (SpatialInteraction.cutoffFormFactorL2_ae c L hL))
  have he : s.indicator (fun k => (SpatialInteraction.cutoffFormFactor c L k : ℂ)) =
      (fun k => (SpatialInteraction.cutoffFormFactor c L k : ℂ)) := by
    funext k
    by_cases hk : k ∈ s
    · exact indicator_of_mem hk _
    · have hn : ¬ ‖k‖ ≤ L := by simpa [s,Metric.mem_closedBall,dist_zero_right] using hk
      simp [indicator_of_notMem hk,SpatialInteraction.cutoffFormFactor,hn]
  rw [← he]
  exact hi.integrable_indicator measurableSet_closedBall

/-- The bounded continuous physical representative, without a false L¹ claim
for its spatial inverse transform. -/
def inverseNormCutoffRepresentative (c L : ℝ) : Spatial.EuclideanSpace3 → ℂ :=
  physicalFourierInvIntegral (fun k => (SpatialInteraction.cutoffFormFactor c L k : ℂ))

theorem inverseNormCutoffRepresentative_continuous (c L : ℝ) (hL : 0 < L) :
    Continuous (inverseNormCutoffRepresentative c L) :=
  physicalFourierInvIntegral_continuous _ (inverseNormCutoff_integrable c L hL)

theorem inverseNormCutoffRepresentative_bounded (c L : ℝ) (hL : 0 < L) :
    Bornology.IsBounded (range (inverseNormCutoffRepresentative c L)) :=
  physicalFourierInvIntegral_bounded _ (inverseNormCutoff_integrable c L hL)

theorem inverseNormCutoffRepresentative_ae (c L : ℝ) (hL : 0 < L) :
    inverseNormCutoffRepresentative c L =ᵐ[volume]
      physicalFourierUnitary.symm (SpatialInteraction.cutoffFormFactorL2 c L hL) := by
  have h := physicalFourierInvIntegral_compat _ (inverseNormCutoff_integrable c L hL)
    (SpatialInteraction.cutoffFormFactor_memLp c L hL)
  have he : (SpatialInteraction.cutoffFormFactor_memLp c L hL).toLp
      (fun k => (SpatialInteraction.cutoffFormFactor c L k : ℂ)) =
      SpatialInteraction.cutoffFormFactorL2 c L hL := by
    apply Lp.ext
    exact (SpatialInteraction.cutoffFormFactor_memLp c L hL).coeFn_toLp.trans
      (SpatialInteraction.cutoffFormFactorL2_ae c L hL).symm
  simpa only [he,inverseNormCutoffRepresentative] using h

theorem inverseNormCutoffRepresentative_even (c L : ℝ) (x : Spatial.EuclideanSpace3) :
    inverseNormCutoffRepresentative c L (-x) = inverseNormCutoffRepresentative c L x := by
  change (dilationAmplitude (2*Real.pi) : ℂ) * (∫ k, physicalPhase (-(-x)) k * (SpatialInteraction.cutoffFormFactor c L k : ℂ)) =
    (dilationAmplitude (2*Real.pi) : ℂ) * (∫ k, physicalPhase (-x) k * (SpatialInteraction.cutoffFormFactor c L k : ℂ))
  apply congrArg (fun z : ℂ => (dilationAmplitude (2*Real.pi) : ℂ) * z)
  have h := (Measure.measurePreserving_neg (volume : Measure Spatial.EuclideanSpace3)).integral_comp
    (MeasurableEquiv.neg Spatial.EuclideanSpace3).measurableEmbedding
    (fun k => physicalPhase (-x) k * (SpatialInteraction.cutoffFormFactor c L k : ℂ))
  calc
    _ = ∫ k : Spatial.EuclideanSpace3, physicalPhase (-x) (-k) * (SpatialInteraction.cutoffFormFactor c L (-k) : ℂ) := by
      apply integral_congr_ae
      filter_upwards [] with k
      simp [physicalPhase,SpatialInteraction.cutoffFormFactor,SpatialInteraction.fiberFormFactor]
    _ = _ := h

theorem inverseNormCutoffRepresentative_conj (c L : ℝ) (x : Spatial.EuclideanSpace3) :
    star (inverseNormCutoffRepresentative c L x) = inverseNormCutoffRepresentative c L x := by
  have hc : star (inverseNormCutoffRepresentative c L x) = inverseNormCutoffRepresentative c L (-x) := by
    change conj ((dilationAmplitude (2*Real.pi) : ℂ) *
      (∫ k, physicalPhase (-x) k * (SpatialInteraction.cutoffFormFactor c L k : ℂ))) =
      (dilationAmplitude (2*Real.pi) : ℂ) *
      (∫ k, physicalPhase (-(-x)) k * (SpatialInteraction.cutoffFormFactor c L k : ℂ))
    rw [map_mul,Complex.conj_ofReal,← integral_conj]
    apply congrArg (fun z : ℂ => (dilationAmplitude (2*Real.pi) : ℂ) * z)
    apply integral_congr_ae
    filter_upwards [] with k
    simp [physicalPhase,← Complex.exp_conj]
  exact hc.trans (inverseNormCutoffRepresentative_even c L x)

/-- Physical unitarity transfers the exact normalized Fourier norm. -/
theorem normalizedInverseNormCutoffPhysical_norm_sq (L : ℝ) (hL : 0 < L) :
    ‖physicalFourierUnitary.symm
      (SpatialInteraction.cutoffFormFactorL2 (dilationAmplitude (2*Real.pi)) L hL)‖^2 =
      L/(2*Real.pi^2) := by
  rw [LinearIsometryEquiv.norm_map,normalizedInverseNormCutoffClass_norm_sq]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory Filter
namespace Spatial.Analysis
open Spatial.Bosons

/-- The scalar cutoff is the literal real spatial regularized convolution,
with the source's actual Fourier-normalized cutoff representative. -/
theorem pekarScoreSquareScalarCutoff_regularized_convolution (c L : ℝ) (hL : 0 < L)
    (x : Spatial.EuclideanSpace3) :
    pekarScoreSquareScalarCutoff c L hL x =
      ∫ y : Spatial.EuclideanSpace3,
        inverseNormCutoffRepresentative c L (y - x) *
          ((‖pekarTranslationScoreVector y‖ ^ 2 : ℝ) : ℂ) * StrongCoupling.Pekar.centeredField y := by
  rw [pekarScoreSquareScalarCutoff_original_integral]
  have hr : physicalInverseNormCutoffSmearing c L hL =ᵐ[volume]
      inverseNormCutoffRepresentative c L :=
    Filter.EventuallyEq.symm (inverseNormCutoffRepresentative_ae c L hL)
  have hs := (measurePreserving_sub_right (volume : Measure Spatial.EuclideanSpace3) x).quasiMeasurePreserving.ae hr
  apply integral_congr_ae
  filter_upwards [StrongCoupling.Analysis.Sobolev.lpTranslation_ae 2 x (physicalInverseNormCutoffSmearing c L hL), hs] with y ht hy
  rw [ht, hy]
  have hc : (starRingEnd ℂ) (inverseNormCutoffRepresentative c L (y - x)) =
      inverseNormCutoffRepresentative c L (y - x) := inverseNormCutoffRepresentative_conj c L (y - x)
  rw [hc]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons Spatial.Operators

lemma inner_operator_difference_bound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (A B : H →L[ℂ] H) (u : H) :
    ‖inner ℂ u (A u) - inner ℂ u (B u)‖ ≤ ‖A - B‖ * ‖u‖ ^ 2 := by
  rw [← inner_sub_right]
  change ‖inner ℂ u ((A - B) u)‖ ≤ _
  calc
    _ ≤ ‖u‖ * ‖(A - B) u‖ := norm_inner_le_norm _ _
    _ ≤ ‖u‖ * (‖A - B‖ * ‖u‖) :=
      mul_le_mul_of_nonneg_left ((A - B).le_opNorm u) (norm_nonneg _)
    _ = _ := by ring

/-- Original form-norm ultraviolet control gives the same bound for every
vector in a graph ball; no finite-dimensional basis is selected. -/
theorem weightedFullAlphaCutoff_diagonal_uniform_error
    (m : ∀ n, Coordinates (n+1) → ℂ) (hm : ∀ n, Measurable (m n))
    (r : ℝ) (hr : 0 ≤ r) (hb : ∀ n, ∀ᵐ K ∂sectorMeasure (n+1), ‖m n K‖ ≤ r)
    (hp : ∀ n (τ : Equiv.Perm (Fin n)) K,
      m n (coordinatePermutation (n+1) (extendSpectator n τ) K) = m n K)
    (α : ℝ) (ha : 1 ≤ α) (c R : ℝ) (hR : 0 < R)
    (L : PositiveCutoff) (hL : R ≤ L.val) (u : AlphaFullFormDomain α) :
    ‖weightedFullAlphaAnnihilationForm m hm hr hb hp α ha
        (physicalInverseNormCutoffSmearing c L.val L.property) u u -
      weightedFullAlphaSingularAnnihilationForm m hm hr hb hp α ha c u u‖ ≤
      weightedFullAlphaCutoffError r c R * ‖u‖ ^ 2 := by
  let A : AlphaFullFormDomain α →L[ℂ] AlphaFullFormDomain α := weightedFullAlphaCutoffOperator m hm hr hb hp α ha c L
  let B : AlphaFullFormDomain α →L[ℂ] AlphaFullFormDomain α := weightedFullAlphaSingularAnnihilationOperator m hm hr hb hp α ha c
  have he : ‖A - B‖ ≤ weightedFullAlphaCutoffError r c R :=
    weightedFullAlphaSingularAnnihilationOperator_error m hm hr hb hp α ha c R hR L hL
  simp only [weightedFullAlphaAnnihilationForm, weightedFullAlphaSingularAnnihilationForm,
    operatorBoundedForm_apply]
  change ‖inner ℂ u (A u) - inner ℂ u (B u)‖ ≤ _
  have hf : ‖inner ℂ u (A u) - inner ℂ u (B u)‖ ≤ ‖A - B‖ * ‖u‖ ^ 2 := by
    with_reducible exact inner_operator_difference_bound A B u
  exact hf.trans (mul_le_mul_of_nonneg_right he (sq_nonneg ‖u‖))

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons Spatial.Operators

/-- Native fiber form-norm control holds simultaneously for every graph input. -/
theorem weightedFiberCutoff_diagonal_uniform_error {J : Type*}
    (m : ∀ n, Coordinates (n+1) → ℂ) (hm : ∀ n, Measurable (m n))
    (r : ℝ) (hr : 0 ≤ r) (hb : ∀ n, ∀ᵐ K ∂sectorMeasure (n+1), ‖m n K‖ ≤ r)
    (hp : ∀ n (τ : Equiv.Perm (Fin n)) K,
      m n (coordinatePermutation (n+1) (extendSpectator n τ) K) = m n K)
    (B : HilbertBasis J ℂ OneBoson)
    (hinv : ∀ n x K, m n (configurationShift (n+1) x K) = m n K)
    (α : ℝ) (ha : 1 ≤ α) (c R : ℝ) (hR : 0 < R)
    (L : PositiveCutoff) (hL : R ≤ L.val) (u : AlphaMomentumNumberGraph B α) :
    ‖weightedFiberAnnihilationForm m hm hr hb hp B α ha
        (physicalInverseNormCutoffSmearing c L.val L.property) u u -
      weightedFiberSingularAnnihilationForm m hm hr hb hp B hinv α ha c u u‖ ≤
      weightedFiberCutoffError r c R * ‖u‖ ^ 2 := by
  let A := weightedFiberCutoffForm m hm hr hb hp B α ha c L
  let S := weightedFiberSingularAnnihilationForm m hm hr hb hp B hinv α ha c
  have he : ‖A - S‖ ≤ weightedFiberCutoffError r c R :=
    weightedFiberSingularAnnihilationForm_error m hm hr hb hp B hinv α ha c R hR L hL
  have hf : ‖A u u - S u u‖ ≤ ‖A - S‖ * ‖u‖ * ‖u‖ := by
    simpa only [sub_apply] using form_bound (A - S) u u
  calc
    _ ≤ ‖A - S‖ * ‖u‖ * ‖u‖ := hf
    _ ≤ weightedFiberCutoffError r c R * ‖u‖ * ‖u‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he (norm_nonneg _)) (norm_nonneg _)
    _ = _ := by ring

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons Spatial.Operators

/-- Actual source unweighted singular lift difference, on the full tube form
 domain. The same file exposes the general weighted identity, literal sharp
 coefficient expansion, actual bounded scalar potential and singular Weyl limit. -/
theorem gaussianLiftSingularLimit {J : Type*} (B : HilbertBasis J ℂ OneBoson)
    (α δ : ℝ) (ha : 1 ≤ α) (hδ : δ ≤ centerLiftTubeRadius)
    (hsmall : (α ^ 2)⁻¹ < collectiveCenterWorkingRadius / 4)
    (u : centerTubeFockSpace α δ) (hu : u.val ∈ (jointMomentumNumber B).domain)
    (c : ℝ) :
    let hα : 0 < α := lt_of_lt_of_le zero_lt_one ha
    let T := alphaFullFormGraphMap α (ne_of_gt hα)
    let v := gaussianLiftFormInput B α δ hα hδ u hu
    let U := fiberPhysicalGraphLift B α ha ⟨u.val, hu⟩
    weightedFullAlphaSingularAnnihilationForm unitConfigurationWeight unitConfigurationWeight_measurable
      (by norm_num : (0 : ℝ) ≤ 1) unitConfigurationWeight_bound unitConfigurationWeight_permutation α ha c (T v) (T v) =
      weightedFiberSingularAnnihilationForm unitConfigurationWeight unitConfigurationWeight_measurable
        (by norm_num : (0 : ℝ) ≤ 1) unitConfigurationWeight_bound unitConfigurationWeight_permutation B
        (fun n q K => rfl) α ha c U U -
      weightedFiberSingularAnnihilationForm (gaussianLiftOverlapFieldWeight α) (gaussianLiftOverlapFieldWeight_measurable α)
        (by norm_num : (0 : ℝ) ≤ 1) (fun n => ae_of_all _ (gaussianLiftOverlapFieldWeight_unit_bound α n))
        (gaussianLiftOverlapFieldWeight_permutation α) B
        (gaussianLiftOverlapFieldWeight_translation α hsmall) α ha c U U := by
  obtain ⟨N, hcut⟩ := centerTubeFockSpace_exists_cutoff α δ (lt_of_lt_of_le zero_lt_one ha) u
  exact gaussianLift_singular_annihilation_difference B α δ ha hδ hsmall u hu c N hcut

end Spatial.Analysis

end
end
