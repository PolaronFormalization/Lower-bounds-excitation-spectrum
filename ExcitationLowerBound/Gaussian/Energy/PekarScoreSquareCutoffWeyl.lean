import ExcitationLowerBound.Center.Partition.EmpiricalCenterWorkingIncrement
import ExcitationLowerBound.Envelope.BroadEnvelopeLowerTransfer
import ExcitationLowerBound.Gaussian.Energy.AddedWeightCutoffWeyl
import ExcitationLowerBound.Gaussian.Energy.SobolevInverseRadiusIntegrability
import StrongCoupling.Analysis.Sobolev.Test
import StrongCoupling.Analysis.Sobolev.WeakGraph
import StrongCoupling.Classical.Minimizers.Centered
import StrongCoupling.Spatial.Analysis.FourierIntegralCompatibility
import StrongCoupling.Spatial.Energy.FullSpaceMomentumProductCore

/-!
# Pekar Score Square Cutoff Weyl
-/

section

noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace Spatial.Analysis

/-- The unnormalized inverse integral matching a translated-smearing pairing. -/
def inverseFourierPairingPotential (f : Spatial.EuclideanSpace3 → ℂ)
    (x : Spatial.EuclideanSpace3) : ℂ :=
  ∫ k, physicalPhase (-x) k * f k

lemma inverseFourierPairingPotential_integrable (f : Spatial.EuclideanSpace3 → ℂ)
    (hf : Integrable f volume) (x : Spatial.EuclideanSpace3) :
    Integrable (fun k => physicalPhase (-x) k * f k) volume := by
  simpa only [smul_eq_mul] using physicalPhase_smul_integrable f hf (-x)

lemma inverseFourierPairingPotential_norm_le (f : Spatial.EuclideanSpace3 → ℂ)
    (hf : Integrable f volume) (x : Spatial.EuclideanSpace3) :
    ‖inverseFourierPairingPotential f x‖ ≤ ∫ k, ‖f k‖ ∂volume := by
  apply norm_integral_le_of_norm_le hf.norm
  exact Eventually.of_forall (fun k => by rw [norm_mul, physicalPhase_norm, one_mul])

lemma inverseFourierPairingPotential_sub (f g : Spatial.EuclideanSpace3 → ℂ)
    (hf : Integrable f volume) (hg : Integrable g volume) (x : Spatial.EuclideanSpace3) :
    inverseFourierPairingPotential f x - inverseFourierPairingPotential g x =
      inverseFourierPairingPotential (fun k => f k - g k) x := by
  unfold inverseFourierPairingPotential
  simp_rw [mul_sub]
  exact (integral_sub (inverseFourierPairingPotential_integrable f hf x)
    (inverseFourierPairingPotential_integrable g hg x)).symm

lemma inverseFourierPairingPotential_continuous (f : Spatial.EuclideanSpace3 → ℂ)
    (hf : Integrable f volume) : Continuous (inverseFourierPairingPotential f) := by
  apply continuous_iff_seqContinuous.mpr
  intro p x hp
  apply tendsto_integral_of_dominated_convergence (fun k => ‖f k‖)
    (fun n => (inverseFourierPairingPotential_integrable f hf (p n)).1) hf.norm
  · intro n
    exact Eventually.of_forall (fun k => by rw [norm_mul, physicalPhase_norm, one_mul])
  · apply Eventually.of_forall
    intro k
    have hc : Continuous (fun y : Spatial.EuclideanSpace3 => physicalPhase (-y) k * f k) :=
      (physicalPhase_joint_continuous.comp (continuous_neg.prodMk continuous_const)).mul continuous_const
    exact hc.continuousAt.tendsto.comp hp

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace Spatial.Analysis

def inverseRadiusFourierCutoffSymbol (L : ℝ) (u : Spatial.OnePhonon)
    (k : Spatial.EuclideanSpace3) : ℂ :=
  if ‖k‖ ≤ L then inverseRadiusFourierSymbol u k else 0

lemma inverseRadiusFourierCutoffSymbol_integrable (L : ℝ) (g : StrongCoupling.Analysis.Sobolev.WeakSpace 2) :
    Integrable (inverseRadiusFourierCutoffSymbol L (g.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 2))) volume := by
  change Integrable ({k : Spatial.EuclideanSpace3 | ‖k‖ ≤ L}.indicator
    (inverseRadiusFourierSymbol (g.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 2)))) volume
  exact (inverseRadiusFourierSymbol_integrable g).indicator
    (measurableSet_le measurable_norm measurable_const)

lemma inverseRadiusFourierCutoffSymbol_error_norm (L : ℝ) (u : Spatial.OnePhonon)
    (k : Spatial.EuclideanSpace3) :
    ‖inverseRadiusFourierCutoffSymbol L u k - inverseRadiusFourierSymbol u k‖ =
      inverseRadiusFourierTail L u k := by
  by_cases hk : ‖k‖ ≤ L
  · simp only [inverseRadiusFourierCutoffSymbol, ite_eq_left hk, sub_self, norm_zero,
      inverseRadiusFourierTail, ite_eq_right (not_lt.mpr hk)]
  · simp only [inverseRadiusFourierCutoffSymbol, ite_eq_right hk, zero_sub, norm_neg,
      inverseRadiusFourierSymbol_norm, inverseRadiusFourierTail, ite_eq_left (lt_of_not_ge hk)]

/-- Original translated-pairing normalization, without an extra Fourier amplitude. -/
def sobolevInverseRadiusPotential (g : StrongCoupling.Analysis.Sobolev.WeakSpace 2) : Spatial.EuclideanSpace3 → ℂ :=
  inverseFourierPairingPotential (inverseRadiusFourierSymbol (g.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 2)))

def sobolevInverseRadiusCutoffPotential (L : ℝ) (g : StrongCoupling.Analysis.Sobolev.WeakSpace 2) : Spatial.EuclideanSpace3 → ℂ :=
  inverseFourierPairingPotential (inverseRadiusFourierCutoffSymbol L (g.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 2)))

lemma sobolevInverseRadiusPotential_continuous (g : StrongCoupling.Analysis.Sobolev.WeakSpace 2) :
    Continuous (sobolevInverseRadiusPotential g) :=
  inverseFourierPairingPotential_continuous _ (inverseRadiusFourierSymbol_integrable g)

lemma sobolevInverseRadiusPotential_bounded (g : StrongCoupling.Analysis.Sobolev.WeakSpace 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖sobolevInverseRadiusPotential g x‖ ≤ C := by
  refine ⟨∫ k, ‖inverseRadiusFourierSymbol (g.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 2)) k‖ ∂volume,
    integral_nonneg (fun k => norm_nonneg _), ?_⟩
  exact inverseFourierPairingPotential_norm_le _ (inverseRadiusFourierSymbol_integrable g)

/-- Source L^-3/2 convergence uniformly in the electron position and actual H2 input. -/
theorem exists_sobolevInverseRadiusCutoffPotential_error_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : StrongCoupling.Analysis.Sobolev.WeakSpace 2) (L : ℝ) (hL : 0 < L)
      (x : Spatial.EuclideanSpace3),
      ‖sobolevInverseRadiusCutoffPotential L g x - sobolevInverseRadiusPotential g x‖ ≤
        C * L ^ (-(3 : ℝ) / 2) * ‖g‖ := by
  obtain ⟨C, hC, hb⟩ := exists_inverseRadiusFourierTail_bound
  refine ⟨C, hC, ?_⟩
  intro g L hL x
  rw [sobolevInverseRadiusCutoffPotential, sobolevInverseRadiusPotential,
    inverseFourierPairingPotential_sub _ _
      (inverseRadiusFourierCutoffSymbol_integrable L g) (inverseRadiusFourierSymbol_integrable g)]
  calc
    _ ≤ ∫ k, ‖inverseRadiusFourierCutoffSymbol L (g.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 2)) k -
        inverseRadiusFourierSymbol (g.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 2)) k‖ ∂volume :=
      inverseFourierPairingPotential_norm_le _
        ((inverseRadiusFourierCutoffSymbol_integrable L g).sub (inverseRadiusFourierSymbol_integrable g)) x
    _ = ∫ k, inverseRadiusFourierTail L (g.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 2)) k ∂volume :=
      integral_congr_ae (Eventually.of_forall (inverseRadiusFourierCutoffSymbol_error_norm L _))
    _ ≤ _ := hb g L hL

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons

/-- The scalar cutoff potential is the actual original translated-smearing pairing. -/
theorem sobolevInverseRadiusCutoffPotential_original_pairing (c L : ℝ) (hL : 0 < L)
    (g : StrongCoupling.Analysis.Sobolev.WeakSpace 2) (x : Spatial.EuclideanSpace3) :
    inner ℂ (StrongCoupling.Analysis.Sobolev.lpTranslation 2 x (physicalInverseNormCutoffSmearing c L hL))
      (g.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 2)) =
      (c : ℂ) * sobolevInverseRadiusCutoffPotential L g x := by
  let u := g.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 2)
  have hF : physicalFourierUnitary (StrongCoupling.Analysis.Sobolev.lpTranslation 2 x (physicalInverseNormCutoffSmearing c L hL)) =
      modulation x (SpatialInteraction.cutoffFormFactorL2 c L hL) := by
    change physicalFourierUnitary (translation x (physicalInverseNormCutoffSmearing c L hL)) = _
    rw [physicalFourier_translation, physicalInverseNormCutoffSmearing,
      LinearIsometryEquiv.apply_symm_apply]
  rw [← (physicalFourierUnitary (H := ℂ)).inner_map_map
    (StrongCoupling.Analysis.Sobolev.lpTranslation 2 x (physicalInverseNormCutoffSmearing c L hL)) u, hF, L2.inner_def]
  rw [sobolevInverseRadiusCutoffPotential, inverseFourierPairingPotential, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [modulation_ae x (SpatialInteraction.cutoffFormFactorL2 c L hL),
    SpatialInteraction.cutoffFormFactorL2_ae c L hL] with k hm hk
  rw [hm, smul_eq_mul, hk]
  have hphase : (starRingEnd ℂ) (physicalPhase x k) = physicalPhase (-x) k := by
    simpa only [neg_neg, physicalPhase_comm k (-x)] using physicalPhase_inverse_conjugate k (-x)
  by_cases h : ‖k‖ ≤ L
  · simp only [RCLike.inner_apply, map_mul, hphase, Complex.conj_ofReal,
      SpatialInteraction.cutoffFormFactor, SpatialInteraction.fiberFormFactor,
      inverseRadiusFourierCutoffSymbol, ite_eq_left h, inverseRadiusFourierSymbol,
      div_eq_mul_inv, Complex.ofReal_mul, Complex.ofReal_inv, map_inv₀]
    dsimp only [u]
    ring
  · simp only [RCLike.inner_apply,
      SpatialInteraction.cutoffFormFactor, Complex.ofReal_zero, mul_zero,
      inverseRadiusFourierCutoffSymbol, ite_eq_right h, map_zero]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace Spatial.Analysis
open Spatial.Bosons

def sobolevSmearingPotential (c : ℝ) (g : StrongCoupling.Analysis.Sobolev.WeakSpace 2)
    (x : Spatial.EuclideanSpace3) : ℂ := (c : ℂ) * sobolevInverseRadiusPotential g x

lemma sobolevSmearingPotential_continuous (c : ℝ) (g : StrongCoupling.Analysis.Sobolev.WeakSpace 2) :
    Continuous (sobolevSmearingPotential c g) :=
  continuous_const.mul (sobolevInverseRadiusPotential_continuous g)

lemma sobolevSmearingPotential_bounded (c : ℝ) (g : StrongCoupling.Analysis.Sobolev.WeakSpace 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖sobolevSmearingPotential c g x‖ ≤ C := by
  obtain ⟨C, hC, hb⟩ := sobolevInverseRadiusPotential_bounded g
  refine ⟨|c| * C, mul_nonneg (abs_nonneg _) hC, ?_⟩
  intro x
  simpa only [sobolevSmearingPotential, norm_mul, Complex.norm_real, Real.norm_eq_abs] using
    mul_le_mul_of_nonneg_left (hb x) (abs_nonneg c)

/-- Uniform removal of the original cutoff with its literal Fourier coefficient c. -/
theorem exists_smearingPairing_error_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : ℝ) (g : StrongCoupling.Analysis.Sobolev.WeakSpace 2) (L : ℝ) (hL : 0 < L)
      (x : Spatial.EuclideanSpace3),
      ‖inner ℂ (StrongCoupling.Analysis.Sobolev.lpTranslation 2 x (physicalInverseNormCutoffSmearing c L hL))
          (g.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 2)) - sobolevSmearingPotential c g x‖ ≤
        C * |c| * L ^ (-(3 : ℝ) / 2) * ‖g‖ := by
  obtain ⟨C, hC, hb⟩ := exists_sobolevInverseRadiusCutoffPotential_error_bound
  refine ⟨C, hC, ?_⟩
  intro c g L hL x
  rw [sobolevInverseRadiusCutoffPotential_original_pairing, sobolevSmearingPotential,
    ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc
    _ ≤ |c| * (C * L ^ (-(3 : ℝ) / 2) * ‖g‖) :=
      mul_le_mul_of_nonneg_left (hb g L hL x) (abs_nonneg _)
    _ = _ := by ring

/-- Every positive cutoff family tending to infinity has the same actual scalar limit. -/
theorem smearingPairing_tendsto {ι : Type*} {l : Filter ι}
    (c : ℝ) (g : StrongCoupling.Analysis.Sobolev.WeakSpace 2) (L : ι → ℝ) (hL : ∀ i, 0 < L i)
    (ht : Tendsto L l atTop) (x : Spatial.EuclideanSpace3) :
    Tendsto (fun i => inner ℂ (StrongCoupling.Analysis.Sobolev.lpTranslation 2 x (physicalInverseNormCutoffSmearing c (L i) (hL i)))
      (g.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 2))) l (𝓝 (sobolevSmearingPotential c g x)) := by
  obtain ⟨C, hC, hb⟩ := exists_smearingPairing_error_bound
  have hp : Tendsto (fun i => (L i) ^ (-(3 : ℝ) / 2)) l (𝓝 0) := by
    simpa only [Function.comp_def, neg_div] using
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 2)).comp ht
  have hz : Tendsto (fun i => C * |c| * (L i) ^ (-(3 : ℝ) / 2) * ‖g‖) l (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using (hp.const_mul (C * |c|)).mul_const ‖g‖
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero (fun i => norm_nonneg _) (fun i => hb c g (L i) (hL i) x) hz

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons

/-- The actual original |f|² phi weak H2 graph, selected from its proved construction. -/
def pekarScoreSquareH2 : StrongCoupling.Analysis.Sobolev.WeakSpace 2 := Classical.choose exists_pekarScoreSquareField_H2

lemma pekarScoreSquareH2_zero_ae :
    pekarScoreSquareH2.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 2) =ᵐ[volume]
      (fun y => ((‖pekarTranslationScoreVector y‖ ^ 2 : ℝ) : ℂ) * StrongCoupling.Pekar.centeredField y) :=
  Classical.choose_spec exists_pekarScoreSquareField_H2

/-- Fixed scalar potential associated with the original, unnormalized reference field. -/
def pekarScoreSquareScalarPotential (c : ℝ) : Spatial.EuclideanSpace3 → ℂ :=
  sobolevSmearingPotential c pekarScoreSquareH2

def pekarScoreSquareScalarCutoff (c L : ℝ) (hL : 0 < L)
    (x : Spatial.EuclideanSpace3) : ℂ :=
  inner ℂ (StrongCoupling.Analysis.Sobolev.lpTranslation 2 x (physicalInverseNormCutoffSmearing c L hL))
    (pekarScoreSquareH2.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 2))

lemma pekarScoreSquareScalarCutoff_original_integral (c L : ℝ) (hL : 0 < L)
    (x : Spatial.EuclideanSpace3) :
    pekarScoreSquareScalarCutoff c L hL x =
      ∫ y : Spatial.EuclideanSpace3,
        (starRingEnd ℂ) (StrongCoupling.Analysis.Sobolev.lpTranslation 2 x (physicalInverseNormCutoffSmearing c L hL) y) *
          ((‖pekarTranslationScoreVector y‖ ^ 2 : ℝ) : ℂ) * StrongCoupling.Pekar.centeredField y := by
  rw [pekarScoreSquareScalarCutoff, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [pekarScoreSquareH2_zero_ae] with y hy
  rw [hy]
  simp only [RCLike.inner_apply]
  ring

lemma pekarScoreSquareScalarPotential_continuous (c : ℝ) :
    Continuous (pekarScoreSquareScalarPotential c) :=
  sobolevSmearingPotential_continuous c pekarScoreSquareH2

lemma pekarScoreSquareScalarPotential_bounded (c : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖pekarScoreSquareScalarPotential c x‖ ≤ C :=
  sobolevSmearingPotential_bounded c pekarScoreSquareH2

/-- Fixed source constant before c, L and x, in the same actual regularized pairing. -/
theorem exists_pekarScoreSquareScalarCutoff_error_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c L : ℝ) (hL : 0 < L) (x : Spatial.EuclideanSpace3),
      ‖pekarScoreSquareScalarCutoff c L hL x - pekarScoreSquareScalarPotential c x‖ ≤
        C * |c| * L ^ (-(3 : ℝ) / 2) := by
  obtain ⟨C, hC, hb⟩ := exists_smearingPairing_error_bound
  refine ⟨C * ‖pekarScoreSquareH2‖, mul_nonneg hC (norm_nonneg _), ?_⟩
  intro c L hL x
  calc
    _ ≤ C * |c| * L ^ (-(3 : ℝ) / 2) * ‖pekarScoreSquareH2‖ :=
      hb c pekarScoreSquareH2 L hL x
    _ = _ := by ring

lemma pekarScoreSquareScalarCutoff_tendsto {ι : Type*} {l : Filter ι}
    (c : ℝ) (L : ι → ℝ) (hL : ∀ i, 0 < L i) (ht : Tendsto L l atTop)
    (x : Spatial.EuclideanSpace3) :
    Tendsto (fun i => pekarScoreSquareScalarCutoff c (L i) (hL i) x) l
      (𝓝 (pekarScoreSquareScalarPotential c x)) :=
  smearingPairing_tendsto c pekarScoreSquareH2 L hL ht x

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace Spatial.Bosons

/-- Real bounded multiplication is self-adjoint on the actual original L2 carrier. -/
theorem realWeightedSmearing_inner (b : Spatial.EuclideanSpace3 → ℝ) (hm : Measurable b)
    {r : ℝ} (hb : ∀ y, |b y| ≤ r) (g f : OneBoson) :
    inner ℂ (realWeightedSmearing b hm hb g) f =
      inner ℂ g (realWeightedSmearing b hm hb f) := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [realWeightedSmearing_ae b hm hb g, realWeightedSmearing_ae b hm hb f] with y hg hf
  rw [hg, hf]
  simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

end Spatial.Bosons

end
end

section

noncomputable section
open MeasureTheory Filter
namespace Spatial.Analysis
open Spatial.Bosons

def pekarScoreSquare (y : Spatial.EuclideanSpace3) : ℝ := ‖pekarTranslationScoreVector y‖ ^ 2

lemma pekarScoreSquare_measurable : Measurable pekarScoreSquare := by
  exact (pekarTranslationScoreVector_contDiff.continuous.norm.pow 2).measurable

def pekarScoreSquareBound : ℝ := (Classical.choose exists_pekarTranslationScoreVector_bound) ^ 2

lemma pekarScoreSquareBound_nonneg : 0 ≤ pekarScoreSquareBound := sq_nonneg _

lemma pekarScoreSquare_bound (y : Spatial.EuclideanSpace3) : |pekarScoreSquare y| ≤ pekarScoreSquareBound := by
  have h := Classical.choose_spec exists_pekarTranslationScoreVector_bound
  change |‖pekarTranslationScoreVector y‖ ^ 2| ≤ (Classical.choose exists_pekarTranslationScoreVector_bound) ^ 2
  rw [abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (h.2 y) 2

/-- Actual bounded multiplication on the original phi agrees with the constructed H2 class. -/
lemma pekarScoreSquare_weightedSmearing :
    realWeightedSmearing pekarScoreSquare pekarScoreSquare_measurable pekarScoreSquare_bound StrongCoupling.Pekar.centeredField =
      pekarScoreSquareH2.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 2) := by
  apply Lp.ext
  exact (realWeightedSmearing_ae pekarScoreSquare pekarScoreSquare_measurable
    pekarScoreSquare_bound StrongCoupling.Pekar.centeredField).trans (Filter.EventuallyEq.symm pekarScoreSquareH2_zero_ae)

/-- The scalar from the original weighted cutoff annihilator is the same regularized potential. -/
lemma pekarScoreSquare_weighted_cutoff_pairing (c L : ℝ) (hL : 0 < L)
    (x : Spatial.EuclideanSpace3) :
    inner ℂ (realWeightedSmearing pekarScoreSquare pekarScoreSquare_measurable pekarScoreSquare_bound
      (StrongCoupling.Analysis.Sobolev.lpTranslation 2 x (physicalInverseNormCutoffSmearing c L hL))) StrongCoupling.Pekar.centeredField =
      pekarScoreSquareScalarCutoff c L hL x := by
  rw [realWeightedSmearing_inner, pekarScoreSquare_weightedSmearing]
  rfl

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons
local notation "m" => addedCoordinateRealWeight pekarScoreSquare
local notation "hm" => addedCoordinateRealWeight_measurable pekarScoreSquare pekarScoreSquare_measurable
local notation "hb" => addedCoordinateRealWeight_bound pekarScoreSquare pekarScoreSquare_bound
local notation "hp" => addedCoordinateRealWeight_permutation pekarScoreSquare
local notation "hr" => pekarScoreSquareBound_nonneg

/-- Actual weighted finite-cutoff Weyl identity on every original full form state. -/
theorem pekarScoreSquareFullAlphaCutoff_weyl (α : ℝ) (ha : 1 ≤ α)
    (c L : ℝ) (hL : 0 < L) (u : FreeFormDomain) :
    let T := alphaFullFormGraphMap α (by linarith : α ≠ 0)
    let g := physicalInverseNormCutoffSmearing c L hL
    let v := constantWeylFormInput ((α : ℂ) • StrongCoupling.Pekar.centeredField) u
    weightedFullAlphaAnnihilationForm m hm hr hb hp α ha g (T v) (T v) =
      weightedFullAlphaAnnihilationForm m hm hr hb hp α ha g (T u) (T u) +
        ∫ x : Spatial.EuclideanSpace3,
          pekarScoreSquareScalarCutoff c L hL x * ((‖u.val x‖ ^ 2 : ℝ) : ℂ) := by
  dsimp only
  rw [weightedFullAlphaAnnihilationForm_original_input,
    weightedFullAlphaAnnihilationForm_original_input,
    addedWeightFullAnnihilationForm_weyl pekarScoreSquare pekarScoreSquare_measurable
      pekarScoreSquareBound_nonneg pekarScoreSquare_bound, mul_add]
  congr 1
  rw [← integral_const_mul]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  change ((α⁻¹ : ℝ) : ℂ) *
    (inner ℂ (realWeightedSmearing pekarScoreSquare pekarScoreSquare_measurable pekarScoreSquare_bound
      (StrongCoupling.Analysis.Sobolev.lpTranslation 2 x (physicalInverseNormCutoffSmearing c L hL)))
      ((α : ℂ) • StrongCoupling.Pekar.centeredField) * ((‖u.val x‖ ^ 2 : ℝ) : ℂ)) =
      pekarScoreSquareScalarCutoff c L hL x * ((‖u.val x‖ ^ 2 : ℝ) : ℂ)
  rw [inner_smul_right, pekarScoreSquare_weighted_cutoff_pairing]
  calc
    _ = (((α⁻¹ : ℝ) : ℂ) * (α : ℂ)) *
      (pekarScoreSquareScalarCutoff c L hL x * ((‖u.val x‖ ^ 2 : ℝ) : ℂ)) := by ring
    _ = _ := by
      rw [← Complex.ofReal_mul, inv_mul_cancel₀ (show α ≠ 0 by linarith), Complex.ofReal_one, one_mul]

end Spatial.Analysis

end
end
