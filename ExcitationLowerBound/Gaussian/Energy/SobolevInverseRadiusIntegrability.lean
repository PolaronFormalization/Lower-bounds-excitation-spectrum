import StrongCoupling.Spatial.Coordinates.Fourier
import ExcitationLowerBound.Center.Geometry.CenterScoreMap
import ExcitationLowerBound.Center.Geometry.LogarithmicDerivativeRatioForm
import ExcitationLowerBound.Center.Geometry.RieszKernelPositiveLower
import StrongCoupling.Analysis.Riesz.PowerBounds
import StrongCoupling.Analysis.Sobolev.Derivatives
import StrongCoupling.Analysis.Sobolev.Identities
import StrongCoupling.Analysis.Sobolev.IntegrableFourier
import StrongCoupling.Analysis.Sobolev.Multiplication
import StrongCoupling.Analysis.Sobolev.ProductRule
import StrongCoupling.Analysis.Sobolev.Test
import StrongCoupling.Analysis.Sobolev.WeakGraph
import StrongCoupling.Analysis.Sobolev.WeightedNorm
import StrongCoupling.Analysis.Sobolev.Weights
import StrongCoupling.Classical.Minimizers.Centered
import StrongCoupling.Spatial.Analysis.L2Quotient
import StrongCoupling.Spatial.Analysis.SmoothTestDensity
import StrongCoupling.Spatial.Energy.MultiplierSymmetry

/-!
# Sobolev Inverse Radius Integrability
-/

section

noncomputable section
open MeasureTheory
open scoped ContDiff InnerProductSpace
namespace Spatial.Analysis

def smoothSobolevAmbient (m : ℕ) (f : Spatial.EuclideanSpace3 → ℂ)
    (hL : ∀ β : StrongCoupling.Analysis.Sobolev.MultiIndex m, MemLp (StrongCoupling.Analysis.Sobolev.coefficientDerivative β f) 2 volume) : StrongCoupling.Analysis.Sobolev.Ambient m :=
  WithLp.toLp 2 (fun β => (hL β).toLp (StrongCoupling.Analysis.Sobolev.coefficientDerivative β f))

/-- Actual smooth derivatives with finite L2 norms give the original weak
graph, by adjacent weak identities and their native multiindex recurrence. -/
theorem smoothSobolevAmbient_mem (m : ℕ) (f : Spatial.EuclideanSpace3 → ℂ)
    (hf : ContDiff ℝ ∞ f)
    (hL : ∀ β : StrongCoupling.Analysis.Sobolev.MultiIndex m, MemLp (StrongCoupling.Analysis.Sobolev.coefficientDerivative β f) 2 volume) :
    smoothSobolevAmbient m f hL ∈ StrongCoupling.Analysis.Sobolev.weakGraph m := by
  apply StrongCoupling.Analysis.Sobolev.mem_weakGraph_of_adjacent_identities
  intro β j horder φ
  have hD := StrongCoupling.Analysis.Sobolev.coordinate_coefficientDerivative β hf j horder
  have hd : MemLp (fun x => fderiv ℝ (StrongCoupling.Analysis.Sobolev.coefficientDerivative β f) x (momentumAxis j)) 2 volume := by
    change MemLp (StrongCoupling.Analysis.Sobolev.coordinateCoefficientDerivative (StrongCoupling.Analysis.Sobolev.coefficientDerivative β f) j) 2 volume
    rw [hD]
    exact hL (β.increment j horder)
  have he : hd.toLp (fun x => fderiv ℝ (StrongCoupling.Analysis.Sobolev.coefficientDerivative β f) x (momentumAxis j)) =
      (hL (β.increment j horder)).toLp (StrongCoupling.Analysis.Sobolev.coefficientDerivative (β.increment j horder) f) := by
    apply Lp.ext
    filter_upwards [hd.coeFn_toLp, (hL (β.increment j horder)).coeFn_toLp] with x hx hy
    exact hx.trans ((congrFun hD x).trans hy.symm)
  have hi := smoothL2_weak_coordinate_derivative (StrongCoupling.Analysis.Sobolev.coefficientDerivative β f)
    (StrongCoupling.Analysis.Sobolev.contDiff_coefficientDerivative β hf) (hL β) j hd φ
  change ⟪StrongCoupling.Analysis.Sobolev.Test.toLp 2 φ,
    (hL (β.increment j horder)).toLp (StrongCoupling.Analysis.Sobolev.coefficientDerivative (β.increment j horder) f)⟫_ℂ =
      -⟪StrongCoupling.Analysis.Sobolev.Test.toLp 2 (StrongCoupling.Analysis.Sobolev.Test.coordinateDerivative j φ),
        (hL β).toLp (StrongCoupling.Analysis.Sobolev.coefficientDerivative β f)⟫_ℂ
  rw [← he]
  exact hi

def smoothSobolevInput (m : ℕ) (f : Spatial.EuclideanSpace3 → ℂ) (hf : ContDiff ℝ ∞ f)
    (hL : ∀ β : StrongCoupling.Analysis.Sobolev.MultiIndex m, MemLp (StrongCoupling.Analysis.Sobolev.coefficientDerivative β f) 2 volume) : StrongCoupling.Analysis.Sobolev.WeakSpace m :=
  ⟨smoothSobolevAmbient m f hL, smoothSobolevAmbient_mem m f hf hL⟩

theorem smoothSobolevInput_zero_ae (m : ℕ) (f : Spatial.EuclideanSpace3 → ℂ) (hf : ContDiff ℝ ∞ f)
    (hL : ∀ β : StrongCoupling.Analysis.Sobolev.MultiIndex m, MemLp (StrongCoupling.Analysis.Sobolev.coefficientDerivative β f) 2 volume) :
    (smoothSobolevInput m f hf hL).val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero m) =ᵐ[volume] f :=
  (hL (StrongCoupling.Analysis.Sobolev.MultiIndex.zero m)).coeFn_toLp.trans
    (ae_of_all _ (fun x => congrFun (StrongCoupling.Analysis.Sobolev.coefficientDerivative_zero m f) x))

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped ContDiff
namespace Spatial.Analysis

theorem memLp_pekarField_complex_word (w : List (Fin 3)) :
    MemLp (StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w (fun x => (pekarFieldConvolutionRepresentative x : ℂ))) 2 volume := by
  have he : StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w (fun x => (pekarFieldConvolutionRepresentative x : ℂ)) =
      (fun x => ((StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w pekarFieldConvolutionRepresentative x : ℝ) : ℂ)) := by
    convert coordinateWordDerivative_clm Complex.ofRealCLM pekarFieldConvolutionRepresentative
      pekarFieldConvolutionRepresentative_contDiff w using 1 <;> rfl
  rw [he]
  exact (memLp_pekarFieldConvolutionRepresentative_word w).ofReal

/-- The original chosen field belongs to each finite weak Sobolev graph,
with its actual smooth ordinary derivatives. -/
def pekarFieldSobolevInput (m : ℕ) : StrongCoupling.Analysis.Sobolev.WeakSpace m :=
  smoothSobolevInput m (fun x => (pekarFieldConvolutionRepresentative x : ℂ))
    (Complex.ofRealCLM.contDiff.comp pekarFieldConvolutionRepresentative_contDiff)
    (fun β => memLp_pekarField_complex_word β.word)

theorem pekarFieldSobolevInput_zero (m : ℕ) :
    (pekarFieldSobolevInput m).val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero m) = StrongCoupling.Pekar.centeredField := by
  apply Lp.ext
  exact (smoothSobolevInput_zero_ae m (fun x => (pekarFieldConvolutionRepresentative x : ℂ))
    (Complex.ofRealCLM.contDiff.comp pekarFieldConvolutionRepresentative_contDiff)
    (fun β => memLp_pekarField_complex_word β.word)).trans
      (Filter.EventuallyEq.symm pekarChosenField_ae_convolution)

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped ContDiff InnerProductSpace BigOperators
namespace Spatial.Analysis

def pekarScoreComplex (i : Fin 3) (x : Spatial.EuclideanSpace3) : ℂ := (pekarTranslationScore i x : ℂ)

theorem pekarScoreComplex_contDiff (i : Fin 3) : ContDiff ℝ ∞ (pekarScoreComplex i) :=
  Complex.ofRealCLM.contDiff.comp (pekarTranslationScore_contDiff i)

theorem exists_pekarScoreComplex_sobolevCoefficient_bound (i : Fin 3) (β : StrongCoupling.Analysis.Sobolev.MultiIndex 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖StrongCoupling.Analysis.Sobolev.coefficientDerivative β (pekarScoreComplex i) x‖ ≤ C := by
  have hw : β.word.length ≤ 2 := by
    rw [StrongCoupling.Analysis.Sobolev.MultiIndex.word_length]
    exact β.property
  obtain ⟨C, hC, hb⟩ := pekarTranslationScore_word_bounded i β.word hw
  refine ⟨C, hC, ?_⟩
  intro x
  have he : StrongCoupling.Analysis.Sobolev.coordinateWordDerivative β.word (pekarScoreComplex i) =
      (fun y => ((StrongCoupling.Analysis.Sobolev.coordinateWordDerivative β.word (pekarTranslationScore i) y : ℝ) : ℂ)) := by
    convert coordinateWordDerivative_clm Complex.ofRealCLM (pekarTranslationScore i)
      (pekarTranslationScore_contDiff i) β.word using 1 <;> rfl
  change ‖StrongCoupling.Analysis.Sobolev.coordinateWordDerivative β.word (pekarScoreComplex i) x‖ ≤ C
  rw [congrFun he x, Complex.norm_real, Real.norm_eq_abs]
  exact hb x

/-- Actual bounded C2 score multiplication on the original weak H2 graph. -/
theorem exists_pekarScore_H2_product (i : Fin 3) (g : StrongCoupling.Analysis.Sobolev.WeakSpace 2) :
    ∃ h : StrongCoupling.Analysis.Sobolev.WeakSpace 2, h.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 2) =ᵐ[volume]
      (fun x => pekarScoreComplex i x * g.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 2) x) := by
  choose C hC hb using exists_pekarScoreComplex_sobolevCoefficient_bound i
  have hB (β : StrongCoupling.Analysis.Sobolev.MultiIndex 2) : ∀ᵐ x ∂(volume : Measure Spatial.EuclideanSpace3),
      ‖StrongCoupling.Analysis.Sobolev.coefficientDerivative β (pekarScoreComplex i) x‖ ≤ C β := ae_of_all _ (hb β)
  let h := StrongCoupling.Analysis.Sobolev.multiply (pekarScoreComplex i) (pekarScoreComplex_contDiff i) C hB g
  refine ⟨h, ?_⟩
  change (StrongCoupling.Analysis.Sobolev.multiply (pekarScoreComplex i) (pekarScoreComplex_contDiff i) C hB g).val
    (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 2) =ᵐ[volume] _
  rw [StrongCoupling.Analysis.Sobolev.multiply_zeroth]
  have hzero : ∀ᵐ x ∂(volume : Measure Spatial.EuclideanSpace3), ‖pekarScoreComplex i x‖ ≤ C (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 2) := by
    simpa only [StrongCoupling.Analysis.Sobolev.coefficientDerivative_zero] using hB (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 2)
  simpa only [smul_eq_mul] using Filter.EventuallyEq.symm
    (MathPhys.L2.boundedMultiplier_ae (pekarScoreComplex i) (pekarScoreComplex_contDiff i).continuous.measurable hzero
      (g.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 2)))

/-- The literal m=|f|² times the original chosen field belongs to H2.
Two native score multipliers are applied before the finite graph sum. -/
theorem exists_pekarScoreSquareField_H2 :
    ∃ G : StrongCoupling.Analysis.Sobolev.WeakSpace 2, G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 2) =ᵐ[volume]
      (fun x => ((‖pekarTranslationScoreVector x‖ ^ 2 : ℝ) : ℂ) * StrongCoupling.Pekar.centeredField x) := by
  have hi (i : Fin 3) : ∃ H : StrongCoupling.Analysis.Sobolev.WeakSpace 2,
      H.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 2) =ᵐ[volume] (fun x => (pekarScoreComplex i x) ^ 2 * StrongCoupling.Pekar.centeredField x) := by
    obtain ⟨h1, hh1⟩ := exists_pekarScore_H2_product i (pekarFieldSobolevInput 2)
    obtain ⟨h2, hh2⟩ := exists_pekarScore_H2_product i h1
    rw [pekarFieldSobolevInput_zero] at hh1
    refine ⟨h2, ?_⟩
    filter_upwards [hh1, hh2] with x h1x h2x
    rw [h2x, h1x]
    ring
  choose H hH using hi
  let G : StrongCoupling.Analysis.Sobolev.WeakSpace 2 := ∑ i : Fin 3, H i
  let T : StrongCoupling.Analysis.Sobolev.WeakSpace 2 →ₗ[ℂ] Spatial.OnePhonon :=
    (PiLp.proj (𝕜 := ℂ) 2 (fun _ : StrongCoupling.Analysis.Sobolev.MultiIndex 2 => Spatial.OnePhonon) (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 2)).toLinearMap.comp
      (StrongCoupling.Analysis.Sobolev.weakGraph 2).subtype
  have hG : G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 2) = ∑ i : Fin 3, (H i).val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 2) := by
    change T (∑ i : Fin 3, H i) = ∑ i : Fin 3, T (H i)
    exact map_sum T H Finset.univ
  refine ⟨G, ?_⟩
  rw [hG]
  have hall := ae_all_iff.mpr hH
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i : Fin 3 => (H i).val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 2)), hall] with x hsum hx
  rw [hsum]
  calc
    _ = ∑ i : Fin 3, (pekarScoreComplex i x) ^ 2 * StrongCoupling.Pekar.centeredField x := Finset.sum_congr rfl (fun i _ => hx i)
    _ = (∑ i : Fin 3, (pekarScoreComplex i x) ^ 2) * StrongCoupling.Pekar.centeredField x := by rw [Finset.sum_mul]
    _ = _ := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp only [pekarTranslationScoreVector_apply, Complex.ofReal_sum, Complex.ofReal_pow, pekarScoreComplex]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory Set
namespace Spatial.Analysis

def inverseCubeExteriorWeight (L : ℝ) (k : Spatial.EuclideanSpace3) : ℝ :=
  if L < ‖k‖ then ‖k‖ ^ (-(3 : ℝ)) else 0

theorem inverseCubeExteriorWeight_measurable (L : ℝ) : Measurable (inverseCubeExteriorWeight L) :=
  (measurable_norm.pow_const (-(3 : ℝ))).piecewise
    (measurableSet_lt measurable_const measurable_norm) measurable_const

theorem inverseCubeExteriorWeight_nonneg (L : ℝ) (k : Spatial.EuclideanSpace3) :
    0 ≤ inverseCubeExteriorWeight L k := by
  unfold inverseCubeExteriorWeight
  split_ifs
  · exact Real.rpow_nonneg (norm_nonneg k) _
  · rfl

theorem inverseCubeExteriorWeight_norm_sq (L : ℝ) (k : Spatial.EuclideanSpace3) :
    ‖inverseCubeExteriorWeight L k‖ ^ 2 =
      ({k : Spatial.EuclideanSpace3 | L < ‖k‖}.indicator (fun k => ‖k‖ ^ (-(6 : ℝ)))) k := by
  classical
  by_cases hk : L < ‖k‖
  · rw [indicator_of_mem hk]
    simp only [inverseCubeExteriorWeight, ite_eq_left hk, Real.norm_eq_abs, sq_abs]
    calc
      _ = ‖k‖ ^ ((-(3 : ℝ)) * 2) := (Real.rpow_mul_natCast (norm_nonneg k) (-(3 : ℝ)) 2).symm
      _ = _ := by norm_num
  · simp only [inverseCubeExteriorWeight, ite_eq_right hk, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), indicator_of_notMem (show k ∉ {k : Spatial.EuclideanSpace3 | L < ‖k‖} from hk)]

theorem inverseCubeExteriorWeight_memLp (L : ℝ) (hL : 0 < L) :
    MemLp (inverseCubeExteriorWeight L) 2 (volume : Measure Spatial.EuclideanSpace3) := by
  obtain ⟨C, hC, hb⟩ := StrongCoupling.Analysis.Riesz.exterior_power_integrable_bound 6 (by norm_num)
  have hs : MeasurableSet {k : Spatial.EuclideanSpace3 | L < ‖k‖} := measurableSet_lt measurable_const measurable_norm
  have hi := (hb L hL).1.integrable_indicator hs
  apply (memLp_two_iff_integrable_sq_norm (inverseCubeExteriorWeight_measurable L).aestronglyMeasurable).mpr
  exact hi.congr (ae_of_all _ (fun k => (inverseCubeExteriorWeight_norm_sq L k).symm))

/-- The native R3 power estimate yields precisely L^-3/2 in the original L2 norm. -/
theorem exists_inverseCubeExteriorWeight_norm_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℝ) (hL : 0 < L),
      ‖(inverseCubeExteriorWeight_memLp L hL).toLp (inverseCubeExteriorWeight L)‖ ≤ C * L ^ (-(3 : ℝ) / 2) := by
  obtain ⟨A, hA, hb⟩ := StrongCoupling.Analysis.Riesz.exterior_power_integrable_bound 6 (by norm_num)
  refine ⟨Real.sqrt A, Real.sqrt_nonneg _, ?_⟩
  intro L hL
  let H := (inverseCubeExteriorWeight_memLp L hL).toLp (inverseCubeExteriorWeight L)
  have hs : MeasurableSet {k : Spatial.EuclideanSpace3 | L < ‖k‖} := measurableSet_lt measurable_const measurable_norm
  have hsq : ‖H‖ ^ 2 ≤ A * L ^ (-(3 : ℝ)) := by
    calc
      _ = ∫ k : Spatial.EuclideanSpace3, ‖H k‖ ^ 2 := l2_norm_sq (𝕜 := ℝ) H
      _ = ∫ k : Spatial.EuclideanSpace3, ‖inverseCubeExteriorWeight L k‖ ^ 2 := by
        apply integral_congr_ae
        filter_upwards [(inverseCubeExteriorWeight_memLp L hL).coeFn_toLp] with k hk
        rw [hk]
      _ = ∫ k : Spatial.EuclideanSpace3 in {k | L < ‖k‖}, ‖k‖ ^ (-(6 : ℝ)) := by
        simp_rw [inverseCubeExteriorWeight_norm_sq]
        exact integral_indicator hs
      _ ≤ A * L ^ ((3 : ℝ) - 6) := (hb L hL).2
      _ = _ := by norm_num
  have he : (Real.sqrt A * L ^ (-(3 : ℝ) / 2)) ^ 2 = A * L ^ (-(3 : ℝ)) := by
    rw [mul_pow, Real.sq_sqrt hA, ← Real.rpow_mul_natCast hL.le]
    norm_num
  apply (sq_le_sq₀ (norm_nonneg H) (mul_nonneg (Real.sqrt_nonneg A) (Real.rpow_nonneg hL.le _))).mp
  rw [he]
  exact hsq

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory Filter
namespace Spatial.Analysis

/-- Cauchy--Schwarz in the original measure, with actual quotient norms. -/
theorem integral_nonnegative_mul_norm_le_L2 {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {a : X → ℝ} {b : X → ℂ}
    (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) (hpos : ∀ x, 0 ≤ a x) :
    (∫ x, a x * ‖b x‖ ∂μ) ≤ ‖ha.toLp a‖ * ‖hb.toLp b‖ := by
  have ha' : MemLp a (ENNReal.ofReal (2 : ℝ)) μ := by
    simpa only [ENNReal.ofReal_ofNat] using ha
  have hb' : MemLp (fun x => ‖b x‖) (ENNReal.ofReal (2 : ℝ)) μ := by
    simpa only [ENNReal.ofReal_ofNat] using hb.norm
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Eventually.of_forall hpos) (Eventually.of_forall (fun x => norm_nonneg (b x))) ha' hb'
  simp only [Real.rpow_two] at hh
  have hia : (∫ x, a x ^ 2 ∂μ) = ‖ha.toLp a‖ ^ 2 := by
    rw [l2_norm_sq (𝕜 := ℝ)]
    apply integral_congr_ae
    filter_upwards [ha.coeFn_toLp] with x hx
    simp only [hx, Real.norm_eq_abs, sq_abs]
  have hib : (∫ x, ‖b x‖ ^ 2 ∂μ) = ‖hb.toLp b‖ ^ 2 := by
    rw [l2_norm_sq (𝕜 := ℂ)]
    apply integral_congr_ae
    filter_upwards [hb.coeFn_toLp] with x hx
    rw [hx]
  rw [hia, hib, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
    Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs,
    abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] at hh
  exact hh

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory Filter
namespace Spatial.Analysis

def inverseRadiusFourierTail (L : ℝ) (u : Spatial.OnePhonon)
    (k : Spatial.EuclideanSpace3) : ℝ :=
  if L < ‖k‖ then ‖k‖⁻¹ * ‖physicalFourierUnitary u k‖ else 0

lemma inverseRadiusFourierTail_nonneg (L : ℝ) (u : Spatial.OnePhonon)
    (k : Spatial.EuclideanSpace3) : 0 ≤ inverseRadiusFourierTail L u k := by
  unfold inverseRadiusFourierTail
  split_ifs
  · exact mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _)
  · rfl

lemma inverseRadiusFourierTail_measurable (L : ℝ) (u : Spatial.OnePhonon) :
    Measurable (inverseRadiusFourierTail L u) :=
  (measurable_norm.inv.mul (Lp.stronglyMeasurable (physicalFourierUnitary u)).measurable.norm).piecewise
    (measurableSet_lt measurable_const measurable_norm) measurable_const

lemma inverseRadiusFourierTail_le_weighted (L : ℝ) (hL : 0 < L)
    (u : Spatial.OnePhonon) (k : Spatial.EuclideanSpace3) :
    inverseRadiusFourierTail L u k ≤
      inverseCubeExteriorWeight L k * ‖StrongCoupling.Analysis.Sobolev.weightedFourier 2 u k‖ := by
  by_cases hk : L < ‖k‖
  · have hr : 0 < ‖k‖ := hL.trans hk
    have hw : ‖k‖⁻¹ ≤ ‖k‖ ^ (-(3 : ℝ)) * (1 + ‖k‖ ^ 2) := by
      rw [Real.rpow_neg hr.le]
      simp only [Real.rpow_ofNat]
      have hn : ‖k‖ ≠ 0 := ne_of_gt hr
      apply (le_of_sub_nonneg ?_)
      have he : (‖k‖ ^ 3)⁻¹ * (1 + ‖k‖ ^ 2) - ‖k‖⁻¹ = (‖k‖ ^ 3)⁻¹ := by
        field_simp
        ring
      rw [he]
      positivity
    simpa only [Spatial.Coordinates.physicalFourier_eq, inverseRadiusFourierTail, inverseCubeExteriorWeight, ite_eq_left hk,
      StrongCoupling.Analysis.Sobolev.weightedFourier_two, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (show 0 ≤ 1 + ‖k‖ ^ 2 by positivity), mul_assoc] using
        mul_le_mul_of_nonneg_right hw (norm_nonneg (physicalFourierUnitary u k))
  · simp only [inverseRadiusFourierTail, inverseCubeExteriorWeight, ite_eq_right hk, zero_mul, le_refl]

lemma inverseRadiusFourierTail_integrable (L : ℝ) (hL : 0 < L)
    (g : StrongCoupling.Analysis.Sobolev.WeakSpace 2) :
    Integrable (inverseRadiusFourierTail L (g.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 2))) volume := by
  have hp : MemLp (fun k => inverseCubeExteriorWeight L k *
      ‖StrongCoupling.Analysis.Sobolev.weightedFourier 2 (g.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 2)) k‖) 1 volume :=
    (inverseCubeExteriorWeight_memLp L hL).fun_mul (StrongCoupling.Analysis.Sobolev.memLp_weightedFourier_of_graph g).norm
  apply (memLp_one_iff_integrable.mp hp).mono'
    (inverseRadiusFourierTail_measurable L _).aestronglyMeasurable
  exact Eventually.of_forall (fun k => by
    rw [Real.norm_of_nonneg (inverseRadiusFourierTail_nonneg L _ k)]
    exact inverseRadiusFourierTail_le_weighted L hL _ k)

/-- A uniform cutoff constant for every actual original weak H2 input. -/
theorem exists_inverseRadiusFourierTail_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : StrongCoupling.Analysis.Sobolev.WeakSpace 2) (L : ℝ) (hL : 0 < L),
      (∫ k, inverseRadiusFourierTail L (g.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 2)) k ∂volume) ≤
        C * L ^ (-(3 : ℝ) / 2) * ‖g‖ := by
  obtain ⟨C, hC, hb⟩ := exists_inverseCubeExteriorWeight_norm_bound
  refine ⟨4 * C, by positivity, ?_⟩
  intro g L hL
  have hw := StrongCoupling.Analysis.Sobolev.memLp_weightedFourier_of_graph g
  have hp : Integrable (fun k => inverseCubeExteriorWeight L k *
      ‖StrongCoupling.Analysis.Sobolev.weightedFourier 2 (g.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 2)) k‖) volume :=
    memLp_one_iff_integrable.mp ((inverseCubeExteriorWeight_memLp L hL).fun_mul hw.norm)
  have hnorm : ‖StrongCoupling.Analysis.Sobolev.weightedFourierClass g‖ ≤ 4 * ‖g‖ := by
    have hs := StrongCoupling.Analysis.Sobolev.weightedFourierClass_norm_sq_le_sobolev g
    change ‖StrongCoupling.Analysis.Sobolev.weightedFourierClass g‖ ^ 2 ≤ (4 : ℝ) ^ 2 * ‖g‖ ^ 2 at hs
    nlinarith [norm_nonneg (StrongCoupling.Analysis.Sobolev.weightedFourierClass g), norm_nonneg g]
  calc
    _ ≤ ∫ k, inverseCubeExteriorWeight L k *
        ‖StrongCoupling.Analysis.Sobolev.weightedFourier 2 (g.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 2)) k‖ ∂volume :=
      integral_mono (inverseRadiusFourierTail_integrable L hL g) hp
        (inverseRadiusFourierTail_le_weighted L hL _)
    _ ≤ ‖(inverseCubeExteriorWeight_memLp L hL).toLp (inverseCubeExteriorWeight L)‖ *
        ‖StrongCoupling.Analysis.Sobolev.weightedFourierClass g‖ :=
      integral_nonnegative_mul_norm_le_L2 _ hw (inverseCubeExteriorWeight_nonneg L)
    _ ≤ (C * L ^ (-(3 : ℝ) / 2)) * (4 * ‖g‖) :=
      mul_le_mul (hb L hL) hnorm (norm_nonneg _) (by positivity)
    _ = _ := by ring

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory Filter
namespace Spatial.Analysis

def inverseRadiusFourierSymbol (u : Spatial.OnePhonon) (k : Spatial.EuclideanSpace3) : ℂ :=
  ((‖k‖⁻¹ : ℝ) : ℂ) * physicalFourierUnitary u k

lemma inverseRadiusFourierSymbol_norm (u : Spatial.OnePhonon) (k : Spatial.EuclideanSpace3) :
    ‖inverseRadiusFourierSymbol u k‖ = ‖k‖⁻¹ * ‖physicalFourierUnitary u k‖ := by
  simp only [inverseRadiusFourierSymbol, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg k))]

lemma inverseRadiusFourierSymbol_integrable (g : StrongCoupling.Analysis.Sobolev.WeakSpace 2) :
    Integrable (inverseRadiusFourierSymbol (g.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 2))) volume := by
  let u := g.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 2)
  have hnear : Integrable (fun k => ‖(SpatialInteraction.cutoffFormFactor 1 1 k : ℂ)‖ *
      ‖physicalFourierUnitary u k‖) volume :=
    memLp_one_iff_integrable.mp ((SpatialInteraction.cutoffFormFactor_memLp 1 1 (by norm_num)).norm.fun_mul
      (Lp.memLp (physicalFourierUnitary u)).norm)
  have hfar := inverseRadiusFourierTail_integrable 1 (by norm_num) g
  apply (hnear.add hfar).mono'
    ((Complex.measurable_ofReal.comp measurable_norm.inv).mul
      (Lp.stronglyMeasurable (physicalFourierUnitary u)).measurable).aestronglyMeasurable
  apply Eventually.of_forall
  intro k
  change ‖inverseRadiusFourierSymbol u k‖ ≤ ‖(SpatialInteraction.cutoffFormFactor 1 1 k : ℂ)‖ * ‖physicalFourierUnitary u k‖ + inverseRadiusFourierTail 1 u k
  rw [inverseRadiusFourierSymbol_norm]
  by_cases hk : ‖k‖ ≤ 1
  · simp only [SpatialInteraction.cutoffFormFactor, ite_eq_left hk, SpatialInteraction.fiberFormFactor,
      one_div, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg k)),
      inverseRadiusFourierTail, ite_eq_right (not_lt.mpr hk), add_zero, le_refl]
  · simp only [SpatialInteraction.cutoffFormFactor, ite_eq_right hk, Complex.ofReal_zero, norm_zero,
      zero_mul, inverseRadiusFourierTail, ite_eq_left (lt_of_not_ge hk), zero_add, le_refl]

end Spatial.Analysis

end
end
