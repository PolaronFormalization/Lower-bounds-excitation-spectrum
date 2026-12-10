import StrongCoupling.Spatial.Coordinates.Fourier
import ExcitationLowerBound.Center.Geometry.RieszKernelPositiveLower
import ExcitationLowerBound.Ground.Displacement.L2TranslationPeriods
import StrongCoupling.Analysis.Sobolev.Embedding
import StrongCoupling.Analysis.Sobolev.FirstOrder
import StrongCoupling.Analysis.Sobolev.FirstOrderFourier
import StrongCoupling.Analysis.Sobolev.Test
import StrongCoupling.Analysis.Sobolev.WeakGraph
import StrongCoupling.Analysis.Sobolev.WeightedNorm
import StrongCoupling.Classical.Hessian.Columns
import StrongCoupling.Classical.Hessian.Operator.Generators
import StrongCoupling.Classical.Hessian.Operator.Variations
import StrongCoupling.Classical.Minimizers.Centered
import StrongCoupling.Spatial.Analysis.SmoothTestDensity
import StrongCoupling.Spatial.Basic

/-!
# Pekar Overlap Separation
-/

section

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis

/-- The source overlap is the real original L2 pairing of phi squared with
its translate; the sign comes from the native translated-measure convention. -/
theorem pekarTranslatedOverlap_reference_inner (q : Spatial.EuclideanSpace3) :
    (inner ℂ pekarFieldSquareL2 (StrongCoupling.Analysis.Sobolev.lpTranslation 2 (-q) pekarFieldSquareL2)).re=
      pekarTranslatedOverlap (fieldDensityMeasure StrongCoupling.Pekar.centeredField) q := by
  have hi := L2.integrable_inner (𝕜 := ℂ) pekarFieldSquareL2 (StrongCoupling.Analysis.Sobolev.lpTranslation 2 (-q) pekarFieldSquareL2)
  have he : inner ℂ pekarFieldSquareL2 (StrongCoupling.Analysis.Sobolev.lpTranslation 2 (-q) pekarFieldSquareL2)=
      ∫ y : Spatial.EuclideanSpace3, inner ℂ (pekarFieldSquareL2 y) (StrongCoupling.Analysis.Sobolev.lpTranslation 2 (-q) pekarFieldSquareL2 y) :=
    L2.inner_def _ _
  have hre : (inner ℂ pekarFieldSquareL2 (StrongCoupling.Analysis.Sobolev.lpTranslation 2 (-q) pekarFieldSquareL2)).re=
      ∫ y : Spatial.EuclideanSpace3, (inner ℂ (pekarFieldSquareL2 y) (StrongCoupling.Analysis.Sobolev.lpTranslation 2 (-q) pekarFieldSquareL2 y)).re :=
    (congrArg Complex.re he).trans (integral_re hi).symm
  refine hre.trans ?_
  rw [pekarTranslatedOverlap_eq_shift,integral_pekarReferenceMeasure]
  apply integral_congr_ae
  have hp := (measurePreserving_sub_right (volume : Measure Spatial.EuclideanSpace3) (-q)).quasiMeasurePreserving.ae
    pekarFieldSquareL2_ae
  filter_upwards [pekarFieldSquareL2_ae,StrongCoupling.Analysis.Sobolev.lpTranslation_ae 2 (-q) pekarFieldSquareL2,hp] with y hy ht hz
  rw [ht,hz,hy]
  simp only [RCLike.inner_apply',Complex.conj_ofReal,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero,sub_neg_eq_add]
  change pekarFieldSquareValue y*pekarFieldSquareValue (y+q)=
    pekarFieldSquareValue (y+q)*(pekarFieldConvolutionRepresentative y)^2
  unfold pekarFieldSquareValue
  ring

/-- Exact source overlap defect, with its sharp factor one half. -/
theorem pekarTranslatedOverlap_reference_defect (q : Spatial.EuclideanSpace3) :
    pekarFieldFourthMoment-pekarTranslatedOverlap (fieldDensityMeasure StrongCoupling.Pekar.centeredField) q=
      (1/2)*‖pekarFieldSquareL2-StrongCoupling.Analysis.Sobolev.lpTranslation 2 (-q) pekarFieldSquareL2‖^2 := by
  have h := norm_sub_sq (𝕜 := ℂ) pekarFieldSquareL2 (StrongCoupling.Analysis.Sobolev.lpTranslation 2 (-q) pekarFieldSquareL2)
  change ‖pekarFieldSquareL2-StrongCoupling.Analysis.Sobolev.lpTranslation 2 (-q) pekarFieldSquareL2‖^2=
    ‖pekarFieldSquareL2‖^2-2*(inner ℂ pekarFieldSquareL2 (StrongCoupling.Analysis.Sobolev.lpTranslation 2 (-q) pekarFieldSquareL2)).re+
      ‖StrongCoupling.Analysis.Sobolev.lpTranslation 2 (-q) pekarFieldSquareL2‖^2 at h
  rw [LinearIsometry.norm_map,pekarFieldSquareL2_norm_sq,pekarTranslatedOverlap_reference_inner] at h
  linarith only [h]

theorem pekarTranslatedOverlap_reference_le (q : Spatial.EuclideanSpace3) :
    pekarTranslatedOverlap (fieldDensityMeasure StrongCoupling.Pekar.centeredField) q ≤ pekarFieldFourthMoment := by
  have h := pekarTranslatedOverlap_reference_defect q
  nlinarith only [h,sq_nonneg ‖pekarFieldSquareL2-StrongCoupling.Analysis.Sobolev.lpTranslation 2 (-q) pekarFieldSquareL2‖]

theorem pekarTranslatedOverlap_reference_zero :
    pekarTranslatedOverlap (fieldDensityMeasure StrongCoupling.Pekar.centeredField) 0=pekarFieldFourthMoment := by
  have h := pekarTranslatedOverlap_reference_defect 0
  simp only [neg_zero,StrongCoupling.Analysis.Sobolev.lpTranslation_zero,sub_self,norm_zero,zero_pow (by norm_num : (2:ℕ) ≠ 0),mul_zero] at h
  linarith only [h]

theorem pekarTranslatedOverlap_reference_maximum_unique (q : Spatial.EuclideanSpace3)
    (hq : pekarTranslatedOverlap (fieldDensityMeasure StrongCoupling.Pekar.centeredField) q=pekarFieldFourthMoment) : q=0 := by
  have h := pekarTranslatedOverlap_reference_defect q
  rw [hq,sub_self] at h
  have hn : ‖pekarFieldSquareL2-StrongCoupling.Analysis.Sobolev.lpTranslation 2 (-q) pekarFieldSquareL2‖^2=0 := by linarith only [h]
  have hp : StrongCoupling.Analysis.Sobolev.lpTranslation 2 (-q) pekarFieldSquareL2=pekarFieldSquareL2 :=
    (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hn))).symm
  exact neg_eq_zero.mp (lpTranslation_no_nonzero_period pekarFieldSquareL2 pekarFieldSquareL2_ne_zero (-q) hp)

theorem pekarFieldFourthMoment_pos : 0 < pekarFieldFourthMoment := by
  rw [←pekarFieldSquareL2_norm_sq]
  exact sq_pos_of_pos (norm_pos_iff.mpr pekarFieldSquareL2_ne_zero)

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped ContDiff InnerProductSpace
namespace Spatial.Analysis

theorem pekarFieldSquareValue_complex_coordinate_derivative (j : Fin 3) (x : Spatial.EuclideanSpace3) :
    fderiv ℝ (fun y => (pekarFieldSquareValue y:ℂ)) x (momentumAxis j)=
      2*(pekarFieldConvolutionRepresentative x:ℂ)*
        fderiv ℝ (fun y => (pekarFieldConvolutionRepresentative y:ℂ)) x (momentumAxis j) := by
  let u : Spatial.EuclideanSpace3 → ℂ := fun y => (pekarFieldConvolutionRepresentative y:ℂ)
  have hu : Differentiable ℝ u :=
    (Complex.ofRealCLM.contDiff.comp pekarFieldConvolutionRepresentative_contDiff).differentiable (by simp)
  have he : (fun y => (pekarFieldSquareValue y:ℂ))=(fun y => u y*u y) := by
    funext y
    simp only [pekarFieldSquareValue,u,pow_two,Complex.ofReal_mul]
  have hsq := (hu x).hasFDerivAt.mul (hu x).hasFDerivAt
  have hD : fderiv ℝ (fun y => u y*u y) x=u x • fderiv ℝ u x+u x • fderiv ℝ u x := hsq.fderiv
  rw [he,hD]
  simp only [add_apply,smul_apply,smul_eq_mul]
  dsimp only [u]
  ring

theorem memLp_pekarFieldSquare_complex_coordinate_derivative (j : Fin 3) :
    MemLp (fun x : Spatial.EuclideanSpace3 =>
      fderiv ℝ (fun y => (pekarFieldSquareValue y:ℂ)) x (momentumAxis j)) 2 volume := by
  obtain ⟨B,hB,hbound⟩ := pekarFieldConvolutionRepresentative_bounded
  have hd := memLp_pekarField_complex_coordinate_derivative j
  have hm : AEStronglyMeasurable (fun x : Spatial.EuclideanSpace3 =>
      fderiv ℝ (fun y => (pekarFieldSquareValue y:ℂ)) x (momentumAxis j)) volume := by
    have hc : ContDiff ℝ ∞ (fun y : Spatial.EuclideanSpace3 => (pekarFieldSquareValue y:ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (pekarFieldConvolutionRepresentative_contDiff.pow 2)
    exact ((hc.continuous_fderiv (by simp)).clm_apply continuous_const).aestronglyMeasurable
  apply (hd.norm.const_mul (2*B)).mono' hm
  filter_upwards [] with x
  rw [pekarFieldSquareValue_complex_coordinate_derivative,norm_mul,norm_mul]
  have hb : ‖(pekarFieldConvolutionRepresentative x:ℂ)‖ ≤ B := by
    simpa only [Complex.norm_real,Real.norm_eq_abs] using hbound x
  have htwo : ‖(2:ℂ)‖=2 := by norm_num
  rw [htwo]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by norm_num)) (norm_nonneg _)

/-- The square belongs to the original weak H1 graph with its actual smooth
coordinate derivatives, not a separately supplied gradient. -/
def pekarFieldSquareH1Input : StrongCoupling.Analysis.Sobolev.WeakSpace 1 :=
  StrongCoupling.Analysis.Sobolev.firstOrderOfWeakDerivatives pekarFieldSquareL2
    (fun j => (memLp_pekarFieldSquare_complex_coordinate_derivative j).toLp
      (fun x => fderiv ℝ (fun y => (pekarFieldSquareValue y:ℂ)) x (momentumAxis j)))
    (fun j φ => smoothL2_weak_coordinate_derivative (fun y => (pekarFieldSquareValue y:ℂ))
      (Complex.ofRealCLM.contDiff.comp (pekarFieldConvolutionRepresentative_contDiff.pow 2))
      memLp_pekarFieldSquareValue_complex j (memLp_pekarFieldSquare_complex_coordinate_derivative j) φ)

theorem pekarFieldSquareH1Input_zero :
    pekarFieldSquareH1Input.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)=pekarFieldSquareL2 :=
  StrongCoupling.Analysis.Sobolev.firstOrderCoordinates_zero _ _

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis

/-- The exact physical phase convention has sharp unit translation slope. -/
theorem physicalPhase_sub_one_le (k a : Spatial.EuclideanSpace3) :
    ‖physicalPhase k a-1‖ ≤ ‖a‖*‖k‖ := by
  have hp : physicalPhase k a=scalarLinePhase (inner ℝ a k) 1 := by
    unfold physicalPhase scalarLinePhase
    simp only [mul_one]
  rw [hp]
  exact (scalarLinePhase_sub_one_bound _).trans (abs_real_inner_le_norm _ _)

set_option maxHeartbeats 550000 in
/-- Sharp source H1 translation estimate in the original Fourier normalization.
The three squared weak derivative norms combine as the Euclidean gradient norm. -/
theorem lpTranslation_sobolev_gradient_bound_sq (u : StrongCoupling.Analysis.Sobolev.WeakSpace 1)
    (a : Spatial.EuclideanSpace3) :
    ‖StrongCoupling.Analysis.Sobolev.lpTranslation 2 a (u.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))-u.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)‖^2 ≤
      ‖a‖^2*StrongCoupling.Analysis.Sobolev.gradientNorm u^2 := by
  let U := u.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)
  let F := physicalFourierUnitary U
  let V := phaseAt F a-F
  let G : Spatial.EuclideanSpace3 → ℝ := fun k =>
    ∑ j : Fin 3, ‖(k j:ℂ)*F k‖^2
  have hGj (j : Fin 3) : Integrable (fun k : Spatial.EuclideanSpace3 => ‖(k j:ℂ)*F k‖^2) volume := by
    simpa only [U,F,Spatial.Coordinates.physicalFourier_eq, StrongCoupling.Analysis.Sobolev.coordinateMonomial_firstIndex] using StrongCoupling.Analysis.Sobolev.integrable_sq_coordinateMoment u (StrongCoupling.Analysis.Sobolev.firstIndex j)
  have hGi : Integrable G volume := integrable_finsetSum _ (fun j _ => hGj j)
  have hGe : (∫ k, G k)=StrongCoupling.Analysis.Sobolev.gradientNorm u^2 := by
    calc
      _ = ∑ j : Fin 3, ∫ k, ‖(k j:ℂ)*F k‖^2 := integral_finsetSum _ (fun j _ => hGj j)
      _ = ∑ j : Fin 3, ‖u.val (StrongCoupling.Analysis.Sobolev.firstIndex j)‖^2 := by
        apply Finset.sum_congr rfl
        intro j _
        simpa only [U,F,Spatial.Coordinates.physicalFourier_eq, StrongCoupling.Analysis.Sobolev.coordinateMonomial_firstIndex] using StrongCoupling.Analysis.Sobolev.integral_sq_coordinateMoment u (StrongCoupling.Analysis.Sobolev.firstIndex j)
      _ = StrongCoupling.Analysis.Sobolev.gradientNorm u^2 := (Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))).symm
  have hGp (k : Spatial.EuclideanSpace3) : G k=‖k‖^2*‖F k‖^2 := by
    simp only [G,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
    rw [EuclideanSpace.real_norm_sq_eq,Finset.sum_mul]
  have hbound : ∀ᵐ k ∂(volume : Measure Spatial.EuclideanSpace3), ‖V k‖^2 ≤ ‖a‖^2*G k := by
    filter_upwards [Lp.coeFn_sub (phaseAt F a) F,phaseAt_ae F a] with k hs hp
    change V k=phaseAt F a k-F k at hs
    have hv : V k=(physicalPhase k a-1)*F k := by rw [hs,hp]; ring
    have hb : ‖V k‖ ≤ (‖a‖*‖k‖)*‖F k‖ := by
      rw [hv,norm_mul]
      exact mul_le_mul_of_nonneg_right (physicalPhase_sub_one_le k a) (norm_nonneg _)
    have hh := (sq_le_sq₀ (norm_nonneg (V k)) (by positivity : 0 ≤ (‖a‖*‖k‖)*‖F k‖)).mpr hb
    rw [hGp]
    nlinarith only [hh]
  have hVi := (memLp_two_iff_integrable_sq_norm (Lp.memLp V).aestronglyMeasurable).mp (Lp.memLp V)
  have hunit : ‖StrongCoupling.Analysis.Sobolev.lpTranslation 2 a U-U‖=‖V‖ := by
    have h := physicalFourierUnitary.norm_map (StrongCoupling.Analysis.Sobolev.lpTranslation 2 a U-U)
    change ‖physicalFourierUnitary (translation a U-U)‖ = _ at h
    rw [map_sub,physicalFourier_translation,modulation_phaseAt] at h
    exact h.symm
  calc
    _ = ‖V‖^2 := congrArg (fun t : ℝ => t^2) hunit
    _ = ∫ k, ‖V k‖^2 := l2_norm_sq (𝕜 := ℂ) V
    _ ≤ ∫ k, ‖a‖^2*G k := integral_mono_ae hVi (hGi.const_mul (‖a‖^2)) hbound
    _ = ‖a‖^2*StrongCoupling.Analysis.Sobolev.gradientNorm u^2 :=
      (integral_const_mul _ _).trans (congrArg (fun t : ℝ => ‖a‖^2*t) hGe)

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis

/-- The literal source C2, one half the squared original weak gradient norm. -/
def pekarOverlapGradientConstant : ℝ := (1/2)*StrongCoupling.Analysis.Sobolev.gradientNorm pekarFieldSquareH1Input^2

theorem pekarOverlapGradientConstant_nonneg : 0 ≤ pekarOverlapGradientConstant := by
  unfold pekarOverlapGradientConstant
  positivity

theorem pekarTranslatedOverlap_reference_quadratic_gap (q : Spatial.EuclideanSpace3) :
    0 ≤ pekarFieldFourthMoment-pekarTranslatedOverlap (fieldDensityMeasure StrongCoupling.Pekar.centeredField) q ∧
    pekarFieldFourthMoment-pekarTranslatedOverlap (fieldDensityMeasure StrongCoupling.Pekar.centeredField) q ≤
      pekarOverlapGradientConstant*‖q‖^2 := by
  have h := lpTranslation_sobolev_gradient_bound_sq pekarFieldSquareH1Input (-q)
  rw [pekarFieldSquareH1Input_zero,norm_neg,norm_sub_rev] at h
  refine ⟨sub_nonneg.mpr (pekarTranslatedOverlap_reference_le q),?_⟩
  rw [pekarTranslatedOverlap_reference_defect]
  calc
    _ ≤ (1/2)*(‖q‖^2*StrongCoupling.Analysis.Sobolev.gradientNorm pekarFieldSquareH1Input^2) :=
      mul_le_mul_of_nonneg_left h (by norm_num)
    _ = _ := by unfold pekarOverlapGradientConstant; ring

/-- The original chosen field in its native H1 graph, with the already
identified negative translation generators as weak coordinate derivatives. -/
def pekarChosenFieldH1Input : StrongCoupling.Analysis.Sobolev.WeakSpace 1 :=
  StrongCoupling.Analysis.Sobolev.firstOrderOfWeakDerivatives StrongCoupling.Pekar.centeredField
    (fun j => -StrongCoupling.Pekar.centeredFieldTranslationDerivative j) StrongCoupling.Pekar.centeredField_weakDerivative

theorem pekarChosenFieldH1Input_zero :
    pekarChosenFieldH1Input.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)=StrongCoupling.Pekar.centeredField :=
  StrongCoupling.Analysis.Sobolev.firstOrderCoordinates_zero _ _

/-- Both source estimates, sharp locally and bounded globally, combine with
exactly the source maximum constant. -/
theorem pekarChosenField_translation_min_bound (q : Spatial.EuclideanSpace3) :
    ‖StrongCoupling.Analysis.Sobolev.lpTranslation 2 q StrongCoupling.Pekar.centeredField-StrongCoupling.Pekar.centeredField‖^2 ≤
      max (StrongCoupling.Analysis.Sobolev.gradientNorm pekarChosenFieldH1Input^2) (4*‖StrongCoupling.Pekar.centeredField‖^2)*min (‖q‖^2) 1 := by
  have hlocal := lpTranslation_sobolev_gradient_bound_sq pekarChosenFieldH1Input q
  rw [pekarChosenFieldH1Input_zero] at hlocal
  have hglobal : ‖StrongCoupling.Analysis.Sobolev.lpTranslation 2 q StrongCoupling.Pekar.centeredField-StrongCoupling.Pekar.centeredField‖^2 ≤ 4*‖StrongCoupling.Pekar.centeredField‖^2 := by
    have h := norm_sub_le (StrongCoupling.Analysis.Sobolev.lpTranslation 2 q StrongCoupling.Pekar.centeredField) StrongCoupling.Pekar.centeredField
    rw [LinearIsometry.norm_map] at h
    nlinarith only [h,norm_nonneg (StrongCoupling.Analysis.Sobolev.lpTranslation 2 q StrongCoupling.Pekar.centeredField-StrongCoupling.Pekar.centeredField),norm_nonneg StrongCoupling.Pekar.centeredField]
  by_cases hq : ‖q‖^2 ≤ 1
  · rw [min_eq_left hq]
    have hm := mul_le_mul_of_nonneg_right
      (le_max_left (StrongCoupling.Analysis.Sobolev.gradientNorm pekarChosenFieldH1Input^2) (4*‖StrongCoupling.Pekar.centeredField‖^2)) (sq_nonneg ‖q‖)
    nlinarith only [hlocal,hm]
  · rw [min_eq_right (le_of_not_ge hq),mul_one]
    exact hglobal.trans (le_max_right _ _)

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace Spatial.Analysis

private theorem euclideanCocompact_isCountablyGenerated :
    (cocompact Spatial.EuclideanSpace3).IsCountablyGenerated := by
  rw [←(Metric.cobounded_eq_cocompact (α := Spatial.EuclideanSpace3)),
    ←(comap_norm_atTop (E := Spatial.EuclideanSpace3))]
  infer_instance

/-- Translated integration of an actual bounded continuous function vanishing
at infinity, against an arbitrary finite measure. -/
theorem finiteMeasure_translation_integral_tendsto_zero
    (f : Spatial.EuclideanSpace3 → ℝ) (hf : Continuous f) (B : ℝ)
    (hB : ∀ y, ‖f y‖ ≤ B) (hf0 : Tendsto f (cocompact Spatial.EuclideanSpace3) (𝓝 0))
    (ν : Measure Spatial.EuclideanSpace3) [IsFiniteMeasure ν] :
    Tendsto (fun q : Spatial.EuclideanSpace3 => ∫ y, f (y+q) ∂ν)
      (cocompact Spatial.EuclideanSpace3) (𝓝 0) := by
  have := euclideanCocompact_isCountablyGenerated
  have hm (q : Spatial.EuclideanSpace3) : AEStronglyMeasurable (fun y => f (y+q)) ν :=
    (hf.comp (continuous_id.add continuous_const)).aestronglyMeasurable
  have hb (q : Spatial.EuclideanSpace3) : ∀ᵐ y ∂ν, ‖f (y+q)‖ ≤ B := ae_of_all ν (fun y => hB (y+q))
  have ht : ∀ᵐ y ∂ν, Tendsto (fun q : Spatial.EuclideanSpace3 => f (y+q))
      (cocompact Spatial.EuclideanSpace3) (𝓝 0) := by
    filter_upwards [] with y
    have hy : Tendsto (fun q : Spatial.EuclideanSpace3 => y+q)
        (cocompact Spatial.EuclideanSpace3) (cocompact Spatial.EuclideanSpace3) := by
      change map (Homeomorph.addLeft y) (cocompact Spatial.EuclideanSpace3) ≤ cocompact Spatial.EuclideanSpace3
      rw [(Homeomorph.addLeft y).map_cocompact]
    exact hf0.comp hy
  have h := tendsto_integral_filter_of_dominated_convergence (μ := ν)
    (l := cocompact Spatial.EuclideanSpace3) (fun _ : Spatial.EuclideanSpace3 => B)
    (Eventually.of_forall hm) (Eventually.of_forall hb) (integrable_const (μ := ν) B) ht
  simpa only [integral_zero] using h

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace Spatial.Analysis

/-- Decay of the actual smooth field, using its already proved source bound. -/
theorem pekarFieldConvolutionRepresentative_tendsto_zero :
    Tendsto pekarFieldConvolutionRepresentative (cocompact Spatial.EuclideanSpace3) (𝓝 0) := by
  obtain ⟨C,hC,hbound⟩ := pekarFieldConvolutionRepresentative_word_decay []
  change ∀ y, |pekarFieldConvolutionRepresentative y| ≤ C/(1+‖y‖)^2 at hbound
  have h1 : Tendsto (fun y : Spatial.EuclideanSpace3 => 1+‖y‖)
      (cocompact Spatial.EuclideanSpace3) atTop :=
    tendsto_atTop_mono (fun y => by linarith only [norm_nonneg y]) tendsto_norm_cocompact_atTop
  have h2 : Tendsto (fun y : Spatial.EuclideanSpace3 => (1+‖y‖)^2)
      (cocompact Spatial.EuclideanSpace3) atTop :=
    (tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0)).comp h1
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  exact squeeze_zero (fun y => norm_nonneg _) (fun y => by simpa only [Real.norm_eq_abs] using hbound y)
    (h2.const_div_atTop C)

theorem pekarFieldSquareValue_tendsto_zero :
    Tendsto pekarFieldSquareValue (cocompact Spatial.EuclideanSpace3) (𝓝 0) := by
  change Tendsto (fun y : Spatial.EuclideanSpace3 => (pekarFieldConvolutionRepresentative y)^2)
    (cocompact Spatial.EuclideanSpace3) (𝓝 0)
  simpa only [zero_pow (by norm_num : (2:ℕ) ≠ 0)] using pekarFieldConvolutionRepresentative_tendsto_zero.pow 2

/-- The original overlap tends to zero at spatial infinity. The source's
proved global field bound dominates integration against the finite original
reference density; its mass is not normalized. -/
theorem pekarTranslatedOverlap_reference_tendsto_zero :
    Tendsto (pekarTranslatedOverlap (fieldDensityMeasure StrongCoupling.Pekar.centeredField))
      (cocompact Spatial.EuclideanSpace3) (𝓝 0) := by
  obtain ⟨A,L,hA,hL⟩ := pekarFieldSquareValue_bounded_lipschitz
  have h := finiteMeasure_translation_integral_tendsto_zero pekarFieldSquareValue hL.continuous (A:ℝ)
    (fun y => by simpa only [Real.norm_eq_abs] using hA y) pekarFieldSquareValue_tendsto_zero
    (fieldDensityMeasure StrongCoupling.Pekar.centeredField)
  exact h.congr' (Eventually.of_forall (fun q => (pekarTranslatedOverlap_eq_shift _ q).symm))

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace Spatial.Analysis

/-- Strict overlap loss away from zero, before choosing the polynomial
parameter. The constant is uniform over the entire unbounded exterior. -/
theorem pekarTranslatedOverlap_reference_separated (r : ℝ) (hr : 0 < r) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ q : Spatial.EuclideanSpace3, r ≤ ‖q‖ →
      2*γ ≤ pekarFieldFourthMoment-pekarTranslatedOverlap (fieldDensityMeasure StrongCoupling.Pekar.centeredField) q := by
  let S := pekarTranslatedOverlap (fieldDensityMeasure StrongCoupling.Pekar.centeredField)
  let a := pekarFieldFourthMoment
  have ha : 0 < a := pekarFieldFourthMoment_pos
  have hc : Continuous (fun q => a-S q) := continuous_const.sub (pekarTranslatedOverlap_continuous _)
  have htail : ∀ᶠ q in cocompact Spatial.EuclideanSpace3, S q < a/2 :=
    pekarTranslatedOverlap_reference_tendsto_zero.eventually (Iio_mem_nhds (half_pos ha))
  obtain ⟨R,hR⟩ := Metric.closedBall_compl_subset_of_mem_cocompact htail (0 : Spatial.EuclideanSpace3)
  let K : Set Spatial.EuclideanSpace3 := Metric.closedBall 0 R ∩ {q | r ≤ ‖q‖}
  have hK : IsCompact K := (isCompact_closedBall (0 : Spatial.EuclideanSpace3) R).inter_right
    (isClosed_le continuous_const continuous_norm)
  have hpos (q : Spatial.EuclideanSpace3) (hq : r ≤ ‖q‖) : 0 < a-S q := by
    have hle := pekarTranslatedOverlap_reference_le q
    by_contra! hn
    have he : S q=a := by linarith only [hle,hn]
    have hz := pekarTranslatedOverlap_reference_maximum_unique q he
    rw [hz,norm_zero] at hq
    exact (not_le_of_gt hr) hq
  by_cases hne : K.Nonempty
  · obtain ⟨q₀,hq₀,hmin⟩ := hK.exists_isMinOn hne hc.continuousOn
    have hm : 0 < a-S q₀ := hpos q₀ hq₀.2
    let γ := (1/2)*min (a/2) (a-S q₀)
    refine ⟨γ,by dsimp only [γ]; positivity,?_⟩
    intro q hq
    change 2*γ ≤ a-S q
    have he : 2*γ=min (a/2) (a-S q₀) := by dsimp only [γ]; ring
    rw [he]
    by_cases hball : q ∈ Metric.closedBall (0 : Spatial.EuclideanSpace3) R
    · exact (min_le_right _ _).trans (hmin ⟨hball,hq⟩)
    · have ht : S q < a/2 := hR hball
      exact (min_le_left _ _).trans (by linarith only [ht])
  · refine ⟨a/4,by positivity,?_⟩
    intro q hq
    have hball : q ∉ Metric.closedBall (0 : Spatial.EuclideanSpace3) R := by
      intro hb
      exact hne ⟨q,hb,hq⟩
    have ht : S q < a/2 := hR hball
    change 2*(a/4) ≤ a-S q
    linarith only [ht]

end Spatial.Analysis

end
end
