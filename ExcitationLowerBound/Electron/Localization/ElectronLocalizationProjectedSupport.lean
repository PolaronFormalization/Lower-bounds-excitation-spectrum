import ExcitationLowerBound.Electron.Localization.ElectronLocalizationCutoffInteractionIntegral
import ExcitationLowerBound.Electron.Localization.MomentumCubePhysicalProjection
import StrongCoupling.Analysis.Sobolev.Test
import StrongCoupling.Analysis.Sobolev.Translation
import StrongCoupling.Spatial.Analysis.PhaseDerivative
import StrongCoupling.Spatial.Fock.FiberFields

/-!
# Electron Localization Projected Support
-/

section

/-! Actual physical finite-dimensional range and orthogonal projection identity. -/
noncomputable section
namespace Spatial.Analysis

/-- The literal weighted momentum span transported into physical L². -/
def momentumCubePhysicalSpan (Λ h : ℝ) (hΛ : 0 < Λ) (y : Spatial.EuclideanSpace3) :
    Submodule ℂ Spatial.OnePhonon :=
  (momentumCubeSpan Λ h hΛ y).map
    (physicalFourierUnitary (H := ℂ)).symm.toLinearEquiv.toLinearMap

private instance momentumCubePhysicalSpan_finiteDimensional (Λ h : ℝ) (hΛ : 0 < Λ)
    (y : Spatial.EuclideanSpace3) : FiniteDimensional ℂ (momentumCubePhysicalSpan Λ h hΛ y) := by
  unfold momentumCubePhysicalSpan
  infer_instance

/-- The transported operator is the genuine orthogonal projection onto its
actual physical finite-dimensional span. -/
lemma momentumCubePhysicalProjection_eq_starProjection (Λ h : ℝ) (hΛ : 0 < Λ)
    (y : Spatial.EuclideanSpace3) :
    momentumCubePhysicalProjection Λ h hΛ y = (momentumCubePhysicalSpan Λ h hΛ y).starProjection := by
  apply ContinuousLinearMap.ext
  intro f
  exact (Submodule.starProjection_map_apply (physicalFourierUnitary (H := ℂ)).symm
    (momentumCubeSpan Λ h hΛ y) f).symm

lemma momentumCubePhysicalProjection_range (Λ h : ℝ) (hΛ : 0 < Λ)
    (y : Spatial.EuclideanSpace3) :
    (momentumCubePhysicalProjection Λ h hΛ y).range = momentumCubePhysicalSpan Λ h hΛ y := by
  rw [momentumCubePhysicalProjection_eq_starProjection, Submodule.range_starProjection]

/-- The physical projection has the exact finite rank bound. -/
theorem momentumCubePhysicalProjection_rank_le (Λ h : ℝ) (hΛ : 0 < Λ) (hh : 0 < h)
    (y : Spatial.EuclideanSpace3) :
    (Module.finrank ℂ (momentumCubePhysicalProjection Λ h hΛ y).range : ℝ) ≤
      (2 * Λ / h + 3) ^ 3 := by
  rw [momentumCubePhysicalProjection_range]
  have hr : Module.finrank ℂ (momentumCubePhysicalSpan Λ h hΛ y) ≤
      Module.finrank ℂ (momentumCubeSpan Λ h hΛ y) :=
    Submodule.finrank_map_le _ _
  calc
    _ ≤ (Module.finrank ℂ (momentumCubeSpan Λ h hΛ y) : ℝ) := by exact_mod_cast hr
    _ ≤ _ := momentumCubeSpan_finrank_le Λ h hΛ hh y

lemma momentumCubePhysicalProjection_idempotent (Λ h : ℝ) (hΛ : 0 < Λ)
    (y : Spatial.EuclideanSpace3) (f : Spatial.OnePhonon) :
    momentumCubePhysicalProjection Λ h hΛ y (momentumCubePhysicalProjection Λ h hΛ y f) =
      momentumCubePhysicalProjection Λ h hΛ y f := by
  simp only [momentumCubePhysicalProjection_eq_starProjection]
  exact Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ _)

end Spatial.Analysis

end
end

section

/-! The exact source translation conjugation for the physical finite projection. -/
noncomputable section
open MeasureTheory Set
namespace Spatial.Analysis

def momentumCubePhysicalWeight (Λ h : ℝ) (hΛ : 0 < Λ)
    (y : Spatial.EuclideanSpace3) (a : Fin 3 → ℤ) : Spatial.OnePhonon :=
  physicalFourierUnitary.symm (momentumCubePhasedWeight Λ h hΛ y a)

private lemma momentumCubePhasedWeight_zero (Λ h : ℝ) (hΛ : 0 < Λ) (a : Fin 3 → ℤ) :
    momentumCubePhasedWeight Λ h hΛ 0 a = momentumCubeUnitWeight Λ h hΛ a := by
  apply Lp.ext
  filter_upwards [modulation_ae (0 : Spatial.EuclideanSpace3) (momentumCubeUnitWeight Λ h hΛ a)] with k hk
  change momentumCubePhasedWeight Λ h hΛ 0 a k = _
  change momentumCubePhasedWeight Λ h hΛ 0 a k = physicalPhase 0 k • momentumCubeUnitWeight Λ h hΛ a k at hk
  simpa only [physicalPhase, inner_zero_right, neg_zero, Complex.ofReal_zero,
    zero_mul, Complex.exp_zero, one_smul] using hk

lemma momentumCubePhysicalWeight_translation (Λ h : ℝ) (hΛ : 0 < Λ)
    (y : Spatial.EuclideanSpace3) (a : Fin 3 → ℤ) :
    momentumCubePhysicalWeight Λ h hΛ y a =
      StrongCoupling.Analysis.Sobolev.lpTranslation 2 y (momentumCubePhysicalWeight Λ h hΛ 0 a) := by
  apply (physicalFourierUnitary (H := ℂ)).injective
  change physicalFourierUnitary (physicalFourierUnitary.symm (momentumCubePhasedWeight Λ h hΛ y a)) =
    physicalFourierUnitary (translation y (physicalFourierUnitary.symm (momentumCubePhasedWeight Λ h hΛ 0 a)))
  rw [physicalFourier_translation]
  simp only [physicalFourierUnitary.apply_symm_apply, momentumCubePhasedWeight_zero]
  rfl

private lemma momentumCubePhysicalSpan_eq_span (Λ h : ℝ) (hΛ : 0 < Λ)
    (y : Spatial.EuclideanSpace3) :
    momentumCubePhysicalSpan Λ h hΛ y = Submodule.span ℂ
      (Set.range (fun a : ↥(momentumCubeActive Λ h hΛ) => momentumCubePhysicalWeight Λ h hΛ y a.val)) := by
  unfold momentumCubePhysicalSpan momentumCubeSpan
  rw [Submodule.map_span, ← Set.range_comp']
  rfl

lemma momentumCubePhysicalSpan_translation (Λ h : ℝ) (hΛ : 0 < Λ)
    (y : Spatial.EuclideanSpace3) :
    momentumCubePhysicalSpan Λ h hΛ y =
      (momentumCubePhysicalSpan Λ h hΛ 0).map (StrongCoupling.Analysis.Sobolev.lpTranslationTwoEquiv y).toLinearEquiv.toLinearMap := by
  rw [momentumCubePhysicalSpan_eq_span, momentumCubePhysicalSpan_eq_span,
    Submodule.map_span, ← Set.range_comp']
  apply congrArg (Submodule.span ℂ)
  apply congrArg Set.range
  funext a
  exact momentumCubePhysicalWeight_translation Λ h hΛ y a.val

/-- Source P_y = τ_y P_0 τ_y*, on original physical L². -/
theorem momentumCubePhysicalProjection_translation (Λ h : ℝ) (hΛ : 0 < Λ)
    (y : Spatial.EuclideanSpace3) (f : Spatial.OnePhonon) :
    momentumCubePhysicalProjection Λ h hΛ y f =
      StrongCoupling.Analysis.Sobolev.lpTranslation 2 y (momentumCubePhysicalProjection Λ h hΛ 0 (StrongCoupling.Analysis.Sobolev.lpTranslation 2 (-y) f)) := by
  have hs : (StrongCoupling.Analysis.Sobolev.lpTranslationTwoEquiv y).symm f = StrongCoupling.Analysis.Sobolev.lpTranslation 2 (-y) f := by
    apply (StrongCoupling.Analysis.Sobolev.lpTranslation 2 y).injective
    change StrongCoupling.Analysis.Sobolev.lpTranslation 2 y ((StrongCoupling.Analysis.Sobolev.lpTranslationTwoEquiv y).symm f) = StrongCoupling.Analysis.Sobolev.lpTranslation 2 y (StrongCoupling.Analysis.Sobolev.lpTranslation 2 (-y) f)
    rw [StrongCoupling.Analysis.Sobolev.lpTranslation_neg_right]
    exact (StrongCoupling.Analysis.Sobolev.lpTranslationTwoEquiv y).apply_symm_apply f
  have he := Submodule.starProjection_map_apply (StrongCoupling.Analysis.Sobolev.lpTranslationTwoEquiv y)
    (momentumCubePhysicalSpan Λ h hΛ 0) f
  rw [hs] at he
  have ht (v : Spatial.OnePhonon) : (StrongCoupling.Analysis.Sobolev.lpTranslationTwoEquiv y) v = StrongCoupling.Analysis.Sobolev.lpTranslation 2 y v := rfl
  simp only [ht] at he
  simpa only [momentumCubePhysicalProjection_eq_starProjection,
    ← momentumCubePhysicalSpan_translation Λ h hΛ y] using he

end Spatial.Analysis

end
end

section

/-! Strong continuity of the physical finite-rank projections. -/
noncomputable section
namespace Spatial.Analysis

/-- The physical projections depend strongly continuously on their center. -/
theorem continuous_momentumCubePhysicalProjection (Λ h : ℝ) (hΛ : 0 < Λ)
    (f : Spatial.OnePhonon) :
    Continuous (fun y : Spatial.EuclideanSpace3 => momentumCubePhysicalProjection Λ h hΛ y f) := by
  let P : Spatial.OnePhonon →L[ℂ] Spatial.OnePhonon := momentumCubePhysicalProjection Λ h hΛ 0
  have hi : Continuous (fun y : Spatial.EuclideanSpace3 => StrongCoupling.Analysis.Sobolev.lpTranslation 2 (-y) f) :=
    (StrongCoupling.Analysis.Sobolev.continuous_lpTranslation_orbit 2 (by norm_num) f).comp
      (continuous_neg : Continuous (fun y : Spatial.EuclideanSpace3 => -y))
  have hm : Continuous (fun y : Spatial.EuclideanSpace3 => P (StrongCoupling.Analysis.Sobolev.lpTranslation 2 (-y) f)) :=
    P.continuous.comp hi
  have ht : Continuous (fun p : Spatial.EuclideanSpace3 × Spatial.OnePhonon =>
      StrongCoupling.Analysis.Sobolev.lpTranslation 2 p.1 p.2) := StrongCoupling.Analysis.Sobolev.continuous_lpTranslation 2 (by norm_num)
  have hpair : Continuous (fun y : Spatial.EuclideanSpace3 => (y, P (StrongCoupling.Analysis.Sobolev.lpTranslation 2 (-y) f))) :=
    continuous_id.prodMk hm
  have ho := ht.comp hpair
  change Continuous (fun y : Spatial.EuclideanSpace3 => StrongCoupling.Analysis.Sobolev.lpTranslation 2 y (P (StrongCoupling.Analysis.Sobolev.lpTranslation 2 (-y) f))) at ho
  exact ho.congr (fun y => (momentumCubePhysicalProjection_translation Λ h hΛ y f).symm)

end Spatial.Analysis

end
end

section

/-! Full weighted momentum-cube approximation endpoint, with the literal
finite-cell construction, physical Fourier convention and translation action. -/
noncomputable section
namespace Spatial.Analysis

def momentumCubeApproximationConstant : ℝ := 125 + momentumCubeErrorConstant

lemma momentumCubeApproximationConstant_pos : 0 < momentumCubeApproximationConstant := by
  unfold momentumCubeApproximationConstant
  linarith [momentumCubeErrorConstant_nonneg]

lemma momentumCubePhysicalProjection_rank_uniform (Λ h : ℝ) (hΛ : 0 < Λ)
    (hh : 0 < h) (hle : h ≤ Λ) (y : Spatial.EuclideanSpace3) :
    (Module.finrank ℂ (momentumCubePhysicalProjection Λ h hΛ y).range : ℝ) ≤
      momentumCubeApproximationConstant * (Λ / h) ^ 3 := by
  have hratio : 1 ≤ Λ / h := (le_div_iff₀ hh).2 (by simpa using hle)
  have hb : 2 * Λ / h + 3 ≤ 5 * (Λ / h) := by
    rw [show 2 * Λ / h = 2 * (Λ / h) by ring]
    linarith
  have hn : 0 ≤ 2 * Λ / h + 3 := by positivity
  have hp := pow_le_pow_left₀ hn hb 3
  calc
    _ ≤ (2 * Λ / h + 3) ^ 3 := momentumCubePhysicalProjection_rank_le Λ h hΛ hh y
    _ ≤ (5 * (Λ / h)) ^ 3 := hp
    _ = 125 * (Λ / h) ^ 3 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (by unfold momentumCubeApproximationConstant; linarith [momentumCubeErrorConstant_nonneg])
      (pow_nonneg (div_nonneg hΛ.le hh.le) _)

lemma momentumCubePhysicalProjection_error_uniform (Λ h : ℝ) (hΛ : 0 < Λ) (hh : 0 < h)
    (x y : Spatial.EuclideanSpace3) :
    ‖momentumCubePhysicalPacket Λ hΛ x -
      momentumCubePhysicalProjection Λ h hΛ y (momentumCubePhysicalPacket Λ hΛ x)‖ ≤
      momentumCubeApproximationConstant * h * ‖x - y‖ * Real.sqrt Λ := by
  calc
    _ ≤ momentumCubeErrorConstant * h * ‖x - y‖ * Real.sqrt Λ :=
      momentumCubePhysicalProjection_error_le Λ h hΛ hh x y
    _ ≤ _ := by
      have hc : momentumCubeErrorConstant ≤ momentumCubeApproximationConstant := by
        unfold momentumCubeApproximationConstant
        linarith
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hh.le) (norm_nonneg _))
        (Real.sqrt_nonneg _)

/-- Weighted momentum cubes, including orthogonal projection,
finite rank, exact phase-conjugation and strong continuity. The positive
cutoff proof is derived from Λ≥1, so no extra cutoff assumption is used. -/
theorem momentumCubePhysicalProjection_estimates :
    ∃ C : ℝ, 0 < C ∧ ∀ (Λ h : ℝ) (hΛone : 1 ≤ Λ) (hh : 0 < h), h ≤ Λ →
      let hΛ : 0 < Λ := lt_of_lt_of_le zero_lt_one hΛone
      (∀ y : Spatial.EuclideanSpace3,
        FiniteDimensional ℂ (momentumCubePhysicalSpan Λ h hΛ y) ∧
        momentumCubePhysicalProjection Λ h hΛ y = (momentumCubePhysicalSpan Λ h hΛ y).starProjection ∧
        (Module.finrank ℂ (momentumCubePhysicalProjection Λ h hΛ y).range : ℝ) ≤ C * (Λ / h) ^ 3) ∧
      (∀ x y : Spatial.EuclideanSpace3,
        ‖momentumCubePhysicalPacket Λ hΛ x -
          momentumCubePhysicalProjection Λ h hΛ y (momentumCubePhysicalPacket Λ hΛ x)‖ ≤
          C * h * ‖x - y‖ * Real.sqrt Λ) ∧
      (∀ (y : Spatial.EuclideanSpace3) (f : Spatial.OnePhonon),
        momentumCubePhysicalProjection Λ h hΛ y f =
          StrongCoupling.Analysis.Sobolev.lpTranslation 2 y (momentumCubePhysicalProjection Λ h hΛ 0 (StrongCoupling.Analysis.Sobolev.lpTranslation 2 (-y) f))) ∧
      (∀ f : Spatial.OnePhonon, Continuous (fun y : Spatial.EuclideanSpace3 =>
        momentumCubePhysicalProjection Λ h hΛ y f)) := by
  refine ⟨momentumCubeApproximationConstant, momentumCubeApproximationConstant_pos, ?_⟩
  intro Λ h hΛone hh hle
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro y
    exact ⟨inferInstance, momentumCubePhysicalProjection_eq_starProjection Λ h _ y,
      momentumCubePhysicalProjection_rank_uniform Λ h _ hh hle y⟩
  · exact fun x y => momentumCubePhysicalProjection_error_uniform Λ h _ hh x y
  · exact fun y f => momentumCubePhysicalProjection_translation Λ h _ y f
  · exact fun f => continuous_momentumCubePhysicalProjection Λ h _ f

end Spatial.Analysis

end
end

section

/-! The actual electron-dependent localized finite-mode residual kernel.
This is independent of the still-separate singular-form/localization passage. -/
noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace
namespace Spatial.Analysis

private lemma momentumCube_modulation_eq_phaseAt (f : Spatial.OnePhonon)
    (x : Spatial.EuclideanSpace3) : modulation x f = phaseAt f x := by
  apply Lp.ext
  filter_upwards [modulation_ae x f, phaseAt_ae f x] with k hm hp
  rw [hm, hp]
  change physicalPhase x k * f k = physicalPhase k x * f k
  rw [physicalPhase_comm]

lemma continuous_momentumCubePhysicalPacket (Λ : ℝ) (hΛ : 0 < Λ) :
    Continuous (momentumCubePhysicalPacket Λ hΛ) := by
  have hphase := phaseAt_continuous (SpatialInteraction.Model.cutoffL2 1 Λ (by norm_num) hΛ)
  have hc := (physicalFourierUnitary (H := ℂ)).symm.continuous.comp hphase
  apply hc.congr
  intro x
  change physicalFourierUnitary.symm (phaseAt (SpatialInteraction.Model.cutoffL2 1 Λ (by norm_num) hΛ) x) =
    physicalFourierUnitary.symm (modulation x (SpatialInteraction.Model.cutoffL2 1 Λ (by norm_num) hΛ))
  rw [momentumCube_modulation_eq_phaseAt]

/-- Source finite-mode residual, localized only in the electron coordinate. -/
def momentumCubeLocalizedResidual (Λ h L : ℝ) (hΛ : 0 < Λ)
    (y : Spatial.EuclideanSpace3) (x : Spatial.EuclideanSpace3) : Spatial.OnePhonon :=
  (Metric.closedBall y L).indicator (fun x => momentumCubePhysicalPacket Λ hΛ x -
    momentumCubePhysicalProjection Λ h hΛ y (momentumCubePhysicalPacket Λ hΛ x)) x

lemma momentumCubeLocalizedResidual_aestronglyMeasurable (Λ h L : ℝ) (hΛ : 0 < Λ)
    (y : Spatial.EuclideanSpace3) :
    AEStronglyMeasurable (momentumCubeLocalizedResidual Λ h L hΛ y)
      (volume : Measure Spatial.EuclideanSpace3) := by
  have hc : Continuous (fun x => momentumCubePhysicalPacket Λ hΛ x -
      momentumCubePhysicalProjection Λ h hΛ y (momentumCubePhysicalPacket Λ hΛ x)) :=
    (continuous_momentumCubePhysicalPacket Λ hΛ).sub
      ((momentumCubePhysicalProjection Λ h hΛ y).continuous.comp
        (continuous_momentumCubePhysicalPacket Λ hΛ))
  exact (hc.stronglyMeasurable.indicator measurableSet_closedBall).aestronglyMeasurable

def momentumCubeLocalizedErrorBound (Λ h L : ℝ) : ℝ :=
  momentumCubeErrorConstant * h * L * Real.sqrt Λ

lemma momentumCubeLocalizedErrorBound_nonneg (Λ h L : ℝ) (hh : 0 ≤ h) (hL : 0 ≤ L) :
    0 ≤ momentumCubeLocalizedErrorBound Λ h L :=
  mul_nonneg (mul_nonneg (mul_nonneg momentumCubeErrorConstant_nonneg hh) hL) (Real.sqrt_nonneg _)

lemma momentumCubeLocalizedResidual_norm_le (Λ h L : ℝ) (hΛ : 0 < Λ)
    (hh : 0 < h) (hL : 0 ≤ L) (y x : Spatial.EuclideanSpace3) :
    ‖momentumCubeLocalizedResidual Λ h L hΛ y x‖ ≤ momentumCubeLocalizedErrorBound Λ h L := by
  unfold momentumCubeLocalizedResidual
  by_cases hx : x ∈ Metric.closedBall y L
  · rw [indicator_of_mem hx]
    have hd : ‖x - y‖ ≤ L := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hx
    exact (momentumCubePhysicalProjection_error_le Λ h hΛ hh x y).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hd (mul_nonneg momentumCubeErrorConstant_nonneg hh.le))
        (Real.sqrt_nonneg _))
  · rw [indicator_of_notMem hx, norm_zero]
    exact momentumCubeLocalizedErrorBound_nonneg Λ h L hh.le hL

/-- Existing concrete BosonKernel, not an assumed interaction packet. -/
def momentumCubeResidualKernel (Λ h L : ℝ) (hΛ : 0 < Λ) (hh : 0 < h) (hL : 0 ≤ L)
    (y : Spatial.EuclideanSpace3) : Spatial.Bosons.BosonKernel Spatial.Bosons.ElectronL2 :=
  Spatial.Bosons.fiberKernel (momentumCubeLocalizedResidual Λ h L hΛ y)
    (momentumCubeLocalizedResidual_aestronglyMeasurable Λ h L hΛ y)
    (Eventually.of_forall (momentumCubeLocalizedResidual_norm_le Λ h L hΛ hh hL y))

lemma momentumCubeResidualKernel_norm_le (Λ h L : ℝ) (hΛ : 0 < Λ) (hh : 0 < h) (hL : 0 ≤ L)
    (y : Spatial.EuclideanSpace3) :
    ‖momentumCubeResidualKernel Λ h L hΛ hh hL y‖ ≤ momentumCubeLocalizedErrorBound Λ h L :=
  Spatial.Bosons.fiberKernel_norm _ _ (momentumCubeLocalizedErrorBound_nonneg Λ h L hh.le hL) _

end Spatial.Analysis

end
end

section

/-! Exact electron-ball support of the original localized state and its
physical Fock root representative. -/
noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons SpatialInteraction.GrossTransform

/-- The original localized state vanishes outside its radius-L electron
ball, as an actual almost-everywhere Fock-valued statement. -/
theorem electronLocalization_zero_outside_ball
    (L : ℝ) (hL : 0 < L) (y : Spatial.EuclideanSpace3)
    (w : ElectronPhononSpace) :
    ∀ᵐ x ∂(volume : Measure Spatial.EuclideanSpace3),
      x ∉ Metric.closedBall y L → electronLocalization L y w x = 0 := by
  filter_upwards [electronLocalization_ae L y w] with x hx
  intro hnot
  have hdist : L < ‖x - y‖ := by
    have hh : ¬ dist x y ≤ L := by
      simpa only [Metric.mem_closedBall] using hnot
    simpa only [dist_eq_norm] using lt_of_not_ge hh
  rw [hx, electronLocalizationCoefficient_eq_zero_of_norm_gt L hL x y hdist]
  simp only [Complex.ofReal_zero, zero_smul]

/-- The physical root representative of the localized form state also
vanishes outside the same electron ball. -/
theorem electronLocalization_rootRepresentative_zero_outside_ball
    (L : ℝ) (hL : 0 < L) (y : Spatial.EuclideanSpace3)
    (u : FreeFormDomain)
    (hy : electronLocalization L y u.val ∈ freeFormOperator.domain) :
    ∀ᵐ x ∂(volume : Measure Spatial.EuclideanSpace3),
      x ∉ Metric.closedBall y L →
        fiberRootRepresentative (grossFormRootMap
          (⟨electronLocalization L y u.val, hy⟩ : FreeFormDomain)) x = 0 := by
  filter_upwards [electronLocalization_form_rootRepresentative_ae L y u hy] with x hx
  intro hnot
  have hdist : L < ‖x - y‖ := by
    have hh : ¬ dist x y ≤ L := by
      simpa only [Metric.mem_closedBall] using hnot
    simpa only [dist_eq_norm] using lt_of_not_ge hh
  rw [hx, electronLocalizationCoefficient_eq_zero_of_norm_gt L hL x y hdist]
  simp only [Complex.ofReal_zero, zero_smul]

end Spatial.Analysis

end
end
