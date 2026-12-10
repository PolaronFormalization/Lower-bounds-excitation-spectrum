import ExcitationLowerBound.Electron.Localization.ElectronLocalizationFormNormIntegral
import StrongCoupling.Analysis.Compactness.Partition
import StrongCoupling.Spatial.Interaction.GrossTransform.FormRepresentation

/-!
# Momentum Cube Retained
-/

section

/-! Exact passage of the averaged original-space interaction to the
singular bounded-form limit. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace Spatial.Analysis
open Spatial.Bosons SpatialInteraction.GrossTransform

/-- The genuine original-carrier singular interaction form has the exact
averaged localization identity, obtained from finite cutoffs and bounded-form
convergence. -/
theorem electronLocalization_singularInteraction_integral
    (L : ℝ) (hL : 0 < L) (α : ℝ) (hα : 0 ≤ α)
    (u : FreeFormDomain) :
    (∫ y : Spatial.EuclideanSpace3,
      constructionLimitForm α hα (electronLocalizationFormAt L y u)
        (electronLocalizationFormAt L y u) ∂volume) =
      constructionLimitForm α hα u u := by
  let B : ℝ → BoundedForm FreeFormDomain := fun R =>
    uvCutoffBoundedForm α (constructionRealCutoff R).val hα
      (constructionRealCutoff R).property
  let Blim : BoundedForm FreeFormDomain := constructionLimitForm α hα
  let F : ℝ → Spatial.EuclideanSpace3 → ℂ := fun R y =>
    B R (electronLocalizationFormAt L y u) (electronLocalizationFormAt L y u)
  let f : Spatial.EuclideanSpace3 → ℂ := fun y =>
    Blim (electronLocalizationFormAt L y u) (electronLocalizationFormAt L y u)
  let d := constructionUniformData α hα
  let C : ℝ := d.relative + d.remainder
  have hBnorm (R : ℝ) : ‖B R‖ ≤ C := by
    change ‖uvCutoffBoundedForm α (constructionRealCutoff R).val hα
      (constructionRealCutoff R).property‖ ≤ C
    rw [← constructionBoundedCutoff_source α hα (constructionRealCutoff R)]
    change ‖Spatial.Operators.operatorBoundedForm
      (Spatial.Operators.uniformFormOperator d (constructionRealCutoff R))‖ ≤ C
    rw [Spatial.Operators.operatorBoundedForm_norm]
    exact (Spatial.Operators.uniformFormOperator_spec d (constructionRealCutoff R)).2.2
  have hFmeas : ∀ᶠ R in atTop, AEStronglyMeasurable (F R) volume := by
    apply Eventually.of_forall
    intro R
    have hi := electronLocalization_uvCutoff_integral L hL α
      (constructionRealCutoff R).val hα (constructionRealCutoff R).property u
    exact hi.1.1
  have hbound : ∀ᶠ R in atTop, ∀ᵐ y ∂(volume : Measure Spatial.EuclideanSpace3),
      ‖F R y‖ ≤ C * ‖electronLocalizationFormAt L y u‖ ^ 2 := by
    apply Eventually.of_forall
    intro R
    apply Eventually.of_forall
    intro y
    let uy := electronLocalizationFormAt L y u
    calc
      ‖F R y‖ = ‖B R uy uy‖ := rfl
      _ ≤ ‖B R‖ * ‖uy‖ * ‖uy‖ := form_bound (B R) uy uy
      _ ≤ C * ‖uy‖ ^ 2 := by
        have hh := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hBnorm R) (norm_nonneg uy)) (norm_nonneg uy)
        simpa only [pow_two, mul_assoc] using hh
  have hboundI : Integrable
      (fun y : Spatial.EuclideanSpace3 =>
        C * ‖electronLocalizationFormAt L y u‖ ^ 2) volume :=
    (electronLocalization_form_norm_sq_integral L hL u).1.const_mul C
  have hlim : ∀ᵐ y ∂(volume : Measure Spatial.EuclideanSpace3),
      Tendsto (fun R => F R y) atTop (𝓝 (f y)) := by
    apply Eventually.of_forall
    intro y
    exact constructionReal_pairing_tendsto α hα
      (electronLocalizationFormAt L y u) (electronLocalizationFormAt L y u)
  have hDCT := tendsto_integral_filter_of_dominated_convergence
    (fun y : Spatial.EuclideanSpace3 =>
      C * ‖electronLocalizationFormAt L y u‖ ^ 2)
    hFmeas hbound hboundI hlim
  have hfinite (R : ℝ) :
      (∫ y : Spatial.EuclideanSpace3, F R y ∂volume) = B R u u := by
    exact (electronLocalization_uvCutoff_integral L hL α
      (constructionRealCutoff R).val hα
      (constructionRealCutoff R).property u).2
  have hpair : Tendsto (fun R => B R u u) atTop (𝓝 (Blim u u)) :=
    constructionReal_pairing_tendsto α hα u u
  have hint : Tendsto (fun R => B R u u) atTop (𝓝 (∫ y, f y ∂volume)) := by
    convert hDCT using 1
    funext R
    exact (hfinite R).symm
  exact tendsto_nhds_unique hint hpair

/-- The singular interaction's localized diagonal is genuinely integrable
in the center variable. -/
theorem electronLocalization_singularInteraction_integrable
    (L : ℝ) (hL : 0 < L) (α : ℝ) (hα : 0 ≤ α)
    (u : FreeFormDomain) :
    Integrable (fun y : Spatial.EuclideanSpace3 =>
      constructionLimitForm α hα (electronLocalizationFormAt L y u)
        (electronLocalizationFormAt L y u)) volume := by
  let F : ℝ → Spatial.EuclideanSpace3 → ℂ := fun R y =>
    uvCutoffForm α (constructionRealCutoff R).val hα
      (constructionRealCutoff R).property
      (electronLocalizationFormAt L y u) (electronLocalizationFormAt L y u)
  let f : Spatial.EuclideanSpace3 → ℂ := fun y =>
    constructionLimitForm α hα (electronLocalizationFormAt L y u)
      (electronLocalizationFormAt L y u)
  have hFmeas (R : ℝ) : AEStronglyMeasurable (F R) volume :=
    (electronLocalization_uvCutoff_integral L hL α
      (constructionRealCutoff R).val hα
      (constructionRealCutoff R).property u).1.1
  have hlim : ∀ᵐ y ∂(volume : Measure Spatial.EuclideanSpace3),
      Tendsto (fun R => F R y) atTop (𝓝 (f y)) := by
    apply Eventually.of_forall
    intro y
    exact constructionReal_pairing_tendsto α hα
      (electronLocalizationFormAt L y u) (electronLocalizationFormAt L y u)
  have hmeas : AEStronglyMeasurable f volume :=
    aestronglyMeasurable_of_tendsto_ae atTop hFmeas hlim
  have hbound : ∀ᵐ y ∂(volume : Measure Spatial.EuclideanSpace3),
      ‖f y‖ ≤ ‖constructionLimitForm α hα‖ *
        ‖electronLocalizationFormAt L y u‖ ^ 2 := by
    apply Eventually.of_forall
    intro y
    have h := form_bound (constructionLimitForm α hα)
      (electronLocalizationFormAt L y u) (electronLocalizationFormAt L y u)
    simpa only [f, pow_two, mul_assoc] using h
  have hboundI := (electronLocalization_form_norm_sq_integral L hL u).1.const_mul
    ‖constructionLimitForm α hα‖
  exact hboundI.mono' hmeas hbound

end Spatial.Analysis

end
end

section

/-! Exact averaged IMS identity for the complete original singular Hamiltonian
quadratic form, with the spatial localization error. -/
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons SpatialInteraction.GrossTransform

/-- The exact profile-gradient contribution to the kinetic IMS formula. -/
def electronLocalizationIMSError (L : ℝ) (u : FreeFormDomain) : ℝ :=
  (L⁻¹ ^ 2 * ∑ j : Fin 3,
    ∫ z, electronLocalizationProfileDerivative j z ^ 2 ∂volume) * ‖u.val‖ ^ 2

/-- The averaged original free-form graph norm has exactly the spatial
kinetic localization error. -/
theorem electronLocalization_form_norm_sq_ims (L : ℝ) (hL : 0 < L)
    (u : FreeFormDomain) :
    (∫ y : Spatial.EuclideanSpace3,
      ‖electronLocalizationFormAt L y u‖ ^ 2 ∂volume) =
      ‖u‖ ^ 2 + electronLocalizationIMSError L u := by
  have hfree := (electronLocalization_free_quadratic_integral L hL u).2
  have hnorm := uniformFreeEnergy_norm u
  change (∫ y : Spatial.EuclideanSpace3,
      electronLocalizationFreeQuadratic L y u ∂volume) =
      ‖u.val‖ ^ 2 +
        ‖freeMomentumModulus
          ⟨u.val, freeForm_momentum_mem (show freeFormOperator.domain from u)⟩‖ ^ 2 +
        ‖physicalNumberPower (1/2 : ℝ) (uniformRootInput u)‖ ^ 2 +
        electronLocalizationIMSError L u at hfree
  rw [(electronLocalization_form_norm_sq_integral L hL u).2, hfree]
  rw [uniformFreeEnergy, freeFormDomainInclusion_apply] at hnorm
  linarith

/-- The base kinetic plus number form is center-integrable and has precisely
the spatial IMS error. -/
theorem electronLocalization_baseForm_integral (L : ℝ) (hL : 0 < L)
    (u : FreeFormDomain) :
    Integrable (fun y : Spatial.EuclideanSpace3 =>
      (uniformBaseForm (electronLocalizationFormAt L y u)
        (electronLocalizationFormAt L y u)).re) volume ∧
    (∫ y : Spatial.EuclideanSpace3,
      (uniformBaseForm (electronLocalizationFormAt L y u)
        (electronLocalizationFormAt L y u)).re ∂volume) =
      (uniformBaseForm u u).re + electronLocalizationIMSError L u := by
  let U : Spatial.EuclideanSpace3 → FreeFormDomain :=
    fun y => electronLocalizationFormAt L y u
  have hform := electronLocalization_form_norm_sq_integral L hL u
  have hmass := electronLocalization_mass_resolution L hL u.val
  have hmassAt : Integrable (fun y : Spatial.EuclideanSpace3 => ‖(U y).val‖ ^ 2) volume := by
    apply hmass.1.congr
    exact (electronLocalizationFormAt_ae L hL u).mono
      (fun y hy => congrArg (fun w : ElectronPhononSpace => ‖w‖ ^ 2) hy.symm)
  have hbase (y : Spatial.EuclideanSpace3) :
      (uniformBaseForm (U y) (U y)).re =
        ‖U y‖ ^ 2 - ‖(U y).val‖ ^ 2 := by
    have hn := uniformBaseForm_norm (U y)
    rw [freeFormDomainInclusion_apply] at hn
    linarith
  have hbaseI : Integrable
      (fun y : Spatial.EuclideanSpace3 => (uniformBaseForm (U y) (U y)).re)
      volume := (hform.1.sub hmassAt).congr
        (Eventually.of_forall (fun y => (hbase y).symm))
  constructor
  · exact hbaseI
  · have hmassAtEq :
        (∫ y : Spatial.EuclideanSpace3, ‖(U y).val‖ ^ 2 ∂volume) =
          ‖u.val‖ ^ 2 := by
      calc
        _ = ∫ y : Spatial.EuclideanSpace3,
            ‖electronLocalization L y u.val‖ ^ 2 ∂volume := by
          apply integral_congr_ae
          exact (electronLocalizationFormAt_ae L hL u).mono
            (fun y hy => congrArg (fun w : ElectronPhononSpace => ‖w‖ ^ 2) hy)
        _ = _ := hmass.2
    calc
      _ = ∫ y : Spatial.EuclideanSpace3,
          (‖U y‖ ^ 2 - ‖(U y).val‖ ^ 2) ∂volume := by
        apply integral_congr_ae
        exact Eventually.of_forall hbase
      _ = (∫ y : Spatial.EuclideanSpace3, ‖U y‖ ^ 2 ∂volume) -
          (∫ y : Spatial.EuclideanSpace3, ‖(U y).val‖ ^ 2 ∂volume) :=
        integral_sub hform.1 hmassAt
      _ = (uniformBaseForm u u).re + electronLocalizationIMSError L u := by
        rw [electronLocalization_form_norm_sq_ims L hL u, hmassAtEq]
        have hn := uniformBaseForm_norm u
        rw [freeFormDomainInclusion_apply] at hn
        linarith

/-- The complete singular quadratic form on the original electron-phonon
carrier satisfies the exact center-integrated IMS identity. -/
theorem electronLocalization_totalLimitForm_integral
    (L : ℝ) (hL : 0 < L) (α : ℝ) (hα : 0 ≤ α)
    (u : FreeFormDomain) :
    Integrable (fun y : Spatial.EuclideanSpace3 =>
      (constructionTotalLimitForm α hα (electronLocalizationFormAt L y u)
        (electronLocalizationFormAt L y u)).re) volume ∧
    (∫ y : Spatial.EuclideanSpace3,
      (constructionTotalLimitForm α hα (electronLocalizationFormAt L y u)
        (electronLocalizationFormAt L y u)).re ∂volume) =
      (constructionTotalLimitForm α hα u u).re +
        electronLocalizationIMSError L u := by
  have hb := electronLocalization_baseForm_integral L hL u
  have hi := electronLocalization_singularInteraction_integrable L hL α hα u
  have hpoint (y : Spatial.EuclideanSpace3) :
      (constructionTotalLimitForm α hα (electronLocalizationFormAt L y u)
        (electronLocalizationFormAt L y u)).re =
      (uniformBaseForm (electronLocalizationFormAt L y u)
        (electronLocalizationFormAt L y u)).re +
      (constructionLimitForm α hα (electronLocalizationFormAt L y u)
        (electronLocalizationFormAt L y u)).re := by
    rw [constructionTotalLimitForm_apply, Complex.add_re]
  constructor
  · exact (hb.1.add hi.re).congr
      (Eventually.of_forall (fun y => (hpoint y).symm))
  · calc
      _ = ∫ y : Spatial.EuclideanSpace3,
          (uniformBaseForm (electronLocalizationFormAt L y u)
            (electronLocalizationFormAt L y u)).re +
          (constructionLimitForm α hα (electronLocalizationFormAt L y u)
            (electronLocalizationFormAt L y u)).re ∂volume := by
        apply integral_congr_ae
        exact Eventually.of_forall hpoint
      _ = (∫ y : Spatial.EuclideanSpace3,
          (uniformBaseForm (electronLocalizationFormAt L y u)
            (electronLocalizationFormAt L y u)).re ∂volume) +
          (∫ y : Spatial.EuclideanSpace3,
          (constructionLimitForm α hα (electronLocalizationFormAt L y u)
            (electronLocalizationFormAt L y u)).re ∂volume) :=
        integral_add hb.1 hi.re
      _ = _ := by
        have hRe := integral_re hi
        change (∫ y : Spatial.EuclideanSpace3,
          (constructionLimitForm α hα (electronLocalizationFormAt L y u)
            (electronLocalizationFormAt L y u)).re ∂volume) =
          (∫ y : Spatial.EuclideanSpace3,
            constructionLimitForm α hα (electronLocalizationFormAt L y u)
              (electronLocalizationFormAt L y u) ∂volume).re at hRe
        rw [hb.2, hRe,
          electronLocalization_singularInteraction_integral L hL α hα u,
          constructionTotalLimitForm_apply, Complex.add_re]
        ring

end Spatial.Analysis

end
end

section

/-! Literal half-open momentum cells and the finite positive-measure retained family.
The counting constant is the (2Λ/h+3)³. -/
noncomputable section
open MeasureTheory Set
open Classical
namespace Spatial.Analysis

/-- Lower corner of a side-h momentum lattice cell. -/
def momentumCubeCorner (h : ℝ) (a : Fin 3 → ℤ) : Spatial.EuclideanSpace3 :=
  WithLp.toLp 2 (fun j => h * (a j : ℝ))

def momentumCubeCell (h : ℝ) (a : Fin 3 → ℤ) : Set Spatial.EuclideanSpace3 :=
  StrongCoupling.Analysis.Compactness.halfOpenCoordinateCube (momentumCubeCorner h a) h

def momentumCubeIndexBox (Λ h : ℝ) : Finset (Fin 3 → ℤ) :=
  Fintype.piFinset (fun _ => Finset.Icc ⌊-(Λ / h)⌋ ⌊Λ / h⌋)

/-- Exactly those lattice cells whose cutoff-ball intersection has positive volume. -/
def momentumCubeRetained (Λ h : ℝ) : Finset (Fin 3 → ℤ) :=
  (momentumCubeIndexBox Λ h).filter (fun a =>
    0 < (volume : Measure Spatial.EuclideanSpace3)
      (momentumCubeCell h a ∩ Metric.closedBall 0 Λ))

lemma momentumCube_intersection_index_mem (Λ h : ℝ) (hh : 0 < h)
    (a : Fin 3 → ℤ)
    (hne : (momentumCubeCell h a ∩ Metric.closedBall 0 Λ).Nonempty) :
    a ∈ momentumCubeIndexBox Λ h := by
  obtain ⟨k, hk, hball⟩ := hne
  have hnorm : ‖k‖ ≤ Λ := by simpa only [Metric.mem_closedBall, dist_zero_right] using hball
  change ∀ j, k j ∈ Ico (h * (a j : ℝ)) (h * (a j : ℝ) + h) at hk
  simp only [momentumCubeIndexBox, Fintype.mem_piFinset, Finset.mem_Icc]
  intro j
  have hj : |k j| ≤ Λ := by
    calc
      |k j| = ‖k j‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖k‖ := PiLp.norm_apply_le k j
      _ ≤ Λ := hnorm
  constructor
  · apply Int.floor_le_iff.mpr
    have hl : -Λ < h * (a j : ℝ) + h := lt_of_le_of_lt (abs_le.mp hj).1 (hk j).2
    rw [← neg_div]
    apply (div_lt_iff₀ hh).2
    nlinarith
  · apply Int.le_floor.mpr
    apply (le_div_iff₀ hh).2
    nlinarith [(hk j).1, (abs_le.mp hj).2]

lemma momentumCube_mem_retained_iff (Λ h : ℝ) (hh : 0 < h) (a : Fin 3 → ℤ) :
    a ∈ momentumCubeRetained Λ h ↔
      0 < (volume : Measure Spatial.EuclideanSpace3)
        (momentumCubeCell h a ∩ Metric.closedBall 0 Λ) := by
  constructor
  · intro ha
    exact (Finset.mem_filter.mp ha).2
  · intro ha
    exact Finset.mem_filter.mpr ⟨momentumCube_intersection_index_mem Λ h hh a
      (nonempty_of_measure_ne_zero ha.ne'), ha⟩

private lemma momentumCube_interval_card_bound (R : ℝ) (hR : 0 ≤ R) :
    ((Finset.Icc ⌊-R⌋ ⌊R⌋ : Finset ℤ).card : ℝ) ≤ 2 * R + 3 := by
  have hi : ⌊-R⌋ ≤ ⌊R⌋ := Int.floor_mono (by linarith)
  have hc := Int.card_Icc_of_le (a := ⌊-R⌋) (b := ⌊R⌋) (by omega)
  have he : ((Finset.Icc ⌊-R⌋ ⌊R⌋ : Finset ℤ).card : ℝ) =
      (⌊R⌋ : ℝ) + 1 - (⌊-R⌋ : ℝ) := by exact_mod_cast hc
  rw [he]
  have hu := Int.floor_le R
  have hl := Int.lt_floor_add_one (-R)
  linarith

/-- The sharp elementary cell-count bound used for the projection rank. -/
theorem momentumCubeRetained_card_le (Λ h : ℝ) (hΛ : 0 ≤ Λ) (hh : 0 < h) :
    ((momentumCubeRetained Λ h).card : ℝ) ≤ (2 * Λ / h + 3) ^ 3 := by
  have hc : (momentumCubeRetained Λ h).card ≤ (momentumCubeIndexBox Λ h).card :=
    Finset.card_filter_le _ _
  have he : (momentumCubeIndexBox Λ h).card =
      (Finset.Icc ⌊-(Λ / h)⌋ ⌊Λ / h⌋ : Finset ℤ).card ^ 3 := by
    exact Fintype.card_piFinset_const _ 3
  have hb := momentumCube_interval_card_bound (Λ / h) (div_nonneg hΛ hh.le)
  have hp := pow_le_pow_left₀
    (Nat.cast_nonneg (Finset.Icc ⌊-(Λ / h)⌋ ⌊Λ / h⌋ : Finset ℤ).card) hb 3
  calc
    _ ≤ ((momentumCubeIndexBox Λ h).card : ℝ) := by exact_mod_cast hc
    _ = (((Finset.Icc ⌊-(Λ / h)⌋ ⌊Λ / h⌋ : Finset ℤ).card : ℝ) ^ 3) := by
      rw [he, Nat.cast_pow]
    _ ≤ (2 * (Λ / h) + 3) ^ 3 := hp
    _ = _ := by ring

end Spatial.Analysis

end
end
