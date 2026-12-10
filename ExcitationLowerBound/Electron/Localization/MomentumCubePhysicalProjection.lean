import ExcitationLowerBound.Electron.Localization.MomentumCubePartition
import StrongCoupling.Spatial.Analysis.SmoothTestDensity
import StrongCoupling.Spatial.Basic

/-!
# Momentum Cube Physical Projection
-/

section

/-! Omitted weighted cells vanish almost everywhere; the retained nonzero
cells therefore recover the actual cutoff without an assumed covering packet. -/
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators
open Classical
namespace Spatial.Analysis

def momentumCubeCellWeightValue (Λ h : ℝ) (a : Fin 3 → ℤ)
    (k : Spatial.EuclideanSpace3) : ℂ :=
  (momentumCubeCell h a).indicator (fun k => (SpatialInteraction.Model.cutoff 1 Λ k : ℂ)) k

lemma momentumCube_omitted_weight_ae_zero (Λ h : ℝ) (hΛ : 0 < Λ) (hh : 0 < h)
    (a : Fin 3 → ℤ) (ha : a ∉ momentumCubeActive Λ h hΛ) :
    momentumCubeCellWeightValue Λ h a =ᵐ[(volume : Measure Spatial.EuclideanSpace3)] 0 := by
  by_cases hr : a ∈ momentumCubeRetained Λ h
  · have hn : momentumCubeWeightNorm Λ h hΛ a = 0 := by
      by_contra hn
      exact ha (Finset.mem_filter.mpr ⟨hr, hn⟩)
    have hz : momentumCubeWeight Λ h hΛ a = 0 := norm_eq_zero.mp hn
    filter_upwards [momentumCubeWeight_ae Λ h hΛ a,
      Lp.coeFn_zero ℂ 2 (volume : Measure Spatial.EuclideanSpace3)] with k hk hzero
    change momentumCubeCellWeightValue Λ h a k = (0 : ℂ)
    change momentumCubeWeight Λ h hΛ a k = momentumCubeCellWeightValue Λ h a k at hk
    rw [hz] at hk
    exact hk.symm.trans hzero
  · have hm : (volume : Measure Spatial.EuclideanSpace3)
        (momentumCubeCell h a ∩ Metric.closedBall 0 Λ) = 0 := by
      apply le_antisymm _ zero_le
      exact not_lt.mp (fun hp => hr ((momentumCube_mem_retained_iff Λ h hh a).2 hp))
    have hav : ∀ᵐ k : Spatial.EuclideanSpace3 ∂volume,
        k ∉ momentumCubeCell h a ∩ Metric.closedBall 0 Λ := by
      rw [ae_iff]
      simp only [not_not]
      change (volume : Measure Spatial.EuclideanSpace3)
        (momentumCubeCell h a ∩ Metric.closedBall 0 Λ) = 0
      exact hm
    filter_upwards [hav] with k hk
    change momentumCubeCellWeightValue Λ h a k = (0 : ℂ)
    unfold momentumCubeCellWeightValue
    by_cases hc : k ∈ momentumCubeCell h a
    · have hb : ¬‖k‖ ≤ Λ := by
        intro hb
        exact hk ⟨hc, by simpa only [Metric.mem_closedBall, dist_zero_right] using hb⟩
      simp only [indicator_of_mem hc, SpatialInteraction.Model.cutoff, ite_eq_right hb, Complex.ofReal_zero]
    · exact indicator_of_notMem hc _

/-- The source's finite weighted-cell decomposition of the cutoff, including
all zero-volume and zero-norm omissions. -/
theorem momentumCube_cutoff_eq_sum_cells_ae (Λ h : ℝ) (hΛ : 0 < Λ) (hh : 0 < h) :
    (fun k => ∑ a ∈ momentumCubeActive Λ h hΛ, momentumCubeCellWeightValue Λ h a k)
      =ᵐ[(volume : Measure Spatial.EuclideanSpace3)]
        (fun k => (SpatialInteraction.Model.cutoff 1 Λ k : ℂ)) := by
  have hall : ∀ᵐ k : Spatial.EuclideanSpace3 ∂volume,
      ∀ a : Fin 3 → ℤ, a ∉ momentumCubeActive Λ h hΛ → momentumCubeCellWeightValue Λ h a k = 0 := by
    apply ae_all_iff.mpr
    intro a
    by_cases ha : a ∈ momentumCubeActive Λ h hΛ
    · exact Eventually.of_forall (fun _ hn => False.elim (hn ha))
    · exact (momentumCube_omitted_weight_ae_zero Λ h hΛ hh a ha).mono (fun _ hk _ => hk)
  filter_upwards [hall] with k hk
  let a : Fin 3 → ℤ := fun j => ⌊k j / h⌋
  have hka : k ∈ momentumCubeCell h a := momentumCubeCell_floor h hh k
  have hz (b : Fin 3 → ℤ) (hba : b ≠ a) : momentumCubeCellWeightValue Λ h b k = 0 := by
    apply indicator_of_notMem
    intro hkb
    exact Set.disjoint_left.mp (momentumCube_pairwise_disjoint h hh hba) hkb hka
  have he : momentumCubeCellWeightValue Λ h a k = (SpatialInteraction.Model.cutoff 1 Λ k : ℂ) :=
    indicator_of_mem hka _
  by_cases ha : a ∈ momentumCubeActive Λ h hΛ
  · rw [Finset.sum_eq_single a]
    · exact he
    · intro b hb hba
      exact hz b hba
    · exact fun hn => False.elim (hn ha)
  · have hs : (∑ b ∈ momentumCubeActive Λ h hΛ, momentumCubeCellWeightValue Λ h b k) = 0 := by
      apply Finset.sum_eq_zero
      intro b hb
      exact hz b (fun heq => ha (heq ▸ hb))
    rw [hs, ← he]
    exact (hk a ha).symm

end Spatial.Analysis

end
end

section

/-! Exact AE representative of the finite weighted-cell approximant. -/
noncomputable section
open MeasureTheory Filter
open scoped BigOperators
open Classical
namespace Spatial.Analysis

def momentumCubeApproximationValue (Λ h : ℝ) (hΛ : 0 < Λ)
    (x y k : Spatial.EuclideanSpace3) : ℂ :=
  ∑ a : ↥(momentumCubeActive Λ h hΛ),
    physicalPhase (momentumCubeCorner h a.val +
      WithLp.toLp 2 (fun _ : Fin 3 => h / 2)) (x - y) *
      physicalPhase k y * momentumCubeCellWeightValue Λ h a.val k

private lemma momentumCube_approximation_term_ae (Λ h : ℝ) (hΛ : 0 < Λ)
    (x y : Spatial.EuclideanSpace3) (a : ↥(momentumCubeActive Λ h hΛ)) :
    (((momentumCubeWeightNorm Λ h hΛ a.val : ℂ) *
      physicalPhase (momentumCubeCorner h a.val + WithLp.toLp 2 (fun _ : Fin 3 => h / 2)) (x - y)) •
      momentumCubePhasedWeight Λ h hΛ y a.val : Spatial.OnePhonon)
      =ᵐ[(volume : Measure Spatial.EuclideanSpace3)] fun k =>
      physicalPhase (momentumCubeCorner h a.val + WithLp.toLp 2 (fun _ : Fin 3 => h / 2)) (x - y) *
        physicalPhase k y * momentumCubeCellWeightValue Λ h a.val k := by
  have hn : momentumCubeWeightNorm Λ h hΛ a.val ≠ 0 := (Finset.mem_filter.mp a.property).2
  have hnc : (momentumCubeWeightNorm Λ h hΛ a.val : ℂ) ≠ 0 := by exact_mod_cast hn
  filter_upwards [Lp.coeFn_smul
    ((momentumCubeWeightNorm Λ h hΛ a.val : ℂ) *
      physicalPhase (momentumCubeCorner h a.val + WithLp.toLp 2 (fun _ : Fin 3 => h / 2)) (x - y))
      (momentumCubePhasedWeight Λ h hΛ y a.val),
    momentumCubePhasedWeight_ae Λ h hΛ y a.val] with k hs hp
  rw [hs]
  change ((momentumCubeWeightNorm Λ h hΛ a.val : ℂ) *
    physicalPhase (momentumCubeCorner h a.val + WithLp.toLp 2 (fun _ : Fin 3 => h / 2)) (x - y)) *
      momentumCubePhasedWeight Λ h hΛ y a.val k = _
  rw [hp]
  unfold momentumCubeCellWeightValue
  push_cast
  calc
    _ = ((momentumCubeWeightNorm Λ h hΛ a.val : ℂ) *
        (momentumCubeWeightNorm Λ h hΛ a.val : ℂ)⁻¹) *
      (physicalPhase (momentumCubeCorner h a.val + WithLp.toLp 2 (fun _ : Fin 3 => h / 2)) (x - y) *
        physicalPhase k y * (momentumCubeCell h a.val).indicator
          (fun k => (SpatialInteraction.Model.cutoff 1 Λ k : ℂ)) k) := by ac_rfl
    _ = _ := by rw [mul_inv_cancel₀ hnc, one_mul]

/-- Cancelling each nonzero cell norm yields the literal finite phase sum. -/
theorem momentumCubeApproximation_ae (Λ h : ℝ) (hΛ : 0 < Λ)
    (x y : Spatial.EuclideanSpace3) :
    momentumCubeApproximation Λ h hΛ x y =ᵐ[(volume : Measure Spatial.EuclideanSpace3)]
      momentumCubeApproximationValue Λ h hΛ x y := by
  have hall : ∀ᵐ k : Spatial.EuclideanSpace3 ∂volume,
      ∀ a : ↥(momentumCubeActive Λ h hΛ),
      (((momentumCubeWeightNorm Λ h hΛ a.val : ℂ) *
        physicalPhase (momentumCubeCorner h a.val + WithLp.toLp 2 (fun _ : Fin 3 => h / 2)) (x - y)) •
        momentumCubePhasedWeight Λ h hΛ y a.val : Spatial.OnePhonon) k =
      physicalPhase (momentumCubeCorner h a.val + WithLp.toLp 2 (fun _ : Fin 3 => h / 2)) (x - y) *
        physicalPhase k y * momentumCubeCellWeightValue Λ h a.val k :=
    ae_all_iff.mpr (fun a => momentumCube_approximation_term_ae Λ h hΛ x y a)
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
    (fun a : ↥(momentumCubeActive Λ h hΛ) =>
      ((momentumCubeWeightNorm Λ h hΛ a.val : ℂ) *
        physicalPhase (momentumCubeCorner h a.val + WithLp.toLp 2 (fun _ : Fin 3 => h / 2)) (x - y)) •
        momentumCubePhasedWeight Λ h hΛ y a.val), hall] with k hs hk
  change (∑ a : ↥(momentumCubeActive Λ h hΛ),
    ((momentumCubeWeightNorm Λ h hΛ a.val : ℂ) *
      physicalPhase (momentumCubeCorner h a.val + WithLp.toLp 2 (fun _ : Fin 3 => h / 2)) (x - y)) •
      momentumCubePhasedWeight Λ h hΛ y a.val : Spatial.OnePhonon) k = _
  rw [hs]
  exact Finset.sum_congr rfl (fun a _ => hk a)

end Spatial.Analysis

end
end

section

/-! Exact pointwise reduction to the unique momentum cell, with no rank factor. -/
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators
open Classical
namespace Spatial.Analysis

lemma momentumCubeApproximationValue_on_cell (Λ h : ℝ) (hΛ : 0 < Λ) (hh : 0 < h)
    (x y k : Spatial.EuclideanSpace3) (a : ↥(momentumCubeActive Λ h hΛ))
    (hk : k ∈ momentumCubeCell h a.val) :
    momentumCubeApproximationValue Λ h hΛ x y k =
      physicalPhase (momentumCubeCenter h a.val) (x - y) * physicalPhase k y *
        (SpatialInteraction.Model.cutoff 1 Λ k : ℂ) := by
  unfold momentumCubeApproximationValue
  rw [Finset.sum_eq_single a]
  · rw [momentumCubeCellWeightValue, indicator_of_mem hk]
    rfl
  · intro b hb hba
    have hv : b.val ≠ a.val := fun he => hba (Subtype.ext he)
    have hkb : k ∉ momentumCubeCell h b.val := fun hmem =>
      Set.disjoint_left.mp (momentumCube_pairwise_disjoint h hh hv) hmem hk
    rw [momentumCubeCellWeightValue, indicator_of_notMem hkb]
    simp only [mul_zero]
  · intro ha
    exact False.elim (ha (Finset.mem_univ a))

lemma momentumCubeApproximationValue_off_active_cell (Λ h : ℝ) (hΛ : 0 < Λ) (hh : 0 < h)
    (x y k : Spatial.EuclideanSpace3) (a : Fin 3 → ℤ)
    (ha : a ∉ momentumCubeActive Λ h hΛ) (hk : k ∈ momentumCubeCell h a) :
    momentumCubeApproximationValue Λ h hΛ x y k = 0 := by
  apply Finset.sum_eq_zero
  intro b hb
  have hv : b.val ≠ a := fun he => ha (he ▸ b.property)
  have hkb : k ∉ momentumCubeCell h b.val := fun hmem =>
    Set.disjoint_left.mp (momentumCube_pairwise_disjoint h hh hv) hmem hk
  rw [momentumCubeCellWeightValue, indicator_of_notMem hkb]
  simp only [mul_zero]

/-- The exact squared phase error times the cutoff-square weight. -/
theorem momentumCubeApproximationValue_error_sq_ae (Λ h : ℝ) (hΛ : 0 < Λ) (hh : 0 < h)
    (x y : Spatial.EuclideanSpace3) :
    ∀ᵐ k : Spatial.EuclideanSpace3 ∂volume,
      ‖physicalPhase k x * (SpatialInteraction.Model.cutoff 1 Λ k : ℂ) -
        momentumCubeApproximationValue Λ h hΛ x y k‖ ^ 2 ≤
      (3 * h ^ 2 * ‖x - y‖ ^ 2) * ‖(SpatialInteraction.Model.cutoff 1 Λ k : ℂ)‖ ^ 2 := by
  have hall : ∀ᵐ k : Spatial.EuclideanSpace3 ∂volume,
      ∀ a : Fin 3 → ℤ, a ∉ momentumCubeActive Λ h hΛ → momentumCubeCellWeightValue Λ h a k = 0 := by
    apply ae_all_iff.mpr
    intro a
    by_cases ha : a ∈ momentumCubeActive Λ h hΛ
    · exact Eventually.of_forall (fun _ hn => False.elim (hn ha))
    · exact (momentumCube_omitted_weight_ae_zero Λ h hΛ hh a ha).mono (fun _ hk _ => hk)
  filter_upwards [hall] with k hk
  let a : Fin 3 → ℤ := fun j => ⌊k j / h⌋
  have hka : k ∈ momentumCubeCell h a := momentumCubeCell_floor h hh k
  by_cases ha : a ∈ momentumCubeActive Λ h hΛ
  · rw [momentumCubeApproximationValue_on_cell Λ h hΛ hh x y k ⟨a, ha⟩ hka]
    have hp : physicalPhase k x = physicalPhase k (x - y) * physicalPhase k y := by
      rw [← physicalPhase_add_space, sub_add_cancel]
    have he : physicalPhase k x * (SpatialInteraction.Model.cutoff 1 Λ k : ℂ) -
        physicalPhase (momentumCubeCenter h a) (x - y) * physicalPhase k y *
          (SpatialInteraction.Model.cutoff 1 Λ k : ℂ) =
        (physicalPhase k (x - y) - physicalPhase (momentumCubeCenter h a) (x - y)) *
          physicalPhase k y * (SpatialInteraction.Model.cutoff 1 Λ k : ℂ) := by rw [hp]; ring
    rw [he, norm_mul, norm_mul, physicalPhase_norm, mul_one, mul_pow]
    exact mul_le_mul_of_nonneg_right (momentumCubeCell_phase_error_sq h hh a k x y hka) (sq_nonneg _)
  · have hz : (SpatialInteraction.Model.cutoff 1 Λ k : ℂ) = 0 := by
      have he := hk a ha
      simpa only [momentumCubeCellWeightValue, indicator_of_mem hka] using he
    rw [momentumCubeApproximationValue_off_active_cell Λ h hΛ hh x y k a ha hka, hz]
    simp only [mul_zero, sub_zero, norm_zero, zero_pow (by decide : 2 ≠ 0), le_refl]

end Spatial.Analysis

end
end

section

/-! Integrated squared approximation and projection error for the literal
physical cutoff packets, using the proved cell phase estimate. -/
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace Spatial.Analysis

/-- Fourier-side physical cutoff packet v-hat_(≤Λ,x). -/
def momentumCubeCutoffPacket (Λ : ℝ) (hΛ : 0 < Λ)
    (x : Spatial.EuclideanSpace3) : Spatial.OnePhonon :=
  modulation x (SpatialInteraction.Model.cutoffL2 1 Λ (by norm_num) hΛ)

lemma momentumCubeCutoffPacket_ae (Λ : ℝ) (hΛ : 0 < Λ)
    (x : Spatial.EuclideanSpace3) :
    momentumCubeCutoffPacket Λ hΛ x =ᵐ[(volume : Measure Spatial.EuclideanSpace3)]
      fun k => physicalPhase k x * (SpatialInteraction.Model.cutoff 1 Λ k : ℂ) := by
  filter_upwards [modulation_ae x (SpatialInteraction.Model.cutoffL2 1 Λ (by norm_num) hΛ),
    SpatialInteraction.Model.cutoffL2_ae 1 Λ (by norm_num) hΛ] with k hm hc
  change momentumCubeCutoffPacket Λ hΛ x k = _
  change momentumCubeCutoffPacket Λ hΛ x k =
    physicalPhase x k * SpatialInteraction.Model.cutoffL2 1 Λ (by norm_num) hΛ k at hm
  rw [hm, hc, physicalPhase_comm x k]

/-- The exact source squared-error estimate before the cutoff norm bound. -/
theorem momentumCubeApproximation_error_sq (Λ h : ℝ) (hΛ : 0 < Λ) (hh : 0 < h)
    (x y : Spatial.EuclideanSpace3) :
    ‖momentumCubeCutoffPacket Λ hΛ x - momentumCubeApproximation Λ h hΛ x y‖ ^ 2 ≤
      (3 * h ^ 2 * ‖x - y‖ ^ 2) *
        ‖SpatialInteraction.Model.cutoffL2 1 Λ (by norm_num) hΛ‖ ^ 2 := by
  let f : Spatial.OnePhonon := momentumCubeCutoffPacket Λ hΛ x - momentumCubeApproximation Λ h hΛ x y
  let v : Spatial.OnePhonon := SpatialInteraction.Model.cutoffL2 1 Λ (by norm_num) hΛ
  let K : ℝ := 3 * h ^ 2 * ‖x - y‖ ^ 2
  have hpoint : ∀ᵐ k : Spatial.EuclideanSpace3 ∂volume, ‖f k‖ ^ 2 ≤ K * ‖v k‖ ^ 2 := by
    filter_upwards [Lp.coeFn_sub (momentumCubeCutoffPacket Λ hΛ x)
      (momentumCubeApproximation Λ h hΛ x y), momentumCubeCutoffPacket_ae Λ hΛ x,
      momentumCubeApproximation_ae Λ h hΛ x y,
      SpatialInteraction.Model.cutoffL2_ae 1 Λ (by norm_num) hΛ,
      momentumCubeApproximationValue_error_sq_ae Λ h hΛ hh x y] with k hs hf ha hv he
    change ‖(momentumCubeCutoffPacket Λ hΛ x - momentumCubeApproximation Λ h hΛ x y) k‖ ^ 2 ≤ _
    rw [hs]
    change ‖momentumCubeCutoffPacket Λ hΛ x k - momentumCubeApproximation Λ h hΛ x y k‖ ^ 2 ≤ _
    change ‖momentumCubeCutoffPacket Λ hΛ x k - momentumCubeApproximation Λ h hΛ x y k‖ ^ 2 ≤
      K * ‖SpatialInteraction.Model.cutoffL2 1 Λ (by norm_num) hΛ k‖ ^ 2
    rw [hf, ha, hv]
    exact he
  have hi := (Lp.memLp f).integrable_norm_pow (p := 2) (by norm_num)
  have hv := (Lp.memLp v).integrable_norm_pow (p := 2) (by norm_num)
  calc
    _ = ∫ k, ‖f k‖ ^ 2 := l2_norm_sq (𝕜 := ℂ) f
    _ ≤ ∫ k, K * ‖v k‖ ^ 2 := integral_mono_ae hi (hv.const_mul K) hpoint
    _ = K * ‖v‖ ^ 2 := by rw [integral_const_mul, ← l2_norm_sq (𝕜 := ℂ)]
    _ = _ := rfl

/-- Quantitative squared projection error, with the same cube mesh and rank. -/
theorem momentumCubeProjection_error_sq (Λ h : ℝ) (hΛ : 0 < Λ) (hh : 0 < h)
    (x y : Spatial.EuclideanSpace3) :
    ‖momentumCubeCutoffPacket Λ hΛ x -
      momentumCubeProjection Λ h hΛ y (momentumCubeCutoffPacket Λ hΛ x)‖ ^ 2 ≤
      (21 * unitBallVolume) * h ^ 2 * ‖x - y‖ ^ 2 * Λ := by
  have hp := momentumCubeProjection_error_le_approximation Λ h hΛ x y (momentumCubeCutoffPacket Λ hΛ x)
  have hs := pow_le_pow_left₀
    (norm_nonneg (momentumCubeCutoffPacket Λ hΛ x -
      momentumCubeProjection Λ h hΛ y (momentumCubeCutoffPacket Λ hΛ x))) hp 2
  have hv := SpatialInteraction.Model.cutoffL2_norm_sq 1 Λ (by norm_num) hΛ
  have hK : 0 ≤ 3 * h ^ 2 * ‖x - y‖ ^ 2 := by positivity
  calc
    _ ≤ ‖momentumCubeCutoffPacket Λ hΛ x - momentumCubeApproximation Λ h hΛ x y‖ ^ 2 := hs
    _ ≤ (3 * h ^ 2 * ‖x - y‖ ^ 2) *
        ‖SpatialInteraction.Model.cutoffL2 1 Λ (by norm_num) hΛ‖ ^ 2 :=
      momentumCubeApproximation_error_sq Λ h hΛ hh x y
    _ ≤ (3 * h ^ 2 * ‖x - y‖ ^ 2) * (7 * unitBallVolume * 1 * Λ) :=
      mul_le_mul_of_nonneg_left hv hK
    _ = _ := by ring

end Spatial.Analysis

end
end

section

/-! Physical-Fourier transport of the literal finite weighted-cell projection,
with the manuscript norm error. -/
noncomputable section
open scoped InnerProductSpace
namespace Spatial.Analysis

/-- The source projection on the original physical one-phonon L² carrier. -/
def momentumCubePhysicalProjection (Λ h : ℝ) (hΛ : 0 < Λ)
    (y : Spatial.EuclideanSpace3) : Spatial.OnePhonon →L[ℂ] Spatial.OnePhonon :=
  (physicalFourierUnitary (H := ℂ)).symm.toLinearIsometry.toContinuousLinearMap.comp
    ((momentumCubeProjection Λ h hΛ y).comp
      (physicalFourierUnitary (H := ℂ)).toLinearIsometry.toContinuousLinearMap)

/-- The actual cutoff form factor, defined through the fixed physical Fourier convention. -/
def momentumCubePhysicalPacket (Λ : ℝ) (hΛ : 0 < Λ)
    (x : Spatial.EuclideanSpace3) : Spatial.OnePhonon :=
  physicalFourierUnitary.symm (momentumCubeCutoffPacket Λ hΛ x)

lemma momentumCubePhysicalProjection_fourier (Λ h : ℝ) (hΛ : 0 < Λ)
    (y : Spatial.EuclideanSpace3) (f : Spatial.OnePhonon) :
    physicalFourierUnitary (momentumCubePhysicalProjection Λ h hΛ y f) =
      momentumCubeProjection Λ h hΛ y (physicalFourierUnitary f) := by
  exact (physicalFourierUnitary (H := ℂ)).apply_symm_apply
    (momentumCubeProjection Λ h hΛ y (physicalFourierUnitary f))

/-- Fourier transport preserves the literal projection error exactly. -/
lemma momentumCubePhysicalProjection_error_eq (Λ h : ℝ) (hΛ : 0 < Λ)
    (x y : Spatial.EuclideanSpace3) :
    ‖momentumCubePhysicalPacket Λ hΛ x -
      momentumCubePhysicalProjection Λ h hΛ y (momentumCubePhysicalPacket Λ hΛ x)‖ =
    ‖momentumCubeCutoffPacket Λ hΛ x -
      momentumCubeProjection Λ h hΛ y (momentumCubeCutoffPacket Λ hΛ x)‖ := by
  rw [← physicalFourierUnitary.norm_map
    (momentumCubePhysicalPacket Λ hΛ x -
      momentumCubePhysicalProjection Λ h hΛ y (momentumCubePhysicalPacket Λ hΛ x)),
    map_sub, momentumCubePhysicalProjection_fourier]
  change ‖physicalFourierUnitary (physicalFourierUnitary.symm _) -
    momentumCubeProjection Λ h hΛ y (physicalFourierUnitary (physicalFourierUnitary.symm _))‖ = _
  simp only [physicalFourierUnitary.apply_symm_apply]

/-- Explicit universal constant for the source h|x-y|sqrtΛ estimate. -/
def momentumCubeErrorConstant : ℝ := Real.sqrt (21 * unitBallVolume)

lemma momentumCubeErrorConstant_nonneg : 0 ≤ momentumCubeErrorConstant := Real.sqrt_nonneg _

/-- Exact norm endpoint, with no change in the literal finite-cube projection. -/
theorem momentumCubePhysicalProjection_error_le (Λ h : ℝ) (hΛ : 0 < Λ) (hh : 0 < h)
    (x y : Spatial.EuclideanSpace3) :
    ‖momentumCubePhysicalPacket Λ hΛ x -
      momentumCubePhysicalProjection Λ h hΛ y (momentumCubePhysicalPacket Λ hΛ x)‖ ≤
      momentumCubeErrorConstant * h * ‖x - y‖ * Real.sqrt Λ := by
  rw [momentumCubePhysicalProjection_error_eq]
  have hs := momentumCubeProjection_error_sq Λ h hΛ hh x y
  have hC : momentumCubeErrorConstant ^ 2 = 21 * unitBallVolume :=
    Real.sq_sqrt (mul_nonneg (by norm_num) unitBallVolume_pos.le)
  have hΛsq : Real.sqrt Λ ^ 2 = Λ := Real.sq_sqrt hΛ.le
  have hp : 0 ≤ momentumCubeErrorConstant * h * ‖x - y‖ * Real.sqrt Λ :=
    mul_nonneg (mul_nonneg (mul_nonneg momentumCubeErrorConstant_nonneg hh.le) (norm_nonneg _))
      (Real.sqrt_nonneg _)
  have he : (momentumCubeErrorConstant * h * ‖x - y‖ * Real.sqrt Λ) ^ 2 =
      (21 * unitBallVolume) * h ^ 2 * ‖x - y‖ ^ 2 * Λ := by
    rw [mul_pow, mul_pow, mul_pow, hC, hΛsq]
  nlinarith [norm_nonneg (momentumCubeCutoffPacket Λ hΛ x -
    momentumCubeProjection Λ h hΛ y (momentumCubeCutoffPacket Λ hΛ x))]

end Spatial.Analysis

end
end
