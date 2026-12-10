import ExcitationLowerBound.Electron.Localization.MomentumCubeRetained
import StrongCoupling.Analysis.Compactness.Partition
import StrongCoupling.Spatial.Analysis.Fourier
import StrongCoupling.Spatial.Analysis.SmoothTestDensity
import StrongCoupling.Spatial.Interaction.Model.FormFactorBounds

/-!
# Momentum Cube Partition
-/

section

/-! The actual weighted L² cell vectors used by the finite momentum projection.
Zero-norm cells are deliberately excluded from normalization hypotheses. -/
noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace
namespace Spatial.Analysis

lemma measurableSet_momentumCube (h : ℝ) (a : Fin 3 → ℤ) :
    MeasurableSet (momentumCubeCell h a) :=
  StrongCoupling.Analysis.Compactness.measurableSet_halfOpenCoordinateCube _ _

lemma momentumCube_pairwise_disjoint (h : ℝ) (hh : 0 < h) :
    Pairwise (fun a b : Fin 3 → ℤ => Disjoint (momentumCubeCell h a) (momentumCubeCell h b)) := by
  intro a b hab
  apply disjoint_left.mpr
  intro k ha hb
  apply hab
  funext j
  have hfloor (c : Fin 3 → ℤ) (hc : k ∈ momentumCubeCell h c) :
      ⌊k j / h⌋ = c j := by
    change ∀ i, k i ∈ Ico (h * (c i : ℝ)) (h * (c i : ℝ) + h) at hc
    apply Int.floor_eq_on_Ico
    constructor
    · apply (le_div_iff₀ hh).2
      nlinarith [(hc j).1]
    · apply (div_lt_iff₀ hh).2
      nlinarith [(hc j).2]
  exact (hfloor a ha).symm.trans (hfloor b hb)

/-- The cutoff already includes the ball indicator, so restricting to the
half-open cell gives exactly v-hat times 1_(cell ∩ cutoff ball). -/
def momentumCubeWeight (Λ h : ℝ) (hΛ : 0 < Λ) (a : Fin 3 → ℤ) : Spatial.OnePhonon :=
  ((SpatialInteraction.Model.cutoff_memLp 1 Λ (by norm_num) hΛ).indicator
    (measurableSet_momentumCube h a).nullMeasurableSet).toLp _

lemma momentumCubeWeight_ae (Λ h : ℝ) (hΛ : 0 < Λ) (a : Fin 3 → ℤ) :
    momentumCubeWeight Λ h hΛ a =ᵐ[(volume : Measure Spatial.EuclideanSpace3)]
      (momentumCubeCell h a).indicator (fun k => (SpatialInteraction.Model.cutoff 1 Λ k : ℂ)) :=
  MemLp.coeFn_toLp _

/-- Source n_C, taken in the original one-phonon L² space. -/
def momentumCubeWeightNorm (Λ h : ℝ) (hΛ : 0 < Λ) (a : Fin 3 → ℤ) : ℝ :=
  ‖momentumCubeWeight Λ h hΛ a‖

lemma momentumCubeWeightNorm_sq (Λ h : ℝ) (hΛ : 0 < Λ) (a : Fin 3 → ℤ) :
    momentumCubeWeightNorm Λ h hΛ a ^ 2 =
      ∫ k in momentumCubeCell h a, ‖(SpatialInteraction.Model.cutoff 1 Λ k : ℂ)‖ ^ 2 := by
  rw [momentumCubeWeightNorm, l2_norm_sq (𝕜 := ℂ)]
  rw [← integral_indicator (measurableSet_momentumCube h a)]
  apply integral_congr_ae
  filter_upwards [momentumCubeWeight_ae Λ h hΛ a] with k hk
  rw [hk]
  by_cases ha : k ∈ momentumCubeCell h a
  · simp only [indicator_of_mem ha]
  · simp only [indicator_of_notMem ha, norm_zero, zero_pow (by decide : 2 ≠ 0)]

lemma momentumCubeWeight_inner_eq_zero (Λ h : ℝ) (hΛ : 0 < Λ) (hh : 0 < h)
    (a b : Fin 3 → ℤ) (hab : a ≠ b) :
    ⟪momentumCubeWeight Λ h hΛ a, momentumCubeWeight Λ h hΛ b⟫_ℂ = 0 := by
  rw [L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [momentumCubeWeight_ae Λ h hΛ a, momentumCubeWeight_ae Λ h hΛ b] with k ha hb
  rw [ha, hb]
  have hd := momentumCube_pairwise_disjoint h hh hab
  by_cases hka : k ∈ momentumCubeCell h a
  · have hkb : k ∉ momentumCubeCell h b := fun hkb => Set.disjoint_left.mp hd hka hkb
    simp only [indicator_of_notMem hkb, inner_zero_right, Pi.zero_apply]
  · simp only [indicator_of_notMem hka, inner_zero_left, Pi.zero_apply]

/-- The unphased normalized weighted cell vector; zero norms are omitted. -/
def momentumCubeUnitWeight (Λ h : ℝ) (hΛ : 0 < Λ) (a : Fin 3 → ℤ) : Spatial.OnePhonon :=
  (momentumCubeWeightNorm Λ h hΛ a)⁻¹ • momentumCubeWeight Λ h hΛ a

lemma momentumCubeUnitWeight_norm (Λ h : ℝ) (hΛ : 0 < Λ) (a : Fin 3 → ℤ)
    (ha : momentumCubeWeightNorm Λ h hΛ a ≠ 0) :
    ‖momentumCubeUnitWeight Λ h hΛ a‖ = 1 := by
  rw [momentumCubeUnitWeight, norm_smul, Real.norm_eq_abs]
  have hn : 0 ≤ momentumCubeWeightNorm Λ h hΛ a := norm_nonneg _
  rw [abs_of_nonneg (inv_nonneg.mpr hn)]
  change (momentumCubeWeightNorm Λ h hΛ a)⁻¹ * momentumCubeWeightNorm Λ h hΛ a = 1
  exact inv_mul_cancel₀ ha

end Spatial.Analysis

end
end

section

/-! The finite family of phased, normalized weighted cell vectors.
Zero-norm cells are omitted literally, and all vectors remain in original L². -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
open Classical
namespace Spatial.Analysis

/-- Omit exactly the zero-norm cells from the finite retained family. -/
def momentumCubeActive (Λ h : ℝ) (hΛ : 0 < Λ) : Finset (Fin 3 → ℤ) :=
  (momentumCubeRetained Λ h).filter (fun a => momentumCubeWeightNorm Λ h hΛ a ≠ 0)

/-- The Fourier-side source vector e_C^y. -/
def momentumCubePhasedWeight (Λ h : ℝ) (hΛ : 0 < Λ)
    (y : Spatial.EuclideanSpace3) (a : Fin 3 → ℤ) : Spatial.OnePhonon :=
  modulation y (momentumCubeUnitWeight Λ h hΛ a)

private lemma momentumCube_modulation_inner (y : Spatial.EuclideanSpace3)
    (f g : Spatial.OnePhonon) :
    ⟪modulation y f, modulation y g⟫_ℂ = ⟪f, g⟫_ℂ := by
  calc
    _ = ⟪physicalFourierUnitary (modulation y f),
        physicalFourierUnitary (modulation y g)⟫_ℂ :=
      (physicalFourierUnitary.inner_map_map (modulation y f) (modulation y g)).symm
    _ = ⟪translation (-y) (physicalFourierUnitary f),
        translation (-y) (physicalFourierUnitary g)⟫_ℂ := by
      rw [physicalFourier_modulation, physicalFourier_modulation]
    _ = ⟪physicalFourierUnitary f, physicalFourierUnitary g⟫_ℂ :=
      (translation (H := ℂ) (-y)).inner_map_map
        (physicalFourierUnitary f) (physicalFourierUnitary g)
    _ = ⟪f, g⟫_ℂ := physicalFourierUnitary.inner_map_map f g

lemma momentumCubePhasedWeight_ae (Λ h : ℝ) (hΛ : 0 < Λ)
    (y : Spatial.EuclideanSpace3) (a : Fin 3 → ℤ) :
    momentumCubePhasedWeight Λ h hΛ y a =ᵐ[(volume : Measure Spatial.EuclideanSpace3)]
      fun k => physicalPhase k y *
        (((momentumCubeWeightNorm Λ h hΛ a)⁻¹ : ℝ) : ℂ) *
        (momentumCubeCell h a).indicator (fun k => (SpatialInteraction.Model.cutoff 1 Λ k : ℂ)) k := by
  filter_upwards [modulation_ae y (momentumCubeUnitWeight Λ h hΛ a),
    Lp.coeFn_smul ((momentumCubeWeightNorm Λ h hΛ a)⁻¹)
      (momentumCubeWeight Λ h hΛ a), momentumCubeWeight_ae Λ h hΛ a] with k hk hs hw
  change momentumCubePhasedWeight Λ h hΛ y a k = _
  change momentumCubePhasedWeight Λ h hΛ y a k =
    physicalPhase y k * momentumCubeUnitWeight Λ h hΛ a k at hk
  rw [hk]
  change (momentumCubeUnitWeight Λ h hΛ a) k =
    (momentumCubeWeightNorm Λ h hΛ a)⁻¹ • (momentumCubeWeight Λ h hΛ a) k at hs
  rw [hs, hw, physicalPhase_comm y k, RCLike.real_smul_eq_coe_smul (K := ℂ), smul_eq_mul]
  push_cast
  ac_rfl

/-- Disjoint weighted cells give exactly the finite orthonormal family used
for the concentration projection. -/
theorem momentumCubePhasedWeight_orthonormal (Λ h : ℝ) (hΛ : 0 < Λ) (hh : 0 < h)
    (y : Spatial.EuclideanSpace3) :
    Orthonormal ℂ (fun a : ↥(momentumCubeActive Λ h hΛ) =>
      momentumCubePhasedWeight Λ h hΛ y a.val) := by
  rw [orthonormal_iff_ite]
  intro a b
  rw [momentumCubePhasedWeight, momentumCubePhasedWeight, momentumCube_modulation_inner]
  by_cases hab : a = b
  · subst b
    rw [ite_eq_left rfl, inner_self_eq_norm_sq_to_K,
      momentumCubeUnitWeight_norm Λ h hΛ a.val (Finset.mem_filter.mp a.property).2]
    norm_num
  · rw [ite_eq_right hab]
    have hv : a.val ≠ b.val := fun he => hab (Subtype.ext he)
    rw [momentumCubeUnitWeight, momentumCubeUnitWeight,
      RCLike.real_smul_eq_coe_smul (K := ℂ),
      RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_left, inner_smul_right,
      momentumCubeWeight_inner_eq_zero Λ h hΛ hh a.val b.val hv]
    simp only [mul_zero]

lemma momentumCubeActive_card_le (Λ h : ℝ) (hΛ : 0 < Λ) (hh : 0 < h) :
    ((momentumCubeActive Λ h hΛ).card : ℝ) ≤ (2 * Λ / h + 3) ^ 3 := by
  have hc : (momentumCubeActive Λ h hΛ).card ≤ (momentumCubeRetained Λ h).card :=
    Finset.card_filter_le _ _
  calc
    _ ≤ ((momentumCubeRetained Λ h).card : ℝ) := by exact_mod_cast hc
    _ ≤ _ := momentumCubeRetained_card_le Λ h hΛ.le hh

end Spatial.Analysis

end
end

section

/-! The literal finite weighted momentum span and its orthogonal projection.
The error reduction below uses the source's finite weighted-cell approximant. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace BigOperators
open Classical
namespace Spatial.Analysis

def momentumCubeSpan (Λ h : ℝ) (hΛ : 0 < Λ) (y : Spatial.EuclideanSpace3) :
    Submodule ℂ Spatial.OnePhonon :=
  Submodule.span ℂ (Set.range (fun a : ↥(momentumCubeActive Λ h hΛ) =>
    momentumCubePhasedWeight Λ h hΛ y a.val))

private instance momentumCubeSpan_finiteDimensional (Λ h : ℝ) (hΛ : 0 < Λ)
    (y : Spatial.EuclideanSpace3) : FiniteDimensional ℂ (momentumCubeSpan Λ h hΛ y) :=
  FiniteDimensional.span_of_finite ℂ (Set.finite_range _)

/-- Fourier-side orthogonal projection onto the manuscript weighted span. -/
def momentumCubeProjection (Λ h : ℝ) (hΛ : 0 < Λ) (y : Spatial.EuclideanSpace3) :
    Spatial.OnePhonon →L[ℂ] Spatial.OnePhonon :=
  (momentumCubeSpan Λ h hΛ y).starProjection

lemma momentumCubeProjection_mem (Λ h : ℝ) (hΛ : 0 < Λ)
    (y : Spatial.EuclideanSpace3) (f : Spatial.OnePhonon) :
    momentumCubeProjection Λ h hΛ y f ∈ momentumCubeSpan Λ h hΛ y :=
  Submodule.starProjection_apply_mem _ _

/-- Thus the actual projection rank has the prescribed cube-count bound. -/
theorem momentumCubeSpan_finrank_le (Λ h : ℝ) (hΛ : 0 < Λ) (hh : 0 < h)
    (y : Spatial.EuclideanSpace3) :
    (Module.finrank ℂ (momentumCubeSpan Λ h hΛ y) : ℝ) ≤ (2 * Λ / h + 3) ^ 3 := by
  have hc : Module.finrank ℂ (momentumCubeSpan Λ h hΛ y) ≤
      Fintype.card ↥(momentumCubeActive Λ h hΛ) := finrank_range_le_card _
  have he : Fintype.card ↥(momentumCubeActive Λ h hΛ) = (momentumCubeActive Λ h hΛ).card :=
    Fintype.card_coe _
  rw [he] at hc
  calc
    _ ≤ ((momentumCubeActive Λ h hΛ).card : ℝ) := by exact_mod_cast hc
    _ ≤ _ := momentumCubeActive_card_le Λ h hΛ hh

/-- Orthogonal projection makes no larger error than any literal span element. -/
lemma momentumCubeProjection_error_le (Λ h : ℝ) (hΛ : 0 < Λ)
    (y : Spatial.EuclideanSpace3) (f v : Spatial.OnePhonon)
    (hv : v ∈ momentumCubeSpan Λ h hΛ y) :
    ‖f - momentumCubeProjection Λ h hΛ y f‖ ≤ ‖f - v‖ := by
  change ‖f - (momentumCubeSpan Λ h hΛ y).starProjection f‖ ≤ _
  rw [Submodule.starProjection_minimal]
  apply ciInf_le _ (⟨v, hv⟩ : momentumCubeSpan Λ h hΛ y)
  refine ⟨0, ?_⟩
  rintro r ⟨z, rfl⟩
  exact norm_nonneg _

/-- The source approximant coefficients n_C exp(-i k_C·(x-y)). -/
def momentumCubeApproximation (Λ h : ℝ) (hΛ : 0 < Λ)
    (x y : Spatial.EuclideanSpace3) : Spatial.OnePhonon :=
  ∑ a : ↥(momentumCubeActive Λ h hΛ),
    ((momentumCubeWeightNorm Λ h hΛ a.val : ℂ) *
      physicalPhase (momentumCubeCorner h a.val +
        WithLp.toLp 2 (fun _ : Fin 3 => h / 2)) (x - y)) •
      momentumCubePhasedWeight Λ h hΛ y a.val

lemma momentumCubeApproximation_mem (Λ h : ℝ) (hΛ : 0 < Λ)
    (x y : Spatial.EuclideanSpace3) :
    momentumCubeApproximation Λ h hΛ x y ∈ momentumCubeSpan Λ h hΛ y := by
  apply Submodule.sum_mem
  intro a ha
  apply Submodule.smul_mem
  exact Submodule.subset_span (Set.mem_range_self a)

/-- The quantitative projection error reduces to the explicit
cell-center phase approximation, with no alternative finite-rank argument. -/
theorem momentumCubeProjection_error_le_approximation (Λ h : ℝ) (hΛ : 0 < Λ)
    (x y : Spatial.EuclideanSpace3) (f : Spatial.OnePhonon) :
    ‖f - momentumCubeProjection Λ h hΛ y f‖ ≤
      ‖f - momentumCubeApproximation Λ h hΛ x y‖ :=
  momentumCubeProjection_error_le Λ h hΛ y f _
    (momentumCubeApproximation_mem Λ h hΛ x y)

end Spatial.Analysis

end
end

section

/-! The literal phase estimate used in the weighted momentum-cube approximation.
No projection or rank assertion is assumed here. -/
noncomputable section
open scoped InnerProductSpace
namespace Spatial.Analysis

lemma momentumCube_physicalPhase_sub_one (k x : Spatial.EuclideanSpace3) :
    ‖physicalPhase k x - 1‖ ≤ ‖k‖ * ‖x‖ := by
  have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := -⟪x, k⟫_ℝ)
  have he : ‖physicalPhase k x - 1‖ ≤ |⟪x, k⟫_ℝ| := by
    simpa only [physicalPhase, mul_comm Complex.I, Real.norm_eq_abs, abs_neg] using h
  exact he.trans (by
    simpa only [Real.norm_eq_abs, mul_comm] using (norm_inner_le_norm (𝕜 := ℝ) x k))

/-- Replacing a momentum by its cell center costs its distance times the
spatial displacement, with the exact physical Fourier phase. -/
theorem momentumCube_physicalPhase_difference
    (k center x y : Spatial.EuclideanSpace3) :
    ‖physicalPhase k (x - y) - physicalPhase center (x - y)‖ ≤
      ‖k - center‖ * ‖x - y‖ := by
  have he : physicalPhase k (x - y) =
      physicalPhase (k - center) (x - y) * physicalPhase center (x - y) := by
    rw [← physicalPhase_add, sub_add_cancel]
  rw [he]
  have hf : physicalPhase (k - center) (x - y) * physicalPhase center (x - y) -
      physicalPhase center (x - y) =
      (physicalPhase (k - center) (x - y) - 1) * physicalPhase center (x - y) := by ring
  rw [hf, norm_mul, physicalPhase_norm, mul_one]
  exact momentumCube_physicalPhase_sub_one (k - center) (x - y)

/-- This is the source's per-cell phase estimate once the literal cube
geometry supplies its radius bound. -/
theorem momentumCube_physicalPhase_difference_of_radius
    (k center x y : Spatial.EuclideanSpace3) (h : ℝ)
    (hk : ‖k - center‖ ≤ Real.sqrt 3 * h) :
    ‖physicalPhase k (x - y) - physicalPhase center (x - y)‖ ≤
      Real.sqrt 3 * h * ‖x - y‖ :=
  (momentumCube_physicalPhase_difference k center x y).trans
    (mul_le_mul_of_nonneg_right hk (norm_nonneg _))

end Spatial.Analysis

end
end

section

/-! Exact lattice coverage and the source cell-center phase error. -/
noncomputable section
open Set
open scoped BigOperators
namespace Spatial.Analysis

def momentumCubeCenter (h : ℝ) (a : Fin 3 → ℤ) : Spatial.EuclideanSpace3 :=
  momentumCubeCorner h a + WithLp.toLp 2 (fun _ : Fin 3 => h / 2)

lemma momentumCubeCell_floor (h : ℝ) (hh : 0 < h) (k : Spatial.EuclideanSpace3) :
    k ∈ momentumCubeCell h (fun j => ⌊k j / h⌋) := by
  change ∀ j, k j ∈ Ico (h * (⌊k j / h⌋ : ℝ)) (h * (⌊k j / h⌋ : ℝ) + h)
  intro j
  have hl := Int.floor_le (k j / h)
  have hu := Int.lt_floor_add_one (k j / h)
  constructor
  · have he := (le_div_iff₀ hh).mp hl
    nlinarith
  · have he := (div_lt_iff₀ hh).mp hu
    nlinarith

/-- The literal side-h half-open cells partition all momentum space. -/
theorem iUnion_momentumCubeCell (h : ℝ) (hh : 0 < h) :
    (⋃ a : Fin 3 → ℤ, momentumCubeCell h a) = univ := by
  apply eq_univ_of_forall
  intro k
  exact mem_iUnion.mpr ⟨fun j => ⌊k j / h⌋, momentumCubeCell_floor h hh k⟩

lemma momentumCubeCell_unique (h : ℝ) (hh : 0 < h) (k : Spatial.EuclideanSpace3)
    (a b : Fin 3 → ℤ) (ha : k ∈ momentumCubeCell h a) (hb : k ∈ momentumCubeCell h b) :
    a = b := by
  by_contra hab
  exact Set.disjoint_left.mp (momentumCube_pairwise_disjoint h hh hab) ha hb

/-- The source uses the harmless bound √3 h (the true radius is √3 h/2). -/
theorem momentumCubeCell_center_distance (h : ℝ) (hh : 0 < h)
    (a : Fin 3 → ℤ) (k : Spatial.EuclideanSpace3) (hk : k ∈ momentumCubeCell h a) :
    ‖k - momentumCubeCenter h a‖ ≤ Real.sqrt 3 * h := by
  have hc (j : Fin 3) : |(k - momentumCubeCenter h a) j| ≤ h := by
    change ∀ i, k i ∈ Ico (h * (a i : ℝ)) (h * (a i : ℝ) + h) at hk
    change |k j - (h * (a j : ℝ) + h / 2)| ≤ h
    exact abs_le.mpr ⟨by linarith [(hk j).1], by linarith [(hk j).2]⟩
  have hs : ‖k - momentumCubeCenter h a‖ ^ 2 ≤ 3 * h ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ)]
    calc
      _ ≤ ∑ _j : Fin 3, h ^ 2 := Finset.sum_le_sum (fun j _ => by
        have he : ‖(k - momentumCubeCenter h a) j‖ ≤ h := by
          simpa only [Real.norm_eq_abs] using hc j
        exact pow_le_pow_left₀ (norm_nonneg _) he 2)
      _ = _ := by simp
  have hr : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hp : 0 ≤ Real.sqrt 3 * h := mul_nonneg (Real.sqrt_nonneg _) hh.le
  nlinarith [norm_nonneg (k - momentumCubeCenter h a)]

/-- Exact per-cell squared phase error, before weighting by the cutoff. -/
theorem momentumCubeCell_phase_error_sq (h : ℝ) (hh : 0 < h)
    (a : Fin 3 → ℤ) (k x y : Spatial.EuclideanSpace3) (hk : k ∈ momentumCubeCell h a) :
    ‖physicalPhase k (x - y) - physicalPhase (momentumCubeCenter h a) (x - y)‖ ^ 2 ≤
      3 * h ^ 2 * ‖x - y‖ ^ 2 := by
  have he := momentumCube_physicalPhase_difference_of_radius k (momentumCubeCenter h a) x y h
    (momentumCubeCell_center_distance h hh a k hk)
  have hs := pow_le_pow_left₀
    (norm_nonneg (physicalPhase k (x - y) - physicalPhase (momentumCubeCenter h a) (x - y))) he 2
  have hr : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  calc
    _ ≤ (Real.sqrt 3 * h * ‖x - y‖) ^ 2 := hs
    _ = _ := by rw [mul_pow, mul_pow, hr]

end Spatial.Analysis

end
end
