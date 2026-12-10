module

public import StrongCoupling.Analysis.Compactness.Poincare
public import StrongCoupling.Analysis.Sobolev.Translation

/-!
# Poincaré inequality for translated cubes

Translation of Lebesgue measure and the Sobolev graph puts the lower corner of the cube
at any point in ℝ³.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

open StrongCoupling.Analysis.Sobolev

open MeasureTheory Set Filter
namespace StrongCoupling.Analysis.Compactness

/-- Cube with lower corner `x₀` and common side `h`. -/
def translatedCoordinateCube (x₀ : ℝ³) (h : ℝ) :
    Set ℝ³ :=
  (fun z : ℝ³ => z + x₀) '' coordinateCube 0 h

lemma mem_translatedCoordinateCube (x₀ x : ℝ³) (h : ℝ) :
    x ∈ translatedCoordinateCube x₀ h ↔
      ∀ j : Fin 3, x j ∈ Icc (x₀ j) (x₀ j + h) := by
  constructor
  · rintro ⟨z, hz, rfl⟩ j
    have hj := hz j
    change 0 ≤ z j ∧ z j ≤ h at hj
    change x₀ j ≤ z j + x₀ j ∧ z j + x₀ j ≤ x₀ j + h
    constructor <;> linarith
  · intro hx
    refine ⟨x - x₀, ?_, sub_add_cancel _ _⟩
    intro j
    have hj := hx j
    change 0 ≤ x j - x₀ j ∧ x j - x₀ j ≤ h
    constructor <;> linarith [hj.1, hj.2]

lemma measurePreserving_translatedCoordinateCube (x₀ : ℝ³) (h : ℝ) :
    MeasurePreserving (fun z : ℝ³ => z + x₀)
      ((volume : Measure ℝ³).restrict (coordinateCube 0 h))
      ((volume : Measure ℝ³).restrict (translatedCoordinateCube x₀ h)) := by
  have hp : MeasurePreserving (fun z : ℝ³ => z + x₀) volume volume := by
    simpa only [sub_neg_eq_add] using measurePreserving_sub_right (volume : Measure ℝ³) (-x₀)
  exact hp.restrict_image_emb (measurableEmbedding_addRight x₀) (coordinateCube 0 h)

lemma volume_translatedCoordinateCube (x₀ : ℝ³) (h : ℝ) (hh : 0 ≤ h) :
    (volume : Measure ℝ³) (translatedCoordinateCube x₀ h) =
      ENNReal.ofReal (h ^ 3) := by
  have hm := (measurePreserving_translatedCoordinateCube x₀ h).measure_preimage
    MeasurableSet.univ.nullMeasurableSet
  simp only [preimage_univ, Measure.restrict_apply_univ] at hm
  rw [← hm, volume_coordinateCube 0 h hh, sub_zero]

lemma real_volume_translatedCoordinateCube (x₀ : ℝ³)
    (h : ℝ) (hh : 0 ≤ h) :
    (volume : Measure ℝ³).real (translatedCoordinateCube x₀ h) = h ^ 3 := by
  change ((volume : Measure ℝ³) (translatedCoordinateCube x₀ h)).toReal = _
  rw [volume_translatedCoordinateCube x₀ h hh, ENNReal.toReal_ofReal (pow_nonneg hh 3)]

lemma integral_translatedCoordinateCube {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (x₀ : ℝ³) (h : ℝ)
    (F : ℝ³ → E) :
    (∫ x in translatedCoordinateCube x₀ h, F x) =
      ∫ z in coordinateCube 0 h, F (z + x₀) := by
  have hp : MeasurePreserving (fun z : ℝ³ => z + x₀) volume volume := by
    simpa only [sub_neg_eq_add] using measurePreserving_sub_right (volume : Measure ℝ³) (-x₀)
  exact hp.setIntegral_image_emb (measurableEmbedding_addRight x₀) F (coordinateCube 0 h)

/-- Poincaré inequality at an arbitrary lower corner for functions in H¹. -/
theorem poincare_translatedCube (g : WeakSpace 1)
    (x₀ : ℝ³) (h : ℝ) (hh : 0 < h) :
    (∫ x in translatedCoordinateCube x₀ h,
      ‖g.val (MultiIndex.zero 1) x -
        ((volume : Measure ℝ³).real (translatedCoordinateCube x₀ h))⁻¹ •
          (∫ y in translatedCoordinateCube x₀ h, g.val (MultiIndex.zero 1) y)‖ ^ 2) ≤
      (3 / 2 : ℝ) * h ^ 2 * (∫ x in translatedCoordinateCube x₀ h,
        ∑ j : Fin 3, ‖g.val (firstIndex j) x‖ ^ 2) := by
  classical
  let v := translate 1 (-x₀) g
  have he (β : MultiIndex 1) :
      v.val β =ᵐ[(volume : Measure ℝ³).restrict (coordinateCube 0 h)]
        fun z => g.val β (z + x₀) := by
    apply ae_restrict_of_ae
    filter_upwards [lpTranslation_ae 2 (-x₀) (g.val β)] with z hz
    change lpTranslation 2 (-x₀) (g.val β) z = g.val β (z + x₀)
    change lpTranslation 2 (-x₀) (g.val β) z = g.val β (z - (-x₀)) at hz
    simpa only [sub_neg_eq_add] using hz
  have hmean : (∫ z in coordinateCube 0 h, v.val (MultiIndex.zero 1) z) =
      ∫ x in translatedCoordinateCube x₀ h, g.val (MultiIndex.zero 1) x := by
    rw [integral_translatedCoordinateCube]
    exact integral_congr_ae (he _)
  have hmass : (volume : Measure ℝ³).real (coordinateCube 0 h) =
      (volume : Measure ℝ³).real (translatedCoordinateCube x₀ h) := by
    rw [real_volume_coordinateCube 0 h hh.le,
      real_volume_translatedCoordinateCube x₀ h hh.le, sub_zero]
  have hleft : (∫ z in coordinateCube 0 h,
      ‖v.val (MultiIndex.zero 1) z -
        ((volume : Measure ℝ³).real (coordinateCube 0 h))⁻¹ •
          (∫ y in coordinateCube 0 h, v.val (MultiIndex.zero 1) y)‖ ^ 2) =
      ∫ x in translatedCoordinateCube x₀ h,
        ‖g.val (MultiIndex.zero 1) x -
          ((volume : Measure ℝ³).real (translatedCoordinateCube x₀ h))⁻¹ •
            (∫ y in translatedCoordinateCube x₀ h, g.val (MultiIndex.zero 1) y)‖ ^ 2 := by
    rw [integral_translatedCoordinateCube, hmean, hmass]
    apply integral_congr_ae
    filter_upwards [he (MultiIndex.zero 1)] with z hz
    rw [hz]
  have hright : (∫ z in coordinateCube 0 h, ∑ j : Fin 3, ‖v.val (firstIndex j) z‖ ^ 2) =
      ∫ x in translatedCoordinateCube x₀ h, ∑ j : Fin 3, ‖g.val (firstIndex j) x‖ ^ 2 := by
    rw [integral_translatedCoordinateCube]
    have hj : ∀ᵐ z ∂(volume : Measure ℝ³).restrict (coordinateCube 0 h),
        ∀ j : Fin 3, v.val (firstIndex j) z = g.val (firstIndex j) (z + x₀) := by
      rw [ae_all_iff]
      exact fun j => he (firstIndex j)
    apply integral_congr_ae
    filter_upwards [hj] with z hz
    simp_rw [hz]
  have hb := poincare_cube v 0 h hh
  rw [sub_zero, hleft, hright] at hb
  exact hb

end StrongCoupling.Analysis.Compactness
