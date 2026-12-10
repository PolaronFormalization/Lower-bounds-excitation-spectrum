module

public import StrongCoupling.Analysis.Compactness.Resampling
public import StrongCoupling.Analysis.Compactness.Variance

/-!
# Integrating a squared difference over two copies of a cube

Each intermediate point in the three-segment path has the same marginal. On a cube of
side h, the double integral of the squared oscillation is therefore at most 3h⁵ times
the Dirichlet energy.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

open StrongCoupling.Analysis.Sobolev

open MeasureTheory Set Finset

namespace StrongCoupling.Analysis.Compactness

lemma volume_coordinateCube (a b : ℝ) (hab : a ≤ b) :
    (volume : Measure ℝ³) (coordinateCube a b) =
      ENNReal.ofReal ((b - a) ^ 3) := by
  let ν : Measure ℝ := volume.restrict (Icc a b)
  let : IsFiniteMeasure ν := ⟨by
    rw [Measure.restrict_apply_univ, Real.volume_Icc]
    exact ENNReal.ofReal_lt_top⟩
  have hp := measurePreserving_toLp_coordinateCube a b
  have he : (Measure.pi (fun _ : Fin 3 => ν)) univ =
      (volume : Measure ℝ³) (coordinateCube a b) := by
    calc
      _ = (Measure.map (WithLp.toLp 2 : (Fin 3 → ℝ) → ℝ³)
          (Measure.pi (fun _ : Fin 3 => ν))) univ := by
        rw [Measure.map_apply hp.measurable MeasurableSet.univ]
        simp only [preimage_univ]
      _ = _ := by rw [hp.map_eq, Measure.restrict_apply_univ]
  rw [← he, Measure.pi_univ]
  simp only [ν, Measure.restrict_apply_univ, Real.volume_Icc, Fin.prod_univ_three]
  rw [ENNReal.ofReal_pow (sub_nonneg.mpr hab)]
  ring

lemma real_volume_coordinateCube (a b : ℝ) (hab : a ≤ b) :
    (volume : Measure ℝ³).real (coordinateCube a b) = (b - a) ^ 3 := by
  change ((volume : Measure ℝ³) (coordinateCube a b)).toReal = _
  rw [volume_coordinateCube a b hab,
    ENNReal.toReal_ofReal (pow_nonneg (sub_nonneg.mpr hab) 3)]

lemma isFiniteMeasure_coordinateCube (a b : ℝ) (hab : a ≤ b) :
    IsFiniteMeasure ((volume : Measure ℝ³).restrict (coordinateCube a b)) :=
  ⟨by rw [Measure.restrict_apply_univ, volume_coordinateCube a b hab]; exact ENNReal.ofReal_lt_top⟩

/-- First exchange coordinate zero, then coordinate one in the same joint product. -/
def cubeFirstTwoCoordinateSwap :
    (ℝ³ × ℝ³) ≃ᵐ
      (ℝ³ × ℝ³) :=
  (cubeCoordinateSwap 0).trans (cubeCoordinateSwap 1)

lemma cubeFirstTwoCoordinateSwap_apply (x y : ℝ³) :
    cubeFirstTwoCoordinateSwap (x, y) =
      (coordinateReplace 1 (coordinateReplace 0 x (y 0)) (y 1),
        coordinateReplace 1 (coordinateReplace 0 y (x 0)) (x 1)) := by
  change cubeCoordinateSwap 1 (cubeCoordinateSwap 0 (x, y)) = _
  rw [cubeCoordinateSwap_apply, cubeCoordinateSwap_apply]
  simp only [coordinateReplace_apply, show (1 : Fin 3) ≠ 0 by decide, ite_false]

lemma measurePreserving_cubeFirstTwoCoordinateSwap (a b : ℝ) :
    MeasurePreserving cubeFirstTwoCoordinateSwap
      (((volume : Measure ℝ³).restrict (coordinateCube a b)).prod
        ((volume : Measure ℝ³).restrict (coordinateCube a b)))
      (((volume : Measure ℝ³).restrict (coordinateCube a b)).prod
        ((volume : Measure ℝ³).restrict (coordinateCube a b))) := by
  convert (measurePreserving_cubeCoordinateSwap a b 1).comp
    (measurePreserving_cubeCoordinateSwap a b 0) using 1
  funext p
  rfl

/-- The three base points in the rectilinear path. -/
def cubePathBase (j : Fin 3) (x y : ℝ³) : ℝ³ :=
  ![x, coordinateReplace 0 x (y 0),
    coordinateReplace 1 (coordinateReplace 0 x (y 0)) (y 1)] j

private def cubePathSwap (j : Fin 3) :
    (ℝ³ × ℝ³) ≃ᵐ
      (ℝ³ × ℝ³) :=
  ![MeasurableEquiv.refl _, cubeCoordinateSwap 0, cubeFirstTwoCoordinateSwap] j

private lemma cubePathSwap_first (j : Fin 3) (x y : ℝ³) :
    (cubePathSwap j (x, y)).1 = cubePathBase j x y := by
  fin_cases j
  · rfl
  · exact congrArg Prod.fst (cubeCoordinateSwap_apply 0 x y)
  · exact congrArg Prod.fst (cubeFirstTwoCoordinateSwap_apply x y)

private lemma measurePreserving_cubePathSwap (a b : ℝ) (j : Fin 3) :
    MeasurePreserving (cubePathSwap j)
      (((volume : Measure ℝ³).restrict (coordinateCube a b)).prod
        ((volume : Measure ℝ³).restrict (coordinateCube a b)))
      (((volume : Measure ℝ³).restrict (coordinateCube a b)).prod
        ((volume : Measure ℝ³).restrict (coordinateCube a b))) := by
  fin_cases j
  · exact MeasurePreserving.id _
  · exact measurePreserving_cubeCoordinateSwap a b 0
  · exact measurePreserving_cubeFirstTwoCoordinateSwap a b

/-- All three rectilinear base maps have the uniform cube first marginal. -/
theorem integral_cubePathBase (a b : ℝ) (hab : a ≤ b) (j : Fin 3)
    (F : ℝ³ → ℝ) (hF : IntegrableOn F (coordinateCube a b) volume) :
    Integrable (fun p : ℝ³ × ℝ³ =>
        F (cubePathBase j p.1 p.2))
      (((volume : Measure ℝ³).restrict (coordinateCube a b)).prod
        ((volume : Measure ℝ³).restrict (coordinateCube a b))) ∧
      (∫ x in coordinateCube a b, ∫ y in coordinateCube a b, F (cubePathBase j x y)) =
        (b - a) ^ 3 * (∫ x in coordinateCube a b, F x) := by
  let μ : Measure ℝ³ := volume.restrict (coordinateCube a b)
  let : IsFiniteMeasure μ := isFiniteMeasure_coordinateCube a b hab
  have hp := measurePreserving_cubePathSwap a b j
  have hf : Integrable (fun p : ℝ³ × ℝ³ => F p.1)
      (μ.prod μ) := hF.comp_fst μ
  have hc : Integrable (fun p : ℝ³ × ℝ³ =>
      F ((cubePathSwap j p).1)) (μ.prod μ) := hp.integrable_comp_of_integrable hf
  have hm : Integrable (fun p : ℝ³ × ℝ³ =>
      F (cubePathBase j p.1 p.2)) (μ.prod μ) := by
    apply hc.congr
    filter_upwards [] with p
    rw [cubePathSwap_first]
  refine ⟨hm, ?_⟩
  calc
    (∫ x in coordinateCube a b, ∫ y in coordinateCube a b, F (cubePathBase j x y)) =
        ∫ p, F ((cubePathSwap j p).1) ∂μ.prod μ := by
      rw [integral_prod _ hc]
      apply integral_congr_ae
      filter_upwards [] with x
      apply integral_congr_ae
      filter_upwards [] with y
      rw [cubePathSwap_first]
    _ = ∫ p, F p.1 ∂μ.prod μ := hp.integral_comp (cubePathSwap j).measurableEmbedding (fun p => F p.1)
    _ = μ.real univ * (∫ x, F x ∂μ) := by
      rw [integral_prod _ hf]
      simp_rw [integral_const, smul_eq_mul]
      rw [integral_const_mul]
    _ = _ := by
      have hmass : μ.real univ = (b - a) ^ 3 := by
        change ((volume : Measure ℝ³).restrict (coordinateCube a b)).real univ = _
        rw [measureReal_restrict_apply_univ]
        exact real_volume_coordinateCube a b hab
      rw [hmass]

/-- Each of the three double-cube line energies contributes exactly `h^4`. -/
theorem doubleIntegral_cubeCoordinateEnergy (φ : Test)
    (a b : ℝ) (hab : a ≤ b) (j : Fin 3) :
    Integrable (fun p : ℝ³ × ℝ³ =>
        cubeCoordinateEnergy φ.val a b j (cubePathBase j p.1 p.2))
      (((volume : Measure ℝ³).restrict (coordinateCube a b)).prod
        ((volume : Measure ℝ³).restrict (coordinateCube a b))) ∧
      (∫ x in coordinateCube a b, ∫ y in coordinateCube a b,
        cubeCoordinateEnergy φ.val a b j (cubePathBase j x y)) =
          (b - a) ^ 4 * (∫ x in coordinateCube a b, ‖fderiv ℝ φ.val x (axis j)‖ ^ 2) := by
  have he := integral_cubePathBase a b hab j (cubeCoordinateEnergy φ.val a b j)
    (integrableOn_cubeCoordinateEnergy φ a b hab j)
  refine ⟨he.1, ?_⟩
  rw [he.2, integral_cubeCoordinateEnergy φ a b hab j]
  ring

/-- Bound the integral of the squared difference over a pair of points in the cube. -/
theorem doubleIntegral_norm_sub_sq_le (φ : Test)
    (a b : ℝ) (hab : a ≤ b) :
    (∫ x in coordinateCube a b, ∫ y in coordinateCube a b, ‖φ.val x - φ.val y‖ ^ 2) ≤
      3 * (b - a) ^ 5 * (∫ x in coordinateCube a b,
        ∑ j : Fin 3, ‖fderiv ℝ φ.val x (axis j)‖ ^ 2) := by
  let μ : Measure ℝ³ := volume.restrict (coordinateCube a b)
  let : IsFiniteMeasure μ := isFiniteMeasure_coordinateCube a b hab
  let E (j : Fin 3) (p : ℝ³ × ℝ³) :=
    cubeCoordinateEnergy φ.val a b j (cubePathBase j p.1 p.2)
  have hi (j : Fin 3) : Integrable (E j) (μ.prod μ) :=
    (doubleIntegral_cubeCoordinateEnergy φ a b hab j).1
  have hsum : Integrable (fun p => ∑ j : Fin 3, E j p) (μ.prod μ) :=
    integrable_finsetSum Finset.univ (fun j _ => hi j)
  have hdens : MemLp (φ.val : ℝ³ → ℂ) 2 μ :=
    (φ.val.memLp 2 volume).mono_measure Measure.restrict_le_self
  have hdiff := integrable_norm_sub_sq_prod μ hdens
  have hregion : ∀ᵐ p : ℝ³ × ℝ³ ∂μ.prod μ,
      p.1 ∈ coordinateCube a b ∧ p.2 ∈ coordinateCube a b := by
    change ∀ᵐ p ∂((volume : Measure ℝ³).restrict (coordinateCube a b)).prod
      ((volume : Measure ℝ³).restrict (coordinateCube a b)), _
    rw [Measure.prod_restrict]
    exact ae_restrict_mem ((isClosed_coordinateCube a b).measurableSet.prod
      (isClosed_coordinateCube a b).measurableSet)
  have hbound : ∀ᵐ p ∂μ.prod μ, ‖φ.val p.1 - φ.val p.2‖ ^ 2 ≤
      (3 * (b - a)) * (∑ j : Fin 3, E j p) := by
    filter_upwards [hregion] with p hp
    have he := norm_sub_sq_le_coordinateEnergies (φ.val.smooth 1) hab hp.1 hp.2
    simpa only [E, Fin.sum_univ_three, cubePathBase, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] using he
  have hb := integral_mono_ae hdiff (hsum.const_mul (3 * (b - a))) hbound
  rw [integral_const_mul, integral_finsetSum Finset.univ (fun j _ => hi j)] at hb
  have he (j : Fin 3) : (∫ p, E j p ∂μ.prod μ) =
      (b - a) ^ 4 * (∫ x in coordinateCube a b, ‖fderiv ℝ φ.val x (axis j)‖ ^ 2) := by
    rw [integral_prod _ (hi j)]
    exact (doubleIntegral_cubeCoordinateEnergy φ a b hab j).2
  simp_rw [he] at hb
  have hgrad : (∑ j : Fin 3, ∫ x in coordinateCube a b, ‖fderiv ℝ φ.val x (axis j)‖ ^ 2) =
      ∫ x in coordinateCube a b, ∑ j : Fin 3, ‖fderiv ℝ φ.val x (axis j)‖ ^ 2 :=
    (integral_finsetSum Finset.univ (fun j _ => integrableOn_test_coordinateEnergy φ a b j)).symm
  calc
    (∫ x in coordinateCube a b, ∫ y in coordinateCube a b, ‖φ.val x - φ.val y‖ ^ 2) =
        ∫ p, ‖φ.val p.1 - φ.val p.2‖ ^ 2 ∂μ.prod μ := (integral_prod _ hdiff).symm
    _ ≤ (3 * (b - a)) *
        (∑ j : Fin 3, (b - a) ^ 4 * (∫ x in coordinateCube a b,
          ‖fderiv ℝ φ.val x (axis j)‖ ^ 2)) := hb
    _ = _ := by
      rw [← Finset.mul_sum, hgrad]
      ring

end StrongCoupling.Analysis.Compactness
