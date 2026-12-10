module

public import StrongCoupling.Analysis.Compactness.Difference
public import StrongCoupling.Analysis.Compactness.Variance
public import StrongCoupling.Analysis.Sobolev.Core
public import StrongCoupling.Analysis.Sobolev.Embedding
public import StrongCoupling.Analysis.Sobolev.FiniteMeasure
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-!
# Poincaré inequality on a cube

Dividing the integrated path estimate by twice the cube volume gives the factor
(3/2)h². Approximation by compact smooth tests extends the inequality to H¹.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

open StrongCoupling.Analysis.Sobolev

open MeasureTheory Set

namespace StrongCoupling.Analysis.Compactness

/-- Poincaré inequality for smooth compactly supported functions. -/
theorem poincare_cube_of_test (φ : Test)
    (a b : ℝ) (hab : a < b) :
    (∫ x in coordinateCube a b,
      ‖φ.val x - ((volume : Measure ℝ³).real (coordinateCube a b))⁻¹ •
        (∫ y in coordinateCube a b, φ.val y)‖ ^ 2) ≤
      (3 / 2 : ℝ) * (b - a) ^ 2 * (∫ x in coordinateCube a b,
        ∑ j : Fin 3, ‖fderiv ℝ φ.val x (axis j)‖ ^ 2) := by
  let : IsFiniteMeasure ((volume : Measure ℝ³).restrict (coordinateCube a b)) :=
    isFiniteMeasure_coordinateCube a b hab.le
  have hφ : MemLp (φ.val : ℝ³ → ℂ) 2
      ((volume : Measure ℝ³).restrict (coordinateCube a b)) :=
    (φ.val.memLp 2 volume).mono_measure Measure.restrict_le_self
  have hmass : 0 < (volume : Measure ℝ³).real (coordinateCube a b) := by
    rw [real_volume_coordinateCube a b hab.le]
    exact pow_pos (sub_pos.mpr hab) 3
  rw [setIntegral_norm_sub_average_sq_eq_doubleIntegral
    (volume : Measure ℝ³) (coordinateCube a b) hmass hφ]
  calc
    _ ≤ (2 * (volume : Measure ℝ³).real (coordinateCube a b))⁻¹ *
        (3 * (b - a) ^ 5 * (∫ x in coordinateCube a b,
          ∑ j : Fin 3, ‖fderiv ℝ φ.val x (axis j)‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left (doubleIntegral_norm_sub_sq_le φ a b hab.le)
        (inv_nonneg.mpr (mul_nonneg (by norm_num) hmass.le))
    _ = _ := by
      rw [real_volume_coordinateCube a b hab.le]
      field_simp [(sub_pos.mpr hab).ne']

end StrongCoupling.Analysis.Compactness

open MeasureTheory Set Filter
open scoped InnerProductSpace Topology
namespace StrongCoupling.Analysis.Compactness

private lemma restricted_norm_sq_eq_integral {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (v : Lp ℂ 2 μ) {u : α → ℂ} (hu : v =ᵐ[μ] u) :
    ‖v‖ ^ 2 = ∫ x, ‖u x‖ ^ 2 ∂μ := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def,
    ← integral_re (L2.integrable_inner v v)]
  apply integral_congr_ae
  filter_upwards [hu] with x hx
  rw [hx]
  exact (norm_sq_eq_re_inner (𝕜 := ℂ) (u x)).symm

/-- Poincaré inequality for the zeroth coordinate of the H¹ graph. -/
theorem poincare_cube (g : WeakSpace 1)
    (a b : ℝ) (hab : a < b) :
    (∫ x in coordinateCube a b,
      ‖g.val (MultiIndex.zero 1) x -
        ((volume : Measure ℝ³).real (coordinateCube a b))⁻¹ •
          (∫ y in coordinateCube a b, g.val (MultiIndex.zero 1) y)‖ ^ 2) ≤
      (3 / 2 : ℝ) * (b - a) ^ 2 * (∫ x in coordinateCube a b,
        ∑ j : Fin 3, ‖g.val (firstIndex j) x‖ ^ 2) := by
  classical
  let C := coordinateCube a b
  let μ : Measure ℝ³ := volume.restrict C
  let : IsFiniteMeasure μ := isFiniteMeasure_coordinateCube a b hab.le
  let R := LpToLpRestrictCLM ℝ³ ℂ ℂ volume 2 C
  let A := Lp.setIntegralOfFiniteMeasure (volume : Measure ℝ³) 2
    (by norm_num) C
  let Z : L²₃ →L[ℂ] Lp ℂ 2 μ :=
    R - (Lp.constL 2 μ ℂ).comp
      (((volume : Measure ℝ³).real C)⁻¹ • A)
  have hZ (v : L²₃) :
      Z v =ᵐ[μ] fun x => v x -
        ((volume : Measure ℝ³).real C)⁻¹ • (∫ y in C, v y) := by
    have hr := LpToLpRestrictCLM_coeFn ℂ C v
    have hc := Lp.coeFn_const 2 μ
      (((volume : Measure ℝ³).real C)⁻¹ • A v)
    have hs := Lp.coeFn_sub (R v) (Lp.const 2 μ
      (((volume : Measure ℝ³).real C)⁻¹ • A v))
    filter_upwards [hr, hc, hs] with x hr hc hs
    change (R v - Lp.const 2 μ
      (((volume : Measure ℝ³).real C)⁻¹ • A v)) x = _
    rw [hs]
    change (R v) x - (Lp.const 2 μ
      (((volume : Measure ℝ³).real C)⁻¹ • A v)) x = _
    change (R v) x = v x at hr
    change (Lp.const 2 μ
      (((volume : Measure ℝ³).real C)⁻¹ • A v)) x =
        ((volume : Measure ℝ³).real C)⁻¹ • A v at hc
    rw [hr, hc, Lp.setIntegralOfFiniteMeasure_apply]
  let Q (v : WeakSpace 1) : ℝ :=
    ‖Z (v.val (MultiIndex.zero 1))‖ ^ 2
  let G (v : WeakSpace 1) : ℝ :=
    ∑ j : Fin 3, ‖R (v.val (firstIndex j))‖ ^ 2
  have hQ : Continuous Q :=
    ((Z.continuous.comp (coordinate 1 (MultiIndex.zero 1)).continuous).norm.pow 2)
  have hG : Continuous G := continuous_finsetSum _ (fun j _ =>
    ((R.continuous.comp (coordinate 1 (firstIndex j)).continuous).norm.pow 2))
  have hQeq (v : WeakSpace 1) : Q v =
      ∫ x in C, ‖v.val (MultiIndex.zero 1) x -
        ((volume : Measure ℝ³).real C)⁻¹ •
          (∫ y in C, v.val (MultiIndex.zero 1) y)‖ ^ 2 :=
    restricted_norm_sq_eq_integral _ (hZ _)
  have hGeq (v : WeakSpace 1) : G v =
      ∫ x in C, ∑ j : Fin 3, ‖v.val (firstIndex j) x‖ ^ 2 := by
    have hi (j : Fin 3) : Integrable (fun x => ‖v.val (firstIndex j) x‖ ^ 2) μ := by
      have hm : MemLp (v.val (firstIndex j)) 2 μ :=
        (Lp.memLp _).mono_measure Measure.restrict_le_self
      exact (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
    rw [integral_finsetSum Finset.univ (fun j _ => hi j)]
    apply Finset.sum_congr rfl
    intro j _
    exact restricted_norm_sq_eq_integral _ (LpToLpRestrictCLM_coeFn ℂ C _)
  have htest (φ : Test) :
      Q (ofTest 1 φ) ≤ (3 / 2 : ℝ) * (b - a)^2 * G (ofTest 1 φ) := by
    rw [hQeq, hGeq]
    have hzero := Test.toLp_ae 2 φ
    have hfirst (j : Fin 3) := Test.toLp_ae 2
      (Test.coordinateDerivative j φ)
    simp only [ofTest_zeroth, ofTest_first_coordinate]
    have hz : ∀ᵐ x ∂μ, Test.toLp 2 φ x = φ.val x :=
      ae_restrict_of_ae hzero
    have hd : ∀ᵐ x ∂μ, ∀ j : Fin 3,
        Test.toLp 2 (Test.coordinateDerivative j φ) x =
          fderiv ℝ φ.val x (axis j) := by
      rw [ae_all_iff]
      intro j
      exact ae_restrict_of_ae (hfirst j)
    have hmean : (∫ y in C, Test.toLp 2 φ y) = ∫ y in C, φ.val y :=
      integral_congr_ae hz
    rw [hmean]
    have hl : (∫ x in C, ‖Test.toLp 2 φ x -
        ((volume : Measure ℝ³).real C)⁻¹ • (∫ y in C, φ.val y)‖^2) =
        ∫ x in C, ‖φ.val x -
          ((volume : Measure ℝ³).real C)⁻¹ • (∫ y in C, φ.val y)‖^2 := by
      apply integral_congr_ae
      filter_upwards [hz] with x hx
      rw [hx]
    have hr : (∫ x in C, ∑ j : Fin 3,
        ‖Test.toLp 2 (Test.coordinateDerivative j φ) x‖^2) =
        ∫ x in C, ∑ j : Fin 3, ‖fderiv ℝ φ.val x (axis j)‖^2 := by
      apply integral_congr_ae
      filter_upwards [hd] with x hx
      simp_rw [hx]
    rw [hl, hr]
    exact poincare_cube_of_test φ a b hab
  obtain ⟨_, _, f, _, _, _, ht⟩ := exists_test_approximation 1 g
  have hlimQ := (hQ.tendsto g).comp ht
  have hlimG : Tendsto (fun n => (3 / 2 : ℝ) * (b - a)^2 *
      G (ofTest 1 (f n))) atTop
      (𝓝 ((3 / 2 : ℝ) * (b - a)^2 * G g)) :=
    tendsto_const_nhds.mul ((hG.tendsto g).comp ht)
  have hb := le_of_tendsto_of_tendsto hlimQ hlimG
    (Eventually.of_forall (fun n => htest (f n)))
  rw [hQeq, hGeq] at hb
  exact hb

end StrongCoupling.Analysis.Compactness
