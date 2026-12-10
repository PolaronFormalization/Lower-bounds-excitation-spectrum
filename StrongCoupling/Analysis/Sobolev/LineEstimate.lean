module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import StrongCoupling.Analysis.Sobolev.Test
public import Mathlib.Analysis.Calculus.Deriv.Support
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Line integrals for a compactly supported test

A one-dimensional fundamental theorem of calculus estimate bounds each point value
by the integral of a coordinate derivative.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

open MeasureTheory Set
open scoped ContDiff
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

namespace Differentiable

omit [CompleteSpace F] in
/-- The derivative along the affine segment is the Fréchet derivative applied to
the displacement, with no unit-direction normalization. -/
theorem hasDerivAt_along_affine_line {f : E → F} (hf : Differentiable ℝ f)
    (x h : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f (x + s • h)) (fderiv ℝ f (x + t • h) h) t := by
  have hs : HasDerivAt (fun s : ℝ => x + s • h) h t := by
    simpa only [id_eq, one_smul] using (((hasDerivAt_id t).smul_const h).const_add x)
  exact (hf (x + t • h)).hasFDerivAt.comp_hasDerivAt t hs

end Differentiable

namespace ContDiff

omit [CompleteSpace F] in
/-- The segment derivative is integrable because it is continuous. -/
theorem continuous_fderiv_along_line {f : E → F} (hf : ContDiff ℝ 1 f)
    (x h : E) : Continuous (fun t : ℝ => fderiv ℝ f (x + t • h) h) :=
  ((hf.continuous_fderiv (by norm_num)).comp
    (continuous_const.add (continuous_id.smul continuous_const))).clm_apply continuous_const

/-- The exact Banach-valued segment fundamental theorem. -/
theorem integral_fderiv_along_segment {f : E → F} (hf : ContDiff ℝ 1 f) (x h : E) :
    (∫ t in (0 : ℝ)..1, fderiv ℝ f (x + t • h) h) = f (x + h) - f x := by
  have hd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => Differentiable.hasDerivAt_along_affine_line hd x h t)
    ((continuous_fderiv_along_line hf x h).intervalIntegrable 0 1)
  simpa only [one_smul, zero_smul, add_zero] using hi

theorem sub_eq_integral_fderiv_along_segment {f : E → F} (hf : ContDiff ℝ 1 f) (x h : E) :
    f (x + h) - f x = ∫ t in (0 : ℝ)..1, fderiv ℝ f (x + t • h) h :=
  (integral_fderiv_along_segment hf x h).symm

/-- A derivative operator bound on this segment gives precisely the displacement
factor in the finite calculus estimate. -/
theorem norm_sub_le_of_fderiv_bound_on_segment {f : E → F} (hf : ContDiff ℝ 1 f) (x h : E) (M : ℝ)
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, ‖fderiv ℝ f (x + t • h)‖ ≤ M) :
    ‖f (x + h) - f x‖ ≤ M * ‖h‖ := by
  rw [sub_eq_integral_fderiv_along_segment hf x h]
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := 1) (C := M * ‖h‖)
    (f := fun t : ℝ => fderiv ℝ f (x + t • h) h) (fun t ht => by
      have ht' : t ∈ Icc (0 : ℝ) 1 := by
        simpa only [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using
          (uIoc_subset_uIcc ht)
      exact ((fderiv ℝ f (x + t • h)).le_opNorm h).trans
        (mul_le_mul_of_nonneg_right (hb t ht') (norm_nonneg h)))
  simpa only [sub_zero, abs_one, mul_one] using hi

end ContDiff

open MeasureTheory Set Topology Filter
open scoped ContDiff

namespace ContDiff
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Elementary one-dimensional compact-support FTC, followed by the integral norm bound. -/
lemma norm_apply_le_integral_norm_deriv_of_compactSupport {f : ℝ → F}
    (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (x : ℝ) :
    ‖f x‖ ≤ ∫ t : ℝ, ‖deriv f t‖ := by
  have hi : Integrable (deriv f) volume :=
    (hf.continuous_deriv le_rfl).integrable_of_hasCompactSupport hc.deriv
  calc
    ‖f x‖ = ‖∫ t in Iic x, deriv f t‖ := by
      rw [HasCompactSupport.integral_Iic_deriv_eq hf hc x]
    _ ≤ ∫ t in Iic x, ‖deriv f t‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t : ℝ, ‖deriv f t‖ :=
      setIntegral_le_integral hi.norm (Eventually.of_forall (fun t => norm_nonneg _))

end ContDiff

namespace StrongCoupling.Analysis.Sobolev

/-- A coordinate affine line is a closed embedding, so restricting a compact test to it
has genuine compact support on the real line. -/
lemma compact_coordinate_line_hasCompactSupport (φ : Test)
    (j : Fin 3) (x : ℝ³) :
    HasCompactSupport (fun t : ℝ => φ.val (x + t • axis j)) := by
  have hv : axis j ≠ 0 := norm_pos_iff.mp (by rw [axis_norm]; norm_num)
  have hs : IsClosedEmbedding (fun t : ℝ => t • axis j) :=
    isClosedEmbedding_smul_left hv
  have hl : IsClosedEmbedding (fun t : ℝ => x + t • axis j) :=
    (Homeomorph.addLeft x).isClosedEmbedding.comp hs
  exact φ.property.comp_isClosedEmbedding hl

lemma compact_coordinate_line_contDiff (φ : Test)
    (j : Fin 3) (x : ℝ³) :
    ContDiff ℝ 1 (fun t : ℝ => φ.val (x + t • axis j)) :=
  (φ.val.smooth 1).comp (contDiff_const.add (contDiff_id.smul contDiff_const))

/-- The real line derivative is exactly the selected ordinary real coordinate derivative. -/
lemma compact_coordinate_line_deriv (φ : Test)
    (j : Fin 3) (x : ℝ³) (t : ℝ) :
    deriv (fun s : ℝ => φ.val (x + s • axis j)) t =
      fderiv ℝ φ.val (x + t • axis j) (axis j) :=
  (Differentiable.hasDerivAt_along_affine_line ((φ.val.smooth 1).differentiable (by norm_num))
    x (axis j) t).deriv

lemma integrable_compact_coordinate_line_derivative (φ : Test)
    (j : Fin 3) (x : ℝ³) :
    Integrable (fun t : ℝ => fderiv ℝ φ.val (x + t • axis j) (axis j)) volume := by
  have hi : Integrable (deriv (fun t : ℝ => φ.val (x + t • axis j))) volume :=
    ((compact_coordinate_line_contDiff φ j x).continuous_deriv le_rfl).integrable_of_hasCompactSupport
      (compact_coordinate_line_hasCompactSupport φ j x).deriv
  exact hi.congr (Eventually.of_forall (fun t => compact_coordinate_line_deriv φ j x t))

/-- Integrating along the coordinate line bounds the point value of a compact test. -/
theorem test_coordinate_bound (φ : Test)
    (j : Fin 3) (x : ℝ³) :
    ‖φ.val x‖ ≤ ∫ t : ℝ, ‖fderiv ℝ φ.val (x + t • axis j) (axis j)‖ := by
  have h := (compact_coordinate_line_contDiff φ j x).norm_apply_le_integral_norm_deriv_of_compactSupport (compact_coordinate_line_hasCompactSupport φ j x) 0
  simp_rw [compact_coordinate_line_deriv φ j x] at h
  simpa only [zero_smul, add_zero] using h

end StrongCoupling.Analysis.Sobolev
