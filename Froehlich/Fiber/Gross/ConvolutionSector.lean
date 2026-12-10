module

public import Froehlich.Fiber.Gross.Graph
public import MathPhys.QFT.Fock.Convolution

/-!
# The Frank–Schlein estimate in one fiber sector

After multiplication by `(H₀(P)+1)⁻¹`, the creation or annihilation norm
is at most one half of the square root of the convolution bound. The
elementary inequality `4 n s ≤ (n+s)²` supplies the constant, uniformly
in particle number and total momentum. The scalar vacuum is included.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter

namespace Froehlich.Fiber.Gross

theorem graphReciprocal_split (P : Fock.Momentum) (n : ℕ) (p : Fock.Momentum) (k : Fock.Configuration n) :
    graphReciprocal P (n + 1) ((Fock.splitCoordinates n 0).symm (p, k)) =
      (((((n + 1 : ℝ) + (1 + ‖(P - Fock.sectorMomentum n k) - p‖ ^ 2))⁻¹) : ℝ) : ℂ) := by
  unfold graphReciprocal freeSymbol
  rw [Fock.sectorMomentum_succ, Fock.splitCoordinates_zero_symm_first,
    Fock.splitCoordinates_zero_symm_tail]
  have he : (P - Fock.sectorMomentum n k) - p = P - (Fock.sectorMomentum n k + p) := by abel
  rw [he, norm_sub_rev P]
  push_cast
  congr 1
  ring

theorem graphReciprocal_convolution_bound (P : Fock.Momentum) (n : ℕ)
    (p : Fock.Momentum) (k : Fock.Configuration n) :
    (n + 1 : ℝ) * ‖graphReciprocal P (n + 1) ((Fock.splitCoordinates n 0).symm (p, k))‖ ^ 2 ≤
      (1 / 4 : ℝ) / (1 + ‖(P - Fock.sectorMomentum n k) - p‖ ^ 2) := by
  rw [graphReciprocal_split, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  let s := 1 + ‖(P - Fock.sectorMomentum n k) - p‖ ^ 2
  have hs : 0 < s := by dsimp [s]; positivity
  have hn : (0 : ℝ) < n + 1 := by positivity
  change (n + 1 : ℝ) * ((n + 1 : ℝ) + s)⁻¹ ^ 2 ≤ (1 / 4 : ℝ) / s
  rw [inv_pow, ← div_eq_mul_inv]
  apply (div_le_div_iff₀ (sq_pos_of_pos (add_pos hn hs)) hs).mpr
  nlinarith [sq_nonneg ((n + 1 : ℝ) - s)]

theorem graph_convolution_integrable (P : Fock.Momentum) (n : ℕ) (k : Fock.Configuration n)
    (f : Fock.OneParticleSpace) :
    Integrable (fun p : Fock.Momentum =>
      ‖graphReciprocal P (n + 1) ((Fock.splitCoordinates n 0).symm (p, k))‖ ^ 2 * ‖f p‖ ^ 2) := by
  apply ((Lp.memLp f).integrable_norm_pow (p := 2) (by norm_num)).mono'
  · apply Measurable.aestronglyMeasurable
    exact (((graphReciprocal_measurable P (n + 1)).comp
      ((Fock.splitCoordinates n 0).symm.measurable.comp
        (measurable_id.prodMk measurable_const))).norm.pow_const 2).mul
      ((Lp.stronglyMeasurable f).measurable.norm.pow_const 2)
  · exact Eventually.of_forall (fun p => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
      apply mul_le_of_le_one_left (sq_nonneg _)
      exact (sq_le_one_iff₀ (norm_nonneg _)).mpr (graphReciprocal_bound P (n + 1) _))

/-- The annihilation sector after the free resolvent has the sharp uniform convolution bound. -/
theorem annihilationSector_graph_norm_le (P : Fock.Momentum) (f : Fock.OneParticleSpace)
    {C : ℝ} (hC : 0 ≤ C) (hconv : ∀ q, Fock.convolutionIntegral f q ≤ C) (n : ℕ) :
    ‖(Fock.annihilationSector f n).comp (sectorGraphEmbedding P (n + 1))‖ ≤
      (1 / 2 : ℝ) * Real.sqrt C := by
  have h := Fock.weighted_annihilation_norm_le n (graphReciprocal P (n + 1))
    (graphReciprocal_measurable P (n + 1)) (graphReciprocal_permutation P (n + 1))
    (graphReciprocal_bound P (n + 1)) (fun k => by simp [graphReciprocal])
    (show 0 ≤ C / 4 by positivity) f (fun k => ?_)
  · change ‖(Fock.annihilationSector f n).comp (sectorGraphEmbedding P (n + 1))‖ ≤ Real.sqrt (C / 4) at h
    convert h using 1
    rw [Real.sqrt_div hC]
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  · calc
      (n + 1 : ℝ) * (∫ p : Fock.Momentum,
          ‖graphReciprocal P (n + 1) ((Fock.splitCoordinates n 0).symm (p, k))‖ ^ 2 * ‖f p‖ ^ 2) =
          ∫ p : Fock.Momentum, (n + 1 : ℝ) *
            (‖graphReciprocal P (n + 1) ((Fock.splitCoordinates n 0).symm (p, k))‖ ^ 2 * ‖f p‖ ^ 2) :=
        (integral_const_mul _ _).symm
      _ ≤ ∫ p : Fock.Momentum, (1 / 4 : ℝ) *
          (‖f p‖ ^ 2 / (1 + ‖(P - Fock.sectorMomentum n k) - p‖ ^ 2)) :=
        integral_mono ((graph_convolution_integrable P n k f).const_mul _)
          ((Fock.convolution_integrable f _).const_mul _)
          (fun p => by
            have hp := mul_le_mul_of_nonneg_right (graphReciprocal_convolution_bound P n p k)
              (sq_nonneg ‖f p‖)
            convert hp using 1 <;> ring)
      _ = (1 / 4 : ℝ) * Fock.convolutionIntegral f (P - Fock.sectorMomentum n k) :=
        integral_const_mul _ _
      _ ≤ C / 4 := by nlinarith [hconv (P - Fock.sectorMomentum n k)]

end Froehlich.Fiber.Gross
