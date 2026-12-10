module

public import MathPhys.Analysis.Measure.Multiplier
public import StrongCoupling.Analysis.Riesz
public import StrongCoupling.Analysis.Sobolev
public import StrongCoupling.Analysis.Sobolev.Derivatives
public import StrongCoupling.Analysis.Sobolev.LineEstimate
public import StrongCoupling.Analysis.Sobolev.Modulus
public import StrongCoupling.Analysis.Sobolev.ProductRule
public import StrongCoupling.Analysis.Sobolev.Test
public import StrongCoupling.Analysis.Sobolev.WeakGraph
public import StrongCoupling.Analysis.Sobolev.YukawaConvolution
public import StrongCoupling.Analysis.Sobolev.YukawaKernel
public import StrongCoupling.Classical.Decay.Comparison
public import StrongCoupling.Classical.Decay.Convolution
public import StrongCoupling.Analysis.Sobolev.DirectionalProductRule
public import StrongCoupling.Classical.Functional.Basic
public import StrongCoupling.Classical.Functional.Polarization
public import StrongCoupling.Classical.Functional.Virial
public import StrongCoupling.Classical.Reflection.EulerEquation
public import StrongCoupling.Classical.Reflection.StrictPositivity
public import StrongCoupling.Classical.Regularity.Complex

/-!
# Exponential decay at every derivative order
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2
open StrongCoupling.Analysis.Sobolev StrongCoupling.Analysis.Riesz

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open MeasureTheory Filter
open scoped ContDiff
namespace StrongCoupling.Pekar

/-- Replace the L² source representative only inside the ordinary
Yukawa integral, by the same smooth electron and its original potential. -/
lemma minimizerRepresentative_eq_smoothSource_convolution
    (u : WeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy u = massEnergy 1) :
    minimizerRepresentative u =
      yukawaConvolution (-3 * massEnergy 1)
        (fun x => eulerPotential u x * minimizerRepresentative u x) := by
  funext x
  change yukawaConvolution (-3 * massEnergy 1) (potentialTimesElectron u) x = _
  unfold yukawaConvolution
  apply integral_congr_ae
  filter_upwards [potentialMul_ae u (u.val (MultiIndex.zero 1)),
    minimizerRepresentative_ae u hmass henergy] with y hy hu
  change potentialTimesElectron u y = eulerPotential u y *
    u.val (MultiIndex.zero 1) y at hy
  rw [hy, hu]

private lemma exists_potential_uniform_bound (u : WeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy u = massEnergy 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖eulerPotential u x‖ ≤ B := by
  obtain ⟨C, hC, hc⟩ := exists_complex_minimizer_potential_derivative_bounds
    u hmass henergy 2 (by norm_num)
  refine ⟨C (MultiIndex.zero 2), hC _, ?_⟩
  intro x
  exact hc (MultiIndex.zero 2) x

/-- The smooth Pekar source inherits the electron decay rate. Differentiating
the Yukawa convolution gives the first derivative. -/
theorem minimizerRepresentative_first_yukawa_of_exponential
    (u : WeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy u = massEnergy 1)
    {a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C)
    (hdec : ∀ x, ‖minimizerRepresentative u x‖ ≤ C * Real.exp (-a * ‖x‖))
    (j : Fin 3) (x : ℝ³) :
    fderiv ℝ (minimizerRepresentative u) x (axis j) =
      yukawaDirectionalConvolution (-3 * massEnergy 1) j
        (fun y => eulerPotential u y * minimizerRepresentative u y) x := by
  obtain ⟨B, hB, hb⟩ := exists_potential_uniform_bound u hmass henergy
  let F := fun y => eulerPotential u y * minimizerRepresentative u y
  have hF : ContDiff ℝ ∞ F :=
    (minimizer_potential_contDiff_infty u hmass henergy).mul
      (complex_minimizer_smooth u hmass henergy).1
  have hFdec (y : ℝ³) : ‖F y‖ ≤
      (B * C) * Real.exp (-a * ‖y‖) := by
    change ‖eulerPotential u y * minimizerRepresentative u y‖ ≤ _
    rw [norm_mul]
    exact (mul_le_mul (hb y) (hdec y) (norm_nonneg _) hB).trans_eq (by ring)
  exact fderiv_yukawaConvolution_of_differentiable_representative
    neg_three_mul_massEnergy_pos ha (mul_nonneg hB hC) F hF hFdec
    (minimizerRepresentative u)
    ((complex_minimizer_smooth u hmass henergy).1.differentiable (by simp))
    (minimizerRepresentative_eq_smoothSource_convolution u hmass henergy) j x

/-- Every first coordinate derivative inherits the base exponent. This is
only the derivative step; the base estimate must be proved independently. -/
theorem exists_first_derivative_exponential_bound (u : WeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy u = massEnergy 1)
    {a C : ℝ} (ha : 0 < a) (haμ : a < Real.sqrt (-3 * massEnergy 1))
    (hC : 0 ≤ C)
    (hdec : ∀ x, ‖minimizerRepresentative u x‖ ≤ C * Real.exp (-a * ‖x‖)) :
    ∃ D : Fin 3 → ℝ, (∀ j, 0 ≤ D j) ∧ ∀ (j : Fin 3) (x : ℝ³),
      ‖fderiv ℝ (minimizerRepresentative u) x (axis j)‖ ≤
        D j * Real.exp (-a * ‖x‖) := by
  obtain ⟨B, hB, hb⟩ := exists_potential_uniform_bound u hmass henergy
  let F := fun y => eulerPotential u y * minimizerRepresentative u y
  have hF : ContDiff ℝ ∞ F :=
    (minimizer_potential_contDiff_infty u hmass henergy).mul
      (complex_minimizer_smooth u hmass henergy).1
  have hFdec (y : ℝ³) : ‖F y‖ ≤
      (B * C) * Real.exp (-a * ‖y‖) := by
    change ‖eulerPotential u y * minimizerRepresentative u y‖ ≤ _
    rw [norm_mul]
    exact (mul_le_mul (hb y) (hdec y) (norm_nonneg _) hB).trans_eq (by ring)
  refine ⟨fun j => (B * C) * ∫ y : ℝ³,
      Real.exp (a * ‖y‖) * ‖fderiv ℝ (yukawaKernel (-3 * massEnergy 1)) y (axis j)‖,
    fun j => mul_nonneg (mul_nonneg hB hC) (integral_nonneg (fun _ => by positivity)), ?_⟩
  intro j x
  rw [minimizerRepresentative_first_yukawa_of_exponential u hmass henergy ha hC hdec]
  exact (yukawaDirectionalConvolution_exponential_bound neg_three_mul_massEnergy_pos ha haμ
    (mul_nonneg hB hC) F hF.continuous hFdec j x).2

end StrongCoupling.Pekar

end

section

open Set
open scoped ContDiff
namespace StrongCoupling.Pekar

lemma exists_potential_word_bound (u : WeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy u = massEnergy 1) (w : List (Fin 3)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖coordinateWordDerivative w (eulerPotential u) x‖ ≤ B := by
  let m := w.length + 2
  let β : MultiIndex m := ⟨fun j => w.count j, by
    rw [Fin.sum_univ_three]
    have hc := coordinateWord_count_sum w
    dsimp [m]
    omega⟩
  obtain ⟨C, hC, hc⟩ := exists_complex_minimizer_potential_derivative_bounds
    u hmass henergy m (by dsimp [m]; omega)
  have he : coordinateWordDerivative w (eulerPotential u) =
      coefficientDerivative β (eulerPotential u) := by
    rw [coordinateWordDerivative_eq_block (minimizer_potential_contDiff_infty u hmass henergy) w]
    rfl
  refine ⟨C β, hC β, ?_⟩
  intro x
  rw [he]
  exact hc β x

lemma exists_representative_word_bound (u : WeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy u = massEnergy 1) (w : List (Fin 3)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x,
      ‖coordinateWordDerivative w (minimizerRepresentative u) x‖ ≤ B := by
  have hb := ((complex_minimizer_smooth u hmass henergy).2.1 w).2.2
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hb
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro x
  exact (hC _ ⟨x, rfl⟩).trans (le_max_left _ _)

/-- Every derivative used in the source-convolution commutation has a
proved global bound, obtained from the finite Leibniz formula. -/
theorem exists_smoothSource_word_bound (u : WeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy u = massEnergy 1) (w : List (Fin 3)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x,
      ‖coordinateWordDerivative w (fun y =>
        eulerPotential u y * minimizerRepresentative u y) x‖ ≤ B := by
  have hgb : ∀ z : List (Fin 3), z.length ≤ w.length → ∃ B : ℝ, 0 ≤ B ∧
      ∀ x, ‖coordinateWordDerivative z (minimizerRepresentative u) x‖ ≤
        B * Real.exp (-(0 : ℝ) * ‖x‖) := by
    intro z _
    obtain ⟨B, hB, hb⟩ := exists_representative_word_bound u hmass henergy z
    exact ⟨B, hB, fun x => by simpa only [neg_zero, zero_mul, Real.exp_zero, mul_one] using hb x⟩
  obtain ⟨B, hB, hb⟩ := exists_coordinateWord_product_exponential_bound
    (eulerPotential u) (minimizerRepresentative u)
    (minimizer_potential_contDiff_infty u hmass henergy)
    (complex_minimizer_smooth u hmass henergy).1
    (exists_potential_word_bound u hmass henergy) 0 w.length hgb w le_rfl
  exact ⟨B, hB, fun x => by simpa only [neg_zero, zero_mul, Real.exp_zero, mul_one] using hb x⟩

end StrongCoupling.Pekar

end

section

open scoped ContDiff
namespace StrongCoupling.Pekar

/-- A genuine all-order convolution identity, obtained by dominated source
differentiation and uniqueness of ordinary line derivatives. -/
theorem minimizerRepresentative_word_yukawa_of_exponential
    (u : WeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy u = massEnergy 1)
    {a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C)
    (hdec : ∀ x, ‖minimizerRepresentative u x‖ ≤ C * Real.exp (-a * ‖x‖))
    (w : List (Fin 3)) (j : Fin 3) :
    coordinateWordDerivative (w ++ [j]) (minimizerRepresentative u) =
      (fun x => yukawaDirectionalConvolution (-3 * massEnergy 1) j
        (coordinateWordDerivative w (fun y =>
          eulerPotential u y * minimizerRepresentative u y)) x) := by
  let U := minimizerRepresentative u
  let F := fun y => eulerPotential u y * U y
  have hU : ContDiff ℝ ∞ U := (complex_minimizer_smooth u hmass henergy).1
  have hF : ContDiff ℝ ∞ F :=
    (minimizer_potential_contDiff_infty u hmass henergy).mul hU
  induction w with
  | nil =>
    funext x
    exact minimizerRepresentative_first_yukawa_of_exponential u hmass henergy ha hC hdec j x
  | cons l w ih =>
    let g := coordinateWordDerivative (w ++ [j]) U
    let Fw := coordinateWordDerivative w F
    have hg : ContDiff ℝ ∞ g :=
      hU.orderedDirectionalDerivative_contDiff_infty ((w ++ [j]).map axis)
    have hFw : ContDiff ℝ ∞ Fw :=
      hF.orderedDirectionalDerivative_contDiff_infty (w.map axis)
    have hgeq : g = (fun x => yukawaDirectionalConvolution (-3 * massEnergy 1) j Fw x) := ih
    obtain ⟨A, _, hAb⟩ := exists_smoothSource_word_bound u hmass henergy w
    obtain ⟨B, _, hBb⟩ := exists_smoothSource_word_bound u hmass henergy (l :: w)
    have hAb' : ∀ y, ‖Fw y‖ ≤ A := hAb
    have hBb' : ∀ y, ‖fderiv ℝ Fw y (axis l)‖ ≤ B := hBb
    funext x
    change fderiv ℝ g x (axis l) =
      yukawaDirectionalConvolution (-3 * massEnergy 1) j
        (coordinateWordDerivative (l :: w) F) x
    have h1 := (hg.differentiable (by simp)).hasDerivAt_along_affine_line x (axis l) (0 : ℝ)
    have h2 := yukawaDirectionalConvolution_hasDerivAt_source neg_three_mul_massEnergy_pos
      Fw (hFw.of_le (by simp)) A B hAb' j l hBb' x (0 : ℝ)
    have hcons : coordinateWordDerivative (l :: w) F =
        (fun y => fderiv ℝ Fw y (axis l)) := rfl
    have h2' : HasDerivAt (fun q : ℝ => g (x + q • axis l))
        (yukawaDirectionalConvolution (-3 * massEnergy 1) j
          (coordinateWordDerivative (l :: w) F) x) 0 := by
      simpa only [hgeq, hcons, zero_smul, add_zero] using h2
    simpa only [zero_smul, add_zero] using h1.unique h2'

end StrongCoupling.Pekar

end

section

open MeasureTheory
open scoped ContDiff
namespace StrongCoupling.Pekar

/-- Finite Leibniz and the differentiated Yukawa representation give
all derivative orders at the base exponent. This is the derivative induction;
the base electron bound remains an explicit intermediate hypothesis. -/
theorem all_derivative_exponential_bound_of_base
    (u : WeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy u = massEnergy 1)
    {a C : ℝ} (ha : 0 < a) (haμ : a < Real.sqrt (-3 * massEnergy 1))
    (hC : 0 ≤ C)
    (hdec : ∀ x, ‖minimizerRepresentative u x‖ ≤ C * Real.exp (-a * ‖x‖)) :
    ∀ w : List (Fin 3), ∃ B : ℝ, 0 ≤ B ∧ ∀ x,
      ‖coordinateWordDerivative w (minimizerRepresentative u) x‖ ≤
        B * Real.exp (-a * ‖x‖) := by
  let U := minimizerRepresentative u
  let F := fun y => eulerPotential u y * U y
  have hU : ContDiff ℝ ∞ U := (complex_minimizer_smooth u hmass henergy).1
  have hF : ContDiff ℝ ∞ F :=
    (minimizer_potential_contDiff_infty u hmass henergy).mul hU
  have hall : ∀ n : ℕ, ∀ w : List (Fin 3), w.length ≤ n →
      ∃ B : ℝ, 0 ≤ B ∧ ∀ x,
        ‖coordinateWordDerivative w U x‖ ≤ B * Real.exp (-a * ‖x‖) := by
    intro n
    induction n with
    | zero =>
      intro w hw
      have he : w = [] := by
        cases w with
        | nil => rfl
        | cons j w => simp at hw
      subst w
      exact ⟨C, hC, hdec⟩
    | succ n ih =>
      intro w hw
      rcases List.eq_nil_or_concat' w with rfl | ⟨v, j, rfl⟩
      · exact ⟨C, hC, hdec⟩
      · have hv : v.length ≤ n := by simp only [List.length_append, List.length_singleton] at hw; omega
        obtain ⟨A, hA, hAF⟩ := exists_coordinateWord_product_exponential_bound
          (eulerPotential u) U
          (minimizer_potential_contDiff_infty u hmass henergy) hU
          (exists_potential_word_bound u hmass henergy) a n ih v hv
        have hFw : ContDiff ℝ ∞ (coordinateWordDerivative v F) :=
          hF.orderedDirectionalDerivative_contDiff_infty (v.map axis)
        refine ⟨A * ∫ y : ℝ³, Real.exp (a * ‖y‖) *
            ‖fderiv ℝ (yukawaKernel (-3 * massEnergy 1)) y (axis j)‖,
          mul_nonneg hA (integral_nonneg (fun _ => by positivity)), ?_⟩
        intro x
        have hword := minimizerRepresentative_word_yukawa_of_exponential
          u hmass henergy ha hC hdec v j
        change coordinateWordDerivative (v ++ [j]) U =
          (fun x => yukawaDirectionalConvolution (-3 * massEnergy 1) j
            (coordinateWordDerivative v F) x) at hword
        rw [hword]
        exact (yukawaDirectionalConvolution_exponential_bound neg_three_mul_massEnergy_pos ha haμ hA
          (coordinateWordDerivative v F) hFw.continuous hAF j x).2
  intro w
  exact hall w.length w le_rfl

end StrongCoupling.Pekar

end

section

open MeasureTheory
namespace StrongCoupling.Pekar

/-- Every coordinate-word derivative has the same arbitrary exponent below
the true Yukawa mass, and every polynomial square moment is finite. -/
theorem real_minimizer_exponential_decay (f : RealWeakSpace 1)
    (hmass : ‖f.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy (RealWeakSpace.toComplex f) =
      massEnergy 1)
    (hpos : ∀ᵐ x ∂volume, 0 ≤ (f.val (MultiIndex.zero 1) x).re)
    {a : ℝ} (ha : 0 < a)
    (haμ : a < Real.sqrt (-3 * massEnergy 1)) :
    (∀ w : List (Fin 3), ∃ B : ℝ, 0 ≤ B ∧
      ∀ x : ℝ³,
        ‖coordinateWordDerivative w
            (minimizerRepresentative (RealWeakSpace.toComplex f)) x‖ ≤
          B * Real.exp (-a * ‖x‖)) ∧
    ∀ n : ℕ, Integrable (fun x : ℝ³ =>
      ‖x‖ ^ n *
        ‖minimizerRepresentative (RealWeakSpace.toComplex f) x‖ ^ 2)
      volume := by
  obtain ⟨A, hA, hbase⟩ :=
    real_minimizer_exponential_bound f hmass henergy hpos ha haμ
  exact ⟨all_derivative_exponential_bound_of_base
    (RealWeakSpace.toComplex f) hmass henergy ha haμ hA.le hbase,
    integrable_real_minimizer_polynomial_moment f hmass henergy hpos⟩

end StrongCoupling.Pekar

end
