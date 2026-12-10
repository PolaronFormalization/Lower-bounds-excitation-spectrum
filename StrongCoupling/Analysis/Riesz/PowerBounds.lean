module

public import MathPhys.Analysis.Measure.RadialTail
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Radial power bounds in three dimensions

Radial integration reduces both estimates to the primitive of r^(2−a).
The constants are the area of the unit sphere divided by |3−a|.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Metric MeasureTheory

namespace StrongCoupling.Analysis.Riesz

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

private lemma power_indicator (a : ℝ) (s : Set ℝ) :
    (fun r : ℝ => r ^ 2 * s.indicator (fun t : ℝ => t ^ (-a)) r)
      =ᵐ[volume.restrict (Ioi 0)] s.indicator (fun r : ℝ => r ^ (2 - a)) := by
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with r hr
  by_cases h : r ∈ s
  · rw [indicator_of_mem h, indicator_of_mem h, sub_eq_add_neg,
      Real.rpow_add (show 0 < r from hr), Real.rpow_two]
  · rw [indicator_of_notMem h, indicator_of_notMem h, mul_zero]

private lemma radial_power_integral (a : ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    (∫ x : ℝ³ in {x | ‖x‖ ∈ s}, ‖x‖ ^ (-a)) =
      3 * (volume : Measure ℝ³).real (ball 0 1) * ∫ r in s ∩ Ioi 0, r ^ (2 - a) := by
  have h : {x : ℝ³ | ‖x‖ ∈ s}.indicator (fun x => ‖x‖ ^ (-a)) =
      (fun x : ℝ³ => s.indicator (fun r : ℝ => r ^ (-a)) ‖x‖) := by
    funext x
    simp [Set.indicator]
  rw [← integral_indicator (show MeasurableSet {x : ℝ³ | ‖x‖ ∈ s} from hs.preimage measurable_norm), h, integral_fun_norm_addHaar volume]
  have hd : Module.finrank ℝ ℝ³ = 3 := by simp
  simp only [hd, Nat.reduceSub, Nat.cast_ofNat, nsmul_eq_mul, smul_eq_mul]
  rw [integral_congr_ae (power_indicator a s), integral_indicator hs, Measure.restrict_restrict hs, mul_assoc]

/-- Inside the ball, the radial power is integrable for exponents below three. -/
theorem interior_power_integrable_bound (a : ℝ) (_ha0 : 0 < a) (ha3 : a < 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R →
      IntegrableOn (fun k : ℝ³ => ‖k‖ ^ (-a)) (ball 0 R) volume ∧
        (∫ k : ℝ³ in ball 0 R, ‖k‖ ^ (-a)) ≤ C * R ^ (3 - a) := by
  refine ⟨3 * (volume : Measure ℝ³).real (ball 0 1) / (3 - a), by positivity, ?_⟩
  intro R hR
  refine ⟨(MathPhys.integrableOn_closedBall_norm_rpow ?_ R).mono_set ball_subset_closedBall, ?_⟩
  · norm_num
    linarith
  have hball : ball (0 : ℝ³) R = {x | ‖x‖ ∈ Iio R} := by ext; simp
  have hi : Iio R ∩ Ioi (0 : ℝ) = Ioo 0 R := by ext; simp [and_comm]
  rw [hball, radial_power_integral a measurableSet_Iio, hi, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hR.le, integral_rpow (Or.inl (by linarith : -1 < 2 - a)),
    show 2 - a + 1 = 3 - a by ring, Real.zero_rpow (by linarith : 3 - a ≠ 0)]
  exact le_of_eq (by ring)

/-- Outside the ball, the tail is integrable for exponents above three. -/
theorem exterior_power_integrable_bound (a : ℝ) (ha : 3 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R →
      IntegrableOn (fun k : ℝ³ => ‖k‖ ^ (-a)) {k | R < ‖k‖} volume ∧
        (∫ k : ℝ³ in {k | R < ‖k‖}, ‖k‖ ^ (-a)) ≤ C * R ^ (3 - a) := by
  refine ⟨3 * (volume : Measure ℝ³).real (ball 0 1) / (a - 3), by positivity, ?_⟩
  intro R hR
  have hp : 2 - a < -1 := by linarith
  have hs : MeasurableSet (Ioi R) := measurableSet_Ioi
  have h : {x : ℝ³ | R < ‖x‖}.indicator (fun x => ‖x‖ ^ (-a)) =
      (fun x : ℝ³ => (Ioi R).indicator (fun r : ℝ => r ^ (-a)) ‖x‖) := by
    funext x
    simp [Set.indicator]
  constructor
  · rw [← integrable_indicator_iff (show MeasurableSet {x : ℝ³ | R < ‖x‖} from hs.preimage measurable_norm), h, integrable_fun_norm_addHaar volume]
    have hd : Module.finrank ℝ ℝ³ = 3 := by simp
    simp only [hd, Nat.reduceSub, smul_eq_mul]
    have hi := (integrable_indicator_iff hs).mpr (integrableOn_Ioi_rpow_of_lt hp hR)
    exact (hi.mono_measure Measure.restrict_le_self).congr (power_indicator a (Ioi R)).symm
  · change (∫ k : ℝ³ in {k | ‖k‖ ∈ Ioi R}, ‖k‖ ^ (-a)) ≤ _
    rw [radial_power_integral a hs, inter_eq_left.mpr (Ioi_subset_Ioi hR.le),
      integral_Ioi_rpow_of_lt hp hR, show 2 - a + 1 = 3 - a by ring,
      show 3 - a = -(a - 3) by ring, neg_div_neg_eq]
    exact le_of_eq (by ring)

end StrongCoupling.Analysis.Riesz
