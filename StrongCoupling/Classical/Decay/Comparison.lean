module

public import MathPhys.Analysis.Measure.Multiplier
public import StrongCoupling.Analysis.Riesz
public import StrongCoupling.Analysis.Riesz.Homogeneous
public import StrongCoupling.Analysis.Riesz.RadialIntegration
public import StrongCoupling.Analysis.Sobolev
public import StrongCoupling.Analysis.Sobolev.Derivatives
public import StrongCoupling.Analysis.Sobolev.Lattice
public import StrongCoupling.Analysis.Sobolev.Modulus
public import StrongCoupling.Analysis.Sobolev.Motions
public import StrongCoupling.Analysis.Sobolev.WeakGraph
public import StrongCoupling.Classical.Decay.Barrier
public import StrongCoupling.Classical.Functional.Basic
public import StrongCoupling.Classical.Functional.Polarization
public import StrongCoupling.Classical.Functional.Virial
public import StrongCoupling.Classical.Reflection.EulerEquation
public import StrongCoupling.Classical.Reflection.StrictPositivity
public import StrongCoupling.Classical.Regularity.Bootstrap

/-!
# Exponential decay of the minimizing electron
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2
open StrongCoupling.Analysis.Sobolev StrongCoupling.Analysis.Riesz

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open MeasureTheory Filter Set
open scoped InnerProductSpace
namespace StrongCoupling.Pekar

private lemma scalar_barrier_comparison {p w U μ a d : ℝ} (_ha : 0 < a)
    (hU : U ≤ μ - a ^ 2) (hd : d ≤ (μ - U) * w) :
    (U * p + d - μ * p) * max (p - w) 0 ≤
      -(a ^ 2) * (max (p - w) 0) ^ 2 := by
  by_cases hp : 0 ≤ p - w
  · rw [max_eq_left hp]
    have ht := mul_nonneg (sub_nonneg.mpr hd) hp
    have ht' := mul_nonneg (show 0 ≤ μ - U - a ^ 2 by linarith) (sq_nonneg (p - w))
    nlinarith [ht, ht']
  · rw [max_eq_right (le_of_not_ge hp)]
    simp

private lemma l2_inner_re_integral (v w : L²₃) :
    (⟪v, w⟫_ℂ).re = ∫ x, (⟪v x, w x⟫_ℂ).re := by
  rw [L2.inner_def]
  exact (integral_re (L2.integrable_inner (𝕜 := ℂ) v w)).symm

/-- The source comparison before the elementary choice of the amplitude.
There are no exterior trace, residual integrability, or weak-testing premises:
the Euler equation and the proved global barrier identity supply them. -/
theorem exponential_domination_of_inside_bound
    (f : RealWeakSpace 1)
    (hmass : ‖f.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy (RealWeakSpace.toComplex f) = massEnergy 1)
    {A a R : ℝ} (hA : 0 ≤ A) (ha : 0 < a)
    (hU : ∀ x : ℝ³, R < ‖x‖ →
      (eulerPotential (RealWeakSpace.toComplex f) x).re ≤
        -3 * massEnergy 1 - a ^ 2)
    (hinside : ∀ᵐ x ∂volume, ‖x‖ ≤ R →
      (f.val (MultiIndex.zero 1) x).re ≤ exponentialBarrier A a x) :
    ∀ᵐ x ∂volume, (f.val (MultiIndex.zero 1) x).re ≤
      exponentialBarrier A a x := by
  let u := RealWeakSpace.toComplex f
  let b := exponentialBarrierRealSobolev A ha
  let d := f - b
  let z := positivePart d
  let h := RealWeakSpace.toComplex z
  let μ : ℝ := -3 * massEnergy 1
  let Q : L²₃ := potentialTimesElectron u + barrierLaplacianClass A ha -
    (μ : ℂ) • u.val (MultiIndex.zero 1)
  have hzrep : z.val (MultiIndex.zero 1) =ᵐ[volume]
      fun x => ((max ((f.val (MultiIndex.zero 1) x).re -
        exponentialBarrier A a x) 0 : ℝ) : ℂ) := by
    filter_upwards [positivePart_zeroth_ae d,
      Lp.coeFn_sub (f.val (MultiIndex.zero 1)) (b.val (MultiIndex.zero 1)),
      exponentialBarrierSobolev_zeroth_ae A ha] with x hz hd hb
    change z.val (MultiIndex.zero 1) x = _
    change d.val (MultiIndex.zero 1) x =
      f.val (MultiIndex.zero 1) x - b.val (MultiIndex.zero 1) x at hd
    change b.val (MultiIndex.zero 1) x = barrierComplex A a x at hb
    rw [hz, hd, hb]
    rfl
  have hQrep : Q =ᵐ[volume] fun x =>
      eulerPotential u x * u.val (MultiIndex.zero 1) x +
        (barrierLaplacian (exponentialBarrier A a) x : ℂ) -
        (μ : ℂ) * u.val (MultiIndex.zero 1) x := by
    filter_upwards [Lp.coeFn_sub (potentialTimesElectron u + barrierLaplacianClass A ha)
        ((μ : ℂ) • u.val (MultiIndex.zero 1)),
      Lp.coeFn_add (potentialTimesElectron u) (barrierLaplacianClass A ha),
      Lp.coeFn_smul (μ : ℂ) (u.val (MultiIndex.zero 1)),
      potentialMul_ae u (u.val (MultiIndex.zero 1)),
      barrierLaplacianClass_ae A ha] with x hs ht hm hp hl
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hs ht hm

    change Q x = _ at hs
    change potentialTimesElectron u x =
      eulerPotential u x * u.val (MultiIndex.zero 1) x at hp
    rw [hs, ht, hm, hp, hl]
  have hpoint : ∀ᵐ x ∂volume,
      (⟪Q x, h.val (MultiIndex.zero 1) x⟫_ℂ).re ≤
        -(a ^ 2) * (⟪h.val (MultiIndex.zero 1) x,
          h.val (MultiIndex.zero 1) x⟫_ℂ).re := by
    filter_upwards [hQrep, hzrep, hinside,
      RealWeakSpace.coordinate_ae_real f (MultiIndex.zero 1)] with x hq hz hi hf
    change (⟪Q x, z.val (MultiIndex.zero 1) x⟫_ℂ).re ≤
      -(a ^ 2) * (⟪z.val (MultiIndex.zero 1) x,
        z.val (MultiIndex.zero 1) x⟫_ℂ).re
    rw [hq, hz]
    have hu : (u.val (MultiIndex.zero 1) x).im = 0 := hf
    simp only [RCLike.inner_apply', Complex.mul_re, Complex.conj_re,
      Complex.conj_im, Complex.add_re, Complex.sub_re, Complex.ofReal_re,
      Complex.ofReal_im, hu, mul_zero, sub_zero]
    change ((eulerPotential u x).re * (f.val (MultiIndex.zero 1) x).re +
      barrierLaplacian (exponentialBarrier A a) x -
      μ * (f.val (MultiIndex.zero 1) x).re) *
        max ((f.val (MultiIndex.zero 1) x).re - exponentialBarrier A a x) 0 ≤ _
    by_cases hx : (f.val (MultiIndex.zero 1) x).re ≤ exponentialBarrier A a x
    · rw [max_eq_right (sub_nonpos.mpr hx)]
      simp
    · have hext : R < ‖x‖ := lt_of_not_ge (fun hin => hx (hi hin))
      have hthreshold := hU x hext
      have hsuper := exponentialBarrier_supersolution hA ha
        (fun y => (eulerPotential u y).re) x hthreshold
      have hl : barrierLaplacian (exponentialBarrier A a) x ≤
          (μ - (eulerPotential u x).re) * exponentialBarrier A a x := by
        dsimp only [μ] at *
        linarith
      simpa only [pow_two] using scalar_barrier_comparison ha hthreshold hl
  have hpair : (⟪Q, h.val (MultiIndex.zero 1)⟫_ℂ).re ≤
      -(a ^ 2) * ‖h.val (MultiIndex.zero 1)‖ ^ 2 := by
    have hi := (L2.integrable_inner (𝕜 := ℂ) Q (h.val (MultiIndex.zero 1))).re
    have hj := (L2.integrable_inner (𝕜 := ℂ)
      (h.val (MultiIndex.zero 1)) (h.val (MultiIndex.zero 1))).re
    have hh := integral_mono_ae hi (hj.const_mul (-(a ^ 2))) hpoint
    rw [integral_const_mul] at hh
    change (∫ x, (⟪Q x, h.val (MultiIndex.zero 1) x⟫_ℂ).re) ≤
      -(a ^ 2) * ∫ x, (⟪h.val (MultiIndex.zero 1) x,
        h.val (MultiIndex.zero 1) x⟫_ℂ).re at hh
    rw [← l2_inner_re_integral, ← l2_inner_re_integral] at hh
    have hself : (⟪h.val (MultiIndex.zero 1),
        h.val (MultiIndex.zero 1)⟫_ℂ).re =
        ‖h.val (MultiIndex.zero 1)‖ ^ 2 :=
      inner_self_eq_norm_sq (𝕜 := ℂ)
        (h.val (MultiIndex.zero 1) : L²₃)
    rw [hself] at hh
    exact hh
  have heuler := weak_euler_equation_of_minimizer u hmass henergy h
  have hbarrier := exponentialBarrier_weak_laplacian A ha h
  have hgrad : gradientMap (RealWeakSpace.toComplex d) =
      gradientMap u - gradientMap (exponentialBarrierSobolev A ha) := by
    change gradientMap (u - exponentialBarrierSobolev A ha) = _
    exact map_sub gradientMap _ _
  have heq : ⟪gradientMap (RealWeakSpace.toComplex d),
      gradientMap h⟫_ℂ = ⟪Q, h.val (MultiIndex.zero 1)⟫_ℂ := by
    rw [hgrad, inner_sub_left, hbarrier]
    change _ = ⟪potentialTimesElectron u + barrierLaplacianClass A ha -
      (μ : ℂ) • u.val (MultiIndex.zero 1), h.val (MultiIndex.zero 1)⟫_ℂ
    rw [inner_sub_left, inner_add_left, inner_smul_left]
    simp only [Complex.conj_ofReal]
    dsimp only [μ]
    simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat] at heuler ⊢
    linear_combination heuler
  have hnorm : ‖gradientMap h‖ ^ 2 ≤
      -(a ^ 2) * ‖h.val (MultiIndex.zero 1)‖ ^ 2 := by
    rw [← positivePart_gradient_inner_re d]
    exact (congrArg Complex.re heq).trans_le hpair
  have hz0 : h.val (MultiIndex.zero 1) = 0 := by
    have hs : 0 < a ^ 2 := sq_pos_of_pos ha
    have hn := sq_nonneg ‖gradientMap h‖
    have hz := sq_nonneg ‖h.val (MultiIndex.zero 1)‖
    have hsq : ‖h.val (MultiIndex.zero 1)‖ ^ 2 = 0 := by
      by_contra hne
      have ht : 0 < ‖h.val (MultiIndex.zero 1)‖ ^ 2 :=
        lt_of_le_of_ne hz (Ne.symm hne)
      have hp := mul_pos hs ht
      nlinarith [hnorm, hp]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  have hzero := Lp.eq_zero_iff_ae_eq_zero.mp hz0
  filter_upwards [hzrep, hzero] with x hp hz
  change z.val (MultiIndex.zero 1) x = 0 at hz
  rw [hp] at hz
  have hm : max ((f.val (MultiIndex.zero 1) x).re -
      exponentialBarrier A a x) 0 = 0 := Complex.ofReal_eq_zero.mp hz
  exact sub_nonpos.mp ((le_max_left _ _).trans_eq hm)

end StrongCoupling.Pekar

end

section

open MeasureTheory Filter Set
open scoped Topology
namespace StrongCoupling.Pekar

theorem real_minimizer_exponential_bound (f : RealWeakSpace 1)
    (hmass : ‖f.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy (RealWeakSpace.toComplex f) = massEnergy 1)
    (hpos : ∀ᵐ x ∂volume, 0 ≤ (f.val (MultiIndex.zero 1) x).re)
    {a : ℝ} (ha : 0 < a) (halt : a < Real.sqrt (-3 * massEnergy 1)) :
    ∃ A : ℝ, 0 < A ∧ ∀ x : ℝ³,
      ‖minimizerRepresentative (RealWeakSpace.toComplex f) x‖ ≤
        A * Real.exp (-a * ‖x‖) := by
  let u := RealWeakSpace.toComplex f
  have hu : ∀ᵐ x ∂volume, (u.val (MultiIndex.zero 1) x).im = 0 :=
    RealWeakSpace.coordinate_ae_real f (MultiIndex.zero 1)
  have hreg := real_minimizer_smooth u hmass henergy hu
  have hb := (hreg.2.1 []).2.2
  change Bornology.IsBounded (range (minimizerRepresentative u)) at hb
  obtain ⟨B, hBpos, hB⟩ := hb.exists_pos_norm_le
  have ha2 : a ^ 2 < -3 * massEnergy 1 := (Real.lt_sqrt ha.le).mp halt
  obtain ⟨R, hRpos, hR⟩ := exists_coulombPotential_exterior_threshold u ha2
  let S : ℝ := Real.sqrt (1 + R ^ 2)
  let A : ℝ := (2 * B) * Real.exp (a * S)
  have hA : 0 < A := mul_pos (by positivity) (Real.exp_pos _)
  have hinterior (x : ℝ³) (hx : ‖x‖ ≤ R) :
      (minimizerRepresentative u x).re ≤ exponentialBarrier A a x := by
    have hs : barrierRadius x ≤ S := by
      apply Real.sqrt_le_sqrt
      simpa only [add_comm] using
        add_le_add_left ((sq_le_sq₀ (norm_nonneg x) hRpos.le).mpr hx) 1
    have hexp : 1 ≤ Real.exp (a * S + -a * barrierRadius x) := by
      apply Real.one_le_exp_iff.mpr
      nlinarith
    have hw : 2 * B ≤ exponentialBarrier A a x := by
      change 2 * B ≤ ((2 * B) * Real.exp (a * S)) *
        Real.exp (-a * barrierRadius x)
      rw [mul_assoc, ← Real.exp_add]
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hexp (show 0 ≤ 2 * B by positivity)
    have hψ : (minimizerRepresentative u x).re ≤ B :=
      (Complex.re_le_norm _).trans (hB _ (mem_range_self x))
    exact hψ.trans ((by linarith : B ≤ 2 * B).trans hw)
  have hrep := minimizerRepresentative_ae u hmass henergy
  have hinside : ∀ᵐ x ∂volume, ‖x‖ ≤ R →
      (f.val (MultiIndex.zero 1) x).re ≤ exponentialBarrier A a x := by
    filter_upwards [hrep] with x hx
    change f.val (MultiIndex.zero 1) x = minimizerRepresentative u x at hx
    rw [hx]
    exact hinterior x
  have hdom := exponential_domination_of_inside_bound f hmass henergy hA.le ha
    (R := R) (fun x hx => hR x hx.le) hinside
  have hmaxae : (fun x : ℝ³ =>
      max ((minimizerRepresentative u x).re - exponentialBarrier A a x) 0)
      =ᵐ[volume] (fun _ => (0 : ℝ)) := by
    filter_upwards [hrep, hdom] with x hx hd
    change f.val (MultiIndex.zero 1) x = minimizerRepresentative u x at hx
    rw [hx] at hd
    exact max_eq_right (sub_nonpos.mpr hd)
  have hmaxcont : Continuous (fun x : ℝ³ =>
      max ((minimizerRepresentative u x).re - exponentialBarrier A a x) 0) :=
    ((Complex.continuous_re.comp (continuous_minimizerRepresentative u)).sub
      (exponentialBarrier_contDiff A a).continuous).max continuous_const
  have heq := continuous_eq_of_ae_eq_volume hmaxcont continuous_const hmaxae
  have hpoint (x : ℝ³) :
      (minimizerRepresentative u x).re ≤ exponentialBarrier A a x := by
    have hz := congrFun heq x
    exact sub_nonpos.mp ((le_max_left _ _).trans_eq hz)
  refine ⟨A, hA, ?_⟩
  intro x
  have him := minimizerRepresentative_im u hmass hu hpos x
  have hpositive := minimizerRepresentative_re_pos u hmass hu hpos x
  have hreal : minimizerRepresentative u x =
      ((minimizerRepresentative u x).re : ℂ) := by
    apply Complex.ext <;> simp [him]
  calc
    ‖minimizerRepresentative u x‖ = (minimizerRepresentative u x).re := by
      conv_lhs => rw [hreal]
      rw [Complex.norm_real, Real.norm_of_nonneg hpositive.le]
    _ ≤ exponentialBarrier A a x := hpoint x
    _ ≤ A * Real.exp (-a * ‖x‖) := exponentialBarrier_le hA.le ha.le x

end StrongCoupling.Pekar

end

section

open MeasureTheory Filter Set
namespace StrongCoupling.Pekar

lemma integrable_spatial_norm_pow_mul_exp (n : ℕ) {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : ℝ³ =>
      ‖x‖ ^ n * Real.exp (-a * ‖x‖)) volume := by
  have hi : IntegrableOn (fun r : ℝ => r ^ (n + 2) * Real.exp (-a * r))
      (Ioi 0) volume := by
    simpa only [Real.rpow_natCast, Real.rpow_one, neg_mul] using
      integrableOn_rpow_mul_exp_neg_mul_rpow (s := ((n + 2 : ℕ) : ℝ))
        (p := (1 : ℝ)) (b := a) (by
          have hn : (0 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := Nat.cast_nonneg _
          linarith) (by norm_num) ha
  refine ⟨(by fun_prop), ?_⟩
  apply (hasFiniteIntegral_iff_ofReal (Eventually.of_forall
    (fun x : ℝ³ =>
      mul_nonneg (pow_nonneg (norm_nonneg x) n) (Real.exp_pos _).le))).mpr
  rw [lintegral_radial_spatial
      (fun r : ℝ => ENNReal.ofReal (r ^ n * Real.exp (-a * r)))
      (by fun_prop)]
  have hn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
      (fun r => r ^ (n + 2) * Real.exp (-a * r)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact mul_nonneg (pow_nonneg (le_of_lt hr) _) (Real.exp_pos _).le
  have he : (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2) *
      ENNReal.ofReal (r ^ n * Real.exp (-a * r))) =
      ENNReal.ofReal (∫ r in Ioi (0 : ℝ),
        r ^ (n + 2) * Real.exp (-a * r)) := by
    simp_rw [← ENNReal.ofReal_mul (sq_nonneg _)]
    have hp : ∀ r : ℝ, r ^ 2 * (r ^ n * Real.exp (-a * r)) =
        r ^ (n + 2) * Real.exp (-a * r) := by
      intro r
      calc
        r ^ 2 * (r ^ n * Real.exp (-a * r)) =
            r ^ (2 + n) * Real.exp (-a * r) := by rw [pow_add, mul_assoc]
        _ = r ^ (n + 2) * Real.exp (-a * r) := by rw [add_comm 2 n]
    simp_rw [hp]
    exact (ofReal_integral_eq_lintegral_ofReal hi hn).symm
  rw [he]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- Every polynomial square moment follows from the exact pointwise
exponential bound; the application supplies the minimizer bound. -/
theorem integrable_spatial_norm_pow_sq_of_exp_bound
    (ψ : ℝ³ → ℂ) (hψ : Continuous ψ)
    (n : ℕ) {a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C)
    (hb : ∀ x, ‖ψ x‖ ≤ C * Real.exp (-a * ‖x‖)) :
    Integrable (fun x : ℝ³ => ‖x‖ ^ n * ‖ψ x‖ ^ 2)
      volume := by
  have hm := (integrable_spatial_norm_pow_mul_exp n
    (show 0 < 2 * a by positivity)).const_mul (C ^ 2)
  have hs : AEStronglyMeasurable
      (fun x : ℝ³ => ‖x‖ ^ n * ‖ψ x‖ ^ 2)
      (volume : Measure ℝ³) := by
    exact ((continuous_norm.pow n).mul (hψ.norm.pow 2)).aestronglyMeasurable
  apply hm.mono' hs
  filter_upwards [] with x
  have hsq : ‖ψ x‖ ^ 2 ≤ C ^ 2 * Real.exp (-(2 * a) * ‖x‖) := by
    have hp := hb x
    have hnon : 0 ≤ ‖ψ x‖ := norm_nonneg _
    have hR : 0 ≤ C * Real.exp (-a * ‖x‖) := mul_nonneg hC (Real.exp_pos _).le
    have he : Real.exp (-(2 * a) * ‖x‖) =
        (Real.exp (-a * ‖x‖)) ^ 2 := by
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring
    rw [he]
    nlinarith [sq_nonneg (C * Real.exp (-a * ‖x‖) - ‖ψ x‖)]
  have hpow : 0 ≤ ‖x‖ ^ n := pow_nonneg (norm_nonneg _) _
  change ‖‖x‖ ^ n * ‖ψ x‖ ^ 2‖ ≤
    C ^ 2 * (‖x‖ ^ n * Real.exp (-(2 * a) * ‖x‖))
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hpow (sq_nonneg _))]
  nlinarith [mul_nonneg hpow (sub_nonneg.mpr hsq)]

/-- Every polynomial square moment of the positive Pekar
minimizer representative is finite. -/
theorem integrable_real_minimizer_polynomial_moment
    (f : RealWeakSpace 1)
    (hmass : ‖f.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy (RealWeakSpace.toComplex f) =
      massEnergy 1)
    (hpos : ∀ᵐ x ∂volume, 0 ≤ (f.val (MultiIndex.zero 1) x).re)
    (n : ℕ) :
    Integrable (fun x : ℝ³ => ‖x‖ ^ n *
      ‖minimizerRepresentative (RealWeakSpace.toComplex f) x‖ ^ 2)
      volume := by
  let u := RealWeakSpace.toComplex f
  have hu : ∀ᵐ x ∂volume, (u.val (MultiIndex.zero 1) x).im = 0 :=
    RealWeakSpace.coordinate_ae_real f (MultiIndex.zero 1)
  let a : ℝ := Real.sqrt (-3 * massEnergy 1) / 2
  have hμ : 0 < Real.sqrt (-3 * massEnergy 1) :=
    Real.sqrt_pos.mpr neg_three_mul_massEnergy_pos
  have ha : 0 < a := by dsimp [a]; positivity
  have halt : a < Real.sqrt (-3 * massEnergy 1) := by
    dsimp [a]
    linarith
  obtain ⟨A, hA, hb⟩ :=
    real_minimizer_exponential_bound f hmass henergy hpos ha halt
  exact integrable_spatial_norm_pow_sq_of_exp_bound _
    (real_minimizer_smooth u hmass henergy hu).1.continuous
    n ha hA.le hb

end StrongCoupling.Pekar

end
