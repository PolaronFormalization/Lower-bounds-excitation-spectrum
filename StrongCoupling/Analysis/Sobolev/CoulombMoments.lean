module

public import MathPhys.Analysis.Fourier.Physical
public import StrongCoupling.Analysis.Sobolev
public import StrongCoupling.Analysis.Sobolev.CoulombFourier
public import StrongCoupling.Analysis.Sobolev.Representatives
public import StrongCoupling.Analysis.Sobolev.WeightedNorm

/-!
# Integrable Fourier moments of Coulomb potentials
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2 StrongCoupling.Analysis.Riesz

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open MeasureTheory Filter Set Metric
namespace StrongCoupling.Analysis.Sobolev

/-- The ordinary Fourier integral of the zeroth coordinate agrees with its
original unitary image, without replacing the L² class. -/
private lemma coulomb_fourier_zeroth_ae {m : ℕ} (g : WeakSpace m)
    (h1 : Integrable (g.val (MultiIndex.zero m)) volume) :
    fourierIntegral (g.val (MultiIndex.zero m)) =ᵐ[volume]
      (physicalFourier ℝ³ ℂ) (g.val (MultiIndex.zero m)) := by
  have h := fourierIntegral_compat _ h1
    (Lp.memLp (g.val (MultiIndex.zero m)))
  simpa only [Lp.toLp_coeFn] using h

/-- Every radial moment through the Sobolev order is integrable
against the singular Fourier symbol. -/
theorem integrable_coulombFourier_norm_moment {m j : ℕ} (hj : j ≤ m)
    (g : WeakSpace m)
    (h1 : Integrable (g.val (MultiIndex.zero m)) volume) :
    Integrable (fun k => ‖k‖ ^ j * ‖((‖k‖⁻¹) ^ 2 : ℝ) •
      fourierIntegral (g.val (MultiIndex.zero m)) k‖) volume := by
  let u := g.val (MultiIndex.zero m)
  let F := fourierIntegral u
  let C := dilationAmplitude ℝ³ (2 * Real.pi) * ∫ x, ‖u x‖
  have hF (k : ℝ³) : ‖F k‖ ≤ C :=
    fourierIntegral_norm_bound u h1 k
  have hK : Measurable (fun k : ℝ³ => (‖k‖⁻¹) ^ (2 : ℕ)) :=
    measurable_norm.fun_inv.pow_const 2
  have hmeas : AEStronglyMeasurable
      (fun k : ℝ³ => ‖k‖ ^ j * ‖((‖k‖⁻¹) ^ 2 : ℝ) • F k‖)
      (volume : Measure ℝ³) := by
    apply Measurable.aestronglyMeasurable
    have hmf : Measurable F := (fourierIntegral_continuous u h1).measurable
    have hms : Measurable (fun k : ℝ³ =>
        ((‖k‖⁻¹) ^ 2 : ℝ) • F k) := by
      simpa only [Pi.smul_def'] using hK.smul hmf
    simpa only [Pi.mul_def] using (measurable_norm.pow_const j).mul hms.norm
  obtain ⟨Cn, hCn, hn⟩ := interior_power_integrable_bound 2 (by norm_num) (by norm_num)
  have hnear : IntegrableOn
      (fun k : ℝ³ => ‖k‖ ^ j * ‖((‖k‖⁻¹) ^ 2 : ℝ) • F k‖)
      (ball 0 1) volume := by
    apply (((hn 1 (by norm_num)).1).const_mul C).mono' hmeas.restrict
    filter_upwards [ae_restrict_mem measurableSet_ball] with k hk
    change ‖‖k‖ ^ j * ‖((‖k‖⁻¹) ^ 2 : ℝ) • F k‖‖ ≤ C * ‖k‖ ^ (-(2 : ℝ))
    rw [Real.norm_of_nonneg (by positivity), norm_smul,
      Real.norm_of_nonneg (sq_nonneg _)]
    have hp : ‖k‖ ^ j ≤ 1 := pow_le_one₀ (norm_nonneg k)
      (mem_ball_zero_iff.mp hk).le
    have he : ‖k‖ ^ (-(2 : ℝ)) = (‖k‖⁻¹) ^ 2 := by norm_num [inv_pow]
    rw [he]
    calc
      _ ≤ 1 * ((‖k‖⁻¹) ^ 2 * ‖F k‖) :=
        mul_le_mul_of_nonneg_right hp (by positivity)
      _ ≤ C * (‖k‖⁻¹) ^ 2 := by
        simpa only [one_mul, mul_comm] using
          mul_le_mul_of_nonneg_left (hF k) (sq_nonneg (‖k‖⁻¹))
  have hw : MemLp (weightedFourier m u) 2 volume :=
    (exists_weakSpace_iff_weightedFourier m u).mp ⟨g, rfl⟩
  have hp : MemLp (fun k => inverseQuadraticFourierWeight k *
      ‖weightedFourier m u k‖) 1 volume :=
    inverseQuadraticFourierWeight_memLp.fun_mul hw.norm
  have hmajor := (memLp_one_iff_integrable.mp hp).const_mul 2
  have hfar : IntegrableOn
      (fun k : ℝ³ => ‖k‖ ^ j * ‖((‖k‖⁻¹) ^ 2 : ℝ) • F k‖)
      (ball 0 1)ᶜ volume := by
    apply hmajor.integrableOn.mono' hmeas.restrict
    filter_upwards [ae_restrict_mem measurableSet_ball.compl,
      ae_restrict_of_ae (coulomb_fourier_zeroth_ae g h1)] with k hk hfk
    have hr : 1 ≤ ‖k‖ := le_of_not_gt (fun hh => hk (mem_ball_zero_iff.mpr hh))
    have hq : (‖k‖⁻¹) ^ 2 ≤ 2 * inverseQuadraticFourierWeight k := by
      unfold inverseQuadraticFourierWeight
      rw [inv_pow, inv_eq_one_div, ← div_eq_mul_inv]
      apply (div_le_div_iff₀ (by nlinarith : 0 < ‖k‖ ^ 2)
        (by positivity : 0 < 1 + ‖k‖ ^ 2)).mpr
      nlinarith
    change ‖‖k‖ ^ j * ‖((‖k‖⁻¹) ^ 2 : ℝ) • F k‖‖ ≤
      2 * (inverseQuadraticFourierWeight k * ‖weightedFourier m u k‖)
    rw [Real.norm_of_nonneg (by positivity), norm_smul,
      Real.norm_of_nonneg (sq_nonneg _)]
    change F k = (physicalFourier ℝ³ ℂ) u k at hfk
    rw [hfk]
    have hwNorm : ‖weightedFourier m u k‖ =
        polynomialWeight m k * ‖(physicalFourier ℝ³ ℂ) u k‖ := by
      rw [weightedFourier, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (polynomialWeight_nonneg _ _)]
    rw [hwNorm]
    have hprod := mul_le_mul (norm_pow_le_polynomialWeight hj k) hq
      (sq_nonneg (‖k‖⁻¹)) (polynomialWeight_nonneg m k)
    nlinarith [mul_le_mul_of_nonneg_right hprod
      (norm_nonneg ((physicalFourier ℝ³ ℂ) u k))]
  simpa only [union_compl_self, integrableOn_univ] using hnear.union hfar

/-- Admitted physical derivative monomials also have integrable singular symbols. -/
theorem integrable_coulombFourier_monomial {m : ℕ} (g : WeakSpace m)
    (h1 : Integrable (g.val (MultiIndex.zero m)) volume)
    (β : MultiIndex m) :
    Integrable (fun k => fourierMonomial β k *
      (((‖k‖⁻¹) ^ 2 : ℝ) • fourierIntegral
        (g.val (MultiIndex.zero m)) k)) volume := by
  have hb (k : ℝ³) :
      ‖fourierMonomial β k‖ ≤ ‖k‖ ^ β.degree := by
    simp only [fourierMonomial, norm_prod, norm_pow, norm_mul,
      Complex.norm_I, one_mul, Complex.norm_real]
    calc
      _ ≤ ∏ i : Fin 3, ‖k‖ ^ β.val i :=
        Finset.prod_le_prod₀ (fun i _ => by positivity)
          (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le k i) _)
      _ = _ := by rw [Finset.prod_pow_eq_pow_sum]; rfl
  have hi := integrable_inverse_sq_fourierIntegral _ h1
    (Lp.memLp (g.val (MultiIndex.zero m)))
  apply (integrable_coulombFourier_norm_moment β.property g h1).mono'
    ((continuous_fourierMonomial β).aestronglyMeasurable.mul hi.aestronglyMeasurable)
  exact Eventually.of_forall (fun k => by
    change ‖fourierMonomial β k *
      (((‖k‖⁻¹) ^ 2 : ℝ) • fourierIntegral
        (g.val (MultiIndex.zero m)) k)‖ ≤
      ‖k‖ ^ β.degree * ‖((‖k‖⁻¹) ^ 2 : ℝ) • fourierIntegral
        (g.val (MultiIndex.zero m)) k‖
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hb k) (norm_nonneg _))

end StrongCoupling.Analysis.Sobolev

end

section

open MeasureTheory Filter Set Metric
namespace StrongCoupling.Analysis.Sobolev

private lemma integral_reciprocalWeight_weightedFourier_le {m : ℕ}
    (g : WeakSpace m) :
    (∫ k : ℝ³, inverseQuadraticFourierWeight k *
      ‖weightedFourier m (g.val (MultiIndex.zero m)) k‖) ≤
      Real.pi * ‖weightedFourierClass g‖ := by
  let u := g.val (MultiIndex.zero m)
  have hw := memLp_weightedFourier_of_graph g
  have hK : MemLp inverseQuadraticFourierWeight (ENNReal.ofReal (2 : ℝ)) volume := by
    simpa only [ENNReal.ofReal_ofNat] using inverseQuadraticFourierWeight_memLp
  have hW : MemLp (fun k => ‖weightedFourier m u k‖)
      (ENNReal.ofReal (2 : ℝ)) volume := by
    simpa only [ENNReal.ofReal_ofNat] using hw.norm
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Eventually.of_forall inverseQuadraticFourierWeight_nonneg)
    (Eventually.of_forall (fun k => norm_nonneg (weightedFourier m u k))) hK hW
  simp only [Real.rpow_two] at hh
  have hKi : (∫ k : ℝ³, inverseQuadraticFourierWeight k ^ 2) = Real.pi ^ 2 := by
    simpa only [inverseQuadraticFourierWeight, inv_pow] using integral_inverseQuadraticWeightSq
  have hWi : (∫ k : ℝ³, ‖weightedFourier m u k‖ ^ 2) =
      ‖weightedFourierClass g‖ ^ 2 :=
    (weightedFourierClass_norm_sq g).symm
  rw [hKi, hWi, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
    Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs, abs_of_pos Real.pi_pos,
    abs_of_nonneg (norm_nonneg _)] at hh
  exact hh

/-- A universal order-dependent constant controls all radial moments.
The right side uses the L¹ representative and original graph norm. -/
theorem exists_coulombFourier_moment_bound (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (j : ℕ), j ≤ m → ∀ (g : WeakSpace m),
      ∀ _h1 : Integrable (g.val (MultiIndex.zero m)) volume,
      (∫ k : ℝ³, ‖k‖ ^ j * ‖((‖k‖⁻¹) ^ 2 : ℝ) •
        fourierIntegral (g.val (MultiIndex.zero m)) k‖) ≤
      C * ((∫ x, ‖g.val (MultiIndex.zero m) x‖) + ‖g‖) := by
  obtain ⟨Cn, hCn, hn⟩ := interior_power_integrable_bound 2 (by norm_num) (by norm_num)
  let A := dilationAmplitude ℝ³ (2 * Real.pi)
  have hA : 0 ≤ A := Real.rpow_nonneg (by positivity) _
  refine ⟨Cn * A + 2 * Real.pi * (2 : ℝ) ^ m, by positivity, ?_⟩
  intro j hj g h1
  let u := g.val (MultiIndex.zero m)
  let F := fourierIntegral u
  let L := ∫ x, ‖u x‖
  let Q := fun k => inverseQuadraticFourierWeight k * ‖weightedFourier m u k‖
  let f := fun k : ℝ³ => ‖k‖ ^ j * ‖((‖k‖⁻¹) ^ 2 : ℝ) • F k‖
  have hi : Integrable f volume := integrable_coulombFourier_norm_moment hj g h1
  have hL : 0 ≤ L := integral_nonneg (fun _ => norm_nonneg _)
  have hF (k : ℝ³) : ‖F k‖ ≤ A * L :=
    fourierIntegral_norm_bound u h1 k
  have hnear : (∫ k : ℝ³ in ball 0 1, f k) ≤ Cn * A * L := by
    have hb : (∫ k : ℝ³ in ball 0 1, f k) ≤
        ∫ k : ℝ³ in ball 0 1, (A * L) * ‖k‖ ^ (-(2 : ℝ)) := by
      apply integral_mono_ae hi.integrableOn (((hn 1 (by norm_num)).1).const_mul (A * L))
      filter_upwards [ae_restrict_mem measurableSet_ball] with k hk
      change ‖k‖ ^ j * ‖((‖k‖⁻¹) ^ 2 : ℝ) • F k‖ ≤ (A * L) * ‖k‖ ^ (-(2 : ℝ))
      rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
      have hp : ‖k‖ ^ j ≤ 1 := pow_le_one₀ (norm_nonneg k) (mem_ball_zero_iff.mp hk).le
      have he : ‖k‖ ^ (-(2 : ℝ)) = (‖k‖⁻¹) ^ 2 := by norm_num [inv_pow]
      rw [he]
      calc
        _ ≤ 1 * ((‖k‖⁻¹) ^ 2 * ‖F k‖) := mul_le_mul_of_nonneg_right hp (by positivity)
        _ ≤ _ := by simpa only [one_mul, mul_comm] using
          mul_le_mul_of_nonneg_left (hF k) (sq_nonneg (‖k‖⁻¹))
    rw [integral_const_mul] at hb
    have hn1 : (∫ k : ℝ³ in ball 0 1, ‖k‖ ^ (-(2 : ℝ))) ≤ Cn := by
      simpa only [Real.one_rpow, mul_one] using (hn 1 (by norm_num)).2
    nlinarith [mul_le_mul_of_nonneg_left hn1 (mul_nonneg hA hL)]
  have hw := memLp_weightedFourier_of_graph g
  have hp : MemLp Q 1 volume := inverseQuadraticFourierWeight_memLp.fun_mul hw.norm
  have hQ : Integrable Q volume := memLp_one_iff_integrable.mp hp
  have hfar : (∫ k : ℝ³ in (ball 0 1)ᶜ, f k) ≤ 2 * Real.pi * ‖weightedFourierClass g‖ := by
    have hb : (∫ k : ℝ³ in (ball 0 1)ᶜ, f k) ≤ ∫ k : ℝ³ in (ball 0 1)ᶜ, 2 * Q k := by
      apply integral_mono_ae hi.integrableOn (hQ.const_mul 2).integrableOn
      have hcompat := fourierIntegral_compat u h1 (Lp.memLp u)
      simp only [Lp.toLp_coeFn] at hcompat
      filter_upwards [ae_restrict_mem measurableSet_ball.compl,
        ae_restrict_of_ae hcompat] with k hk hfk
      have hr : 1 ≤ ‖k‖ := le_of_not_gt (fun hh => hk (mem_ball_zero_iff.mpr hh))
      have hq : (‖k‖⁻¹) ^ 2 ≤ 2 * inverseQuadraticFourierWeight k := by
        unfold inverseQuadraticFourierWeight
        rw [inv_pow, inv_eq_one_div, ← div_eq_mul_inv]
        apply (div_le_div_iff₀ (by nlinarith : 0 < ‖k‖ ^ 2)
          (by positivity : 0 < 1 + ‖k‖ ^ 2)).mpr
        nlinarith
      change ‖k‖ ^ j * ‖((‖k‖⁻¹) ^ 2 : ℝ) • F k‖ ≤
        2 * (inverseQuadraticFourierWeight k * ‖weightedFourier m u k‖)
      rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
      change F k = (physicalFourier ℝ³ ℂ) u k at hfk
      rw [hfk, weightedFourier, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (polynomialWeight_nonneg m k)]
      have hprod := mul_le_mul (norm_pow_le_polynomialWeight hj k) hq
        (sq_nonneg (‖k‖⁻¹)) (polynomialWeight_nonneg m k)
      nlinarith [mul_le_mul_of_nonneg_right hprod (norm_nonneg ((physicalFourier ℝ³ ℂ) u k))]
    have hs : (∫ k : ℝ³ in (ball 0 1)ᶜ, 2 * Q k) ≤ ∫ k : ℝ³, 2 * Q k :=
      setIntegral_le_integral (hQ.const_mul 2)
        (Eventually.of_forall (fun k => by
          change 0 ≤ 2 * (inverseQuadraticFourierWeight k * ‖weightedFourier m u k‖)
          exact mul_nonneg (by norm_num) (mul_nonneg
            (inverseQuadraticFourierWeight_nonneg k) (norm_nonneg _))))
    have hcs := integral_reciprocalWeight_weightedFourier_le g
    simp only [integral_const_mul] at hb hs
    change (∫ k : ℝ³, Q k) ≤
      Real.pi * ‖weightedFourierClass g‖ at hcs
    nlinarith
  have hweight : ‖weightedFourierClass g‖ ≤ (2 : ℝ) ^ m * ‖g‖ := by
    have hs := weightedFourierClass_norm_sq_le_sobolev g
    have he : (4 : ℝ) ^ m = ((2 : ℝ) ^ m) ^ 2 := by
      simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num] using (pow_right_comm (2 : ℝ) 2 m)
    rw [he] at hs
    apply (sq_le_sq₀ (norm_nonneg (weightedFourierClass g))
      (mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) m) (norm_nonneg g))).mp
    simpa only [mul_pow] using hs
  have hsplit := integral_add_compl
    (s := ball (0 : ℝ³) (1 : ℝ)) measurableSet_ball hi
  change (∫ k : ℝ³ in ball 0 1, f k) + (∫ k : ℝ³ in (ball 0 1)ᶜ, f k) = ∫ k : ℝ³, f k at hsplit
  change (∫ k : ℝ³, f k) ≤ (Cn * A + 2 * Real.pi * (2 : ℝ) ^ m) * (L + ‖g‖)
  rw [← hsplit]
  nlinarith [mul_nonneg (mul_nonneg hCn hA) (norm_nonneg g),
    mul_nonneg (by positivity : 0 ≤ 2 * Real.pi * (2 : ℝ) ^ m) hL,
    mul_le_mul_of_nonneg_left hweight (by positivity : 0 ≤ 2 * Real.pi)]

end StrongCoupling.Analysis.Sobolev

end
