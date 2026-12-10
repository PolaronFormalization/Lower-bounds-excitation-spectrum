module

public import MathPhys.Analysis.Measure.Multiplier
public import StrongCoupling.Analysis.Riesz
public import StrongCoupling.Analysis.Riesz.Homogeneous
public import StrongCoupling.Analysis.Riesz.NearField
public import StrongCoupling.Analysis.Sobolev
public import StrongCoupling.Analysis.Sobolev.Core
public import StrongCoupling.Analysis.Sobolev.Cutoff
public import StrongCoupling.Analysis.Sobolev.EllipticTests
public import StrongCoupling.Analysis.Sobolev.Identities
public import StrongCoupling.Analysis.Sobolev.Modulus
public import StrongCoupling.Analysis.Sobolev.Mollification
public import StrongCoupling.Analysis.Sobolev.Test
public import StrongCoupling.Analysis.Sobolev.WeakGraph
public import StrongCoupling.Analysis.Sobolev.WeightIntegral
public import StrongCoupling.Analysis.Sobolev.Weights
public import StrongCoupling.Classical.Functional.Basic
public import StrongCoupling.Classical.Functional.CrossDensity
public import StrongCoupling.Classical.Functional.Infimum
public import StrongCoupling.Classical.Functional.Polarization
public import StrongCoupling.Classical.Hessian.Modes.OddKernel
public import StrongCoupling.Classical.Hessian.Radial.Decay
public import StrongCoupling.Classical.Hessian.Radial.DilationDomain
public import StrongCoupling.Classical.Hessian.Radial.DilationMoment
public import StrongCoupling.Classical.Hessian.Radial.Integrability
public import StrongCoupling.Classical.Hessian.Radial.Linearization
public import StrongCoupling.Classical.Hessian.Radial.Profile
public import StrongCoupling.Classical.Hessian.Radial.RadialEquation
public import StrongCoupling.Classical.Hessian.Radial.RealForm
public import StrongCoupling.Classical.Hessian.Radial.Response
public import StrongCoupling.Classical.Hessian.RealForms
public import StrongCoupling.Classical.Hessian.Scaling
public import StrongCoupling.Classical.Hessian.UnitKernel
public import StrongCoupling.Classical.Minimizers.Centered
public import StrongCoupling.Classical.Reflection.YukawaRepresentation
public import StrongCoupling.Classical.Hessian.Variations.Quadratic
public import StrongCoupling.Classical.Hessian.Variations.Remainder
public import StrongCoupling.Classical.Uniqueness.RadialEquation

/-!
# Kernel of the constrained electron Hessian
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
open scoped InnerProductSpace ContDiff Interval Topology
namespace StrongCoupling.Pekar

/-- The mass-weighted q² moment is inherited from the L² profile. -/
lemma unitChoquard_radial_mass_integrable :
    IntegrableOn (fun r : ℝ => r ^ 2 * unitChoquardRadialProfile r ^ 2) (Ioi 0) volume :=
  newton_radial_square_integrable (unitChoquardRadialProfile_continuous.pow 2).measurable
    (fun _ _ => sq_nonneg _) unitChoquardRadial_square_memLp_one

/-- Exact signed r³ q q' mass moment, including absolute integrability and
both boundary terms. This is the specialized mass identity needed by η. -/
theorem unitChoquard_radial_mass_derivative_moment :
    IntegrableOn (fun r : ℝ => r ^ 3 * unitChoquardRadialProfile r *
      deriv unitChoquardRadialProfile r) (Ioi 0) volume ∧
    (∫ r in Ioi (0 : ℝ), r ^ 3 * unitChoquardRadialProfile r *
      deriv unitChoquardRadialProfile r) =
      -(3/2 : ℝ) * ∫ r in Ioi (0 : ℝ), r ^ 2 * unitChoquardRadialProfile r ^ 2 := by
  let q := unitChoquardRadialProfile
  let J : ℝ → ℝ := fun r => r ^ 3 * q r * deriv q r
  let F : ℝ → ℝ := fun r => r ^ 2 * q r ^ 2
  let I : ℝ := ∫ r in Ioi (0 : ℝ), F r
  let A : ℝ → ℝ := fun r => -(r ^ 3 * q r ^ 2) + 3 * ∫ s in (0 : ℝ)..r, F s
  have hq := unitChoquardRadialProfile_contDiff
  have hFc : Continuous F := (continuous_id.pow 2).mul (hq.continuous.pow 2)
  have hAd (r : ℝ) : HasDerivAt A (-2 * J r) r := by
    have hqd := ((hq.differentiable (by simp)) r).hasDerivAt
    have hprim : HasDerivAt (fun t : ℝ => ∫ s in (0 : ℝ)..t, F s) (F r) r :=
      intervalIntegral.integral_hasDerivAt_right (hFc.intervalIntegrable _ _)
        hFc.aestronglyMeasurable.stronglyMeasurableAtFilter hFc.continuousAt
    have hd := (((hasDerivAt_id r).pow 3).mul (hqd.pow 2)).neg.add (hprim.const_mul 3)
    convert hd using 1
    · funext t
      simp only [A, q, Pi.add_apply, Pi.neg_apply, Pi.mul_apply, Pi.pow_apply, id_eq]
    · simp only [F, J, q, Pi.pow_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
      ring
  have hpos (r : ℝ) (hr : r ∈ Ioi 0) : 0 ≤ -2 * J r := by
    have hn : J r ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (pow_nonneg hr.le 3) (unitChoquardRadialProfile_pos r).le)
      (unitChoquardRadialProfile_deriv_neg hr).le
    linarith
  have hprimlim : Tendsto (fun r : ℝ => ∫ s in (0 : ℝ)..r, F s) atTop (𝓝 I) :=
    intervalIntegral_tendsto_integral_Ioi 0 unitChoquard_radial_mass_integrable tendsto_id
  have hAlim : Tendsto A atTop (𝓝 (3 * I)) := by
    have h := (unitChoquardRadialProfile_polynomial_sq_tendsto 3).neg.add (hprimlim.const_mul 3)
    simpa only [neg_zero, zero_add] using h
  have hAi := integrableOn_Ioi_deriv_of_nonneg' (fun r hr => hAd r) hpos hAlim
  have hAe := integral_Ioi_of_hasDerivAt_of_nonneg' (fun r hr => hAd r) hpos hAlim
  have hA0 : A 0 = 0 := by simp [A]
  rw [hA0, sub_zero] at hAe
  have hJi : IntegrableOn J (Ioi 0) volume := by
    apply (hAi.const_mul (-1 / 2 : ℝ)).congr
    exact Eventually.of_forall (fun r => by ring)
  have hJe : (∫ r in Ioi (0 : ℝ), J r) = -(3/2 : ℝ) * I := by
    have he := integral_const_mul (-2 : ℝ) J (μ := (volume : Measure ℝ).restrict (Ioi 0))
    rw [he] at hAe
    linarith
  exact ⟨hJi, hJe⟩

/-- A real H¹ response is obtained by the real-part construction;
zeroth-coordinate injectivity proves that it is the R. -/
theorem exists_unitDilation_real_response :
    ∃ R : RealWeakSpace 1, RealWeakSpace.toComplex R = unitDilationSobolev := by
  obtain ⟨R, hR⟩ := exists_tangentChart_real_part unitDilationSobolev
  refine ⟨R, ?_⟩
  apply weakSpace_zeroth_injective 1
  apply Lp.ext
  filter_upwards [hR (MultiIndex.zero 1), unitDilationSobolev_real_ae]
    with x hx hr
  change R.val (MultiIndex.zero 1) x = unitDilationSobolev.val (MultiIndex.zero 1) x
  rw [hx, hr]
  simp

/-- The unnormalized response has exactly half the mass pairing with Q. -/
theorem unitDilation_mass_pairing :
    (⟪unitChoquard.val (MultiIndex.zero 1),
      unitDilationSobolev.val (MultiIndex.zero 1)⟫_ℂ).re =
      (1/2 : ℝ) * ‖unitChoquard.val (MultiIndex.zero 1)‖ ^ 2 := by
  let u := unitChoquard.val (MultiIndex.zero 1)
  let v := unitDilationSobolev.val (MultiIndex.zero 1)
  let q := unitChoquardRadialProfile
  let R := unitDilationRadialProfile
  have hi := L2.integrable_inner (𝕜 := ℂ) u v
  have hq := L2.integrable_inner (𝕜 := ℂ) u u
  have hp : (fun x => (⟪u x, v x⟫_ℂ).re) =ᵐ[volume] (fun x => q ‖x‖ * R ‖x‖) := by
    filter_upwards [unitChoquard_zeroth_ae, unitDilationSobolev_real_ae] with x hu hv
    change u x = unitChoquardRepresentative x at hu
    change v x = (unitDilationRealRepresentative x : ℂ) at hv
    rw [hu, hv, unitChoquardRepresentative_radial_profile,
      unitDilationRealRepresentative_radial, RCLike.inner_apply', Complex.conj_ofReal,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  have hs : (fun x => (⟪u x, u x⟫_ℂ).re) =ᵐ[volume] (fun x => q ‖x‖ ^ 2) := by
    filter_upwards [unitChoquard_zeroth_ae] with x hu
    change u x = unitChoquardRepresentative x at hu
    rw [hu, unitChoquardRepresentative_radial_profile,
      RCLike.inner_apply', Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
    ring
  have hri : (⟪u, v⟫_ℂ).re = ∫ x, (⟪u x, v x⟫_ℂ).re := by
    rw [L2.inner_def]
    exact (integral_re hi).symm
  have hrq : (⟪u, u⟫_ℂ).re = ∫ x, (⟪u x, u x⟫_ℂ).re := by
    rw [L2.inner_def]
    exact (integral_re hq).symm
  have hrp := integral_radial_spatial_real (fun r => q r * R r) (hi.re.congr hp)
  have hrs := integral_radial_spatial_real (fun r => q r ^ 2) (hq.re.congr hs)
  rw [integral_congr_ae hp, hrp] at hri
  rw [integral_congr_ae hs, hrs] at hrq
  obtain ⟨hJi, hJe⟩ := unitChoquard_radial_mass_derivative_moment
  have hf : (fun r : ℝ => r ^ 2 * (q r * R r)) =
      (fun r => 2 * (r ^ 2 * q r ^ 2) + r ^ 3 * q r * deriv q r) := by
    funext r
    dsimp only [q, R, unitDilationRadialProfile]
    ring
  rw [hf, integral_add (unitChoquard_radial_mass_integrable.const_mul 2) hJi,
    integral_const_mul, hJe] at hri
  have hn := norm_sq_eq_re_inner (𝕜 := ℂ) u
  change ‖u‖ ^ 2 = (⟪u, u⟫_ℂ).re at hn
  change (⟪u, v⟫_ℂ).re = (1/2 : ℝ) * ‖u‖ ^ 2
  nlinarith

end StrongCoupling.Pekar

end

section

open MeasureTheory Filter
open scoped InnerProductSpace Topology
namespace StrongCoupling.Pekar

private lemma centeredReal_toComplex :
    RealWeakSpace.toComplex centeredRealMinimizer = centeredMinimizer := rfl

/-- Compact-test weak equations extend to all original H¹ tests by the
already verified core approximation and continuity of the gradient pairing. -/
theorem weakLaplacianEquation_sobolev_gradient_pairing (μ : ℝ)
    (u : WeakSpace 1) (f : L²₃)
    (hw : WeakLaplacianEquation μ (u.val (MultiIndex.zero 1)) f)
    (k : WeakSpace 1) :
    ⟪gradientMap u, gradientMap k⟫_ℂ +
      (μ : ℂ) * ⟪u.val (MultiIndex.zero 1), k.val (MultiIndex.zero 1)⟫_ℂ =
      ⟪f, k.val (MultiIndex.zero 1)⟫_ℂ := by
  have hφ (φ : Test) :
      ⟪gradientMap u, gradientMap (ofTest 1 φ)⟫_ℂ +
        (μ : ℂ) * ⟪u.val (MultiIndex.zero 1), Test.toLp 2 φ⟫_ℂ =
        ⟪f, Test.toLp 2 φ⟫_ℂ := by
    have h := hw φ
    have hsecond (j : Fin 3) : (ofTest 2 φ).val (MultiIndex.pureAxis 2 j) =
        Test.toLp 2 (Test.coordinateDerivative j
          (Test.coordinateDerivative j φ)) := by
      change Test.toLp 2 (testDerivative (MultiIndex.pureAxis 2 j) φ) = _
      rw [testDerivative_pureAxis_two]
    rw [ellipticTestOperator_apply, inner_add_right, inner_neg_right, inner_sum,
      inner_smul_right, ofTest_zeroth] at h
    simp_rw [hsecond] at h
    rw [← gradient_compactTest_inner] at h
    exact h
  obtain ⟨_, _, φ, _, _, _, ht⟩ := exists_test_approximation 1 k
  let F : WeakSpace 1 → ℂ := fun v =>
    ⟪gradientMap u, gradientMap v⟫_ℂ +
      (μ : ℂ) * ⟪u.val (MultiIndex.zero 1),
        coordinate 1 (MultiIndex.zero 1) v⟫_ℂ -
      ⟪f, coordinate 1 (MultiIndex.zero 1) v⟫_ℂ
  have hc : Continuous F := by unfold F; fun_prop
  have hzero (n : ℕ) : F (ofTest 1 (φ n)) = 0 := by
    unfold F
    rw [coordinate_apply, ofTest_zeroth]
    exact sub_eq_zero.mpr (hφ (φ n))
  have hlim := (hc.tendsto k).comp ht
  have hlimzero : Tendsto (fun n => F (ofTest 1 (φ n))) atTop (𝓝 0) := by
    simpa only [hzero] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 0))
  have he := tendsto_nhds_unique hlim hlimzero
  change ⟪gradientMap u, gradientMap k⟫_ℂ +
    (μ : ℂ) * ⟪u.val (MultiIndex.zero 1), k.val (MultiIndex.zero 1)⟫_ℂ -
    ⟪f, k.val (MultiIndex.zero 1)⟫_ℂ = 0 at he
  exact sub_eq_zero.mp he

/-- Chosen real H¹ dilation response. -/
def unitRealDilationResponse : RealWeakSpace 1 :=
  Classical.choose exists_unitDilation_real_response

theorem unitRealDilationResponse_toComplex :
    RealWeakSpace.toComplex unitRealDilationResponse = unitDilationSobolev :=
  Classical.choose_spec exists_unitDilation_real_response

private lemma dilation_coulomb_source (x : ℝ³) :
    unitLinearizedCoulomb unitDilationSobolev x =
      coulombPotential (fun y => unitChoquardRepresentative y *
        (unitDilationRealRepresentative y : ℂ)) x := by
  unfold unitLinearizedCoulomb coulombPotential
  apply integral_congr_ae
  filter_upwards [unitChoquard_zeroth_ae, unitDilationSobolev_real_ae] with y hQ hR
  unfold crossDensity
  rw [hQ, hR, unitChoquardRepresentative_radial_profile]
  simp only [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- The original form response L₊R = −2Q on every real H¹ test. -/
theorem unitRealDilationResponse_form (k : RealWeakSpace 1) :
    unitLinearizedRealForm unitRealDilationResponse k =
      -2 * (⟪unitChoquard.val (MultiIndex.zero 1),
        (RealWeakSpace.toComplex k).val (MultiIndex.zero 1)⟫_ℂ).re := by
  obtain ⟨f, hf, hw⟩ := exists_unitDilation_weak_response
  let q := unitChoquard.val (MultiIndex.zero 1)
  let r := unitDilationSobolev.val (MultiIndex.zero 1)
  have hfeq : f = unitLinearizedSource unitDilationSobolev - (2 : ℂ) • q := by
    apply Lp.ext
    filter_upwards [hf, unitLinearizedSource_ae unitDilationSobolev,
      unitDilationSobolev_real_ae, unitChoquard_zeroth_ae,
      Lp.coeFn_sub (unitLinearizedSource unitDilationSobolev) ((2 : ℂ) • q),
      Lp.coeFn_smul (2 : ℂ) q] with x hf hs hr hq hsub hmul
    rw [hsub]
    simp only [Pi.sub_apply]
    rw [hmul]
    change f x = unitLinearizedSource unitDilationSobolev x - (2 : ℂ) * q x
    change q x = unitChoquardRepresentative x at hq
    rw [hf, hs, hr, hq, dilation_coulomb_source, unitDilationRealRepresentative_cast]
    ring
  have hp := weakLaplacianEquation_sobolev_gradient_pairing 1 unitDilationSobolev f hw
    (RealWeakSpace.toComplex k)
  rw [hfeq, inner_sub_left, inner_smul_left] at hp
  norm_num only [Complex.ofReal_one, one_mul, map_ofNat] at hp
  have he : unitLinearizedTestPairing unitDilationSobolev (RealWeakSpace.toComplex k) =
      (-2 : ℂ) * ⟪q, (RealWeakSpace.toComplex k).val (MultiIndex.zero 1)⟫_ℂ := by
    unfold unitLinearizedTestPairing
    linear_combination hp
  unfold unitLinearizedRealForm
  rw [unitRealDilationResponse_toComplex, he]
  norm_num [Complex.mul_re]
  with_unfolding_all rfl

/-- The physical H¹ test obtained by undoing the exact normalization of R. -/
def physicalDilationResponse : RealWeakSpace 1 :=
  unitLinearizedTransportInverse unitRealDilationResponse

lemma physicalDilationResponse_transport :
    unitLinearizedTransport physicalDilationResponse = unitRealDilationResponse :=
  unitLinearizedTransport_right_inverse _

/-- The exact nonzero pairing needed to rule out a projection-created null
vector, in the physical mass-one convention. -/
theorem physicalDilationResponse_mass_pairing :
    (⟪centeredMinimizer.val (MultiIndex.zero 1),
      (RealWeakSpace.toComplex physicalDilationResponse).val
        (MultiIndex.zero 1)⟫_ℂ).re = 1/2 := by
  have hm := unitLinearizedTransport_mass_pairing centeredRealMinimizer
    physicalDilationResponse
  rw [unitLinearizedTransport_reference, physicalDilationResponse_transport,
    unitRealDilationResponse_toComplex, unitDilation_mass_pairing] at hm
  have hq := unitLinearizedTransport_mass_pairing centeredRealMinimizer
    centeredRealMinimizer
  rw [unitLinearizedTransport_reference] at hq
  rw [centeredReal_toComplex] at hm hq
  have hψ := norm_sq_eq_re_inner (𝕜 := ℂ)
    (centeredMinimizer.val (MultiIndex.zero 1))
  change ‖centeredMinimizer.val (MultiIndex.zero 1)‖ ^ 2 =
    (⟪centeredMinimizer.val (MultiIndex.zero 1),
      centeredMinimizer.val (MultiIndex.zero 1)⟫_ℂ).re at hψ
  rw [centeredMinimizer_mass] at hψ
  have hQ := norm_sq_eq_re_inner (𝕜 := ℂ)
    (unitChoquard.val (MultiIndex.zero 1))
  change ‖unitChoquard.val (MultiIndex.zero 1)‖ ^ 2 =
    (⟪unitChoquard.val (MultiIndex.zero 1),
      unitChoquard.val (MultiIndex.zero 1)⟫_ℂ).re at hQ
  apply mul_left_cancel₀ (pow_ne_zero 2 unitLinearizedTransportFactor_pos.ne')
  nlinarith

/-- The original real form satisfies L₊η = 2λψ, λ=3eᴾᵉᵏ. -/
theorem physicalDilationResponse_form (g : RealWeakSpace 1) :
    physicalLinearizedRealForm physicalDilationResponse g =
      (2 * (3 * massEnergy 1)) *
        (⟪centeredMinimizer.val (MultiIndex.zero 1),
          (RealWeakSpace.toComplex g).val (MultiIndex.zero 1)⟫_ℂ).re := by
  have hm := unitLinearizedTransport_mass_pairing centeredRealMinimizer g
  rw [unitLinearizedTransport_reference, centeredReal_toComplex] at hm
  have hu := unitRealDilationResponse_form (unitLinearizedTransport g)
  rw [hm] at hu
  have ht := unitLinearizedRealForm_scaling physicalDilationResponse g
  rw [physicalDilationResponse_transport, hu] at ht
  have hcoef : unitLinearizedFormScale * (-3 * massEnergy 1) =
      unitLinearizedTransportFactor ^ 2 := by
    unfold unitLinearizedFormScale
    rw [← unitChoquardScale_sq]
    field_simp [unitChoquardScale_pos.ne']
  have hcoef' : unitLinearizedFormScale * (2 * (3 * massEnergy 1)) =
      -2 * unitLinearizedTransportFactor ^ 2 := by nlinarith
  apply mul_left_cancel₀ unitLinearizedFormScale_pos.ne'
  calc
    _ = -2 * unitLinearizedTransportFactor ^ 2 *
      (⟪centeredMinimizer.val (MultiIndex.zero 1),
        (RealWeakSpace.toComplex g).val (MultiIndex.zero 1)⟫_ℂ).re := by
        nlinarith [ht]
    _ = _ := by rw [← hcoef']; ring

end StrongCoupling.Pekar

end

section

open scoped InnerProductSpace BigOperators
namespace StrongCoupling.Pekar

private lemma unit_form_add_right (h k l : RealWeakSpace 1) :
    unitLinearizedRealForm h (k+l) = unitLinearizedRealForm h k + unitLinearizedRealForm h l := by
  unfold unitLinearizedRealForm unitLinearizedTestPairing
  change (⟪gradientMap (RealWeakSpace.toComplex h),
      gradientMap (RealWeakSpace.toComplex k + RealWeakSpace.toComplex l)⟫_ℂ +
      ⟪(RealWeakSpace.toComplex h).val (MultiIndex.zero 1),
        (RealWeakSpace.toComplex k + RealWeakSpace.toComplex l).val (MultiIndex.zero 1)⟫_ℂ -
      ⟪unitLinearizedSource (RealWeakSpace.toComplex h),
        (RealWeakSpace.toComplex k + RealWeakSpace.toComplex l).val (MultiIndex.zero 1)⟫_ℂ).re = _
  have hz := (coordinate 1 (MultiIndex.zero 1)).map_add
    (RealWeakSpace.toComplex k) (RealWeakSpace.toComplex l)
  simp only [coordinate_apply] at hz
  rw [gradientMap.map_add, hz]
  simp only [inner_add_right, Complex.add_re, Complex.sub_re]
  ring

theorem physicalLinearizedRealForm_symm (h k : RealWeakSpace 1) :
    physicalLinearizedRealForm h k = physicalLinearizedRealForm k h := by
  apply mul_left_cancel₀ unitLinearizedFormScale_pos.ne'
  rw [← unitLinearizedRealForm_scaling, ← unitLinearizedRealForm_scaling,
    unitLinearizedRealForm_symm]

theorem physicalLinearizedRealForm_add_right (h k l : RealWeakSpace 1) :
    physicalLinearizedRealForm h (k+l) =
      physicalLinearizedRealForm h k + physicalLinearizedRealForm h l := by
  apply mul_left_cancel₀ unitLinearizedFormScale_pos.ne'
  have hT : unitLinearizedTransport (k+l) =
      unitLinearizedTransport k + unitLinearizedTransport l :=
    unitLinearizedTransportLinear.map_add k l
  rw [mul_add, ← unitLinearizedRealForm_scaling, ← unitLinearizedRealForm_scaling,
    ← unitLinearizedRealForm_scaling, hT, unit_form_add_right]

theorem physicalLinearizedRealForm_smul_right (c : ℝ) (h k : RealWeakSpace 1) :
    physicalLinearizedRealForm h (c • k) = c * physicalLinearizedRealForm h k := by
  apply mul_left_cancel₀ unitLinearizedFormScale_pos.ne'
  have hT : unitLinearizedTransport (c • k) = c • unitLinearizedTransport k :=
    unitLinearizedTransportLinear.map_smul c k
  calc
    _ = unitLinearizedRealForm (unitLinearizedTransport h) (c • unitLinearizedTransport k) := by
      rw [← unitLinearizedRealForm_scaling, hT]
    _ = c * unitLinearizedRealForm (unitLinearizedTransport h) (unitLinearizedTransport k) := by
      rw [unitLinearizedRealForm_symm, unitLinearizedRealForm_smul_left,
        unitLinearizedRealForm_symm (unitLinearizedTransport k) (unitLinearizedTransport h)]
    _ = _ := by rw [unitLinearizedRealForm_scaling]; ring

theorem physicalLinearizedRealForm_add_left (h k l : RealWeakSpace 1) :
    physicalLinearizedRealForm (h+k) l =
      physicalLinearizedRealForm h l + physicalLinearizedRealForm k l := by
  rw [physicalLinearizedRealForm_symm (h+k) l,
    physicalLinearizedRealForm_add_right,
    physicalLinearizedRealForm_symm l h, physicalLinearizedRealForm_symm l k]

theorem physicalLinearizedRealForm_smul_left (c : ℝ) (h k : RealWeakSpace 1) :
    physicalLinearizedRealForm (c • h) k = c * physicalLinearizedRealForm h k := by
  rw [physicalLinearizedRealForm_symm (c • h) k,
    physicalLinearizedRealForm_smul_right, physicalLinearizedRealForm_symm k h]

private def realValueLinear : RealWeakSpace 1 →ₗ[ℝ] L²₃ where
  toFun h := h.val (MultiIndex.zero 1)
  map_add' h k := by with_unfolding_all rfl
  map_smul' c h := by with_unfolding_all rfl

private def centeredMass : RealWeakSpace 1 →ₗ[ℝ] ℝ :=
  (innerSL ℝ (centeredMinimizer.val (MultiIndex.zero 1))).toLinearMap.comp realValueLinear

private lemma centeredMass_apply (h : RealWeakSpace 1) :
    centeredMass h = ⟪centeredMinimizer.val (MultiIndex.zero 1),
      (RealWeakSpace.toComplex h).val (MultiIndex.zero 1)⟫_ℝ := rfl

private lemma centeredMass_reference : centeredMass centeredRealMinimizer = 1 := by
  change ⟪centeredMinimizer.val (MultiIndex.zero 1),
    centeredMinimizer.val (MultiIndex.zero 1)⟫_ℝ = 1
  rw [real_inner_self_eq_norm_sq, centeredMinimizer_mass]

private lemma centeredMass_eq_re (h : RealWeakSpace 1) :
    centeredMass h = (⟪centeredMinimizer.val (MultiIndex.zero 1),
      (RealWeakSpace.toComplex h).val (MultiIndex.zero 1)⟫_ℂ).re := by
  have hr := norm_add_sq_real (centeredMinimizer.val (MultiIndex.zero 1))
    ((RealWeakSpace.toComplex h).val (MultiIndex.zero 1))
  have hc := norm_add_sq (𝕜 := ℂ) (centeredMinimizer.val (MultiIndex.zero 1))
    ((RealWeakSpace.toComplex h).val (MultiIndex.zero 1))
  change _ = _ + 2 * (⟪centeredMinimizer.val (MultiIndex.zero 1),
    (RealWeakSpace.toComplex h).val (MultiIndex.zero 1)⟫_ℂ).re + _ at hc
  rw [centeredMass_apply]
  linarith

private lemma tangent_form_nonneg (h : RealWeakSpace 1) (ho : centeredMass h = 0) :
    0 ≤ physicalLinearizedRealForm h h := by
  rw [physicalLinearizedRealForm_self]
  exact quadraticForm_nonneg (RealWeakSpace.toComplex h) ho

private lemma tangent_null_pairing (h : RealWeakSpace 1) (ho : centeredMass h = 0)
    (hz : physicalLinearizedRealForm h h = 0)
    (g : RealWeakSpace 1) (hg : centeredMass g = 0) :
    physicalLinearizedRealForm g h = 0 := by
  have hp (t : ℝ) : 0 ≤ physicalLinearizedRealForm g g +
      2 * t * physicalLinearizedRealForm g h := by
    have ht := tangent_form_nonneg (g + t • h) (by
      simp only [map_add, map_smul, ho, hg, smul_eq_mul, mul_zero, add_zero])
    simp only [physicalLinearizedRealForm_add_left, physicalLinearizedRealForm_add_right,
      physicalLinearizedRealForm_smul_left, physicalLinearizedRealForm_smul_right,
      hz, mul_zero, add_zero, physicalLinearizedRealForm_symm h g] at ht
    nlinarith
  by_contra hb
  let t := -(physicalLinearizedRealForm g g + 1) /
    (2 * physicalLinearizedRealForm g h)
  have he : physicalLinearizedRealForm g g + 2 * t *
      physicalLinearizedRealForm g h = -1 := by
    dsimp only [t]
    field_simp [hb]
    ring
  have ht := hp t
  rw [he] at ht
  norm_num at ht

/-- Exact nullspace of the nonnegative real form on ψ-perp. The response
pairing excludes the extra multiplier created by tangent projection. -/
theorem constrainedHessian_kernel_iff (h : RealWeakSpace 1) :
    (⟪centeredMinimizer.val (MultiIndex.zero 1),
      (RealWeakSpace.toComplex h).val (MultiIndex.zero 1)⟫_ℝ = 0 ∧
      physicalLinearizedRealForm h h = 0) ↔
      ∃ c : Fin 3 → ℝ, h = ∑ j : Fin 3, c j • centeredRealDerivativeMode j := by
  change (centeredMass h = 0 ∧ physicalLinearizedRealForm h h = 0) ↔ _
  have hη : centeredMass physicalDilationResponse = 1/2 := by
    rw [centeredMass_eq_re]
    exact physicalDilationResponse_mass_pairing
  constructor
  · rintro ⟨ho, hz⟩
    let c := physicalLinearizedRealForm centeredRealMinimizer h
    have hgeneral (g : RealWeakSpace 1) :
        physicalLinearizedRealForm g h = centeredMass g * c := by
      let k := g + (-centeredMass g) • centeredRealMinimizer
      have hk : centeredMass k = 0 := by
        simp only [k, map_add, map_smul, centeredMass_reference, smul_eq_mul, mul_one, add_neg_cancel]
      have he := tangent_null_pairing h ho hz k hk
      change physicalLinearizedRealForm (g + (-centeredMass g) • centeredRealMinimizer) h = 0 at he
      rw [physicalLinearizedRealForm_add_left, physicalLinearizedRealForm_smul_left] at he
      change physicalLinearizedRealForm g h + (-centeredMass g) * c = 0 at he
      linarith
    have hr := physicalDilationResponse_form h
    rw [← centeredMass_eq_re, ho, mul_zero] at hr
    have hc : c = 0 := by
      have he := hgeneral physicalDilationResponse
      rw [hη, hr] at he
      linarith
    apply (physicalTranslationKernel_characterization h).mp
    intro g
    rw [hgeneral, hc, mul_zero]
  · intro hs
    have hh := (physicalTranslationKernel_characterization h).mpr hs
    refine ⟨?_, hh h⟩
    have he := hh physicalDilationResponse
    rw [physicalDilationResponse_form] at he
    have hne : 2 * (3 * massEnergy 1) ≠ 0 := by nlinarith [massEnergy_one_neg]
    exact (centeredMass_eq_re h).trans ((mul_eq_zero.mp he).resolve_left hne)

end StrongCoupling.Pekar

end
