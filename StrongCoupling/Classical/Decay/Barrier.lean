module

public import MathPhys.Analysis.Measure.Multiplier
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.MetricSpace.Bounded
public import StrongCoupling.Analysis.Riesz
public import StrongCoupling.Analysis.Riesz.Homogeneous
public import StrongCoupling.Analysis.Riesz.NearField
public import StrongCoupling.Analysis.Riesz.Potential
public import StrongCoupling.Analysis.Riesz.RadialIntegration
public import StrongCoupling.Analysis.Sobolev
public import StrongCoupling.Analysis.Sobolev.ChainRule
public import StrongCoupling.Analysis.Sobolev.Core
public import StrongCoupling.Analysis.Sobolev.Embedding
public import StrongCoupling.Analysis.Sobolev.FirstOrder
public import StrongCoupling.Analysis.Sobolev.Identities
public import StrongCoupling.Analysis.Sobolev.Lattice
public import StrongCoupling.Analysis.Sobolev.Modulus
public import StrongCoupling.Analysis.Sobolev.Mollification
public import StrongCoupling.Analysis.Sobolev.Test
public import StrongCoupling.Analysis.Sobolev.WeakGraph
public import StrongCoupling.Classical.Functional.Basic
public import StrongCoupling.Classical.Functional.Polarization
public import StrongCoupling.Classical.Functional.Virial
public import StrongCoupling.Classical.Reflection.EulerEquation
public import StrongCoupling.Classical.Reflection.YukawaRepresentation

/-!
# The exterior comparison function
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2
open StrongCoupling.Analysis.Sobolev StrongCoupling.Analysis.Riesz

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open scoped ContDiff InnerProductSpace
namespace StrongCoupling.Pekar

def barrierRadius (x : ℝ³) : ℝ :=
  Real.sqrt (1 + ‖x‖ ^ 2)

def exponentialBarrier (A a : ℝ) (x : ℝ³) : ℝ :=
  A * Real.exp (-a * barrierRadius x)

lemma barrierRadius_pos (x : ℝ³) :
    0 < barrierRadius x := by
  exact Real.sqrt_pos.mpr (by positivity)

lemma barrierRadius_sq (x : ℝ³) :
    barrierRadius x ^ 2 = 1 + ‖x‖ ^ 2 := by
  exact Real.sq_sqrt (by positivity)

lemma norm_le_barrierRadius (x : ℝ³) :
    ‖x‖ ≤ barrierRadius x := by
  calc
    ‖x‖ = Real.sqrt (‖x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg x)).symm
    _ ≤ barrierRadius x := Real.sqrt_le_sqrt (by linarith)

lemma barrierRadius_contDiff : ContDiff ℝ ∞ barrierRadius := by
  exact (contDiff_const.add (contDiff_norm_sq ℝ)).sqrt
    (fun x => (show 0 < 1 + ‖x‖ ^ 2 by positivity).ne')

lemma exponentialBarrier_contDiff (A a : ℝ) :
    ContDiff ℝ ∞ (exponentialBarrier A a) :=
  contDiff_const.mul ((contDiff_const.mul barrierRadius_contDiff).exp)

lemma exponentialBarrier_nonneg {A : ℝ} (hA : 0 ≤ A) (a : ℝ)
    (x : ℝ³) : 0 ≤ exponentialBarrier A a x :=
  mul_nonneg hA (Real.exp_pos _).le

lemma exponentialBarrier_le {A a : ℝ} (hA : 0 ≤ A) (ha : 0 ≤ a)
    (x : ℝ³) :
    exponentialBarrier A a x ≤ A * Real.exp (-a * ‖x‖) := by
  apply mul_le_mul_of_nonneg_left _ hA
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonpos_left (norm_le_barrierRadius x) (neg_nonpos.mpr ha)

lemma hasFDerivAt_barrierRadius (x : ℝ³) :
    HasFDerivAt barrierRadius
      ((1 / (2 * barrierRadius x)) • (2 • innerSL ℝ x)) x := by
  exact ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_add 1).sqrt
    (show 1 + ‖x‖ ^ 2 ≠ 0 by positivity)

lemma fderiv_barrierRadius_apply (x v : ℝ³) :
    fderiv ℝ barrierRadius x v = ⟪x, v⟫_ℝ / barrierRadius x := by
  rw [(hasFDerivAt_barrierRadius x).fderiv]
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
  field_simp [(barrierRadius_pos x).ne']
  ring

/-- The genuine gradient of the smooth radius, represented in the original
Euclidean Hilbert space. -/
def barrierRadiusGradient (x : ℝ³) :
    ℝ³ := (barrierRadius x)⁻¹ • x

lemma fderiv_barrierRadius_eq_inner (x v : ℝ³) :
    fderiv ℝ barrierRadius x v = ⟪barrierRadiusGradient x, v⟫_ℝ := by
  rw [fderiv_barrierRadius_apply]
  simp only [barrierRadiusGradient, real_inner_smul_left]
  ring

lemma barrierRadius_gradient_sq_le_one (x : ℝ³) :
    ‖barrierRadiusGradient x‖ ^ 2 ≤ 1 := by
  have hs := barrierRadius_pos x
  have hn : ‖barrierRadiusGradient x‖ = ‖x‖ / barrierRadius x := by
    simp only [barrierRadiusGradient, norm_smul, Real.norm_eq_abs,
      abs_inv, abs_of_pos hs, div_eq_mul_inv]
    ring
  rw [hn, div_pow]
  apply (div_le_one (sq_pos_of_pos hs)).mpr
  rw [barrierRadius_sq]
  linarith

lemma fderiv_exponentialBarrier_apply (A a : ℝ)
    (x v : ℝ³) :
    fderiv ℝ (exponentialBarrier A a) x v =
      -a * exponentialBarrier A a x *
        (⟪x, v⟫_ℝ / barrierRadius x) := by
  have hd := (((hasFDerivAt_barrierRadius x).const_mul (-a)).exp).const_mul A
  have he := congrArg (fun L : ℝ³ →L[ℝ] ℝ => L v) hd.fderiv
  simp only [smul_apply, smul_eq_mul, innerSL_apply_apply] at he
  change fderiv ℝ (exponentialBarrier A a) x v = _ at he
  rw [he]
  simp only [exponentialBarrier]
  field_simp [(barrierRadius_pos x).ne']
  ring

end StrongCoupling.Pekar

end

section

open MeasureTheory Filter Set
open scoped Topology
namespace StrongCoupling.Pekar

lemma coulombPotential_tendsto_zero (u : WeakSpace 1) :
    Tendsto (eulerPotential u)
      (cocompact ℝ³) (𝓝 0) := by
  have hC := (coulombPotential_continuous_vanishes
    (memLp_electronDensity_one u).ofReal
    (memLp_electronDensity_three u).ofReal).2
  have h := (tendsto_const_nhds (x := (1 / (2 * Real.pi) : ℂ))).mul hC
  change Tendsto (eulerPotential u)
    (cocompact ℝ³) (𝓝 ((1 / (2 * Real.pi) : ℂ) * 0)) at h
  simpa only [mul_zero] using h

/-- For every a below the true Yukawa mass sqrt(μ), the Coulomb
potential is at most μ−a² beyond one explicit finite radius. -/
theorem exists_coulombPotential_exterior_threshold (u : WeakSpace 1)
    {a : ℝ} (ha : a ^ 2 < -3 * massEnergy 1) :
    ∃ R : ℝ, 0 < R ∧ ∀ x : ℝ³,
      R ≤ ‖x‖ → (eulerPotential u x).re ≤
        -3 * massEnergy 1 - a ^ 2 := by
  let c : ℝ := -3 * massEnergy 1 - a ^ 2
  have hc : 0 < c := by dsimp [c]; linarith
  have hzero := coulombPotential_tendsto_zero u
  have hball : Metric.ball (0 : ℂ) c ∈ 𝓝 0 := Metric.ball_mem_nhds 0 hc
  have hevent : ∀ᶠ x in cocompact ℝ³,
      ‖eulerPotential u x‖ < c := by
    have h := hzero.eventually hball
    simpa only [Metric.mem_ball, dist_zero_right] using h
  obtain ⟨r, hr⟩ := Metric.closedBall_compl_subset_of_mem_cocompact hevent
    (0 : ℝ³)
  refine ⟨max (r + 1) 1, by positivity, ?_⟩
  intro x hx
  have hxr : r < ‖x‖ := by
    have hm : r + 1 ≤ max (r + 1) (1 : ℝ) := le_max_left _ _
    linarith
  have hsmall : ‖eulerPotential u x‖ < c :=
    hr (by
      change x ∉ Metric.closedBall 0 r
      simpa only [Metric.mem_closedBall, dist_zero_right] using not_le.mpr hxr)
  have hre : (eulerPotential u x).re ≤
      ‖eulerPotential u x‖ := Complex.re_le_norm _
  dsimp [c] at hsmall
  linarith

end StrongCoupling.Pekar

end

section

open MeasureTheory Filter Set
open scoped ContDiff InnerProductSpace
namespace StrongCoupling.Pekar

lemma integrable_spatial_exp_neg_norm {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : ℝ³ => Real.exp (-a * ‖x‖)) volume := by
  have hi : IntegrableOn (fun r : ℝ => r ^ 2 * Real.exp (-a * r)) (Ioi 0) volume := by
    simpa only [Real.rpow_two, Real.rpow_one, neg_mul] using
      integrableOn_rpow_mul_exp_neg_mul_rpow (s := (2 : ℝ)) (p := (1 : ℝ))
        (b := a) (by norm_num) (by norm_num) ha
  refine ⟨(by fun_prop), ?_⟩
  apply (hasFiniteIntegral_iff_ofReal (Eventually.of_forall
    (fun x : ℝ³ => (Real.exp_pos (-a * ‖x‖)).le))).mpr
  rw [lintegral_radial_spatial (fun r : ℝ => ENNReal.ofReal (Real.exp (-a * r)))
    (by fun_prop)]
  have hn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
      (fun r => r ^ 2 * Real.exp (-a * r)) :=
    Eventually.of_forall (fun r => mul_nonneg (sq_nonneg r) (Real.exp_pos _).le)
  have he : (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2) *
      ENNReal.ofReal (Real.exp (-a * r))) =
      ENNReal.ofReal (∫ r in Ioi (0 : ℝ), r ^ 2 * Real.exp (-a * r)) := by
    simp_rw [← ENNReal.ofReal_mul (sq_nonneg _)]
    exact (ofReal_integral_eq_lintegral_ofReal hi hn).symm
  rw [he]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

lemma spatial_exp_neg_norm_memLp_two {a : ℝ} (ha : 0 < a) :
    MemLp (fun x : ℝ³ => Real.exp (-a * ‖x‖)) 2 volume := by
  apply (memLp_two_iff_integrable_sq (by fun_prop)).mpr
  have hi := integrable_spatial_exp_neg_norm (show 0 < 2 * a by positivity)
  apply hi.congr
  filter_upwards [] with x
  simp only [pow_two, ← Real.exp_add]
  congr 1
  ring

lemma exponentialBarrier_memLp_two (A : ℝ) {a : ℝ} (ha : 0 < a) :
    MemLp (exponentialBarrier A a) 2 (volume : Measure ℝ³) := by
  apply ((spatial_exp_neg_norm_memLp_two ha).const_mul |A|).mono'
    (exponentialBarrier_contDiff A a).continuous.aestronglyMeasurable
  filter_upwards [] with x
  change ‖exponentialBarrier A a x‖ ≤ |A| * Real.exp (-a * ‖x‖)
  simp only [exponentialBarrier, Real.norm_eq_abs, abs_mul,
    abs_of_pos (Real.exp_pos _)]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg A)
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonpos_left (norm_le_barrierRadius x) (neg_nonpos.mpr ha.le)

lemma norm_fderiv_exponentialBarrier_axis_le (A a : ℝ)
    (x : ℝ³) (j : Fin 3) :
    ‖fderiv ℝ (exponentialBarrier A a) x (axis j)‖ ≤
      |a| * ‖exponentialBarrier A a x‖ := by
  rw [fderiv_exponentialBarrier_apply]
  have hinner : |⟪x, axis j⟫_ℝ| ≤ barrierRadius x := by
    calc
      _ ≤ ‖x‖ * ‖axis j‖ := abs_real_inner_le_norm _ _
      _ = ‖x‖ := by rw [axis_norm, mul_one]
      _ ≤ _ := norm_le_barrierRadius x
  have hratio : ‖⟪x, axis j⟫_ℝ / barrierRadius x‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (barrierRadius_pos x)]
    exact (div_le_one (barrierRadius_pos x)).mpr hinner
  rw [norm_mul, norm_mul, norm_neg, Real.norm_eq_abs a]
  exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg a) (norm_nonneg _)) hratio

lemma exponentialBarrier_axis_memLp_two (A : ℝ) {a : ℝ} (ha : 0 < a)
    (j : Fin 3) :
    MemLp (fun x : ℝ³ =>
      fderiv ℝ (exponentialBarrier A a) x (axis j)) 2 volume := by
  have hc : Continuous (fun x : ℝ³ =>
      fderiv ℝ (exponentialBarrier A a) x (axis j)) :=
    ((exponentialBarrier_contDiff A a).continuous_fderiv (by simp)).clm_apply continuous_const
  exact (((exponentialBarrier_memLp_two A ha).norm).const_mul |a|).mono'
    hc.aestronglyMeasurable (Eventually.of_forall
      (fun x => norm_fderiv_exponentialBarrier_axis_le A a x j))

def barrierComplex (A a : ℝ) (x : ℝ³) : ℂ :=
  (exponentialBarrier A a x : ℂ)

lemma barrierComplex_contDiff (A a : ℝ) : ContDiff ℝ ∞ (barrierComplex A a) :=
  Complex.ofRealCLM.contDiff.comp (exponentialBarrier_contDiff A a)

lemma barrierComplex_memLp_two (A : ℝ) {a : ℝ} (ha : 0 < a) :
    MemLp (barrierComplex A a) 2 (volume : Measure ℝ³) :=
  (exponentialBarrier_memLp_two A ha).ofReal

lemma barrierComplex_axis (A a : ℝ) (x : ℝ³) (j : Fin 3) :
    fderiv ℝ (barrierComplex A a) x (axis j) =
      (fderiv ℝ (exponentialBarrier A a) x (axis j) : ℂ) := by
  have hf := (exponentialBarrier_contDiff A a).differentiable (by simp) x
  exact congrArg (fun T : ℝ³ →L[ℝ] ℂ => T (axis j))
    (Complex.ofRealCLM.hasFDerivAt.comp x hf.hasFDerivAt).fderiv

lemma barrierComplex_axis_memLp_two (A : ℝ) {a : ℝ} (ha : 0 < a) (j : Fin 3) :
    MemLp (fun x : ℝ³ =>
      fderiv ℝ (barrierComplex A a) x (axis j)) 2 volume := by
  apply (memLp_congr_ae (Eventually.of_forall
    (fun x => barrierComplex_axis A a x j))).mpr
  exact (exponentialBarrier_axis_memLp_two A ha j).ofReal

lemma barrierComplex_weakDerivative_inner (A : ℝ) {a : ℝ} (ha : 0 < a)
    (j : Fin 3) (φ : Test) :
    ⟪Test.toLp 2 φ,
      (barrierComplex_axis_memLp_two A ha j).toLp
        (fun x => fderiv ℝ (barrierComplex A a) x (axis j))⟫_ℂ =
      -⟪Test.toLp 2 (Test.coordinateDerivative j φ),
        (barrierComplex_memLp_two A ha).toLp (barrierComplex A a)⟫_ℂ := by
  let f := barrierComplex A a
  let ψ := Test.conj φ
  have hf : ContDiff ℝ 1 f := (barrierComplex_contDiff A a).of_le (by simp)
  have hcψ : Continuous (fun x => fderiv ℝ ψ.val x (axis j)) :=
    ((ψ.val.smooth 1).continuous_fderiv (by simp)).clm_apply continuous_const
  have hcf : Continuous (fun x => fderiv ℝ f x (axis j)) :=
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hi₁ : Integrable (fun x => fderiv ℝ ψ.val x (axis j) * f x) volume :=
    (hcψ.mul hf.continuous).integrable_of_hasCompactSupport
      ((ψ.property.fderiv_apply ℝ (axis j)).mul_right)
  have hi₂ : Integrable (fun x => ψ.val x * fderiv ℝ f x (axis j)) volume :=
    (ψ.val.continuous.mul hcf).integrable_of_hasCompactSupport ψ.property.mul_right
  have hi₀ : Integrable (fun x => ψ.val x * f x) volume :=
    (ψ.val.continuous.mul hf.continuous).integrable_of_hasCompactSupport ψ.property.mul_right
  have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hi₁ hi₂ hi₀
    (fun x _ => (ψ.val.smooth 1).differentiable (by simp) x)
    (fun x _ => hf.differentiable (by simp) x)
  have hstar (x : ℝ³) :
      fderiv ℝ ψ.val x (axis j) = star (fderiv ℝ φ.val x (axis j)) := by
    change fderiv ℝ (fun y => star (φ.val y)) x (axis j) = _
    exact congrArg (fun L : ℝ³ →L[ℝ] ℂ => L (axis j))
      (fderiv_star (𝕜 := ℝ) (f := (φ.val : ℝ³ → ℂ)) (x := x))
  have hl : ⟪Test.toLp 2 φ,
      (barrierComplex_axis_memLp_two A ha j).toLp
        (fun x => fderiv ℝ (barrierComplex A a) x (axis j))⟫_ℂ =
      ∫ x, ψ.val x * fderiv ℝ f x (axis j) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Test.toLp_ae 2 φ,
      (barrierComplex_axis_memLp_two A ha j).coeFn_toLp] with x hφ hd
    rw [hφ, hd]
    exact RCLike.inner_apply' _ _
  have hr : ⟪Test.toLp 2 (Test.coordinateDerivative j φ),
      (barrierComplex_memLp_two A ha).toLp (barrierComplex A a)⟫_ℂ =
      ∫ x, fderiv ℝ ψ.val x (axis j) * f x := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Test.toLp_ae 2 (Test.coordinateDerivative j φ),
      (barrierComplex_memLp_two A ha).coeFn_toLp] with x hφ hd
    rw [hφ, hd, hstar]
    exact RCLike.inner_apply' _ _
  rw [hl, hr]
  exact hibp

/-- The exponential barrier as an element of the weak graph. -/
def exponentialBarrierSobolev (A : ℝ) {a : ℝ} (ha : 0 < a) : WeakSpace 1 :=
  firstOrderOfWeakDerivatives
    ((barrierComplex_memLp_two A ha).toLp (barrierComplex A a))
    (fun j => (barrierComplex_axis_memLp_two A ha j).toLp
      (fun x => fderiv ℝ (barrierComplex A a) x (axis j)))
    (barrierComplex_weakDerivative_inner A ha)

lemma exponentialBarrierSobolev_zeroth_ae (A : ℝ) {a : ℝ} (ha : 0 < a) :
    (exponentialBarrierSobolev A ha).val (MultiIndex.zero 1) =ᵐ[volume]
      barrierComplex A a := by
  simp only [exponentialBarrierSobolev, firstOrderOfWeakDerivatives,
    firstOrderCoordinates_zero]
  exact (barrierComplex_memLp_two A ha).coeFn_toLp

lemma exponentialBarrierSobolev_first_ae (A : ℝ) {a : ℝ} (ha : 0 < a) (j : Fin 3) :
    (exponentialBarrierSobolev A ha).val (firstIndex j) =ᵐ[volume]
      fun x => (fderiv ℝ (exponentialBarrier A a) x (axis j) : ℂ) := by
  simp only [exponentialBarrierSobolev, firstOrderOfWeakDerivatives,
    firstOrderCoordinates_first]
  filter_upwards [(barrierComplex_axis_memLp_two A ha j).coeFn_toLp] with x hx
  rw [hx, barrierComplex_axis]

lemma exponentialBarrierSobolev_coordinate_real (A : ℝ) {a : ℝ} (ha : 0 < a)
    (β : MultiIndex 1) :
    ∀ᵐ x ∂volume, ((exponentialBarrierSobolev A ha).val β x).im = 0 := by
  obtain ⟨o, rfl⟩ := firstOrderIndexEquiv.surjective β
  cases o with
  | none =>
    change ∀ᵐ x ∂volume,
      ((exponentialBarrierSobolev A ha).val (MultiIndex.zero 1) x).im = 0
    filter_upwards [exponentialBarrierSobolev_zeroth_ae A ha] with x hx
    rw [hx]
    rfl
  | some j =>
    change ∀ᵐ x ∂volume,
      ((exponentialBarrierSobolev A ha).val (firstIndex j) x).im = 0
    filter_upwards [exponentialBarrierSobolev_first_ae A ha j] with x hx
    rw [hx]
    rfl

/-- The same graph element in the real fixed-conjugation subspace,
ready for the positive-part operation. -/
def exponentialBarrierRealSobolev (A : ℝ) {a : ℝ} (ha : 0 < a) :
    RealWeakSpace 1 := by
  refine ⟨(exponentialBarrierSobolev A ha).val, ?_⟩
  apply (mem_realWeakGraph_iff _).mpr
  refine ⟨(exponentialBarrierSobolev A ha).property, ?_⟩
  intro β
  apply Lp.ext
  filter_upwards [l2Conjugation_ae ((exponentialBarrierSobolev A ha).val β),
    exponentialBarrierSobolev_coordinate_real A ha β] with x hx hi
  rw [hx]
  apply Complex.ext <;> simp [hi]

end StrongCoupling.Pekar

end

section

open scoped ContDiff InnerProductSpace
namespace StrongCoupling.Pekar

/-- The ordinary coordinate trace on the fixed three-dimensional space. -/
def barrierLaplacian (f : ℝ³ → ℝ)
    (x : ℝ³) : ℝ :=
  ∑ j : Fin 3, fderiv ℝ (fun y => fderiv ℝ f y (axis j)) x (axis j)

private def radialFactor (v x : ℝ³) : ℝ :=
  ⟪v, x⟫_ℝ * (barrierRadius x)⁻¹

private lemma radius_direction (v : ℝ³) :
    (fun x => fderiv ℝ barrierRadius x v) = radialFactor v := by
  funext x
  rw [fderiv_barrierRadius_apply, real_inner_comm]
  rfl

private lemma radialFactor_hasFDerivAt (v x : ℝ³) :
    HasFDerivAt (radialFactor v)
      (⟪v, x⟫_ℝ • ((-(barrierRadius x ^ 2)⁻¹) •
        ((1 / (2 * barrierRadius x)) • (2 • innerSL ℝ x))) +
        (barrierRadius x)⁻¹ • innerSL ℝ v) x := by
  exact (innerSL ℝ v).hasFDerivAt.mul
    ((hasDerivAt_inv (barrierRadius_pos x).ne').comp_hasFDerivAt x
      (hasFDerivAt_barrierRadius x))

private lemma radialFactor_fderiv_apply (v x : ℝ³) :
    fderiv ℝ (radialFactor v) x v =
      ‖v‖ ^ 2 / barrierRadius x -
        ⟪x, v⟫_ℝ ^ 2 / barrierRadius x ^ 3 := by
  rw [(radialFactor_hasFDerivAt v x).fderiv]
  simp only [add_apply, smul_apply, innerSL_apply_apply,
    smul_eq_mul, real_inner_self_eq_norm_sq]
  rw [real_inner_comm v x]
  field_simp [(barrierRadius_pos x).ne']
  ring

lemma barrierRadius_second_direction (v x : ℝ³) :
    fderiv ℝ (fun y => fderiv ℝ barrierRadius y v) x v =
      ‖v‖ ^ 2 / barrierRadius x -
        ⟪x, v⟫_ℝ ^ 2 / barrierRadius x ^ 3 := by
  rw [radius_direction]
  exact radialFactor_fderiv_apply v x

private lemma inner_axis (x : ℝ³) (j : Fin 3) :
    ⟪x, axis j⟫_ℝ = x j := by
  simp [axis, EuclideanSpace.inner_single_right]

lemma barrierRadius_laplacian (x : ℝ³) :
    barrierLaplacian barrierRadius x =
      (3 + 2 * ‖x‖ ^ 2) / barrierRadius x ^ 3 := by
  unfold barrierLaplacian
  simp_rw [barrierRadius_second_direction, axis_norm, inner_axis]
  have hn : (x 0)^2 + (x 1)^2 + (x 2)^2 = ‖x‖ ^ 2 := by
    simpa only [Fin.sum_univ_three] using (EuclideanSpace.real_norm_sq_eq x).symm
  rw [Fin.sum_univ_three]
  have hs := barrierRadius_sq x
  field_simp [(barrierRadius_pos x).ne']
  nlinarith [hs, hn]

lemma barrierRadius_cube (x : ℝ³) :
    barrierRadius x ^ 3 = (1 + ‖x‖ ^ 2) ^ ((3 : ℝ) / 2) := by
  unfold barrierRadius
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (by positivity : 0 ≤ 1 + ‖x‖ ^ 2)]
  congr 1
  norm_num

lemma barrierRadius_laplacian_rpow (x : ℝ³) :
    barrierLaplacian barrierRadius x =
      (3 + 2 * ‖x‖ ^ 2) / (1 + ‖x‖ ^ 2) ^ ((3 : ℝ) / 2) := by
  rw [barrierRadius_laplacian, barrierRadius_cube]

lemma barrierRadius_laplacian_pos (x : ℝ³) :
    0 < barrierLaplacian barrierRadius x := by
  rw [barrierRadius_laplacian]
  exact div_pos (by positivity) (pow_pos (barrierRadius_pos x) _)

private lemma barrier_direction (A a : ℝ) (v : ℝ³) :
    (fun x => fderiv ℝ (exponentialBarrier A a) x v) =
      fun x => -a * exponentialBarrier A a x * radialFactor v x := by
  funext x
  rw [fderiv_exponentialBarrier_apply]
  simp only [radialFactor, div_eq_mul_inv, real_inner_comm x v]

lemma exponentialBarrier_second_direction (A a : ℝ)
    (v x : ℝ³) :
    fderiv ℝ (fun y => fderiv ℝ (exponentialBarrier A a) y v) x v =
      exponentialBarrier A a x *
        (a ^ 2 * (⟪x, v⟫_ℝ / barrierRadius x) ^ 2 -
          a * (‖v‖ ^ 2 / barrierRadius x -
            ⟪x, v⟫_ℝ ^ 2 / barrierRadius x ^ 3)) := by
  rw [barrier_direction]
  have hw := (exponentialBarrier_contDiff A a).differentiable
    (by simp) x
  have hr := (radialFactor_hasFDerivAt v x).differentiableAt
  change (fderiv ℝ ((fun y : ℝ³ =>
    -a * exponentialBarrier A a y) * radialFactor v) x) v = _
  rw [fderiv_mul (hw.const_mul (-a)) hr]
  simp only [add_apply, smul_apply, smul_eq_mul]
  rw [fderiv_const_mul hw, radialFactor_fderiv_apply]
  simp only [smul_apply, smul_eq_mul]
  rw [fderiv_exponentialBarrier_apply]
  simp only [radialFactor, real_inner_comm v x, div_eq_mul_inv]
  ring

lemma exponentialBarrier_laplacian (A a : ℝ) (x : ℝ³) :
    barrierLaplacian (exponentialBarrier A a) x =
      exponentialBarrier A a x *
        (a ^ 2 * (‖x‖ ^ 2 / barrierRadius x ^ 2) -
          a * barrierLaplacian barrierRadius x) := by
  unfold barrierLaplacian
  simp_rw [exponentialBarrier_second_direction, barrierRadius_second_direction,
    axis_norm, inner_axis]
  have hn : (x 0)^2 + (x 1)^2 + (x 2)^2 = ‖x‖ ^ 2 := by
    simpa only [Fin.sum_univ_three] using (EuclideanSpace.real_norm_sq_eq x).symm
  simp only [Fin.sum_univ_three]
  rw [← hn]
  field_simp [(barrierRadius_pos x).ne']
  ring

/-- Pointwise exterior supersolution, under precisely the local
potential inequality. Integrability and exterior comparison are not premises. -/
theorem exponentialBarrier_supersolution {A a μ : ℝ}
    (hA : 0 ≤ A) (ha : 0 < a) (U : ℝ³ → ℝ)
    (x : ℝ³) (hU : U x ≤ μ - a ^ 2) :
    0 ≤ -barrierLaplacian (exponentialBarrier A a) x +
      (μ - U x) * exponentialBarrier A a x := by
  rw [exponentialBarrier_laplacian]
  have hw := exponentialBarrier_nonneg hA a x
  have hratio : ‖x‖ ^ 2 / barrierRadius x ^ 2 ≤ 1 := by
    apply (div_le_one (pow_pos (barrierRadius_pos x) 2)).mpr
    rw [barrierRadius_sq]
    linarith
  have hd := mul_nonneg ha.le (barrierRadius_laplacian_pos x).le
  have hb : 0 ≤ a * barrierLaplacian barrierRadius x -
      a ^ 2 * (‖x‖ ^ 2 / barrierRadius x ^ 2) + μ - U x := by
    nlinarith [mul_nonneg (sq_nonneg a) (sub_nonneg.mpr hratio)]
  nlinarith [mul_nonneg hw hb]

end StrongCoupling.Pekar

end

section

open MeasureTheory Filter Set
open scoped ContDiff InnerProductSpace
namespace StrongCoupling.Pekar

lemma one_le_barrierRadius (x : ℝ³) :
    1 ≤ barrierRadius x := by
  have hp := barrierRadius_pos x
  have hs := barrierRadius_sq x
  nlinarith [sq_nonneg ‖x‖]

lemma barrierRadius_laplacian_le_three (x : ℝ³) :
    barrierLaplacian barrierRadius x ≤ 3 := by
  rw [barrierRadius_laplacian]
  apply (div_le_iff₀ (pow_pos (barrierRadius_pos x) 3)).mpr
  have hs := barrierRadius_sq x
  have h1 := one_le_barrierRadius x
  nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sq_nonneg (barrierRadius x))]

lemma norm_exponentialBarrier_laplacian_le (A : ℝ) {a : ℝ} (ha : 0 < a)
    (x : ℝ³) :
    ‖barrierLaplacian (exponentialBarrier A a) x‖ ≤
      (a ^ 2 + 3 * a) * ‖exponentialBarrier A a x‖ := by
  rw [exponentialBarrier_laplacian, norm_mul]
  have hr : 0 ≤ ‖x‖ ^ 2 / barrierRadius x ^ 2 := by positivity
  have hr1 : ‖x‖ ^ 2 / barrierRadius x ^ 2 ≤ 1 := by
    apply (div_le_one (pow_pos (barrierRadius_pos x) 2)).mpr
    rw [barrierRadius_sq]
    linarith
  have hb : ‖a ^ 2 * (‖x‖ ^ 2 / barrierRadius x ^ 2) -
      a * barrierLaplacian barrierRadius x‖ ≤ a ^ 2 + 3 * a := by
    calc
      _ ≤ ‖a ^ 2 * (‖x‖ ^ 2 / barrierRadius x ^ 2)‖ +
          ‖a * barrierLaplacian barrierRadius x‖ := norm_sub_le _ _
      _ = a ^ 2 * (‖x‖ ^ 2 / barrierRadius x ^ 2) +
          a * barrierLaplacian barrierRadius x := by
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg a) hr),
          Real.norm_of_nonneg (mul_nonneg ha.le (barrierRadius_laplacian_pos x).le)]
      _ ≤ _ := by
        have hd := mul_le_mul_of_nonneg_left (barrierRadius_laplacian_le_three x) ha.le
        nlinarith [hd, mul_nonneg (sq_nonneg a) (sub_nonneg.mpr hr1)]
  exact (mul_le_mul_of_nonneg_left hb (norm_nonneg _)).trans_eq (mul_comm _ _)

lemma exponentialBarrier_laplacian_continuous (A a : ℝ) :
    Continuous (barrierLaplacian (exponentialBarrier A a)) := by
  have he : barrierLaplacian (exponentialBarrier A a) =
      fun x => exponentialBarrier A a x *
        (a ^ 2 * (‖x‖ ^ 2 / barrierRadius x ^ 2) -
          a * ((3 + 2 * ‖x‖ ^ 2) / barrierRadius x ^ 3)) := by
    funext x
    rw [exponentialBarrier_laplacian, barrierRadius_laplacian]
  rw [he]
  have hs := barrierRadius_contDiff.continuous
  exact (exponentialBarrier_contDiff A a).continuous.mul
    ((continuous_const.mul ((continuous_norm.pow 2).div (hs.pow 2)
      (fun x => pow_ne_zero 2 (barrierRadius_pos x).ne'))).sub
      (continuous_const.mul ((continuous_const.add (continuous_const.mul (continuous_norm.pow 2))).div
        (hs.pow 3) (fun x => pow_ne_zero 3 (barrierRadius_pos x).ne'))))

lemma exponentialBarrier_laplacian_memLp_two (A : ℝ) {a : ℝ} (ha : 0 < a) :
    MemLp (barrierLaplacian (exponentialBarrier A a)) 2
      (volume : Measure ℝ³) :=
  (((exponentialBarrier_memLp_two A ha).norm).const_mul (a ^ 2 + 3 * a)).mono'
    (exponentialBarrier_laplacian_continuous A a).aestronglyMeasurable
    (Eventually.of_forall (norm_exponentialBarrier_laplacian_le A ha))

lemma exponentialBarrier_laplacian_complex_memLp_two (A : ℝ) {a : ℝ}
    (ha : 0 < a) : MemLp (fun x : ℝ³ =>
      (barrierLaplacian (exponentialBarrier A a) x : ℂ)) 2
      (volume : Measure ℝ³) :=
  (exponentialBarrier_laplacian_memLp_two A ha).ofReal

def barrierLaplacianClass (A : ℝ) {a : ℝ} (ha : 0 < a) : L²₃ :=
  (exponentialBarrier_laplacian_complex_memLp_two A ha).toLp
    (fun x : ℝ³ =>
      (barrierLaplacian (exponentialBarrier A a) x : ℂ))

lemma barrierLaplacianClass_ae (A : ℝ) {a : ℝ} (ha : 0 < a) :
    barrierLaplacianClass A ha =ᵐ[volume]
      fun x => (barrierLaplacian (exponentialBarrier A a) x : ℂ) := by
  unfold barrierLaplacianClass
  exact (exponentialBarrier_laplacian_complex_memLp_two A ha).coeFn_toLp

private def barrierFirst (A a : ℝ) (j : Fin 3) (x : ℝ³) : ℝ :=
  fderiv ℝ (exponentialBarrier A a) x (axis j)

private lemma barrierFirst_contDiff (A a : ℝ) (j : Fin 3) :
    ContDiff ℝ ∞ (barrierFirst A a j) := by
  have he : barrierFirst A a j = fun x : ℝ³ =>
      -a * exponentialBarrier A a x * (x j / barrierRadius x) := by
    funext x
    unfold barrierFirst
    rw [fderiv_exponentialBarrier_apply]
    simp [axis, EuclideanSpace.inner_single_right]
  rw [he]
  have hc : ContDiff ℝ ∞ (fun x : ℝ³ => x j) :=
    (EuclideanSpace.proj j : ℝ³ →L[ℝ] ℝ).contDiff
  exact (contDiff_const.mul (exponentialBarrier_contDiff A a)).mul
    (hc.div barrierRadius_contDiff (fun x => (barrierRadius_pos x).ne'))

private lemma barrierFirst_complex_fderiv (A a : ℝ) (j : Fin 3)
    (x : ℝ³) :
    fderiv ℝ (fun y => (barrierFirst A a j y : ℂ)) x (axis j) =
      (fderiv ℝ (barrierFirst A a j) x (axis j) : ℂ) := by
  have hf := (barrierFirst_contDiff A a j).differentiable (by simp) x
  exact congrArg (fun T : ℝ³ →L[ℝ] ℂ => T (axis j))
    (Complex.ofRealCLM.hasFDerivAt.comp x hf.hasFDerivAt).fderiv

private lemma barrierFirst_complex_contDiff (A a : ℝ) (j : Fin 3) :
    ContDiff ℝ ∞ (fun x => (barrierFirst A a j x : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp (barrierFirst_contDiff A a j)

private lemma barrier_compact_ibp (A a : ℝ) (j : Fin 3) (φ : Test) :
    (∫ x : ℝ³,
      (barrierFirst A a j x : ℂ) * fderiv ℝ φ.val x (axis j)) =
      -∫ x : ℝ³,
        (fderiv ℝ (barrierFirst A a j) x (axis j) : ℂ) * φ.val x := by
  let f : ℝ³ → ℂ := fun x => (barrierFirst A a j x : ℂ)
  have hf : ContDiff ℝ ∞ f := barrierFirst_complex_contDiff A a j
  have hdf := (hf.continuous_fderiv (by simp)).clm_apply
    (continuous_const : Continuous (fun _ : ℝ³ => axis j))
  have hdφ := ((φ.val.smooth 1).continuous_fderiv (by simp)).clm_apply
    (continuous_const : Continuous (fun _ : ℝ³ => axis j))
  have hi₁ : Integrable (fun x => fderiv ℝ f x (axis j) * φ.val x) volume :=
    (hdf.mul φ.val.continuous).integrable_of_hasCompactSupport φ.property.mul_left
  have hi₂ : Integrable (fun x => f x * fderiv ℝ φ.val x (axis j)) volume :=
    (hf.continuous.mul hdφ).integrable_of_hasCompactSupport
      ((φ.property.fderiv_apply ℝ (axis j)).mul_left)
  have hi₀ : Integrable (fun x => f x * φ.val x) volume :=
    (hf.continuous.mul φ.val.continuous).integrable_of_hasCompactSupport φ.property.mul_left
  have he := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hi₁ hi₂ hi₀
    (fun x _ => hf.differentiable (by simp) x)
    (fun x _ => (φ.val.smooth 1).differentiable (by simp) x)
  simpa only [f, barrierFirst_complex_fderiv] using he

theorem exponentialBarrier_compact_weak_laplacian (A : ℝ) {a : ℝ}
    (ha : 0 < a) (φ : Test) :
    ⟪gradientMap (exponentialBarrierSobolev A ha),
      gradientMap (ofTest 1 φ)⟫_ℂ =
      -⟪barrierLaplacianClass A ha, Test.toLp 2 φ⟫_ℂ := by
  have hpair (j : Fin 3) :
      ⟪(exponentialBarrierSobolev A ha).val (firstIndex j),
        Test.toLp 2 (Test.coordinateDerivative j φ)⟫_ℂ =
        ∫ x, (barrierFirst A a j x : ℂ) * fderiv ℝ φ.val x (axis j) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [exponentialBarrierSobolev_first_ae A ha j,
      Test.toLp_ae 2 (Test.coordinateDerivative j φ)] with x hx hy
    rw [hx, hy]
    simp only [RCLike.inner_apply', Complex.conj_ofReal]
    rfl
  have hlap : ⟪barrierLaplacianClass A ha, Test.toLp 2 φ⟫_ℂ =
      ∫ x, (barrierLaplacian (exponentialBarrier A a) x : ℂ) * φ.val x := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [barrierLaplacianClass_ae A ha,
      Test.toLp_ae 2 φ] with x hx hy
    rw [hx, hy]
    simp only [RCLike.inner_apply', Complex.conj_ofReal]
  rw [PiLp.inner_apply]
  simp_rw [gradientMap_apply, ofTest_first_coordinate, hpair,
    barrier_compact_ibp]
  rw [hlap, Finset.sum_neg_distrib]
  congr 1
  have hi (j : Fin 3) : Integrable (fun x : ℝ³ =>
      (fderiv ℝ (barrierFirst A a j) x (axis j) : ℂ) * φ.val x) volume := by
    have hc : Continuous (fun x : ℝ³ =>
        (fderiv ℝ (barrierFirst A a j) x (axis j) : ℂ)) :=
      Complex.continuous_ofReal.comp
        (((barrierFirst_contDiff A a j).continuous_fderiv (by simp)).clm_apply
          (continuous_const : Continuous (fun _ : ℝ³ => axis j)))
    exact (hc.mul φ.val.continuous).integrable_of_hasCompactSupport φ.property.mul_left
  rw [← integral_finsetSum _ (fun j _ => hi j)]
  apply integral_congr_ae
  filter_upwards [] with x
  simp [barrierLaplacian, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rfl

/-- Equality extends to every H¹ test by continuity of both L²
pairings and density of the compact core. -/
theorem exponentialBarrier_weak_laplacian (A : ℝ) {a : ℝ} (ha : 0 < a)
    (h : WeakSpace 1) :
    ⟪gradientMap (exponentialBarrierSobolev A ha), gradientMap h⟫_ℂ =
      -⟪barrierLaplacianClass A ha, h.val (MultiIndex.zero 1)⟫_ℂ := by
  have he := (denseRange_ofTest 1).equalizer
    (((innerSL ℂ (gradientMap (exponentialBarrierSobolev A ha))).comp
      gradientMap).continuous)
    ((((innerSL ℂ (barrierLaplacianClass A ha)).comp
      (coordinate 1 (MultiIndex.zero 1))).continuous).neg)
    (funext fun φ => by
      change ⟪gradientMap (exponentialBarrierSobolev A ha),
        gradientMap (ofTest 1 φ)⟫_ℂ =
        -⟪barrierLaplacianClass A ha,
          (ofTest 1 φ).val (MultiIndex.zero 1)⟫_ℂ
      rw [ofTest_zeroth]
      exact exponentialBarrier_compact_weak_laplacian A ha φ)
  exact congrFun he h

end StrongCoupling.Pekar

end

section

open MeasureTheory Filter Set
open scoped InnerProductSpace
namespace StrongCoupling.Pekar

lemma positivePart_zeroth_if_ae (f : RealWeakSpace 1) :
    (positivePart f).val (MultiIndex.zero 1) =ᵐ[volume]
      fun x => if 0 < (f.val (MultiIndex.zero 1) x).re then
        f.val (MultiIndex.zero 1) x else 0 := by
  filter_upwards [positivePart_zeroth_ae f,
    RealWeakSpace.coordinate_ae_real f (MultiIndex.zero 1)] with x hp hi
  rw [hp]
  by_cases hx : 0 < (f.val (MultiIndex.zero 1) x).re
  · rw [ite_eq_left hx, max_eq_left hx.le]
    apply Complex.ext <;> simp [hi]
  · rw [ite_eq_right hx, max_eq_right (le_of_not_gt hx)]
    exact Complex.ofReal_zero

lemma positivePart_value_inner_self (f : RealWeakSpace 1) :
    ⟪f.val (MultiIndex.zero 1),
      (positivePart f).val (MultiIndex.zero 1)⟫_ℂ =
    ⟪(positivePart f).val (MultiIndex.zero 1),
      (positivePart f).val (MultiIndex.zero 1)⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [positivePart_zeroth_if_ae f] with x hx
  rw [hx]
  split_ifs <;> simp

lemma positivePart_first_inner_self (f : RealWeakSpace 1) (j : Fin 3) :
    ⟪f.val (firstIndex j), (positivePart f).val (firstIndex j)⟫_ℂ =
    ⟪(positivePart f).val (firstIndex j),
      (positivePart f).val (firstIndex j)⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [positivePart_first_ae f j] with x hx
  rw [hx]
  split_ifs <;> simp

lemma positivePart_gradient_inner_self (f : RealWeakSpace 1) :
    ⟪gradientMap (RealWeakSpace.toComplex f),
      gradientMap (RealWeakSpace.toComplex (positivePart f))⟫_ℂ =
    ⟪gradientMap (RealWeakSpace.toComplex (positivePart f)),
      gradientMap (RealWeakSpace.toComplex (positivePart f))⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro j _
  simp only [gradientMap_apply, RealWeakSpace.toComplex_coordinate]
  exact positivePart_first_inner_self f j

lemma positivePart_value_inner_re (f : RealWeakSpace 1) :
    (⟪f.val (MultiIndex.zero 1),
      (positivePart f).val (MultiIndex.zero 1)⟫_ℂ).re =
      ‖(positivePart f).val (MultiIndex.zero 1)‖ ^ 2 := by
  rw [positivePart_value_inner_self]
  exact inner_self_eq_norm_sq (𝕜 := ℂ)
    ((positivePart f).val (MultiIndex.zero 1) : L²₃)

lemma positivePart_gradient_inner_re (f : RealWeakSpace 1) :
    (⟪gradientMap (RealWeakSpace.toComplex f),
      gradientMap (RealWeakSpace.toComplex (positivePart f))⟫_ℂ).re =
      ‖gradientMap (RealWeakSpace.toComplex (positivePart f))‖ ^ 2 := by
  rw [positivePart_gradient_inner_self]
  exact inner_self_eq_norm_sq (𝕜 := ℂ)
    (gradientMap (RealWeakSpace.toComplex (positivePart f)) :
      PiLp 2 (fun _ : Fin 3 => L²₃))

end StrongCoupling.Pekar

end
