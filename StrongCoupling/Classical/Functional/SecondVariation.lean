module

public import MathPhys.Analysis.Measure.Multiplier
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import StrongCoupling.Analysis.Riesz
public import StrongCoupling.Analysis.Riesz.Homogeneous
public import StrongCoupling.Analysis.Sobolev
public import StrongCoupling.Analysis.Sobolev.Embedding
public import StrongCoupling.Analysis.Sobolev.WeakGraph
public import StrongCoupling.Classical.Functional.Basic
public import StrongCoupling.Classical.Functional.CrossDensity
public import StrongCoupling.Classical.Functional.Infimum
public import StrongCoupling.Classical.Functional.Polarization
public import StrongCoupling.Classical.Functional.Scaling
public import StrongCoupling.Classical.Functional.Virial
public import StrongCoupling.Classical.Reflection.FirstVariation

/-!
# The constrained electronic and joint second variations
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
open scoped InnerProductSpace Topology
namespace StrongCoupling.Pekar

private lemma real_affine_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x y : E) (t : ℝ) :
    ‖x + t • y‖ ^ 2 = ‖x‖ ^ 2 + 2 * t * ⟪x, y⟫_ℝ + t ^ 2 * ‖y‖ ^ 2 := by
  rw [norm_add_sq_real, norm_smul, real_inner_smul_right]
  simp only [mul_pow, Real.norm_eq_abs, sq_abs]
  ring

private lemma real_quadratic_curve_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x y z : E) (t : ℝ) :
    ‖x + (2 * t) • y + (t ^ 2) • z‖ ^ 2 =
      ‖x‖ ^ 2 + 4 * t * ⟪x, y⟫_ℝ +
        t ^ 2 * (2 * ⟪x, z⟫_ℝ + 4 * ‖y‖ ^ 2) +
        4 * t ^ 3 * ⟪y, z⟫_ℝ + t ^ 4 * ‖z‖ ^ 2 := by
  rw [norm_add_sq_real, norm_add_sq_real, norm_smul, norm_smul]
  simp only [inner_add_left, real_inner_smul_left, real_inner_smul_right,
    Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- The first-variation coefficient, expressed with the real Hilbert
pairings of the gradient and Riesz fields. -/
def electronVariationLinear (u h : WeakSpace 1) : ℝ :=
  2 * ⟪gradientMap u, gradientMap h⟫_ℝ -
    4 * ⟪optimalField u, crossDensityField u h⟫_ℝ

/-- The quadratic coefficient before mass-constraint correction. -/
def electronVariationQuadratic (u h : WeakSpace 1) : ℝ :=
  gradientNorm h ^ 2 - 2 * ⟪optimalField u, optimalField h⟫_ℝ -
    4 * ‖crossDensityField u h‖ ^ 2

/-- Exact finite quartic expansion on the complex H¹ carrier. -/
theorem electronEnergy_real_quartic (u h : WeakSpace 1) (t : ℝ) :
    electronEnergy (u + t • h) = electronEnergy u +
      t * electronVariationLinear u h + t ^ 2 * electronVariationQuadratic u h -
      4 * t ^ 3 * ⟪crossDensityField u h, optimalField h⟫_ℝ -
      t ^ 4 * ‖optimalField h‖ ^ 2 := by
  have hg : gradientMap (u + t • h) =
      gradientMap u + t • gradientMap h := by
    rw [map_add]
    exact congrArg (fun z => gradientMap u + z)
      ((gradientMap.restrictScalars ℝ).map_smul t h)
  unfold electronEnergy electronVariationLinear electronVariationQuadratic
  simp_rw [← gradientMap_norm]
  rw [hg, optimalField_real_variation, real_affine_norm_sq,
    real_quadratic_curve_norm_sq]
  ring

/-- The second-variation quotient is its genuine quadratic coefficient;
no differentiability or Hessian identity is taken as an assumption. -/
theorem electronEnergy_second_variation (u h : WeakSpace 1) :
    Tendsto (fun t : ℝ => (electronEnergy (u + t • h) - electronEnergy u -
        t * electronVariationLinear u h) / t ^ 2)
      (nhdsWithin 0 ({0} : Set ℝ)ᶜ) (𝓝 (electronVariationQuadratic u h)) := by
  let Q := electronVariationQuadratic u h
  let R := ⟪crossDensityField u h, optimalField h⟫_ℝ
  let D := ‖optimalField h‖ ^ 2
  have hc : Continuous (fun t : ℝ => Q - 4 * t * R - t ^ 2 * D) := by fun_prop
  have ht : Tendsto (fun t : ℝ => Q - 4 * t * R - t ^ 2 * D) (𝓝 0) (𝓝 Q) := by
    simpa only [mul_zero, zero_mul, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero] using
      hc.tendsto (0 : ℝ)
  apply (ht.mono_left inf_le_left).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht0
  have htne : t ≠ 0 := by simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using ht0
  rw [electronEnergy_real_quartic]
  dsimp [Q, R, D]
  field_simp [htne]
  ring

end StrongCoupling.Pekar

end

section

open MeasureTheory Filter Set
open scoped InnerProductSpace Topology
namespace StrongCoupling.Pekar

def normalizedTangent (u h : WeakSpace 1) (t : ℝ) : WeakSpace 1 :=
  (Real.sqrt (1 + ‖h.val (MultiIndex.zero 1)‖ ^ 2 * t ^ 2))⁻¹ • (u + t • h)

lemma normalizedTangent_den_pos (h : WeakSpace 1) (t : ℝ) :
    0 < 1 + ‖h.val (MultiIndex.zero 1)‖ ^ 2 * t ^ 2 := by positivity

/-- The source normalization, using real tangent orthogonality. -/
theorem normalizedTangent_mass (u h : WeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (horth : ⟪u.val (MultiIndex.zero 1), h.val (MultiIndex.zero 1)⟫_ℝ = 0)
    (t : ℝ) : ‖(normalizedTangent u h t).val (MultiIndex.zero 1)‖ ^ 2 = 1 := by
  let A := 1 + ‖h.val (MultiIndex.zero 1)‖ ^ 2 * t ^ 2
  have hA : 0 < A := normalizedTangent_den_pos h t
  have hlin : ‖u.val (MultiIndex.zero 1) + t • h.val (MultiIndex.zero 1)‖ ^ 2 = A := by
    rw [norm_add_sq_real, norm_smul, real_inner_smul_right, hmass, horth]
    simp only [Real.norm_eq_abs, mul_pow, sq_abs, mul_zero, add_zero]
    dsimp [A]
    ring
  have hc : ((Real.sqrt A)⁻¹) ^ 2 = A⁻¹ := by rw [inv_pow, Real.sq_sqrt hA.le]
  change ‖(Real.sqrt A)⁻¹ •
    (u.val (MultiIndex.zero 1) + t • h.val (MultiIndex.zero 1))‖ ^ 2 = 1
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hc, hlin, inv_mul_cancel₀ hA.ne']

/-- Exact rational energy identity, before using any minimizer properties. -/
lemma normalizedTangent_energy (u h : WeakSpace 1) (t : ℝ) :
    electronEnergy (normalizedTangent u h t) =
      (electronEnergy (u + t • h) +
        ‖h.val (MultiIndex.zero 1)‖ ^ 2 * t ^ 2 * gradientNorm (u + t • h) ^ 2) /
      (1 + ‖h.val (MultiIndex.zero 1)‖ ^ 2 * t ^ 2) ^ 2 := by
  let A := 1 + ‖h.val (MultiIndex.zero 1)‖ ^ 2 * t ^ 2
  have hA : 0 < A := normalizedTangent_den_pos h t
  have hc : ((Real.sqrt A)⁻¹) ^ 2 = A⁻¹ := by rw [inv_pow, Real.sq_sqrt hA.le]
  have hc4 : ((Real.sqrt A)⁻¹) ^ 4 = (A ^ 2)⁻¹ := by
    calc
      _ = (((Real.sqrt A)⁻¹) ^ 2) ^ 2 := by ring
      _ = _ := by rw [hc, inv_pow]
  unfold normalizedTangent
  rw [electronEnergy_real_smul]
  change ((Real.sqrt A)⁻¹) ^ 2 * gradientNorm (u + t • h) ^ 2 -
      ((Real.sqrt A)⁻¹) ^ 4 * ‖optimalField (u + t • h)‖ ^ 2 = _
  rw [hc, hc4]
  unfold electronEnergy
  dsimp [A]
  field_simp [(normalizedTangent_den_pos h t).ne']
  ring

/-- The mass correction to the genuine second variation, prior to imposing
stationarity or the virial identity. -/
theorem normalizedTangent_second_remainder (u h : WeakSpace 1) :
    Tendsto (fun t : ℝ => (electronEnergy (normalizedTangent u h t) -
        electronEnergy u - t * electronVariationLinear u h) / t ^ 2)
      (nhdsWithin 0 ({0} : Set ℝ)ᶜ)
      (𝓝 (electronVariationQuadratic u h + ‖h.val (MultiIndex.zero 1)‖ ^ 2 *
        gradientNorm u ^ 2 - 2 * ‖h.val (MultiIndex.zero 1)‖ ^ 2 * electronEnergy u)) := by
  let s := ‖h.val (MultiIndex.zero 1)‖ ^ 2
  let l : Filter ℝ := nhdsWithin 0 ({0} : Set ℝ)ᶜ
  let q := fun t : ℝ => (electronEnergy (u + t • h) - electronEnergy u -
    t * electronVariationLinear u h) / t ^ 2
  let k := fun t : ℝ => s * gradientNorm (u + t • h) ^ 2 -
    (2 * s + s ^ 2 * t ^ 2) * electronEnergy u -
    (2 * s * t + s ^ 2 * t ^ 3) * electronVariationLinear u h
  have hTc : Continuous (fun t : ℝ => gradientNorm (u + t • h) ^ 2) :=
    (continuous_gradientNorm.comp (continuous_const.add (continuous_id.smul continuous_const))).pow 2
  have hkc : Continuous k := by dsimp [k]; fun_prop
  have hkt : Tendsto k l (𝓝 (s * gradientNorm u ^ 2 - 2 * s * electronEnergy u)) := by
    simpa only [l, nhdsWithin, k, mul_zero, zero_mul, add_zero, sub_zero, zero_smul,
      zero_pow (by decide : (2 : ℕ) ≠ 0), zero_pow (by decide : (3 : ℕ) ≠ 0)] using
      (hkc.tendsto (0 : ℝ)).mono_left inf_le_left
  have hdc : Continuous (fun t : ℝ => (1 + s * t ^ 2) ^ 2) := by fun_prop
  have hdt : Tendsto (fun t : ℝ => (1 + s * t ^ 2) ^ 2) l (𝓝 1) := by
    simpa only [l, nhdsWithin, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, add_zero, one_pow] using
      (hdc.tendsto (0 : ℝ)).mono_left inf_le_left
  have hq : Tendsto q l (𝓝 (electronVariationQuadratic u h)) :=
    electronEnergy_second_variation u h
  have ht := (hq.add hkt).div hdt (by norm_num : (1 : ℝ) ≠ 0)
  have ht' : Tendsto (fun t : ℝ => (q t + k t) / (1 + s * t ^ 2) ^ 2) l
      (𝓝 (electronVariationQuadratic u h + s * gradientNorm u ^ 2 -
        2 * s * electronEnergy u)) := by simpa only [Pi.div_def, Pi.add_def, div_one, add_sub_assoc] using ht
  apply ht'.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht0
  have htne : t ≠ 0 := by simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using ht0
  rw [normalizedTangent_energy]
  dsimp [q, k, s]
  field_simp [htne, (normalizedTangent_den_pos h t).ne']
  ring

private lemma real_complex_inner_bridge {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [InnerProductSpace ℂ E] (x y : E) :
    ⟪x, y⟫_ℝ = (⟪x, y⟫_ℂ).re := by
  have hr := norm_add_sq_real x y
  have hc := norm_add_sq (𝕜 := ℂ) x y
  change ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + 2 * (⟪x, y⟫_ℂ).re + ‖y‖ ^ 2 at hc
  linarith

/-- At a minimizer the tangent linear coefficient vanishes. -/
lemma minimizer_tangent_linear_zero (u h : WeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy u = massEnergy 1)
    (horth : ⟪u.val (MultiIndex.zero 1), h.val (MultiIndex.zero 1)⟫_ℝ = 0) :
    electronVariationLinear u h = 0 := by
  have hs := stationarity_of_minimizer u hmass henergy h
  have horth' : (⟪u.val (MultiIndex.zero 1), h.val (MultiIndex.zero 1)⟫_ℂ).re = 0 := by
    rw [← real_complex_inner_bridge]
    exact horth
  rw [horth', mul_zero] at hs
  unfold electronVariationLinear
  rw [real_complex_inner_bridge, real_complex_inner_bridge]
  change 2 * (⟪gradientMap u, gradientMap h⟫_ℂ).re -
    4 * (⟪optimalField u, crossDensityField u h⟫_ℂ).re = 0
  linarith

/-- The exact constrained electron quadratic form, including the source
multiplier 3 e(1), is obtained by normalized variations. -/
theorem minimizer_normalized_second_variation (u h : WeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy u = massEnergy 1)
    (horth : ⟪u.val (MultiIndex.zero 1), h.val (MultiIndex.zero 1)⟫_ℝ = 0) :
    Tendsto (fun t : ℝ => (electronEnergy (normalizedTangent u h t) - massEnergy 1) / t ^ 2)
      (nhdsWithin 0 ({0} : Set ℝ)ᶜ)
      (𝓝 (electronVariationQuadratic u h -
        3 * massEnergy 1 * ‖h.val (MultiIndex.zero 1)‖ ^ 2)) := by
  have ht := normalizedTangent_second_remainder u h
  rw [minimizer_tangent_linear_zero u h hmass henergy horth] at ht
  simp only [mul_zero, sub_zero] at ht
  rw [henergy, minimizer_kinetic_energy u hmass henergy] at ht
  convert ht using 1
  ring_nf

/-- Positivity follows from global constrained minimality. -/
theorem minimizer_constrained_quadratic_nonneg (u h : WeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy u = massEnergy 1)
    (horth : ⟪u.val (MultiIndex.zero 1), h.val (MultiIndex.zero 1)⟫_ℝ = 0) :
    0 ≤ electronVariationQuadratic u h -
      3 * massEnergy 1 * ‖h.val (MultiIndex.zero 1)‖ ^ 2 := by
  apply ge_of_tendsto (minimizer_normalized_second_variation u h hmass henergy horth)
  exact Eventually.of_forall (fun t => div_nonneg
    (sub_nonneg.mpr (massEnergy_le (normalizedTangent_mass u h hmass horth t))) (sq_nonneg t))

end StrongCoupling.Pekar

end

section

open MeasureTheory Filter Set
open scoped InnerProductSpace Topology
namespace StrongCoupling.Pekar

lemma normalizedTangent_densityField (u h : WeakSpace 1) (t : ℝ) :
    optimalField (normalizedTangent u h t) =
      (1 + ‖h.val (MultiIndex.zero 1)‖ ^ 2 * t ^ 2)⁻¹ •
        optimalField (u + t • h) := by
  let A := 1 + ‖h.val (MultiIndex.zero 1)‖ ^ 2 * t ^ 2
  have hA : 0 < A := normalizedTangent_den_pos h t
  have hc : ((Real.sqrt A)⁻¹) ^ 2 = A⁻¹ := by rw [inv_pow, Real.sq_sqrt hA.le]
  unfold normalizedTangent
  rw [optimalField_real_smul]
  change (((((Real.sqrt A)⁻¹) ^ 2 : ℝ) : ℂ)) • optimalField (u + t • h) =
    A⁻¹ • optimalField (u + t • h)
  rw [hc]
  exact (RCLike.real_smul_eq_coe_smul (K := ℂ) A⁻¹ _).symm

/-- Normalization has no first-order effect on the density curve. -/
theorem hasDerivAt_normalizedTangent_densityField (u h : WeakSpace 1) :
    HasDerivAt (fun t : ℝ => optimalField (normalizedTangent u h t))
      ((2 : ℝ) • crossDensityField u h) 0 := by
  let s := ‖h.val (MultiIndex.zero 1)‖ ^ 2
  have hA : HasDerivAt (fun t : ℝ => 1 + s * t ^ 2) (0 : ℝ) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).pow 2).const_mul s).const_add 1
  have hc : HasDerivAt (fun t : ℝ => (1 + s * t ^ 2)⁻¹) (0 : ℝ) 0 := by
    simpa [Pi.inv_def] using hA.inv (by simp)
  have heq : (fun t : ℝ => optimalField (normalizedTangent u h t)) =
      (fun t => (1 + s * t ^ 2)⁻¹ • optimalField (u + t • h)) := by
    funext t
    exact normalizedTangent_densityField u h t
  rw [heq]
  simpa only [Pi.smul_def', zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, add_zero,
    inv_one, one_smul, zero_smul] using
      hc.smul (hasDerivAt_optimalField_real_variation u h)

/-- The field-square contribution to the normalized joint Hessian is an
L² norm limit, not a formal vector Taylor expansion. -/
theorem normalized_field_square_second_variation
    (u h : WeakSpace 1) (η : L²₃) :
    Tendsto (fun t : ℝ => ‖optimalField u + t • η -
        optimalField (normalizedTangent u h t)‖ ^ 2 / t ^ 2)
      (nhdsWithin 0 ({0} : Set ℝ)ᶜ)
      (𝓝 (‖η - (2 : ℝ) • crossDensityField u h‖ ^ 2)) := by
  let d := fun t : ℝ => optimalField u + t • η -
    optimalField (normalizedTangent u h t)
  have hd : HasDerivAt d (η - (2 : ℝ) • crossDensityField u h) 0 := by
    simpa only [d, Pi.add_def, Pi.sub_def, Pi.smul_def, id_eq, zero_add, one_smul] using
      ((hasDerivAt_const (0 : ℝ) (optimalField u)).add
        ((hasDerivAt_id (0 : ℝ)).smul_const η)).sub
          (hasDerivAt_normalizedTangent_densityField u h)
  have h0 : d 0 = 0 := by simp [d, normalizedTangent]
  have hs : Tendsto (fun t : ℝ => t⁻¹ • d t) (nhdsWithin 0 ({0} : Set ℝ)ᶜ)
      (𝓝 (η - (2 : ℝ) • crossDensityField u h)) := by
    simpa only [zero_add, h0, sub_zero] using hd.tendsto_slope_zero
  have hn := hs.norm.pow 2
  simpa only [d, Function.comp_def, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    inv_pow, div_eq_mul_inv, mul_comm] using hn

/-- The exact normalized joint limit, before any operator square completion. -/
theorem minimizer_joint_second_variation (u h : WeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy u = massEnergy 1)
    (horth : ⟪u.val (MultiIndex.zero 1), h.val (MultiIndex.zero 1)⟫_ℝ = 0)
    (η : L²₃) :
    Tendsto (fun t : ℝ => (electronEnergy (normalizedTangent u h t) +
        ‖optimalField u + t • η - optimalField (normalizedTangent u h t)‖ ^ 2 -
        massEnergy 1) / t ^ 2)
      (nhdsWithin 0 ({0} : Set ℝ)ᶜ)
      (𝓝 (electronVariationQuadratic u h -
        3 * massEnergy 1 * ‖h.val (MultiIndex.zero 1)‖ ^ 2 +
        ‖η - (2 : ℝ) • crossDensityField u h‖ ^ 2)) := by
  have ht := (minimizer_normalized_second_variation u h hmass henergy horth).add
    (normalized_field_square_second_variation u h η)
  apply ht.congr'
  exact Eventually.of_forall (fun t => by ring)

/-- Expanding the field square cancels exactly the density-map square in
the electron quadratic coefficient. All fields are the Riesz images. -/
lemma joint_quadratic_square_identity (u h : WeakSpace 1) (η : L²₃) :
    electronVariationQuadratic u h -
        3 * massEnergy 1 * ‖h.val (MultiIndex.zero 1)‖ ^ 2 +
        ‖η - (2 : ℝ) • crossDensityField u h‖ ^ 2 =
      gradientNorm h ^ 2 - 3 * massEnergy 1 * ‖h.val (MultiIndex.zero 1)‖ ^ 2 -
        2 * ⟪optimalField u, optimalField h⟫_ℝ + ‖η‖ ^ 2 -
        4 * ⟪η, crossDensityField u h⟫_ℝ := by
  unfold electronVariationQuadratic
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul]
  norm_num
  ring

theorem minimizer_joint_quadratic_nonneg (u h : WeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy u = massEnergy 1)
    (horth : ⟪u.val (MultiIndex.zero 1), h.val (MultiIndex.zero 1)⟫_ℝ = 0)
    (η : L²₃) :
    0 ≤ electronVariationQuadratic u h -
      3 * massEnergy 1 * ‖h.val (MultiIndex.zero 1)‖ ^ 2 +
      ‖η - (2 : ℝ) • crossDensityField u h‖ ^ 2 :=
  add_nonneg (minimizer_constrained_quadratic_nonneg u h hmass henergy horth) (sq_nonneg _)

end StrongCoupling.Pekar

end
