module

public import MathPhys.Analysis.Measure.Multiplier
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import StrongCoupling.Analysis.Riesz.Coulomb
public import StrongCoupling.Analysis.Riesz.Fourier
public import StrongCoupling.Analysis.Sobolev

/-!
# Spherical coordinates in three dimensions
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2
open StrongCoupling.Analysis.Sobolev

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open Set Matrix
open scoped ContDiff

namespace StrongCoupling.Analysis.Riesz

/-- The exact open chart domain in radius, height fraction, and azimuth order. -/
def spatialPolarDomain : Set ℝ³ :=
  {p | 0 < p 0 ∧ -1 < p 1 ∧ p 1 < 1 ∧ -Real.pi < p 2 ∧ p 2 < Real.pi}

lemma isOpen_spatialPolarDomain : IsOpen spatialPolarDomain := by
  change IsOpen ({p : ℝ³ | 0 < p 0} ∩
    ({p : ℝ³ | -1 < p 1} ∩
      ({p : ℝ³ | p 1 < 1} ∩
        ({p : ℝ³ | -Real.pi < p 2} ∩
          {p : ℝ³ | p 2 < Real.pi}))))
  have hc (i : Fin 3) : Continuous (fun p : ℝ³ => p i) :=
    (EuclideanSpace.proj i : ℝ³ →L[ℝ] ℝ).continuous
  exact (isOpen_lt continuous_const (hc 0)).inter
    ((isOpen_lt continuous_const (hc 1)).inter
      ((isOpen_lt (hc 1) continuous_const).inter
        ((isOpen_lt continuous_const (hc 2)).inter
          (isOpen_lt (hc 2) continuous_const))))

lemma spatialPolar_sqrt_arg_pos {p : ℝ³}
    (hp : p ∈ spatialPolarDomain) : 0 < 1 - (p 1) ^ 2 := by
  have hprod := mul_pos (sub_pos.mpr hp.2.2.1) (by linarith [hp.2.1] : 0 < 1 + p 1)
  nlinarith

/-- The chart takes values in the Euclidean `PiLp` carrier. -/
def spatialPolarChart (p : ℝ³) : ℝ³ :=
  WithLp.toLp 2 ![p 0 * Real.sqrt (1 - (p 1) ^ 2) * Real.cos (p 2),
    p 0 * Real.sqrt (1 - (p 1) ^ 2) * Real.sin (p 2), p 0 * p 1]

/-- Rows of the differential; its columns are the source's `(r,u,θ)` columns. -/
def spatialPolarMatrix (p : ℝ³) : Matrix (Fin 3) (Fin 3) ℝ :=
  let q := Real.sqrt (1 - (p 1) ^ 2)
  !![q * Real.cos (p 2), -(p 0) * p 1 * Real.cos (p 2) / q,
      -(p 0) * q * Real.sin (p 2);
    q * Real.sin (p 2), -(p 0) * p 1 * Real.sin (p 2) / q,
      p 0 * q * Real.cos (p 2);
    p 1, p 0, 0]

/-- The differential is a continuous linear map on that same Euclidean space. -/
def spatialPolarDerivative (p : ℝ³) :
    ℝ³ →L[ℝ] ℝ³ :=
  (spatialPolarMatrix p).toEuclideanLin.toContinuousLinearMap

lemma spatialPolarDerivative_apply (p v : ℝ³) (i : Fin 3) :
    spatialPolarDerivative p v i = ∑ j : Fin 3, spatialPolarMatrix p i j * v j := by
  simp [spatialPolarDerivative, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

lemma hasStrictFDerivAt_spatialPolarChart {p : ℝ³}
    (hp : p ∈ spatialPolarDomain) :
    HasStrictFDerivAt spatialPolarChart (spatialPolarDerivative p) p := by
  have hcoord (i : Fin 3) : HasStrictFDerivAt
      (fun y : ℝ³ => y i)
      (EuclideanSpace.proj i : ℝ³ →L[ℝ] ℝ) p :=
    (EuclideanSpace.proj i : ℝ³ →L[ℝ] ℝ).hasStrictFDerivAt
  have harg := spatialPolar_sqrt_arg_pos hp
  have hqne : Real.sqrt (1 - (p 1) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr harg).ne'
  have hq := (((hcoord 1).pow 2).const_sub 1).sqrt harg.ne'
  have h0 := ((hcoord 0).mul hq).mul ((hcoord 2).cos)
  have h1 := ((hcoord 0).mul hq).mul ((hcoord 2).sin)
  have h2 := (hcoord 0).mul (hcoord 1)
  apply (hasStrictFDerivAt_piLp (p := 2)).mpr
  intro i
  fin_cases i
  · change HasStrictFDerivAt
      (fun y : ℝ³ => y 0 * Real.sqrt (1 - (y 1) ^ 2) * Real.cos (y 2)) _ p
    refine h0.congr_fderiv ?_
    ext v
    simp [ContinuousLinearMap.comp_apply, spatialPolarDerivative_apply, spatialPolarMatrix,
      Fin.sum_univ_three, EuclideanSpace.proj, div_eq_mul_inv]
    field_simp [hqne]
    ring
  · change HasStrictFDerivAt
      (fun y : ℝ³ => y 0 * Real.sqrt (1 - (y 1) ^ 2) * Real.sin (y 2)) _ p
    refine h1.congr_fderiv ?_
    ext v
    simp [ContinuousLinearMap.comp_apply, spatialPolarDerivative_apply, spatialPolarMatrix,
      Fin.sum_univ_three, EuclideanSpace.proj, div_eq_mul_inv]
    field_simp [hqne]
    ring
  · change HasStrictFDerivAt (fun y : ℝ³ => y 0 * y 1) _ p
    refine h2.congr_fderiv ?_
    ext v
    simp [ContinuousLinearMap.comp_apply, spatialPolarDerivative_apply, spatialPolarMatrix,
      Fin.sum_univ_three, EuclideanSpace.proj]
    ring

lemma hasFDerivAt_spatialPolarChart {p : ℝ³}
    (hp : p ∈ spatialPolarDomain) :
    HasFDerivAt spatialPolarChart (spatialPolarDerivative p) p :=
  (hasStrictFDerivAt_spatialPolarChart hp).hasFDerivAt

lemma contDiffAt_spatialPolarChart {p : ℝ³}
    (hp : p ∈ spatialPolarDomain) : ContDiffAt ℝ ∞ spatialPolarChart p := by
  have hc (i : Fin 3) : ContDiffAt ℝ ∞ (fun y : ℝ³ => y i) p :=
    contDiffAt_piLp_apply 2
  have hq := (contDiffAt_const.sub ((hc 1).pow 2)).sqrt (spatialPolar_sqrt_arg_pos hp).ne'
  apply (contDiffAt_piLp (p := 2)).mpr
  intro i
  fin_cases i
  · exact ((hc 0).mul hq).mul (hc 2).cos
  · exact ((hc 0).mul hq).mul (hc 2).sin
  · exact (hc 0).mul (hc 1)

lemma contDiffOn_spatialPolarChart : ContDiffOn ℝ ∞ spatialPolarChart spatialPolarDomain :=
  fun _ hp => (contDiffAt_spatialPolarChart hp).contDiffWithinAt

/-- The radius column is `(q cos θ, q sin θ, u)`. -/
lemma spatialPolarDerivative_radius (p : ℝ³) :
    spatialPolarDerivative p (EuclideanSpace.single 0 1) =
      WithLp.toLp 2 ![Real.sqrt (1 - (p 1) ^ 2) * Real.cos (p 2),
        Real.sqrt (1 - (p 1) ^ 2) * Real.sin (p 2), p 1] := by
  ext i
  fin_cases i <;> simp [spatialPolarDerivative_apply, spatialPolarMatrix]

/-- The height-fraction column is `r(-u cos θ/q, -u sin θ/q, 1)`. -/
lemma spatialPolarDerivative_height (p : ℝ³) :
    spatialPolarDerivative p (EuclideanSpace.single 1 1) =
      p 0 • WithLp.toLp 2 ![-(p 1) * Real.cos (p 2) / Real.sqrt (1 - (p 1) ^ 2),
        -(p 1) * Real.sin (p 2) / Real.sqrt (1 - (p 1) ^ 2), (1 : ℝ)] := by
  ext i
  fin_cases i <;> simp [spatialPolarDerivative_apply, spatialPolarMatrix,
    div_eq_mul_inv] <;> ring

/-- The azimuth column is `r(-q sin θ, q cos θ, 0)`. -/
lemma spatialPolarDerivative_azimuth (p : ℝ³) :
    spatialPolarDerivative p (EuclideanSpace.single 2 1) =
      p 0 • WithLp.toLp 2 ![-Real.sqrt (1 - (p 1) ^ 2) * Real.sin (p 2),
        Real.sqrt (1 - (p 1) ^ 2) * Real.cos (p 2), (0 : ℝ)] := by
  ext i
  fin_cases i <;> simp [spatialPolarDerivative_apply, spatialPolarMatrix] <;> ring

lemma det_spatialPolarMatrix {p : ℝ³} (hp : p ∈ spatialPolarDomain) :
    (spatialPolarMatrix p).det = -(p 0) ^ 2 := by
  have harg := spatialPolar_sqrt_arg_pos hp
  have hqne : Real.sqrt (1 - (p 1) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr harg).ne'
  have he : (spatialPolarMatrix p).det =
      -(p 0) ^ 2 * ((Real.sqrt (1 - (p 1) ^ 2)) ^ 2 + (p 1) ^ 2) *
        ((Real.sin (p 2)) ^ 2 + (Real.cos (p 2)) ^ 2) := by
    rw [Matrix.det_fin_three]
    dsimp [spatialPolarMatrix]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hqne]
    ring
  rw [he, Real.sq_sqrt harg.le, Real.sin_sq_add_cos_sq]
  ring

lemma det_spatialPolarDerivative {p : ℝ³}
    (hp : p ∈ spatialPolarDomain) :
    LinearMap.det (spatialPolarDerivative p).toLinearMap = -(p 0) ^ 2 := by
  change LinearMap.det (spatialPolarMatrix p).toEuclideanLin = _
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin]
  exact det_spatialPolarMatrix hp

lemma abs_det_spatialPolarDerivative {p : ℝ³}
    (hp : p ∈ spatialPolarDomain) :
    |LinearMap.det (spatialPolarDerivative p).toLinearMap| = (p 0) ^ 2 := by
  rw [det_spatialPolarDerivative hp, abs_neg, abs_of_nonneg (sq_nonneg _)]

lemma det_fderiv_spatialPolarChart {p : ℝ³}
    (hp : p ∈ spatialPolarDomain) :
    LinearMap.det (fderiv ℝ spatialPolarChart p).toLinearMap = -(p 0) ^ 2 := by
  rw [(hasFDerivAt_spatialPolarChart hp).fderiv]
  exact det_spatialPolarDerivative hp

end StrongCoupling.Analysis.Riesz

end

section

open Set

namespace StrongCoupling.Analysis.Riesz

/-- The radius is recovered by the ordinary Euclidean norm on the chart domain. -/
lemma norm_spatialPolarChart {p : ℝ³} (hp : p ∈ spatialPolarDomain) :
    ‖spatialPolarChart p‖ = p 0 := by
  have harg := spatialPolar_sqrt_arg_pos hp
  have he : ‖spatialPolarChart p‖ ^ 2 =
      (p 0) ^ 2 * ((Real.sqrt (1 - (p 1) ^ 2)) ^ 2 *
        ((Real.cos (p 2)) ^ 2 + (Real.sin (p 2)) ^ 2) + (p 1) ^ 2) := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    dsimp [spatialPolarChart]
    ring
  apply (sq_eq_sq₀ (norm_nonneg _) hp.1.le).mp
  rw [he, Real.cos_sq_add_sin_sq, Real.sq_sqrt harg.le]
  ring

lemma spatialPolarChart_eq_radius {p q : ℝ³}
    (hp : p ∈ spatialPolarDomain) (hq : q ∈ spatialPolarDomain)
    (he : spatialPolarChart p = spatialPolarChart q) : p 0 = q 0 := by
  simpa only [norm_spatialPolarChart hp, norm_spatialPolarChart hq] using congrArg norm he

lemma spatialPolarChart_eq_height {p q : ℝ³}
    (hp : p ∈ spatialPolarDomain) (hq : q ∈ spatialPolarDomain)
    (he : spatialPolarChart p = spatialPolarChart q) : p 1 = q 1 := by
  have hr := spatialPolarChart_eq_radius hp hq he
  have hz := congrArg (fun x : ℝ³ => x 2) he
  change p 0 * p 1 = q 0 * q 1 at hz
  rw [← hr] at hz
  exact mul_left_cancel₀ hp.1.ne' hz

/-- Both trigonometric coordinates are recovered, not just one of them. -/
lemma spatialPolarChart_eq_cos_sin {p q : ℝ³}
    (hp : p ∈ spatialPolarDomain) (hq : q ∈ spatialPolarDomain)
    (he : spatialPolarChart p = spatialPolarChart q) :
    Real.cos (p 2) = Real.cos (q 2) ∧ Real.sin (p 2) = Real.sin (q 2) := by
  have hr := spatialPolarChart_eq_radius hp hq he
  have hu := spatialPolarChart_eq_height hp hq he
  have hfactor : p 0 * Real.sqrt (1 - (p 1) ^ 2) ≠ 0 :=
    mul_ne_zero hp.1.ne' (Real.sqrt_pos.mpr (spatialPolar_sqrt_arg_pos hp)).ne'
  constructor
  · have hx := congrArg (fun x : ℝ³ => x 0) he
    change p 0 * Real.sqrt (1 - (p 1) ^ 2) * Real.cos (p 2) =
      q 0 * Real.sqrt (1 - (q 1) ^ 2) * Real.cos (q 2) at hx
    rw [← hr, ← hu] at hx
    exact mul_left_cancel₀ hfactor hx
  · have hx := congrArg (fun x : ℝ³ => x 1) he
    change p 0 * Real.sqrt (1 - (p 1) ^ 2) * Real.sin (p 2) =
      q 0 * Real.sqrt (1 - (q 1) ^ 2) * Real.sin (q 2) at hx
    rw [← hr, ← hu] at hx
    exact mul_left_cancel₀ hfactor hx

/-- Principal-argument uniqueness uses exactly the source azimuth interval. -/
lemma spatialPolarChart_eq_azimuth {p q : ℝ³}
    (hp : p ∈ spatialPolarDomain) (hq : q ∈ spatialPolarDomain)
    (he : spatialPolarChart p = spatialPolarChart q) : p 2 = q 2 := by
  obtain ⟨hc, hs⟩ := spatialPolarChart_eq_cos_sin hp hq he
  have hz : (Real.cos (p 2) : ℂ) + (Real.sin (p 2) : ℂ) * Complex.I =
      (Real.cos (q 2) : ℂ) + (Real.sin (q 2) : ℂ) * Complex.I := by rw [hc, hs]
  have ha := congrArg Complex.arg hz
  simp only [Complex.ofReal_cos, Complex.ofReal_sin] at ha
  rw [Complex.arg_cos_add_sin_mul_I ⟨hp.2.2.2.1, hp.2.2.2.2.le⟩,
    Complex.arg_cos_add_sin_mul_I ⟨hq.2.2.2.1, hq.2.2.2.2.le⟩] at ha
  exact ha

/-- Injectivity holds on the exact open Euclidean chart domain. -/
theorem injOn_spatialPolarChart : Set.InjOn spatialPolarChart spatialPolarDomain := by
  intro p hp q hq he
  ext i
  fin_cases i
  · exact spatialPolarChart_eq_radius hp hq he
  · exact spatialPolarChart_eq_height hp hq he
  · exact spatialPolarChart_eq_azimuth hp hq he

end StrongCoupling.Analysis.Riesz

end

section

open Set

namespace StrongCoupling.Analysis.Riesz

/-- The source's excluded half-plane, including the vertical axis. -/
def spatialPolarCut : Set ℝ³ := {x | x 1 = 0 ∧ x 0 ≤ 0}

/-- The first two spatial coordinates, regarded as one complex number. -/
def spatialHorizontalComplex (x : ℝ³) : ℂ :=
  (x 0 : ℂ) + (x 1 : ℂ) * Complex.I

@[simp] lemma spatialHorizontalComplex_re (x : ℝ³) :
    (spatialHorizontalComplex x).re = x 0 := by simp [spatialHorizontalComplex]
@[simp] lemma spatialHorizontalComplex_im (x : ℝ³) :
    (spatialHorizontalComplex x).im = x 1 := by simp [spatialHorizontalComplex]

lemma spatialHorizontalComplex_ne_zero {x : ℝ³}
    (hx : x ∉ spatialPolarCut) : spatialHorizontalComplex x ≠ 0 := by
  intro hz
  have hre := congrArg Complex.re hz
  have him := congrArg Complex.im hz
  simp only [spatialHorizontalComplex_re, spatialHorizontalComplex_im,
    Complex.zero_re, Complex.zero_im] at hre him
  exact hx ⟨him, hre.le⟩

lemma norm_sq_spatialHorizontalComplex (x : ℝ³) :
    ‖x‖ ^ 2 = ‖spatialHorizontalComplex x‖ ^ 2 + (x 2) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Complex.sq_norm,
    Complex.normSq_apply, spatialHorizontalComplex_re, spatialHorizontalComplex_im]
  ring

lemma norm_pos_of_not_mem_spatialPolarCut {x : ℝ³}
    (hx : x ∉ spatialPolarCut) : 0 < ‖x‖ := by
  have hz := norm_pos_iff.mpr (spatialHorizontalComplex_ne_zero hx)
  have he := norm_sq_spatialHorizontalComplex x
  nlinarith [sq_pos_of_pos hz, sq_nonneg (x 2), norm_nonneg x]

lemma abs_height_lt_norm_of_not_mem_spatialPolarCut {x : ℝ³}
    (hx : x ∉ spatialPolarCut) : |x 2| < ‖x‖ := by
  have hz := norm_pos_iff.mpr (spatialHorizontalComplex_ne_zero hx)
  have he := norm_sq_spatialHorizontalComplex x
  apply (sq_lt_sq₀ (abs_nonneg _) (norm_nonneg _)).mp
  rw [sq_abs]
  nlinarith [sq_pos_of_pos hz]

/-- Radius, normalized height, and principal azimuth, on the E3 carrier. -/
def spatialPolarInverse (x : ℝ³) : ℝ³ :=
  WithLp.toLp 2 ![‖x‖, x 2 / ‖x‖, Complex.arg (spatialHorizontalComplex x)]

lemma spatialPolarInverse_mem_domain {x : ℝ³}
    (hx : x ∉ spatialPolarCut) : spatialPolarInverse x ∈ spatialPolarDomain := by
  have hr := norm_pos_of_not_mem_spatialPolarCut hx
  have hu : |x 2 / ‖x‖| < 1 := by
    rw [abs_div, abs_of_nonneg (norm_nonneg x)]
    exact (div_lt_one hr).mpr (abs_height_lt_norm_of_not_mem_spatialPolarCut hx)
  change 0 < ‖x‖ ∧ -1 < x 2 / ‖x‖ ∧ x 2 / ‖x‖ < 1 ∧
    -Real.pi < Complex.arg (spatialHorizontalComplex x) ∧
      Complex.arg (spatialHorizontalComplex x) < Real.pi
  refine ⟨hr, (abs_lt.mp hu).1, (abs_lt.mp hu).2, Complex.neg_pi_lt_arg _, ?_⟩
  apply Complex.arg_lt_pi_iff.mpr
  by_cases him : x 1 = 0
  · left
    have hre : 0 < x 0 := lt_of_not_ge (fun hle => hx ⟨him, hle⟩)
    simpa only [spatialHorizontalComplex_re] using hre.le
  · right
    simpa only [spatialHorizontalComplex_im] using him

/-- The horizontal norm is the radius times the source square-root factor. -/
lemma spatialPolar_radial_factor {x : ℝ³}
    (hx : x ∉ spatialPolarCut) :
    ‖x‖ * Real.sqrt (1 - (x 2 / ‖x‖) ^ 2) = ‖spatialHorizontalComplex x‖ := by
  have hr := norm_pos_of_not_mem_spatialPolarCut hx
  have harg := spatialPolar_sqrt_arg_pos (spatialPolarInverse_mem_domain hx)
  change 0 < 1 - (x 2 / ‖x‖) ^ 2 at harg
  have he := norm_sq_spatialHorizontalComplex x
  have hroot : ‖spatialHorizontalComplex x‖ / ‖x‖ =
      Real.sqrt (1 - (x 2 / ‖x‖) ^ 2) := by
    apply (sq_eq_sq₀ (div_nonneg (norm_nonneg _) hr.le) (Real.sqrt_nonneg _)).mp
    rw [div_pow, Real.sq_sqrt harg.le, div_pow]
    field_simp [hr.ne']
    nlinarith [he]
  rw [← hroot]
  field_simp [hr.ne']

/-- The proposed inverse reconstructs every point outside the excluded half-plane. -/
lemma spatialPolarChart_inverse {x : ℝ³}
    (hx : x ∉ spatialPolarCut) : spatialPolarChart (spatialPolarInverse x) = x := by
  have hz := spatialHorizontalComplex_ne_zero hx
  have hnz := norm_ne_zero_iff.mpr hz
  have hr := (norm_pos_of_not_mem_spatialPolarCut hx).ne'
  have hf := spatialPolar_radial_factor hx
  ext i
  fin_cases i
  · change ‖x‖ * Real.sqrt (1 - (x 2 / ‖x‖) ^ 2) *
      Real.cos (Complex.arg (spatialHorizontalComplex x)) = x 0
    rw [hf, Complex.cos_arg hz, spatialHorizontalComplex_re]
    field_simp [hnz]
  · change ‖x‖ * Real.sqrt (1 - (x 2 / ‖x‖) ^ 2) *
      Real.sin (Complex.arg (spatialHorizontalComplex x)) = x 1
    rw [hf, Complex.sin_arg, spatialHorizontalComplex_im]
    field_simp [hnz]
  · change ‖x‖ * (x 2 / ‖x‖) = x 2
    field_simp [hr]

lemma spatialPolarChart_not_mem_cut {p : ℝ³}
    (hp : p ∈ spatialPolarDomain) : spatialPolarChart p ∉ spatialPolarCut := by
  intro hcut
  have hfactor : 0 < p 0 * Real.sqrt (1 - (p 1) ^ 2) :=
    mul_pos hp.1 (Real.sqrt_pos.mpr (spatialPolar_sqrt_arg_pos hp))
  have hy : p 0 * Real.sqrt (1 - (p 1) ^ 2) * Real.sin (p 2) = 0 := hcut.1
  have hs : Real.sin (p 2) = 0 := (mul_eq_zero.mp hy).resolve_left hfactor.ne'
  have htheta : p 2 = 0 :=
    (Real.sin_eq_zero_iff_of_lt_of_lt hp.2.2.2.1 hp.2.2.2.2).mp hs
  have hpos : 0 < spatialPolarChart p 0 := by
    change 0 < p 0 * Real.sqrt (1 - (p 1) ^ 2) * Real.cos (p 2)
    rw [htheta, Real.cos_zero, mul_one]
    exact hfactor
  exact (not_le_of_gt hpos) hcut.2

/-- Exactly the source image: the complement of `x₁ = 0, x₀ ≤ 0`. -/
theorem image_spatialPolarChart :
    spatialPolarChart '' spatialPolarDomain = spatialPolarCutᶜ := by
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact spatialPolarChart_not_mem_cut hp
  · intro hx
    exact ⟨spatialPolarInverse x, spatialPolarInverse_mem_domain hx,
      spatialPolarChart_inverse hx⟩

lemma spatialPolarInverse_chart {p : ℝ³}
    (hp : p ∈ spatialPolarDomain) : spatialPolarInverse (spatialPolarChart p) = p := by
  apply injOn_spatialPolarChart
    (spatialPolarInverse_mem_domain (spatialPolarChart_not_mem_cut hp)) hp
  exact spatialPolarChart_inverse (spatialPolarChart_not_mem_cut hp)

end StrongCoupling.Analysis.Riesz

end
