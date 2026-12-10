module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import StrongCoupling.Analysis.Oscillator.Moments
public import StrongCoupling.Analysis.Oscillator.Polynomial

/-!
# Completeness of the Hermite functions in complex L²
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Filter Polynomial
open scoped Topology

namespace StrongCoupling.Oscillator
open SchwartzMap

/-- The oscillator Gaussian remains square integrable under exponential weights. -/
theorem gaussian_exponential_memLp (a : ℝ) :
    MemLp (fun x : ℝ => Real.exp (-(x ^ 2 / 2) + a * |x|)) 2
      (volume : Measure ℝ) := by
  apply (memLp_two_iff_integrable_sq (by fun_prop)).mpr
  have hi := (integrable_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num)).const_mul
    (Real.exp (2 * a ^ 2))
  apply hi.mono' (by fun_prop)
  apply Eventually.of_forall
  intro x
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), pow_two,
    ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hx : |x| ^ 2 = x ^ 2 := sq_abs x
  nlinarith [sq_nonneg (|x| - 2 * a)]

/-- Multiplication by the positive oscillator Gaussian preserves L². -/
theorem gaussianWeighted_memLp {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume : Measure ℝ)) :
    MemLp (fun x : ℝ => f x * (gaussian x : ℂ)) 2
      (volume : Measure ℝ) := by
  apply hf.of_le (hf.aestronglyMeasurable.mul (by fun_prop))
  apply Eventually.of_forall
  intro x
  change ‖f x * (gaussian x : ℂ)‖ ≤ ‖f x‖
  rw [gaussian_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  apply mul_le_of_le_one_right (norm_nonneg _)
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))

/-- A Gaussian-weighted L² function is integrable against every exponential weight. -/
theorem gaussianWeighted_exponential_integrable {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume : Measure ℝ)) (a : ℝ) :
    Integrable (fun x : ℝ => ‖f x * (gaussian x : ℂ)‖ *
      Real.exp (a * |x|)) volume := by
  have hi := hf.norm.integrable_mul (gaussian_exponential_memLp a)
  convert hi using 1
  funext x
  simp only [Pi.mul_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    gaussian_apply, abs_of_pos (Real.exp_pos _), Real.exp_add]
  ring

/-- In particular, a Gaussian-weighted L² function belongs to L¹. -/
theorem gaussianWeighted_integrable {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume : Measure ℝ)) :
    Integrable (fun x : ℝ => f x * (gaussian x : ℂ)) volume := by
  apply integrable_norm_iff (hf.aestronglyMeasurable.mul (by fun_prop)) |>.mp
  change Integrable (fun x => ‖f x * (gaussian x : ℂ)‖) volume
  simpa only [zero_mul, Real.exp_zero, mul_one] using
    gaussianWeighted_exponential_integrable hf 0

private theorem polynomial_temperate (p : ℝ[X]) :
    (fun x : ℝ => p.eval x).HasTemperateGrowth := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [show (fun x : ℝ => (p + q).eval x) =
      ((fun x => p.eval x) + (fun x => q.eval x)) by funext x; simp]
    exact hp.add hq
  | monomial n a => simp only [Polynomial.eval_monomial]; fun_prop

/-- Polynomial multiples of the Gaussian as Schwartz functions. -/
noncomputable def polynomialGaussian (p : ℝ[X]) : SchwartzMap ℝ ℝ :=
  smulLeftCLM ℝ (fun x : ℝ => p.eval x) gaussian

@[simp] theorem polynomialGaussian_apply (p : ℝ[X]) (x : ℝ) :
    polynomialGaussian p x = p.eval x * gaussian x :=
  smulLeftCLM_apply_apply (polynomial_temperate p) _ _

/-- Hölder's inequality gives integrability of the weighted moments. -/
theorem gaussianWeighted_polynomial_integrable {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume : Measure ℝ)) (p : ℝ[X]) :
    Integrable (fun x : ℝ => ((p.eval x : ℝ) : ℂ) *
      (f x * (gaussian x : ℂ))) volume := by
  have hi := (postcompCLM Complex.ofRealCLM (polynomialGaussian p)).memLp 2
  have hprod := hi.integrable_mul hf
  convert hprod using 1
  funext x
  simp only [postcompCLM_apply, Complex.ofRealCLM_apply, polynomialGaussian_apply,
    Complex.ofReal_mul, Pi.mul_apply]
  ring

/-- The linear functional of Gaussian-weighted polynomial moments. -/
noncomputable def gaussianMomentFunctional (f : ℝ → ℂ)
    (hf : MemLp f 2 (volume : Measure ℝ)) : ℝ[X] →ₗ[ℝ] ℂ where
  toFun p := ∫ x : ℝ, ((p.eval x : ℝ) : ℂ) * (f x * (gaussian x : ℂ))
  map_add' p q := by
    simp only [Polynomial.eval_add, Complex.ofReal_add, add_mul]
    exact integral_add (gaussianWeighted_polynomial_integrable hf p)
      (gaussianWeighted_polynomial_integrable hf q)
  map_smul' a p := by
    simp only [Polynomial.eval_smul, smul_eq_mul, Complex.ofReal_mul]
    change (∫ x : ℝ, ((a : ℂ) * ((p.eval x : ℝ) : ℂ)) *
      (f x * (gaussian x : ℂ))) =
      (a : ℂ) * (∫ x : ℝ, ((p.eval x : ℝ) : ℂ) *
        (f x * (gaussian x : ℂ)))
    rw [← integral_const_mul]
    congr 1
    funext x
    ring

/-- Orthogonality to one Hermite function makes the corresponding integral vanish. -/
theorem hermite_orthogonality_integral (f : Lp ℂ 2 (volume : Measure ℝ)) (n : ℕ)
    (h : inner ℂ (hermiteL2 n) f = 0) :
    (∫ x : ℝ, ((hermiteFunction n x : ℝ) : ℂ) * f x) = 0 := by
  rw [L2.inner_def] at h
  convert h using 1
  apply integral_congr_ae
  filter_upwards [(complexHermiteFunction n).coeFn_toLp 2 volume] with x hx
  change ((hermiteFunction n x : ℝ) : ℂ) * f x =
    inner ℂ ((complexHermiteFunction n).toLp 2 volume x) (f x)
  rw [hx]
  simp only [complexHermiteFunction, postcompCLM_apply, Complex.ofRealCLM_apply,
    RCLike.inner_apply', Complex.conj_ofReal]

/-- Orthogonality to every Hermite function forces all Gaussian-weighted polynomial moments to
vanish. Fourier uniqueness and strict positivity of the Gaussian give the conclusion. -/
theorem eq_zero_of_inner_hermiteL2 (f : Lp ℂ 2 (volume : Measure ℝ))
    (horth : ∀ n : ℕ, inner ℂ (hermiteL2 n) f = 0) : f = 0 := by
  let hf : MemLp (f : ℝ → ℂ) 2 (volume : Measure ℝ) := Lp.memLp f
  let F := gaussianMomentFunctional (f : ℝ → ℂ) hf
  have hp (n : ℕ) : F (hermiteFactor n) = 0 := by
    change (∫ x : ℝ, (((hermiteFactor n).eval x : ℝ) : ℂ) *
      (f x * (gaussian x : ℂ))) = 0
    convert hermite_orthogonality_integral f n (horth n) using 1
    congr 1
    funext x
    rw [hermiteFunction_eq_polynomial_mul_gaussian]
    push_cast
    ring
  have hker : Submodule.span ℝ (Set.range hermiteFactor) ≤
      LinearMap.ker F := by
    apply Submodule.span_le.mpr
    rintro p ⟨n, rfl⟩
    exact hp n
  rw [span_hermiteFactor] at hker
  have hm (n : ℕ) :
      (∫ x : ℝ, (x : ℂ) ^ n * (f x * (gaussian x : ℂ))) = 0 := by
    have h := hker (show (Polynomial.X ^ n : ℝ[X]) ∈ ⊤ from Submodule.mem_top)
    change F (Polynomial.X ^ n) = 0 at h
    simpa only [F, gaussianMomentFunctional, LinearMap.coe_mk, AddHom.coe_mk,
      Polynomial.eval_pow, Polynomial.eval_X, Complex.ofReal_pow] using h
  have hmi (n : ℕ) : Integrable
      (fun x : ℝ => (x : ℂ) ^ n * (f x * (gaussian x : ℂ))) volume := by
    simpa only [Polynomial.eval_pow, Polynomial.eval_X, Complex.ofReal_pow] using
      gaussianWeighted_polynomial_integrable hf (Polynomial.X ^ n)
  have hz := ae_eq_zero_of_exponential_moments
    (fun x : ℝ => f x * (gaussian x : ℂ))
    (gaussianWeighted_integrable hf)
    (fun a _ => gaussianWeighted_exponential_integrable hf a) hmi hm
  apply Lp.ext
  filter_upwards [hz, Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with x hx hzero
  rw [hzero]
  change f x * (gaussian x : ℂ) = 0 at hx
  exact (mul_eq_zero.mp hx).resolve_right (Complex.ofReal_ne_zero.mpr
    (Real.exp_ne_zero _))

/-- The Hermite Hilbert basis of complex L². -/
noncomputable def hermiteHilbertBasis : HilbertBasis ℕ ℂ (Lp ℂ 2 (volume : Measure ℝ)) :=
  HilbertBasis.mkOfOrthogonalEqBot orthonormal_hermiteL2 (by
    apply bot_unique
    intro f hf
    change f = 0
    apply eq_zero_of_inner_hermiteL2
    intro n
    exact (Submodule.mem_orthogonal _ _).mp hf _ (Submodule.subset_span ⟨n, rfl⟩))

@[simp] theorem hermiteHilbertBasis_apply (n : ℕ) :
    hermiteHilbertBasis n = hermiteL2 n :=
  congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot _ _) n

end StrongCoupling.Oscillator

namespace StrongCoupling.Oscillator
open Polynomial

noncomputable section

/-- Hermite factors as a sequence of complex polynomials. -/
def complexHermiteFactorSequence : Sequence ℂ where
  elems' n := (hermiteFactor n).map Complex.ofRealHom
  degree_eq' n := by rw [degree_map, degree_hermiteFactor]

/-- Complex polynomial-Gaussian representatives. -/
def complexHermiteFactorFunction : ℂ[X] →ₗ[ℂ] (ℝ → ℂ) where
  toFun p x := p.eval (x : ℂ) * (gaussian x : ℂ)
  map_add' p q := by ext x; simp [add_mul]
  map_smul' a p := by ext x; simp [mul_assoc]

end
end StrongCoupling.Oscillator

namespace StrongCoupling.Oscillator
open SchwartzMap

/-- The first n + 1 Hermite functions span all complex polynomials of degree at most n times the
Gaussian. -/
theorem span_complexHermiteFunction_degreeLE (n : ℕ) :
    Submodule.span ℂ ((fun j => (complexHermiteFunction j : ℝ → ℂ)) '' Set.Iic n) =
      (Polynomial.degreeLE ℂ n).map complexHermiteFactorFunction := by
  have hs := complexHermiteFactorSequence.span_degreeLE
    (m := n) (fun j _ => isUnit_iff_ne_zero.mpr
      (Polynomial.leadingCoeff_ne_zero.mpr
        (complexHermiteFactorSequence.ne_zero j)))
  rw [← hs, Submodule.map_span, Set.image_image]
  congr 1
  congr 1
  funext j x
  simp only [complexHermiteFunction, postcompCLM_apply, Complex.ofRealCLM_apply,
    complexHermiteFactorFunction, LinearMap.coe_mk, AddHom.coe_mk,
    complexHermiteFactorSequence, Polynomial.eval_map,
    hermiteFunction_eq_polynomial_mul_gaussian,
    Complex.ofReal_mul]
  congr 1
  exact (Polynomial.eval₂_at_apply Complex.ofRealHom x).symm

end StrongCoupling.Oscillator
