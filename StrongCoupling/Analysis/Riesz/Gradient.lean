module

public import MathPhys.Analysis.Measure.Multiplier
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import StrongCoupling.Analysis.Riesz.Coulomb
public import StrongCoupling.Analysis.Riesz.Fourier
public import StrongCoupling.Analysis.Sobolev

/-!
# The isometric gradient of the Riesz potential
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2
open StrongCoupling.Analysis.Sobolev

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open MeasureTheory Filter Finset
open scoped InnerProductSpace ENNReal
namespace StrongCoupling.Analysis.Riesz

/-- The exact physical derivative symbol i k_j/|k|, totalized at zero. -/
def gradientSymbol (j : Fin 3) (k : ℝ³) : ℂ :=
  Complex.I * (k j : ℂ) * (‖k‖ : ℂ)⁻¹

lemma measurable_gradientSymbol (j : Fin 3) : Measurable (gradientSymbol j) := by
  have hc : Measurable (fun k : ℝ³ => Complex.I * (k j : ℂ)) := by
    simpa only [Pi.mul_def, Function.comp_def] using
      (measurable_const (a := Complex.I)).mul
        (Complex.measurable_ofReal.comp (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) j).measurable)
  have hn : Measurable (fun k : ℝ³ => (‖k‖ : ℂ)) := by
    simpa only [Function.comp_def] using Complex.measurable_ofReal.comp
      (measurable_norm : Measurable (fun k : ℝ³ => ‖k‖))
  have hi : Measurable (fun k : ℝ³ => (‖k‖ : ℂ)⁻¹) := hn.fun_inv
  change Measurable (fun k : ℝ³ => Complex.I * (k j : ℂ) * (‖k‖ : ℂ)⁻¹)
  simpa only [Pi.mul_def] using hc.mul hi

lemma norm_gradientSymbol_le_one (j : Fin 3) (k : ℝ³) :
    ‖gradientSymbol j k‖ ≤ 1 := by
  by_cases hk : k = 0
  · subst k
    simp [gradientSymbol]
  have hc : |k j| ≤ ‖k‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le k j
  change ‖Complex.I * (k j : ℂ) * (‖k‖ : ℂ)⁻¹‖ ≤ 1
  rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg k)]
  exact (mul_le_mul_of_nonneg_right hc (inv_nonneg.mpr (norm_nonneg k))).trans_eq
    (mul_inv_cancel₀ (norm_ne_zero_iff.mpr hk))

lemma sum_norm_sq_gradientSymbol {k : ℝ³} (hk : k ≠ 0) :
    (∑ j : Fin 3, ‖gradientSymbol j k‖ ^ 2) = 1 := by
  have he (j : Fin 3) : ‖gradientSymbol j k‖ ^ 2 = (k j) ^ 2 * (‖k‖⁻¹) ^ 2 := by
    simp only [gradientSymbol, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, norm_inv, abs_of_nonneg (norm_nonneg k), mul_pow, sq_abs]
  simp_rw [he]
  rw [← Finset.sum_mul, ← EuclideanSpace.real_norm_sq_eq, ← mul_pow,
    mul_inv_cancel₀ (norm_ne_zero_iff.mpr hk), one_pow]

/-- Each bounded component is inverse Fourier, multiplication, then Fourier. -/
def gradientComponent (j : Fin 3) : L²₃ →L[ℂ] L²₃ := by
  let M : L²₃ →L[ℂ] L²₃ :=
    boundedMultiplier (E := ℂ) (μ := (volume : Measure ℝ³))
      (gradientSymbol j) (measurable_gradientSymbol j)
      (Eventually.of_forall (norm_gradientSymbol_le_one j))
  exact (physicalFourier ℝ³ ℂ).symm.toLinearIsometry.toContinuousLinearMap.comp
    (M.comp (physicalFourier ℝ³ ℂ).toLinearIsometry.toContinuousLinearMap)

@[simp] lemma gradientComponent_apply (j : Fin 3) (u : L²₃) :
    gradientComponent j u = (physicalFourier ℝ³ ℂ).symm
      (boundedMultiplier (E := ℂ) (μ := (volume : Measure ℝ³))
        (gradientSymbol j) (measurable_gradientSymbol j)
        (Eventually.of_forall (norm_gradientSymbol_le_one j))
        ((physicalFourier ℝ³ ℂ) u)) := rfl

/-- The original finite L² Hilbert product receives the three derivatives. -/
def gradientOperator : L²₃ →L[ℂ]
    PiLp 2 (fun _ : Fin 3 => L²₃) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 3 => L²₃)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi gradientComponent)

@[simp] lemma gradientOperator_apply (u : L²₃) (j : Fin 3) :
    gradientOperator u j = gradientComponent j u := rfl

lemma physicalFourier_gradientComponent_ae (j : Fin 3) (u : L²₃) :
    (physicalFourier ℝ³ ℂ) (gradientComponent j u) =ᵐ[volume]
      (fun k => gradientSymbol j k * (physicalFourier ℝ³ ℂ) u k) := by
  rw [gradientComponent_apply, LinearIsometryEquiv.apply_symm_apply]
  simpa only [smul_eq_mul] using
    (boundedMultiplier_ae (gradientSymbol j) (measurable_gradientSymbol j)
      (Eventually.of_forall (norm_gradientSymbol_le_one j)) ((physicalFourier ℝ³ ℂ) u)).symm

/-- Exact energy preservation; the exceptional zero frequency is a null singleton. -/
theorem gradientOperator_norm_sq (u : L²₃) :
    ‖gradientOperator u‖ ^ 2 = ‖u‖ ^ 2 := by
  have hmem (j : Fin 3) : MemLp
      (fun k => gradientSymbol j k * (physicalFourier ℝ³ ℂ) u k) 2 volume :=
    (Lp.memLp ((physicalFourier ℝ³ ℂ) (gradientComponent j u))).ae_eq
      (physicalFourier_gradientComponent_ae j u)
  have hi (j : Fin 3) : Integrable
      (fun k => ‖gradientSymbol j k * (physicalFourier ℝ³ ℂ) u k‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (hmem j).aestronglyMeasurable).mp (hmem j)
  have hn (j : Fin 3) : ‖gradientComponent j u‖ ^ 2 =
      ∫ k, ‖gradientSymbol j k * (physicalFourier ℝ³ ℂ) u k‖ ^ 2 := by
    rw [← (physicalFourier ℝ³ ℂ).norm_map (gradientComponent j u), MathPhys.L2.norm_sq (𝕜 := ℂ)]
    apply integral_congr_ae
    exact (physicalFourier_gradientComponent_ae j u).mono
      (fun k hk => congrArg (fun z : ℂ => ‖z‖ ^ 2) hk)
  rw [PiLp.norm_sq_eq_of_L2]
  change (∑ j : Fin 3, ‖gradientComponent j u‖ ^ 2) = _
  simp_rw [hn]
  rw [← integral_finsetSum Finset.univ (fun j _ => hi j)]
  calc
    _ = ∫ k, ‖(physicalFourier ℝ³ ℂ) u k‖ ^ 2 := by
      apply integral_congr_ae
      have hzero : ∀ᵐ k : ℝ³ ∂volume, k ≠ 0 := by rw [ae_iff]; simp
      filter_upwards [hzero] with k hk
      simp only [norm_mul, mul_pow]
      rw [← Finset.sum_mul, sum_norm_sq_gradientSymbol hk, one_mul]
    _ = ‖(physicalFourier ℝ³ ℂ) u‖ ^ 2 := (MathPhys.L2.norm_sq (𝕜 := ℂ) _).symm
    _ = _ := by rw [(physicalFourier ℝ³ ℂ).norm_map]

theorem gradientOperator_norm (u : L²₃) :
    ‖gradientOperator u‖ = ‖u‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (gradientOperator_norm_sq u)

/-- Isometric view of the same bounded gradient map. -/
def gradientIsometry : L²₃ →ₗᵢ[ℂ]
    PiLp 2 (fun _ : Fin 3 => L²₃) where
  toLinearMap := gradientOperator.toLinearMap
  norm_map' := gradientOperator_norm

end StrongCoupling.Analysis.Riesz

end
