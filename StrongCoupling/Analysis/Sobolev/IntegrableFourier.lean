module

public import MathPhys.Analysis.Fourier.Physical
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import StrongCoupling.Analysis.Riesz.Representation
public import StrongCoupling.Analysis.Riesz.Transform
public import StrongCoupling.Analysis.Sobolev
public import StrongCoupling.Analysis.Sobolev.InverseDerivatives
public import StrongCoupling.Analysis.Sobolev.WeightIntegral
public import StrongCoupling.Analysis.Sobolev.Weights

/-!
# Integrable Fourier transforms and moments from Sobolev bounds
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2
open StrongCoupling.Analysis.Riesz

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open MeasureTheory Filter
open scoped Topology ENNReal
namespace StrongCoupling.Analysis.Sobolev

def inverseQuadraticFourierWeight (k : ℝ³) : ℝ := (1 + ‖k‖ ^ 2)⁻¹

lemma inverseQuadraticFourierWeight_nonneg (k : ℝ³) :
    0 ≤ inverseQuadraticFourierWeight k := inv_nonneg.mpr (by positivity)

lemma inverseQuadraticFourierWeight_memLp :
    MemLp inverseQuadraticFourierWeight 2 (volume : Measure ℝ³) := by
  have hc : Continuous inverseQuadraticFourierWeight :=
    (continuous_const.add (continuous_norm.pow 2)).inv₀
      (fun k : ℝ³ => by change 1 + ‖k‖ ^ 2 ≠ 0; positivity)
  apply (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
  apply integrable_inverseQuadraticWeightSq.congr
  exact Eventually.of_forall (fun k => by
    change ((1 + ‖k‖ ^ 2) ^ 2)⁻¹ = ‖(1 + ‖k‖ ^ 2)⁻¹‖ ^ 2
    simp only [Real.norm_eq_abs, sq_abs, inv_pow])

lemma weightedFourier_two (u : L²₃) (k : ℝ³) :
    weightedFourier 2 u k = ((1 + ‖k‖ ^ 2 : ℝ) : ℂ) * (physicalFourier ℝ³ ℂ) u k := by
  unfold weightedFourier polynomialWeight
  norm_num

lemma norm_fourier_factor_quadraticWeight (u : L²₃) (k : ℝ³) :
    ‖(physicalFourier ℝ³ ℂ) u k‖ =
      inverseQuadraticFourierWeight k * ‖weightedFourier 2 u k‖ := by
  have hB : 0 < 1 + ‖k‖ ^ 2 := by positivity
  rw [weightedFourier_two, norm_mul, Complex.norm_real, Real.norm_of_nonneg hB.le]
  simp only [inverseQuadraticFourierWeight, ← mul_assoc, inv_mul_cancel₀ hB.ne', one_mul]

/-- Cauchy--Schwarz with the reciprocal weight gives Fourier integrability. -/
lemma integrable_fourier_of_weighted_two (u : L²₃)
    (hw : MemLp (weightedFourier 2 u) 2 volume) :
    Integrable ((physicalFourier ℝ³ ℂ) u) volume := by
  have hp : MemLp (fun k => inverseQuadraticFourierWeight k * ‖weightedFourier 2 u k‖)
      1 volume := inverseQuadraticFourierWeight_memLp.fun_mul hw.norm
  have hi := memLp_one_iff_integrable.mp hp
  apply hi.mono' (Lp.memLp ((physicalFourier ℝ³ ℂ) u)).aestronglyMeasurable
  exact Eventually.of_forall (fun k => (norm_fourier_factor_quadraticWeight u k).le)

/-- The reciprocal weight has squared L² norm π², giving the constant π. -/
theorem integral_norm_fourier_le_pi_weighted (u : L²₃)
    (hw : MemLp (weightedFourier 2 u) 2 volume) :
    (∫ k, ‖(physicalFourier ℝ³ ℂ) u k‖ ∂volume) ≤
      Real.pi * ‖hw.toLp (weightedFourier 2 u)‖ := by
  have hK : MemLp inverseQuadraticFourierWeight (ENNReal.ofReal (2 : ℝ)) volume := by
    simpa only [ENNReal.ofReal_ofNat] using inverseQuadraticFourierWeight_memLp
  have hW : MemLp (fun k => ‖weightedFourier 2 u k‖)
      (ENNReal.ofReal (2 : ℝ)) volume := by
    simpa only [ENNReal.ofReal_ofNat] using hw.norm
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Eventually.of_forall inverseQuadraticFourierWeight_nonneg)
    (Eventually.of_forall (fun k => norm_nonneg (weightedFourier 2 u k))) hK hW
  simp only [Real.rpow_two] at hh
  have hKi : (∫ k, inverseQuadraticFourierWeight k ^ 2 ∂volume) = Real.pi ^ 2 := by
    simpa only [inverseQuadraticFourierWeight, inv_pow] using integral_inverseQuadraticWeightSq
  have hWi : (∫ k, ‖weightedFourier 2 u k‖ ^ 2 ∂volume) =
      ‖hw.toLp (weightedFourier 2 u)‖ ^ 2 := by
    rw [MathPhys.L2.norm_sq (𝕜 := ℂ)]
    apply integral_congr_ae
    filter_upwards [hw.coeFn_toLp] with k hk
    rw [hk]
  rw [hKi, hWi, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
    Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs, abs_of_pos Real.pi_pos,
    abs_of_nonneg (norm_nonneg _)] at hh
  calc
    _ = ∫ k, inverseQuadraticFourierWeight k * ‖weightedFourier 2 u k‖ ∂volume :=
      integral_congr_ae (Eventually.of_forall (norm_fourier_factor_quadraticWeight u))
    _ ≤ _ := hh

lemma orderTwo_fourier_integrable (g : WeakSpace 2) :
    Integrable ((physicalFourier ℝ³ ℂ) (g.val (MultiIndex.zero 2))) volume :=
  integrable_fourier_of_weighted_two _
    ((exists_weakSpace_iff_weightedFourier 2 _).mp ⟨g, rfl⟩)

/-- The H2 class has its continuous inverse-integral representative vanishing at infinity. -/
theorem orderTwo_continuous_representative (g : WeakSpace 2) :
    ∃ f : ℝ³ → ℂ, Continuous f ∧
      Tendsto f (cocompact ℝ³) (𝓝 0) ∧
      f =ᵐ[volume] (g.val (MultiIndex.zero 2) : ℝ³ → ℂ) := by
  let u := g.val (MultiIndex.zero 2)
  let f := inverseFourierIntegral ((physicalFourier ℝ³ ℂ) u)
  have hi := orderTwo_fourier_integrable g
  refine ⟨f, (inverseFourierIntegral_continuous_vanishes _ hi).1,
    (inverseFourierIntegral_continuous_vanishes _ hi).2, ?_⟩
  have he := inverseFourierIntegral_compat ((physicalFourier ℝ³ ℂ) u) hi
    (Lp.memLp ((physicalFourier ℝ³ ℂ) u))
  rw [Lp.toLp_coeFn, LinearIsometryEquiv.symm_apply_apply] at he
  exact he

end StrongCoupling.Analysis.Sobolev

end

section

open MeasureTheory Filter
open scoped Topology
namespace StrongCoupling.Analysis.Sobolev

lemma norm_pow_le_polynomialWeight {j n : ℕ} (hjn : j ≤ n)
    (k : ℝ³) : ‖k‖ ^ j ≤ polynomialWeight n k := by
  have hB : 1 ≤ 1 + ‖k‖ ^ 2 := by nlinarith [sq_nonneg ‖k‖]
  have hpow : (‖k‖ ^ j) ^ 2 ≤ (1 + ‖k‖ ^ 2) ^ n := by
    calc
      _ = (‖k‖ ^ 2) ^ j := by ring
      _ ≤ (1 + ‖k‖ ^ 2) ^ j := pow_le_pow_left₀ (sq_nonneg _) (by linarith) j
      _ ≤ _ := pow_le_pow_right₀ hB hjn
  rw [← polynomialWeight_sq] at hpow
  nlinarith [pow_nonneg (norm_nonneg k) j, polynomialWeight_nonneg n k]

lemma polynomialWeight_add_two (n : ℕ) (k : ℝ³) :
    polynomialWeight (n + 2) k = (1 + ‖k‖ ^ 2) * polynomialWeight n k := by
  unfold polynomialWeight
  have he : ((n + 2 : ℕ) : ℝ) / 2 = 1 + (n : ℝ) / 2 := by push_cast; ring
  rw [he, Real.rpow_add (by positivity : 0 < 1 + ‖k‖ ^ 2), Real.rpow_one]

lemma quadraticWeight_mul_weightedFourier_norm (n : ℕ) (u : L²₃)
    (k : ℝ³) :
    inverseQuadraticFourierWeight k * ‖weightedFourier (n + 2) u k‖ =
      polynomialWeight n k * ‖(physicalFourier ℝ³ ℂ) u k‖ := by
  rw [weightedFourier, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (polynomialWeight_nonneg _ _), polynomialWeight_add_two]
  unfold inverseQuadraticFourierWeight
  rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (by positivity : (1 + ‖k‖ ^ 2 : ℝ) ≠ 0), one_mul]

/-- Every radial moment through n is integrable for the H^(n+2) Fourier representative. -/
theorem integrable_fourier_norm_moment {n j : ℕ} (hjn : j ≤ n)
    (g : WeakSpace (n + 2)) :
    Integrable (fun k => ‖k‖ ^ j *
      ‖(physicalFourier ℝ³ ℂ) (g.val (MultiIndex.zero (n + 2))) k‖) volume := by
  let u := g.val (MultiIndex.zero (n + 2))
  have hw : MemLp (weightedFourier (n + 2) u) 2 volume :=
    (exists_weakSpace_iff_weightedFourier (n + 2) u).mp ⟨g, rfl⟩
  have hp : MemLp (fun k => inverseQuadraticFourierWeight k *
      ‖weightedFourier (n + 2) u k‖) 1 volume :=
    inverseQuadraticFourierWeight_memLp.fun_mul hw.norm
  apply (memLp_one_iff_integrable.mp hp).mono'
    ((continuous_norm.pow j).aestronglyMeasurable.mul (Lp.memLp ((physicalFourier ℝ³ ℂ) u)).norm.aestronglyMeasurable)
  exact Eventually.of_forall (fun k => by
    change ‖‖k‖ ^ j * ‖(physicalFourier ℝ³ ℂ) u k‖‖ ≤
      inverseQuadraticFourierWeight k * ‖weightedFourier (n + 2) u k‖
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖k‖ ^ j * ‖(physicalFourier ℝ³ ℂ) u k‖),
      quadraticWeight_mul_weightedFourier_norm]
    exact mul_le_mul_of_nonneg_right (norm_pow_le_polynomialWeight hjn k) (norm_nonneg _))

/-- The ordinary inverse integral is a C^n representative, with no pointwise inversion assumption. -/
theorem sobolev_contDiff_representative (n : ℕ) (g : WeakSpace (n + 2)) :
    ∃ f : ℝ³ → ℂ, ContDiff ℝ n f ∧
      Tendsto f (cocompact ℝ³) (𝓝 0) ∧
      f =ᵐ[volume] (g.val (MultiIndex.zero (n + 2)) : ℝ³ → ℂ) := by
  let u := g.val (MultiIndex.zero (n + 2))
  have hm := fun j hj => integrable_fourier_norm_moment (n := n) (j := j) hj g
  have hi : Integrable ((physicalFourier ℝ³ ℂ) u) volume := by
    apply (integrable_norm_iff (Lp.memLp ((physicalFourier ℝ³ ℂ) u)).aestronglyMeasurable).mp
    simpa only [pow_zero, one_mul] using hm 0 (Nat.zero_le n)
  refine ⟨inverseFourierIntegral ((physicalFourier ℝ³ ℂ) u),
    inverseFourierIntegral_contDiff n _ hm,
    (inverseFourierIntegral_continuous_vanishes _ hi).2, ?_⟩
  have he := inverseFourierIntegral_compat ((physicalFourier ℝ³ ℂ) u) hi
    (Lp.memLp ((physicalFourier ℝ³ ℂ) u))
  rw [Lp.toLp_coeFn, LinearIsometryEquiv.symm_apply_apply] at he
  exact he

end StrongCoupling.Analysis.Sobolev

end
