module

public import StrongCoupling.Classical.Minimizers.Cubes
public import StrongCoupling.Analysis.Sobolev.Multiplication
public import StrongCoupling.Analysis.Sobolev.FirstOrder
public import StrongCoupling.Analysis.Sobolev.Embedding
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Local Sobolev estimate on a unit cube

Multiplying by the smooth cutoff and applying the H¹ product rule controls
the L⁶ norm on each cube by the H¹ energy on its enlargement. Interpolation
with L² gives a bound for the local integral of |u|^(10/3).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2
open MeasureTheory Filter Set
open scoped ContDiff
open StrongCoupling.Analysis.Sobolev

namespace StrongCoupling.Pekar

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

private local instance : Fact (1 ≤ (6 : ENNReal)) := ⟨by norm_num⟩

def cubeDerivativeBound : ℝ := cubeCutoff_derivative_bound.choose

lemma cubeDerivativeBound_nonneg : 0 ≤ cubeDerivativeBound :=
  cubeCutoff_derivative_bound.choose_spec.1

lemma cubeCutoff_fderiv_bound (a : Fin 3 → ℤ) (x : ℝ³) :
    ‖fderiv ℝ (cubeCutoff a) x‖ ≤ cubeDerivativeBound :=
  cubeCutoff_derivative_bound.choose_spec.2 a x

def cubeCoefficient (a : Fin 3 → ℤ) (x : ℝ³) : ℂ := (cubeCutoff a x : ℂ)

lemma cubeCoefficient_contDiff (a : Fin 3 → ℤ) : ContDiff ℝ ∞ (cubeCoefficient a) :=
  Complex.ofRealCLM.contDiff.comp (cubeCutoff_contDiff a)

lemma cubeCoefficient_bound (a : Fin 3 → ℤ) :
    ∀ᵐ x ∂(volume : Measure ℝ³), ‖cubeCoefficient a x‖ ≤ 1 := by
  filter_upwards [] with x
  simpa only [cubeCoefficient, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (cubeCutoff_nonneg a x)] using cubeCutoff_le_one a x

lemma cubeCoefficient_derivative (a : Fin 3 → ℤ) (j : Fin 3) (x : ℝ³) :
    coordinateCoefficientDerivative (cubeCoefficient a) j x =
      (fderiv ℝ (cubeCutoff a) x (axis j) : ℂ) := by
  have hd := Complex.ofRealCLM.hasFDerivAt.comp x
    ((cubeCutoff_contDiff a).differentiable (by simp)).differentiableAt.hasFDerivAt
  have he := congrArg (fun T : ℝ³ →L[ℝ] ℂ => T (axis j)) hd.fderiv
  exact he

lemma cubeCoefficient_derivative_bound (a : Fin 3 → ℤ) (j : Fin 3) :
    ∀ᵐ x ∂(volume : Measure ℝ³),
      ‖coordinateCoefficientDerivative (cubeCoefficient a) j x‖ ≤ cubeDerivativeBound := by
  filter_upwards [] with x
  rw [cubeCoefficient_derivative, Complex.norm_real]
  calc
    _ ≤ ‖fderiv ℝ (cubeCutoff a) x‖ * ‖axis j‖ :=
      (fderiv ℝ (cubeCutoff a) x).le_opNorm _
    _ ≤ cubeDerivativeBound := by
      rw [axis_norm, mul_one]
      exact cubeCutoff_fderiv_bound a x

def cubeMultiplier (a : Fin 3 → ℤ) : L²₃ →L[ℂ] L²₃ :=
  boundedMultiplier (cubeCoefficient a) (cubeCoefficient_contDiff a).continuous.measurable
    (cubeCoefficient_bound a)

def cubeDerivativeMultiplier (a : Fin 3 → ℤ) (j : Fin 3) :
    L²₃ →L[ℂ] L²₃ :=
  boundedMultiplier (coordinateCoefficientDerivative (cubeCoefficient a) j)
    (contDiff_coordinateCoefficientDerivative _ (cubeCoefficient_contDiff a) j).continuous.measurable
    (cubeCoefficient_derivative_bound a j)

/-- Product of an H¹ function with the cutoff at a lattice cube. -/
def cubeSobolevProduct (a : Fin 3 → ℤ) (u : WeakSpace 1) : WeakSpace 1 :=
  firstOrderOfWeakDerivatives
    (cubeMultiplier a (u.val (MultiIndex.zero 1)))
    (fun j => cubeMultiplier a (u.val (firstIndex j)) +
      cubeDerivativeMultiplier a j (u.val (MultiIndex.zero 1)))
    (fun j => weak_coordinate_product_rule j (cubeCoefficient a) (cubeCoefficient_contDiff a)
      (cubeCoefficient_bound a) (cubeCoefficient_derivative_bound a j) _ _
      (fun φ => weakSpace_adjacent_identity u (MultiIndex.zero 1) j
        (by simp [MultiIndex.degree, MultiIndex.zero]) φ))

private lemma cubeProduct_zero (a : Fin 3 → ℤ) (u : WeakSpace 1) :
    (cubeSobolevProduct a u).val (MultiIndex.zero 1) =
      cubeMultiplier a (u.val (MultiIndex.zero 1)) :=
  firstOrderCoordinates_zero _ _

private lemma cubeProduct_first (a : Fin 3 → ℤ) (u : WeakSpace 1) (j : Fin 3) :
    (cubeSobolevProduct a u).val (firstIndex j) =
      cubeMultiplier a (u.val (firstIndex j)) +
        cubeDerivativeMultiplier a j (u.val (MultiIndex.zero 1)) :=
  firstOrderCoordinates_first _ _ j

lemma cubeSobolevProduct_zero_ae (a : Fin 3 → ℤ) (u : WeakSpace 1) :
    (cubeSobolevProduct a u).val (MultiIndex.zero 1) =ᵐ[volume]
      (fun x => (cubeCutoff a x : ℂ) * u.val (MultiIndex.zero 1) x) :=
  by
    rw [cubeProduct_zero]
    exact (boundedMultiplier_ae (cubeCoefficient a)
      (cubeCoefficient_contDiff a).continuous.measurable (cubeCoefficient_bound a) _).symm

lemma cubeSobolevProduct_first_ae (a : Fin 3 → ℤ) (u : WeakSpace 1) (j : Fin 3) :
    (cubeSobolevProduct a u).val (firstIndex j) =ᵐ[volume]
      (fun x => (cubeCutoff a x : ℂ) * u.val (firstIndex j) x +
        (fderiv ℝ (cubeCutoff a) x (axis j) : ℂ) *
          u.val (MultiIndex.zero 1) x) := by
  rw [cubeProduct_first]
  filter_upwards [Lp.coeFn_add
    (cubeMultiplier a (u.val (firstIndex j)))
    (cubeDerivativeMultiplier a j (u.val (MultiIndex.zero 1))),
    boundedMultiplier_ae (cubeCoefficient a) (cubeCoefficient_contDiff a).continuous.measurable
      (cubeCoefficient_bound a) (u.val (firstIndex j)),
    boundedMultiplier_ae (coordinateCoefficientDerivative (cubeCoefficient a) j)
      (contDiff_coordinateCoefficientDerivative _ (cubeCoefficient_contDiff a) j).continuous.measurable
      (cubeCoefficient_derivative_bound a j) (u.val (MultiIndex.zero 1))]
    with x ha hb hd
  change (cubeMultiplier a (u.val (firstIndex j)) +
    cubeDerivativeMultiplier a j (u.val (MultiIndex.zero 1))) x = _
  change cubeCoefficient a x * u.val (firstIndex j) x =
    cubeMultiplier a (u.val (firstIndex j)) x at hb
  change coordinateCoefficientDerivative (cubeCoefficient a) j x *
    u.val (MultiIndex.zero 1) x =
      cubeDerivativeMultiplier a j (u.val (MultiIndex.zero 1)) x at hd
  simp only [Pi.add_apply] at ha
  rw [ha, ← hb, ← hd, cubeCoefficient_derivative]
  rfl

private lemma cutoff_tsupport_subset (a : Fin 3 → ℤ) :
    tsupport (cubeCutoff a) ⊆ enlargedLatticeCube a := by
  let S : Set ℝ³ := {x | ∀ j, x j - (a j : ℝ) ∈ Icc (-1 / 2 : ℝ) (3 / 2 : ℝ)}
  have hs : IsClosed S := by
    have he : S = ⋂ j : Fin 3,
        (fun x : ℝ³ => x j - (a j : ℝ)) ⁻¹' Icc (-1 / 2 : ℝ) (3 / 2 : ℝ) := by
      ext x
      simp [S]
    rw [he]
    exact isClosed_iInter fun j => isClosed_Icc.preimage
      ((EuclideanSpace.proj j : ℝ³ →L[ℝ] ℝ).continuous.sub continuous_const)
  have hsub : Function.support (cubeCutoff a) ⊆ S := by
    intro x hx j
    have ht := unitCubeCutoff_support hx j
    simpa only [PiLp.sub_apply, latticeCorner_apply] using ht
  have hc : tsupport (cubeCutoff a) ⊆ S := closure_minimal hsub hs
  intro x hx j
  have ht := hc hx j
  constructor <;> linarith [ht.1, ht.2]

def localEnergyDensity (u : WeakSpace 1) (x : ℝ³) : ℝ :=
  ‖u.val (MultiIndex.zero 1) x‖ ^ 2 + ∑ j : Fin 3, ‖u.val (firstIndex j) x‖ ^ 2

lemma localEnergyDensity_nonneg (u : WeakSpace 1) (x : ℝ³) :
    0 ≤ localEnergyDensity u x :=
  add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma localEnergyDensity_integrable (u : WeakSpace 1) :
    Integrable (localEnergyDensity u) volume := by
  have hi (β : MultiIndex 1) : Integrable (fun x => ‖u.val β x‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (u.val β))).mp (Lp.memLp _)
  exact (hi _).add (integrable_finsetSum Finset.univ (fun j _ => hi (firstIndex j)))

lemma cubeSobolevProduct_first_sq_bound (a : Fin 3 → ℤ)
    (u : WeakSpace 1) (j : Fin 3) :
    ∀ᵐ x ∂(volume : Measure ℝ³),
      ‖(cubeSobolevProduct a u).val (firstIndex j) x‖ ^ 2 ≤
        2 * (1 + cubeDerivativeBound ^ 2) *
          (enlargedLatticeCube a).indicator (localEnergyDensity u) x := by
  filter_upwards [cubeSobolevProduct_first_ae a u j] with x hx
  rw [hx]
  by_cases hmem : x ∈ enlargedLatticeCube a
  · rw [Set.indicator_of_mem hmem]
    have h0 : ‖u.val (MultiIndex.zero 1) x‖ ^ 2 ≤ localEnergyDensity u x :=
      le_add_of_nonneg_right (Finset.sum_nonneg fun k _ => sq_nonneg _)
    have hj : ‖u.val (firstIndex j) x‖ ^ 2 ≤ localEnergyDensity u x := by
      exact (Finset.single_le_sum (fun k _ => sq_nonneg ‖u.val (firstIndex k) x‖)
        (Finset.mem_univ j)).trans (le_add_of_nonneg_left (sq_nonneg _))
    have hb : ‖(cubeCutoff a x : ℂ) * u.val (firstIndex j) x‖ ≤
        ‖u.val (firstIndex j) x‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (cubeCutoff_nonneg a x)]
      exact mul_le_of_le_one_left (norm_nonneg _) (cubeCutoff_le_one a x)
    have hd : ‖(fderiv ℝ (cubeCutoff a) x (axis j) : ℂ) *
        u.val (MultiIndex.zero 1) x‖ ≤
        cubeDerivativeBound * ‖u.val (MultiIndex.zero 1) x‖ := by
      rw [norm_mul]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      simpa only [cubeCoefficient_derivative] using
        (show ‖coordinateCoefficientDerivative (cubeCoefficient a) j x‖ ≤ cubeDerivativeBound from
          (by rw [cubeCoefficient_derivative, Complex.norm_real]
              exact ((fderiv ℝ (cubeCutoff a) x).le_opNorm _).trans
                (by rw [axis_norm, mul_one]; exact cubeCutoff_fderiv_bound a x)))
    have hn := (norm_add_le
      ((cubeCutoff a x : ℂ) * u.val (firstIndex j) x)
      ((fderiv ℝ (cubeCutoff a) x (axis j) : ℂ) *
        u.val (MultiIndex.zero 1) x)).trans (add_le_add hb hd)
    have hs := pow_le_pow_left₀ (norm_nonneg _) hn 2
    have hcross := sq_nonneg (‖u.val (firstIndex j) x‖ -
      cubeDerivativeBound * ‖u.val (MultiIndex.zero 1) x‖)
    have hm := mul_le_mul_of_nonneg_left h0 (sq_nonneg cubeDerivativeBound)
    nlinarith [hs]
  · rw [Set.indicator_of_notMem hmem, mul_zero]
    have ht : x ∉ tsupport (cubeCutoff a) := fun hx => hmem (cutoff_tsupport_subset a hx)
    have hz := image_eq_zero_of_notMem_tsupport ht
    have hd := fderiv_of_notMem_tsupport (𝕜 := ℝ) ht
    simp only [hz, hd, zero_apply, Complex.ofReal_zero,
      zero_mul, add_zero, norm_zero, zero_pow (by decide : 2 ≠ 0), le_refl]

/-- The cutoff kinetic energy is bounded by the H¹ energy on the enlarged cube. -/
theorem cubeSobolevProduct_gradient_sq_le (a : Fin 3 → ℤ) (u : WeakSpace 1) :
    gradientNorm (cubeSobolevProduct a u) ^ 2 ≤
      6 * (1 + cubeDerivativeBound ^ 2) *
        ∫ x in enlargedLatticeCube a, localEnergyDensity u x := by
  have hm := measurableSet_enlargedLatticeCube a
  have hi := (localEnergyDensity_integrable u).indicator hm
  have hb (j : Fin 3) : ‖(cubeSobolevProduct a u).val (firstIndex j)‖ ^ 2 ≤
      2 * (1 + cubeDerivativeBound ^ 2) *
        ∫ x in enlargedLatticeCube a, localEnergyDensity u x := by
    rw [MathPhys.L2.norm_sq (𝕜 := ℂ), ← integral_indicator hm, ← integral_const_mul]
    apply integral_mono_ae
      ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp _))
      (hi.const_mul _)
    exact cubeSobolevProduct_first_sq_bound a u j
  rw [gradientNorm, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  have hs := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin 3))) => hb j)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  norm_num only [Nat.cast_ofNat] at hs
  nlinarith [hs]

private lemma local_six_norm_le (a : Fin 3 → ℤ) (u : WeakSpace 1) :
    lpNorm (u.val (MultiIndex.zero 1)) 6 (volume.restrict (latticeCube a)) ≤
      ‖toLpSix (cubeSobolevProduct a u)‖ := by
  have hae : (cubeSobolevProduct a u).val (MultiIndex.zero 1) =ᵐ[
      volume.restrict (latticeCube a)] u.val (MultiIndex.zero 1) := by
    filter_upwards [ae_restrict_of_ae (s := latticeCube a)
      (cubeSobolevProduct_zero_ae a u),
      ae_restrict_mem (measurableSet_latticeCube a)] with x hp hx
    rw [hp, cubeCutoff_eq_one a (latticeCube_subset_closed a hx)]
    simp
  change (eLpNorm (u.val (MultiIndex.zero 1)) 6
    (volume.restrict (latticeCube a))).toReal ≤ _
  rw [← eLpNorm_congr_ae hae, toLpSix, Lp.norm_toLp]
  exact ENNReal.toReal_mono (memLp_six (cubeSobolevProduct a u)).eLpNorm_ne_top
    (eLpNorm_mono_measure _ Measure.restrict_le_self)

def localSobolevConstant : ℝ :=
  (4 / Real.sqrt 3) ^ 2 * (6 * (1 + cubeDerivativeBound ^ 2))

lemma localSobolevConstant_pos : 0 < localSobolevConstant := by
  unfold localSobolevConstant
  positivity

lemma local_six_norm_sq_le (a : Fin 3 → ℤ) (u : WeakSpace 1) :
    lpNorm (u.val (MultiIndex.zero 1)) 6 (volume.restrict (latticeCube a)) ^ 2 ≤
      localSobolevConstant *
        ∫ x in enlargedLatticeCube a, localEnergyDensity u x := by
  have hl := pow_le_pow_left₀ lpNorm_nonneg (local_six_norm_le a u) 2
  have hs := pow_le_pow_left₀ (norm_nonneg (toLpSix (cubeSobolevProduct a u)))
    (toLpSix_norm_le (cubeSobolevProduct a u)) 2
  rw [mul_pow] at hs
  have hk := mul_le_mul_of_nonneg_left (cubeSobolevProduct_gradient_sq_le a u)
    (sq_nonneg (4 / Real.sqrt 3))
  unfold localSobolevConstant
  nlinarith [hl, hs, hk]

/-- Hölder on a cube gives both integrability and a bound for the 10/3 power. -/
lemma interpolation_on_cube (a : Fin 3 → ℤ) (u : WeakSpace 1) :
    Integrable (fun x => ‖u.val (MultiIndex.zero 1) x‖ ^ (10 / 3 : ℝ))
      (volume.restrict (latticeCube a)) ∧
    (∫ x in latticeCube a, ‖u.val (MultiIndex.zero 1) x‖ ^ (10 / 3 : ℝ)) ≤
      (∫ x in latticeCube a, ‖u.val (MultiIndex.zero 1) x‖ ^ 2) ^ (2 / 3 : ℝ) *
        lpNorm (u.val (MultiIndex.zero 1)) 6 (volume.restrict (latticeCube a)) ^ 2 := by
  let f := u.val (MultiIndex.zero 1)
  let ν := volume.restrict (latticeCube a)
  have h2 : MemLp f 2 ν := (Lp.memLp f).restrict _
  have h6 : MemLp f 6 ν := (memLp_six u).restrict _
  have hdiv2 : (2 : ENNReal) / ENNReal.ofReal (4 / 3 : ℝ) = ENNReal.ofReal (3 / 2 : ℝ) := by
    calc
      _ = ENNReal.ofReal ((2 : ℝ) / (4 / 3)) := by
        have hc : ENNReal.ofReal (2 : ℝ) = (2 : ENNReal) := by norm_num
        simpa only [hc] using
          (ENNReal.ofReal_div_of_pos (x := (2 : ℝ)) (by norm_num : (0 : ℝ) < 4 / 3)).symm
      _ = _ := congrArg ENNReal.ofReal (show (2 : ℝ) / (4 / 3) = 3 / 2 by norm_num)
  have hdiv6 : (6 : ENNReal) / ENNReal.ofReal (2 : ℝ) = ENNReal.ofReal (3 : ℝ) := by
    calc
      _ = ENNReal.ofReal ((6 : ℝ) / 2) := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num)]
        norm_num
      _ = _ := by norm_num
  have hf : MemLp (fun x => ‖f x‖ ^ (4 / 3 : ℝ)) (ENNReal.ofReal (3 / 2 : ℝ)) ν := by
    have h := h2.norm_rpow_div (ENNReal.ofReal (4 / 3 : ℝ))
    rw [ENNReal.toReal_ofReal (by norm_num), hdiv2] at h
    exact h
  have hg : MemLp (fun x => ‖f x‖ ^ (2 : ℝ)) (ENNReal.ofReal (3 : ℝ)) ν := by
    have h := h6.norm_rpow_div (ENNReal.ofReal (2 : ℝ))
    rw [ENNReal.toReal_ofReal (by norm_num), hdiv6] at h
    exact h
  have hpq : Real.HolderConjugate (3 / 2 : ℝ) 3 := ⟨by norm_num, by norm_num, by norm_num⟩
  let : ENNReal.HolderConjugate (ENNReal.ofReal (3 / 2 : ℝ)) (ENNReal.ofReal (3 : ℝ)) :=
    hpq.ennrealOfReal
  have hprod : (fun x => (‖f x‖ ^ (4 / 3 : ℝ)) * (‖f x‖ ^ (2 : ℝ))) =
      (fun x => ‖f x‖ ^ (10 / 3 : ℝ)) := by
    funext x
    rw [← Real.rpow_add_of_nonneg (norm_nonneg _) (by norm_num) (by norm_num)]
    norm_num
  have hi := hf.integrable_mul hg
  change Integrable (fun x => (‖f x‖ ^ (4 / 3 : ℝ)) * (‖f x‖ ^ (2 : ℝ))) ν at hi
  rw [hprod] at hi
  refine ⟨hi, ?_⟩
  have hc := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := ν) hpq
    (Eventually.of_forall fun x => Real.rpow_nonneg (norm_nonneg (f x)) _)
    (Eventually.of_forall fun x => Real.rpow_nonneg (norm_nonneg (f x)) _) hf hg
  have hp (x : ℝ³) : (‖f x‖ ^ (4 / 3 : ℝ)) ^ (3 / 2 : ℝ) = ‖f x‖ ^ (2 : ℕ) := by
    rw [← Real.rpow_mul (norm_nonneg _)]
    norm_num
  have hq (x : ℝ³) : (‖f x‖ ^ (2 : ℝ)) ^ (3 : ℝ) = ‖f x‖ ^ (6 : ℕ) := by
    rw [← Real.rpow_mul (norm_nonneg _)]
    norm_num
  rw [hprod] at hc
  simp_rw [hp, hq] at hc
  norm_num at hc
  have hn := lpNorm_eq_integral_norm_rpow_toReal (p := (6 : ENNReal))
    (by norm_num) (by norm_num) h6.aestronglyMeasurable
  have hn' : lpNorm f 6 ν ^ 2 = (∫ x, ‖f x‖ ^ (6 : ℕ) ∂ν) ^ (1 / 3 : ℝ) := by
    rw [hn, ← Real.rpow_mul_natCast (integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg (f x)) _)]
    norm_num
  rw [hn']
  convert hc using 1

/-- The uniform local estimate used in the lattice nonvanishing argument. -/
theorem local_tenThirds_bound (a : Fin 3 → ℤ) (u : WeakSpace 1) :
    (∫ x in latticeCube a, ‖u.val (MultiIndex.zero 1) x‖ ^ (10 / 3 : ℝ)) ≤
      localSobolevConstant *
        (∫ x in latticeCube a, ‖u.val (MultiIndex.zero 1) x‖ ^ 2) ^ (2 / 3 : ℝ) *
          ∫ x in enlargedLatticeCube a, localEnergyDensity u x := by
  have hh := (interpolation_on_cube a u).2
  have hmass : 0 ≤ ∫ x in latticeCube a,
      ‖u.val (MultiIndex.zero 1) x‖ ^ 2 :=
    integral_nonneg (fun x => sq_nonneg ‖u.val (MultiIndex.zero 1) x‖)
  have hs := mul_le_mul_of_nonneg_left (local_six_norm_sq_le a u)
    (Real.rpow_nonneg hmass (2 / 3 : ℝ))
  exact hh.trans (by convert hs using 1; ring)

end StrongCoupling.Pekar
