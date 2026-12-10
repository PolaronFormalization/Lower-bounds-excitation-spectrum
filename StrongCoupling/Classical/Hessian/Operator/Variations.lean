module

public import Mathlib.Analysis.Asymptotics.Lemmas
public import StrongCoupling.Analysis.Riesz.RealTest
public import StrongCoupling.Classical.Hessian.Operator.Generators
public import StrongCoupling.Classical.Hessian.Operator.RealFields

/-!
# Differentiating the energy and the optimal field along a curve
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2 StrongCoupling.Analysis.Sobolev StrongCoupling.Analysis.Riesz

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open MeasureTheory Finset
open scoped InnerProductSpace
namespace StrongCoupling.Pekar

def gradientInnerReal (u v : WeakSpace 1) : ℝ :=
  ∑ j : Fin 3, ⟪u.val (firstIndex j), v.val (firstIndex j)⟫_ℝ

theorem gradientNorm_add_sq (u v : WeakSpace 1) :
    gradientNorm (u + v) ^ 2 =
      gradientNorm u ^ 2 + 2 * gradientInnerReal u v +
        gradientNorm v ^ 2 := by
  have hsq (w : WeakSpace 1) :
      gradientNorm w ^ 2 =
        ∑ j : Fin 3, ‖w.val (firstIndex j)‖ ^ 2 := by
    unfold gradientNorm
    exact Real.sq_sqrt (sum_nonneg fun j _ => sq_nonneg _)
  rw [hsq, hsq, hsq]
  simp only [gradientInnerReal]
  have hcoord (j : Fin 3) : (u + v).val (firstIndex j) =
      u.val (firstIndex j) + v.val (firstIndex j) := rfl
  simp_rw [hcoord, norm_add_sq_real]
  simp only [sum_add_distrib, ← mul_sum]

end StrongCoupling.Pekar

end

section

open MeasureTheory
open scoped InnerProductSpace
namespace StrongCoupling.Pekar

theorem optimalField_add_expanded (u z : WeakSpace 1) :
    optimalField (u + z) = optimalField u +
      (2 : ℝ) • crossDensityField u z + optimalField z := by
  exact optimalField_add u z

/-- The exact rational numerator of the normalized electron energy. -/
theorem normalizedTangent_energy_one_numerator
    (u z : WeakSpace 1) :
    electronEnergy (normalizedTangent u z 1) =
      ((1 + ‖z.val (MultiIndex.zero 1)‖ ^ 2) *
          (gradientNorm u ^ 2 + 2 * gradientInnerReal u z +
            gradientNorm z ^ 2) -
        ‖optimalField u + (2 : ℝ) • crossDensityField u z +
          optimalField z‖ ^ 2) /
        (1 + ‖z.val (MultiIndex.zero 1)‖ ^ 2) ^ 2 := by
  have he := normalizedTangent_energy u z 1
  simp only [one_pow, one_smul, mul_one] at he
  change electronEnergy (normalizedTangent u z 1) =
    ((gradientNorm (u + z) ^ 2 - ‖optimalField (u + z)‖ ^ 2) +
      ‖z.val (MultiIndex.zero 1)‖ ^ 2 * gradientNorm (u + z) ^ 2) /
      (1 + ‖z.val (MultiIndex.zero 1)‖ ^ 2) ^ 2 at he
  rw [optimalField_add_expanded, gradientNorm_add_sq] at he
  convert he using 1
  ring

end StrongCoupling.Pekar

end

section

open Filter Asymptotics
open scoped Topology
namespace StrongCoupling.Pekar

/-- The affine density derivative remains valid along every H¹
curve having that tangent, in the L² field norm. -/
theorem hasDerivAt_optimalField_curve
    {γ : ℝ → WeakSpace 1} {u h : WeakSpace 1}
    (hγ : HasDerivAt γ h 0) (h0 : γ 0 = u) :
    HasDerivAt (fun t : ℝ => optimalField (γ t))
      ((2 : ℝ) • crossDensityField u h) 0 := by
  let v : ℝ → WeakSpace 1 := fun t => u + t • h
  have hv : HasDerivAt v h 0 := by
    simpa only [v, Pi.add_def, Pi.smul_def, id_eq, one_smul, zero_add] using
      (hasDerivAt_const (0 : ℝ) u).add ((hasDerivAt_id (0 : ℝ)).smul_const h)
  have herr : (fun t : ℝ => γ t - v t) =o[𝓝 0] (fun t : ℝ => t) := by
    simpa only [Pi.sub_apply, v, h0, zero_smul, smul_zero, add_zero,
      sub_self, sub_zero] using (hγ.sub hv).isLittleO
  let B : ℝ := ‖u‖ + 1
  have hγB : ∀ᶠ t : ℝ in 𝓝 0, ‖γ t‖ ≤ B := by
    have hb : ‖γ 0‖ < B := by rw [h0]; exact lt_add_one _
    exact (hγ.continuousAt.norm.eventually (gt_mem_nhds hb)).mono (fun t ht => ht.le)
  have hvB : ∀ᶠ t : ℝ in 𝓝 0, ‖v t‖ ≤ B := by
    have hb : ‖v 0‖ < B := by
      simpa only [v, zero_smul, add_zero] using lt_add_one ‖u‖
    exact (hv.continuousAt.norm.eventually (gt_mem_nhds hb)).mono (fun t ht => ht.le)
  have hbig : (fun t : ℝ => optimalField (γ t) - optimalField (v t)) =O[𝓝 0]
      (fun t : ℝ => γ t - v t) := by
    apply Asymptotics.IsBigO.of_bound (2 * densityMapConstant * B)
    filter_upwards [hγB, hvB] with t ht hu
    exact norm_optimalField_sub_le_of_norm_le (γ t) (v t) ht hu
  have hdiff : HasDerivAt (fun t : ℝ => optimalField (γ t) - optimalField (v t))
      (0 : L²₃) 0 := by
    apply HasDerivAt.of_isLittleO
    simpa only [v, h0, zero_smul, smul_zero, add_zero, sub_self, sub_zero] using
      hbig.trans_isLittleO herr
  have hsum := hdiff.add (hasDerivAt_optimalField_real_variation u h)
  simpa only [Pi.add_def, Pi.sub_def, v, sub_add_cancel, zero_add] using hsum

end StrongCoupling.Pekar

end

section

open MeasureTheory Filter
open scoped Topology
namespace StrongCoupling.Pekar

lemma crossDensityField_real_ae (u h : WeakSpace 1) :
    ∀ᵐ x ∂(volume : Measure ℝ³), (crossDensityField u h x).im = 0 :=
  dual_realDensity_im_ae (crossDensity_memLp_one u h) (crossDensity_memLp_three u h)

/-- With the convention x ↦ x − a, the field derivative in direction j is −∂ⱼφ. -/
def centeredFieldTranslationDerivative (j : Fin 3) : L²₃ :=
  (2 : ℝ) • crossDensityField centeredMinimizer (orbitSpatialGenerator j)

lemma centeredFieldTranslationDerivative_real_ae (j : Fin 3) :
    ∀ᵐ x ∂(volume : Measure ℝ³),
      (centeredFieldTranslationDerivative j x).im = 0 := by
  filter_upwards [Lp.coeFn_smul (2 : ℝ)
    (crossDensityField centeredMinimizer (orbitSpatialGenerator j)),
    crossDensityField_real_ae centeredMinimizer (orbitSpatialGenerator j)]
      with x hx hr
  change (((2 : ℝ) • crossDensityField centeredMinimizer
    (orbitSpatialGenerator j)) x).im = 0
  rw [hx]
  simp only [Pi.smul_apply, Complex.smul_im, hr, smul_zero]

/-- The same translation derivative as an element of real L². -/
def centeredFieldRealTranslationDerivative (j : Fin 3) :
    Lp ℝ 2 (volume : Measure ℝ³) :=
  Complex.reCLM.compLpL 2 volume (centeredFieldTranslationDerivative j)

lemma centeredFieldRealTranslationDerivative_inclusion (j : Fin 3) :
    hessianRealFieldInclusion (centeredFieldRealTranslationDerivative j) =
      centeredFieldTranslationDerivative j := by
  apply Lp.ext
  filter_upwards [hessianRealFieldInclusion_ae (centeredFieldRealTranslationDerivative j),
    Complex.reCLM.coeFn_compLpL (p := 2) (μ := (volume : Measure ℝ³))
      (centeredFieldTranslationDerivative j), centeredFieldTranslationDerivative_real_ae j]
      with x hx hre him
  change centeredFieldRealTranslationDerivative j x = (centeredFieldTranslationDerivative j x).re at hre
  rw [hx, hre]
  apply Complex.ext
  · rfl
  · exact him.symm

/-- Differentiate the optimal field along the translation orbit at zero. -/
theorem centeredField_translation_axis_hasDerivAt_zero (j : Fin 3) :
    HasDerivAt (fun t : ℝ => lpTranslation 2 (t • axis j) centeredField)
      (centeredFieldTranslationDerivative j) 0 := by
  have hγ : HasDerivAt (fun t : ℝ => translate 1 (t • axis j) centeredMinimizer)
      (orbitSpatialGenerator j) 0 := by
    have hg := (Classical.choose_spec exists_centeredMinimizer_spatial_generators).2
      j (0 : ℝ³)
    change HasDerivAt (fun t : ℝ => translate 1 (0 + t • axis j) centeredMinimizer)
      (translate 1 0 (orbitSpatialGenerator j)) 0 at hg
    simpa only [zero_add, translate_zero] using hg
  have hd := hasDerivAt_optimalField_curve (u := centeredMinimizer) hγ
    (by simp only [zero_smul, translate_zero])
  have he : (fun t : ℝ => optimalField
      (translate 1 (t • axis j) centeredMinimizer)) =
      (fun t : ℝ => lpTranslation 2 (t • axis j) centeredField) :=
    funext (fun t => optimalField_translate (t • axis j) centeredMinimizer)
  rw [he] at hd
  exact hd

/-- The derivative at a general translate is the corresponding translate of the derivative at
zero. -/
theorem centeredField_translation_axis_hasDerivAt (j : Fin 3) (a : ℝ³) :
    HasDerivAt (fun t : ℝ => lpTranslation 2 (a + t • axis j) centeredField)
      (lpTranslation 2 a (centeredFieldTranslationDerivative j)) 0 := by
  have hd := ((lpTranslation 2 a).toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0
    (centeredField_translation_axis_hasDerivAt_zero j)
  change HasDerivAt (fun t : ℝ => lpTranslation 2 a
    (lpTranslation 2 (t • axis j) centeredField))
    (lpTranslation 2 a (centeredFieldTranslationDerivative j)) 0 at hd
  simp_rw [lpTranslation_add] at hd
  exact hd

end StrongCoupling.Pekar

end
