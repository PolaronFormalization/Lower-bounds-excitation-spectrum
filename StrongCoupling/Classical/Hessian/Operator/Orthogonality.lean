module

public import StrongCoupling.Classical.Hessian.Operator.Generators

/-!
# Orthogonality of the symmetry generators
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2 StrongCoupling.Analysis.Sobolev StrongCoupling.Analysis.Riesz

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open MeasureTheory
open scoped InnerProductSpace
namespace StrongCoupling.Pekar

lemma centeredMinimizer_orthogonal_zeroth
    (U : ℝ³ ≃ₗᵢ[ℝ] ℝ³) :
    orthogonalPullback U (centeredMinimizer.val (MultiIndex.zero 1)) =
      centeredMinimizer.val (MultiIndex.zero 1) := by
  apply Lp.ext
  have hp := (measurePreserving_spatialOrthogonal U).quasiMeasurePreserving.ae
    centeredRepresentative_ae
  filter_upwards [orthogonalPullback_ae U
    (centeredMinimizer.val (MultiIndex.zero 1)), hp,
    centeredRepresentative_ae] with x ht hx hy
  rw [ht, hx, hy]
  exact centeredRepresentative_radial (U x) x (U.norm_map x)

lemma centeredMinimizer_orthogonal
    (U : ℝ³ ≃ₗᵢ[ℝ] ℝ³) :
    orthogonalPullbackH1 U centeredMinimizer = centeredMinimizer := by
  apply weakSpace_zeroth_injective 1
  change (orthogonalPullbackH1 U centeredMinimizer).val
    (MultiIndex.zero 1) = centeredMinimizer.val (MultiIndex.zero 1)
  rw [orthogonalPullbackH1_zero, centeredMinimizer_orthogonal_zeroth]

/-- The derivative coordinates satisfy the exact orthogonal chain rule. -/
lemma centeredMinimizer_gradient_covariance
    (U : ℝ³ ≃ₗᵢ[ℝ] ℝ³) (j : Fin 3) :
    (∑ k : Fin 3, (U (axis j)) k • orthogonalPullback U
      (centeredMinimizer.val (firstIndex k))) =
        centeredMinimizer.val (firstIndex j) := by
  have he := congrArg (fun g : WeakSpace 1 => g.val (firstIndex j))
    (centeredMinimizer_orthogonal U)
  change firstOrderCoordinates _ _ (firstIndex j) = _ at he
  rw [firstOrderCoordinates_first] at he
  exact he

lemma centeredMinimizer_gradient_norm_eq (j k : Fin 3) :
    ‖centeredMinimizer.val (firstIndex j)‖ =
      ‖centeredMinimizer.val (firstIndex k)‖ := by
  classical
  let U : ℝ³ ≃ₗᵢ[ℝ] ℝ³ :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap j k)
  have haxis : U (axis j) = axis k := by
    simpa only [U, axis, Equiv.swap_apply_left] using
      EuclideanSpace.piLpCongrLeft_single (Equiv.swap j k) j (1 : ℝ)
  have he := centeredMinimizer_gradient_covariance U j
  rw [haxis] at he
  simp only [axis, EuclideanSpace.single, PiLp.single_apply,
    ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true] at he
  have hn := congrArg norm he
  rw [(orthogonalPullback U).norm_map] at hn
  exact hn.symm

/-- Each spatial generator has precisely one third of the kinetic energy. -/
lemma orbitSpatialGenerator_norm_sq (j : Fin 3) :
    ‖(orbitSpatialGenerator j).val (MultiIndex.zero 1)‖ ^ 2 =
      gradientNorm centeredMinimizer ^ 2 / 3 := by
  rw [orbitSpatialGenerator_zeroth, norm_neg]
  have hs : gradientNorm centeredMinimizer ^ 2 =
      ∑ k : Fin 3, ‖centeredMinimizer.val (firstIndex k)‖ ^ 2 := by
    unfold gradientNorm
    exact Real.sq_sqrt (Finset.sum_nonneg (fun k _ => sq_nonneg _))
  have he : (∑ k : Fin 3, ‖centeredMinimizer.val (firstIndex k)‖ ^ 2) =
      3 * ‖centeredMinimizer.val (firstIndex j)‖ ^ 2 := by
    simp_rw [centeredMinimizer_gradient_norm_eq _ j]
    simp
  rw [he] at hs
  linarith

end StrongCoupling.Pekar

end

section

open MeasureTheory
open scoped InnerProductSpace
namespace StrongCoupling.Pekar

private lemma axis_reflection (i l : Fin 3) :
    normalReflection (axis i) (axis l) =
      if l = i then -axis l else axis l := by
  rw [normalReflection_apply _ (axis_norm i)]
  have hi : ⟪axis i, axis l⟫_ℝ = if l = i then 1 else 0 := by
    simp [axis, EuclideanSpace.inner_single_left,
      EuclideanSpace.single, PiLp.single_apply, eq_comm]
  rw [hi]
  by_cases h : l = i
  · subst l
    simp only [ite_true]
    module
  · simp [h]

lemma centeredMinimizer_gradient_inner_eq_zero {j k : Fin 3} (hjk : j ≠ k) :
    ⟪centeredMinimizer.val (firstIndex j),
      centeredMinimizer.val (firstIndex k)⟫_ℂ = 0 := by
  let U := normalReflection (axis j)
  have hj := centeredMinimizer_gradient_covariance U j
  have hk := centeredMinimizer_gradient_covariance U k
  have haj : U (axis j) = -axis j := by
    simp only [U, axis_reflection, ite_true]
  have hak : U (axis k) = axis k := by
    simp only [U, axis_reflection, Ne.symm hjk, ite_false]
  rw [haj] at hj
  rw [hak] at hk
  simp only [PiLp.neg_apply, axis, EuclideanSpace.single, PiLp.single_apply,
    neg_smul, ite_smul, one_smul, zero_smul,
    Finset.sum_neg_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hj hk
  have hj' : orthogonalPullback U
      (centeredMinimizer.val (firstIndex j)) =
        -centeredMinimizer.val (firstIndex j) := neg_eq_iff_eq_neg.mp hj
  have he := (orthogonalPullback U).inner_map_map
    (centeredMinimizer.val (firstIndex j))
    (centeredMinimizer.val (firstIndex k))
  rw [hj', hk, inner_neg_left] at he
  linear_combination (-1 / 2 : ℂ) * he

private lemma real_coordinate_inner_im_eq_zero (β γ : MultiIndex 1) :
    (⟪centeredMinimizer.val β, centeredMinimizer.val γ⟫_ℂ).im = 0 := by
  have hi := integral_im (L2.integrable_inner (𝕜 := ℂ)
    (centeredMinimizer.val β) (centeredMinimizer.val γ))
  change (∫ x : ℝ³,
    (⟪centeredMinimizer.val β x, centeredMinimizer.val γ x⟫_ℂ).im ∂volume) =
      (∫ x : ℝ³,
        ⟪centeredMinimizer.val β x, centeredMinimizer.val γ x⟫_ℂ ∂volume).im at hi
  rw [L2.inner_def, ← hi]
  have hβ := RealWeakSpace.coordinate_ae_real centeredRealMinimizer β
  have hγ := RealWeakSpace.coordinate_ae_real centeredRealMinimizer γ
  calc
    _ = ∫ _x : ℝ³, (0 : ℝ) ∂volume := by
      apply integral_congr_ae
      filter_upwards [hβ, hγ] with x hx hy
      change (centeredMinimizer.val β x).im = 0 at hx
      change (centeredMinimizer.val γ x).im = 0 at hy
      simp [Complex.mul_im, hx, hy]
    _ = 0 := integral_zero _ _

lemma orbitGenerator_phase_spatial_real_inner (j : Fin 3) :
    (⟪(orbitGenerator none).val (MultiIndex.zero 1),
      (orbitGenerator (some j)).val (MultiIndex.zero 1)⟫_ℂ).re = 0 := by
  change (⟪Complex.I • centeredMinimizer.val (MultiIndex.zero 1),
    (orbitSpatialGenerator j).val (MultiIndex.zero 1)⟫_ℂ).re = 0
  rw [orbitSpatialGenerator_zeroth, inner_neg_right, inner_smul_left]
  simp [Complex.mul_re, real_coordinate_inner_im_eq_zero]

lemma orbitGenerator_spatial_inner_eq_zero {j k : Fin 3} (hjk : j ≠ k) :
    ⟪(orbitGenerator (some j)).val (MultiIndex.zero 1),
      (orbitGenerator (some k)).val (MultiIndex.zero 1)⟫_ℂ = 0 := by
  change ⟪(orbitSpatialGenerator j).val (MultiIndex.zero 1),
    (orbitSpatialGenerator k).val (MultiIndex.zero 1)⟫_ℂ = 0
  rw [orbitSpatialGenerator_zeroth, orbitSpatialGenerator_zeroth,
    inner_neg_neg]
  exact centeredMinimizer_gradient_inner_eq_zero hjk

end StrongCoupling.Pekar

end

section

open scoped InnerProductSpace
namespace StrongCoupling.Pekar

lemma centeredMinimizer_value_gradient_inner_eq_zero (j : Fin 3) :
    ⟪centeredMinimizer.val (MultiIndex.zero 1),
      centeredMinimizer.val (firstIndex j)⟫_ℂ = 0 := by
  let U := normalReflection (axis j)
  have ha : U (axis j) = -axis j := by
    change normalReflection (axis j) (axis j) = -axis j
    rw [normalReflection_apply _ (axis_norm j)]
    rw [real_inner_self_eq_norm_sq, axis_norm]
    norm_num
    module
  have hd := centeredMinimizer_gradient_covariance U j
  rw [ha] at hd
  simp only [PiLp.neg_apply, axis, EuclideanSpace.single, PiLp.single_apply,
    neg_smul, ite_smul, one_smul, zero_smul, Finset.sum_neg_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hd
  have hd' : orthogonalPullback U (centeredMinimizer.val (firstIndex j)) =
      -centeredMinimizer.val (firstIndex j) := neg_eq_iff_eq_neg.mp hd
  have he := (orthogonalPullback U).inner_map_map
    (centeredMinimizer.val (MultiIndex.zero 1))
    (centeredMinimizer.val (firstIndex j))
  rw [centeredMinimizer_orthogonal_zeroth, hd', inner_neg_right] at he
  linear_combination (-1 / 2 : ℂ) * he

/-- All four generators are real-orthogonal to the chosen reference. -/
theorem modulation_reference_orthogonality (i : Option (Fin 3)) :
    (⟪centeredMinimizer.val (MultiIndex.zero 1),
      (orbitGenerator i).val (MultiIndex.zero 1)⟫_ℂ).re = 0 := by
  cases i with
  | none =>
    change (⟪centeredMinimizer.val (MultiIndex.zero 1),
      Complex.I • centeredMinimizer.val (MultiIndex.zero 1)⟫_ℂ).re = 0
    rw [inner_smul_right, inner_self_eq_norm_sq_to_K]
    change (Complex.I * (‖centeredMinimizer.val (MultiIndex.zero 1)‖ : ℂ) ^ 2).re = 0
    rw [← Complex.ofReal_pow, centeredMinimizer_mass]
    norm_num
  | some j =>
    change (⟪centeredMinimizer.val (MultiIndex.zero 1),
      (orbitSpatialGenerator j).val (MultiIndex.zero 1)⟫_ℂ).re = 0
    rw [orbitSpatialGenerator_zeroth, inner_neg_right,
      centeredMinimizer_value_gradient_inner_eq_zero]
    simp

/-- The phase-translation action preserves the L² pairing. -/
lemma orbitAction_zeroth_inner (y : ℝ × ℝ³)
    (u v : WeakSpace 1) :
    ⟪(orbitAction y u).val (MultiIndex.zero 1),
      (orbitAction y v).val (MultiIndex.zero 1)⟫_ℂ =
        ⟪u.val (MultiIndex.zero 1), v.val (MultiIndex.zero 1)⟫_ℂ := by
  let c := Complex.exp ((y.1 : ℂ) * Complex.I)
  change ⟪c • lpTranslation 2 y.2 (u.val (MultiIndex.zero 1)),
    c • lpTranslation 2 y.2 (v.val (MultiIndex.zero 1))⟫_ℂ = _
  rw [inner_smul_left, inner_smul_right, ← mul_assoc]
  have hc : (starRingEnd ℂ) c * c = 1 := by
    calc
      _ = (‖c‖ : ℂ) ^ 2 := Complex.conj_mul' c
      _ = 1 := by simp only [c, Complex.norm_exp_ofReal_mul_I, Complex.ofReal_one, one_pow]
  rw [hc, one_mul, (lpTranslation 2 y.2).inner_map_map]

theorem modulation_orbit_reference_orthogonality
    (y : ℝ × ℝ³) (i : Option (Fin 3)) :
    (⟪(orbitAction y centeredMinimizer).val (MultiIndex.zero 1),
      (orbitAction y (orbitGenerator i)).val (MultiIndex.zero 1)⟫_ℂ).re = 0 := by
  rw [orbitAction_zeroth_inner]
  exact modulation_reference_orthogonality i

end StrongCoupling.Pekar

end
