module

public import MathPhys.Analysis.Measure.Multiplier
public import Mathlib.Analysis.Calculus.MeanValue
public import StrongCoupling.Analysis.Riesz.Coulomb
public import StrongCoupling.Analysis.Sobolev
public import StrongCoupling.Analysis.Sobolev.Motions
public import StrongCoupling.Classical.Functional.FieldEnergy
public import StrongCoupling.Classical.Hessian.Operator.Generators
public import StrongCoupling.Classical.Minimizers.Translation
public import StrongCoupling.Classical.Stability.Modulation
public import StrongCoupling.Classical.Stability.OrbitDerivatives

/-!
# Unitary action of phases and translations and Lipschitz estimates on the orbit
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2
open StrongCoupling.Analysis.Sobolev StrongCoupling.Analysis.Riesz StrongCoupling.Pekar

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open Filter
open scoped Topology
namespace StrongCoupling.Pekar

lemma orbitAction_sub (y : ℝ × ℝ³)
    (u v : WeakSpace 1) :
    orbitAction y (u - v) = orbitAction y u - orbitAction y v := by
  unfold orbitAction
  rw [(translate 1 y.2).map_sub, smul_sub]

lemma orbitAction_dist (y : ℝ × ℝ³)
    (u v : WeakSpace 1) :
    dist (orbitAction y u) (orbitAction y v) = dist u v := by
  rw [dist_eq_norm, ← orbitAction_sub, orbitAction_norm, dist_eq_norm]

/-- Both the parameter and electron may vary in the H¹ norm. -/
theorem continuous_orbitAction :
    Continuous (fun p : (ℝ × ℝ³) × WeakSpace 1 =>
      orbitAction p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  apply tendsto_iff_dist_tendsto_zero.mpr
  have h₁ : Tendsto (fun q : (ℝ × ℝ³) × WeakSpace 1 =>
      dist q.2 p.2) (𝓝 p) (𝓝 0) := by
    have hc : Continuous (fun _ : (ℝ × ℝ³) ×
        WeakSpace 1 => p.2) := continuous_const
    simpa only [ContinuousAt, dist_self] using
      (continuous_snd.dist hc).continuousAt (x := p)
  have h₂ : Tendsto (fun q : (ℝ × ℝ³) × WeakSpace 1 =>
      dist (orbitAction q.1 p.2) (orbitAction p.1 p.2))
      (𝓝 p) (𝓝 0) := by
    have hc : Continuous (fun _ : (ℝ × ℝ³) ×
        WeakSpace 1 => orbitAction p.1 p.2) := continuous_const
    simpa only [ContinuousAt, Function.comp_def, dist_self] using
      (((continuous_orbitAction_orbit p.2).comp continuous_fst).dist
        hc).continuousAt (x := p)
  apply squeeze_zero (fun _ => dist_nonneg) (fun q => ?_)
    (by simpa only [add_zero] using h₁.add h₂)
  calc
    _ ≤ dist (orbitAction q.1 q.2) (orbitAction q.1 p.2) +
        dist (orbitAction q.1 p.2) (orbitAction p.1 p.2) := dist_triangle _ _ _
    _ = _ := by rw [orbitAction_dist]

end StrongCoupling.Pekar

end

section

namespace StrongCoupling.Pekar

private lemma orbit_phase_add (θ η : ℝ) :
    Complex.exp (((θ + η : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp ((η : ℂ) * Complex.I) := by
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

def orbitActionL2 (y : ℝ × ℝ³) (u : L²₃) :
    L²₃ := Complex.exp ((y.1 : ℂ) * Complex.I) • lpTranslation 2 y.2 u

lemma orbitActionL2_norm (y : ℝ × ℝ³) (u : L²₃) :
    ‖orbitActionL2 y u‖ = ‖u‖ := by
  unfold orbitActionL2
  rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul, (lpTranslation 2 y.2).norm_map]

@[simp] lemma orbitActionL2_zero (u : L²₃) :
    orbitActionL2 (0, 0) u = u := by
  simp only [orbitActionL2, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
    one_smul, lpTranslation_zero]

theorem orbitActionL2_add (y z : ℝ × ℝ³) (u : L²₃) :
    orbitActionL2 y (orbitActionL2 z u) = orbitActionL2 (y + z) u := by
  unfold orbitActionL2
  rw [(lpTranslation 2 y.2).map_smul, lpTranslation_add, smul_smul, ← orbit_phase_add]
  rfl

theorem orbitAction_add (y z : ℝ × ℝ³) (u : WeakSpace 1) :
    orbitAction y (orbitAction z u) = orbitAction (y + z) u := by
  unfold orbitAction
  rw [(translate 1 y.2).map_smul, translate_add,
    smul_smul, ← orbit_phase_add]
  rfl

@[simp] theorem orbitActionL2_neg_left (y : ℝ × ℝ³)
    (u : L²₃) : orbitActionL2 (-y) (orbitActionL2 y u) = u := by
  rw [orbitActionL2_add, neg_add_cancel]
  change orbitActionL2 (0, 0) u = u
  exact orbitActionL2_zero u

@[simp] theorem orbitActionL2_neg_right (y : ℝ × ℝ³)
    (u : L²₃) : orbitActionL2 y (orbitActionL2 (-y) u) = u := by
  rw [orbitActionL2_add, add_neg_cancel]
  change orbitActionL2 (0, 0) u = u
  exact orbitActionL2_zero u

@[simp] theorem orbitAction_neg_left (y : ℝ × ℝ³)
    (u : WeakSpace 1) : orbitAction (-y) (orbitAction y u) = u := by
  rw [orbitAction_add, neg_add_cancel]
  change orbitAction (0, 0) u = u
  exact orbitAction_zero u

@[simp] theorem orbitAction_neg_right (y : ℝ × ℝ³)
    (u : WeakSpace 1) : orbitAction y (orbitAction (-y) u) = u := by
  rw [orbitAction_add, add_neg_cancel]
  change orbitAction (0, 0) u = u
  exact orbitAction_zero u

def orbitL2Unitary (y : ℝ × ℝ³) :
    L²₃ ≃ₗᵢ[ℂ] L²₃ where
  toFun := orbitActionL2 y
  invFun := orbitActionL2 (-y)
  left_inv := orbitActionL2_neg_left y
  right_inv := orbitActionL2_neg_right y
  map_add' u v := by
    unfold orbitActionL2
    rw [(lpTranslation 2 y.2).map_add, smul_add]
  map_smul' c u := by
    unfold orbitActionL2
    rw [(lpTranslation 2 y.2).map_smul, smul_comm]
    rfl
  norm_map' := orbitActionL2_norm y

def orbitH1Unitary (y : ℝ × ℝ³) :
    WeakSpace 1 ≃ₗᵢ[ℂ] WeakSpace 1 where
  toFun := orbitAction y
  invFun := orbitAction (-y)
  left_inv := orbitAction_neg_left y
  right_inv := orbitAction_neg_right y
  map_add' u v := by
    unfold orbitAction
    rw [(translate 1 y.2).map_add, smul_add]
  map_smul' c u := by
    unfold orbitAction
    rw [(translate 1 y.2).map_smul, smul_comm]
    rfl
  norm_map' := orbitAction_norm y

@[simp] lemma orbitAction_zeroth (y : ℝ × ℝ³)
    (u : WeakSpace 1) :
    (orbitAction y u).val (MultiIndex.zero 1) =
      orbitActionL2 y (u.val (MultiIndex.zero 1)) := rfl

theorem orbitAction_densityField (y : ℝ × ℝ³)
    (u : WeakSpace 1) :
    optimalField (orbitAction y u) = lpTranslation 2 y.2 (optimalField u) := by
  change optimalField (Complex.exp ((y.1 : ℂ) * Complex.I) • translate 1 y.2 u) = _
  rw [optimalField_eq_of_density_ae (electronDensity_unit_smul_ae _
    (Complex.norm_exp_ofReal_mul_I _) (translate 1 y.2 u))]
  exact optimalField_translate y.2 u

end StrongCoupling.Pekar

end

section

open Set
namespace StrongCoupling.Pekar

def orbitLipschitzBound : ℝ := Real.sqrt
  (‖orbitGenerator none‖ ^ 2 + ∑ j : Fin 3, ‖orbitSpatialGenerator j‖ ^ 2)

lemma orbitLipschitzBound_nonneg : 0 ≤ orbitLipschitzBound := Real.sqrt_nonneg _

lemma orbit_phase_difference_bound (θ η : ℝ) (a : ℝ³) :
    ‖orbitAction (θ, a) centeredMinimizer -
      orbitAction (η, a) centeredMinimizer‖ ≤
        ‖orbitGenerator none‖ * |θ - η| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (s := (univ : Set ℝ))
    (fun t _ => (orbitGenerator_phase_hasDerivAt t a).hasDerivWithinAt)
    (fun t _ => (orbitAction_norm (t, a) (orbitGenerator none)).le)
    (convex_univ : Convex ℝ (univ : Set ℝ)) (mem_univ η) (mem_univ θ)
  simpa only [Real.norm_eq_abs] using h

lemma orbit_spatial_difference_bound (θ : ℝ) (a b : ℝ³) :
    ‖orbitAction (θ, a) centeredMinimizer -
      orbitAction (θ, b) centeredMinimizer‖ ≤
        orbitSpatialH1Bound * ‖a - b‖ := by
  exact Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (𝕜 := ℝ)
    (f := fun x : ℝ³ => orbitAction (θ, x) centeredMinimizer)
    (f' := fun x : ℝ³ => axisDerivativeCLM
      (fun j => orbitAction (θ, x) (orbitSpatialGenerator j)))
    (C := orbitSpatialH1Bound) (x := b) (y := a)
    (s := (univ : Set ℝ³))
    (fun x _ => (orbit_reference_spatial_hasFDerivAt θ x).hasFDerivWithinAt)
    (fun x _ => orbit_reference_spatial_derivative_bound θ x)
    (convex_univ : Convex ℝ (univ : Set ℝ³))
    (mem_univ b) (mem_univ a)

/-- The precise global H¹ orbit Lipschitz inequality from the stability argument. -/
theorem orbit_reference_lipschitz (y z : ℝ × ℝ³) :
    ‖orbitAction y centeredMinimizer -
      orbitAction z centeredMinimizer‖ ≤
        orbitLipschitzBound * Real.sqrt ((y.1 - z.1) ^ 2 + ‖y.2 - z.2‖ ^ 2) := by
  let p := ‖orbitGenerator none‖
  let S := orbitSpatialH1Bound
  let t := |y.1 - z.1|
  let h := ‖y.2 - z.2‖
  have hp : 0 ≤ p := norm_nonneg _
  have hS : 0 ≤ S := Real.sqrt_nonneg _
  have ht : 0 ≤ t := abs_nonneg _
  have hh : 0 ≤ h := norm_nonneg _
  have hV : orbitLipschitzBound ^ 2 = p ^ 2 + S ^ 2 := by
    have hs : S ^ 2 = ∑ j : Fin 3, ‖orbitSpatialGenerator j‖ ^ 2 :=
      Real.sq_sqrt (Finset.sum_nonneg (fun j _ => sq_nonneg ‖orbitSpatialGenerator j‖))
    rw [hs]
    exact Real.sq_sqrt (add_nonneg (sq_nonneg _) (Finset.sum_nonneg (fun j _ => sq_nonneg _)))
  have hR : Real.sqrt ((y.1 - z.1) ^ 2 + ‖y.2 - z.2‖ ^ 2) ^ 2 = t ^ 2 + h ^ 2 := by
    rw [Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
    dsimp [t, h]
    rw [sq_abs]
  have hcs : p * t + S * h ≤
      orbitLipschitzBound * Real.sqrt ((y.1 - z.1) ^ 2 + ‖y.2 - z.2‖ ^ 2) := by
    apply (sq_le_sq₀ (add_nonneg (mul_nonneg hp ht) (mul_nonneg hS hh))
      (mul_nonneg orbitLipschitzBound_nonneg (Real.sqrt_nonneg _))).mp
    rw [mul_pow, hV, hR]
    nlinarith [sq_nonneg (p * h - S * t)]
  calc
    _ ≤ ‖orbitAction (y.1, y.2) centeredMinimizer -
          orbitAction (z.1, y.2) centeredMinimizer‖ +
        ‖orbitAction (z.1, y.2) centeredMinimizer -
          orbitAction (z.1, z.2) centeredMinimizer‖ := by
      simpa only [dist_eq_norm] using dist_triangle
        (orbitAction y centeredMinimizer)
        (orbitAction (z.1, y.2) centeredMinimizer)
        (orbitAction z centeredMinimizer)
    _ ≤ p * t + S * h := add_le_add
      (orbit_phase_difference_bound y.1 z.1 y.2)
      (orbit_spatial_difference_bound z.1 y.2 z.2)
    _ ≤ _ := hcs

end StrongCoupling.Pekar

end

section

open Set
namespace StrongCoupling.Pekar

private lemma l2_axis_norm_bound
    (d : Fin 3 → L²₃) :
    ‖axisDerivativeCLM d‖ ≤ Real.sqrt (∑ j : Fin 3, ‖d j‖ ^ 2) := by
  refine ContinuousLinearMap.opNorm_le_bound
    (axisDerivativeCLM d : ℝ³ →L[ℝ] L²₃)
    (M := Real.sqrt (∑ j : Fin 3, ‖d j‖ ^ 2)) (Real.sqrt_nonneg _) ?_
  intro h
  have hn : ‖axisDerivativeCLM d h‖ ≤ ∑ j : Fin 3, |h j| * ‖d j‖ := by
    rw [axisDerivativeCLM_apply]
    exact (norm_sum_le _ _).trans_eq (by
      apply Finset.sum_congr rfl
      intro j _
      rw [norm_smul, Real.norm_eq_abs])
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun j : Fin 3 => |h j|) (fun j : Fin 3 => ‖d j‖)
  have hh : ‖h‖ ^ 2 = ∑ j : Fin 3, |h j| ^ 2 := by
    simpa only [Real.norm_eq_abs] using
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) h
  have hd : (Real.sqrt (∑ j : Fin 3, ‖d j‖ ^ 2)) ^ 2 = ∑ j : Fin 3, ‖d j‖ ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg (fun j _ => sq_nonneg ‖d j‖))
  have hs : 0 ≤ ∑ j : Fin 3, |h j| * ‖d j‖ :=
    Finset.sum_nonneg (fun j _ => mul_nonneg (abs_nonneg _) (norm_nonneg _))
  rw [← hh, ← hd] at hc
  have hp : 0 ≤ Real.sqrt (∑ j : Fin 3, ‖d j‖ ^ 2) * ‖h‖ :=
    mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  exact hn.trans ((sq_le_sq₀ hs hp).mp (by
    simpa only [mul_pow, mul_comm] using hc))

private def l2SpatialDerivative (w : WeakSpace 1) (θ : ℝ)
    (a : ℝ³) (j : Fin 3) : L²₃ :=
  Complex.exp ((θ : ℂ) * Complex.I) • (-lpTranslation 2 a (w.val (firstIndex j)))

private lemma l2SpatialDerivative_norm (w : WeakSpace 1) (θ : ℝ)
    (a : ℝ³) (j : Fin 3) :
    ‖l2SpatialDerivative w θ a j‖ = ‖w.val (firstIndex j)‖ := by
  unfold l2SpatialDerivative
  rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_neg,
    (lpTranslation 2 a).norm_map]

private lemma l2Orbit_spatial_hasFDerivAt (w : WeakSpace 1) (θ : ℝ)
    (a : ℝ³) :
    HasFDerivAt (fun x : ℝ³ =>
      (orbitAction (θ, x) w).val (MultiIndex.zero 1))
      (axisDerivativeCLM (fun j => l2SpatialDerivative w θ a j)) a := by
  refine axisDerivative_hasFDerivAt
    (f := fun x : ℝ³ =>
      (orbitAction (θ, x) w).val (MultiIndex.zero 1))
    (d := fun j (x : ℝ³) => l2SpatialDerivative w θ x j) ?_ ?_ a
  · intro j x
    have hd := (lpTranslation_sobolev_axis_hasDerivAt w j x).const_smul
      (Complex.exp ((θ : ℂ) * Complex.I))
    exact hd
  · intro j
    exact ((continuous_lpTranslation_orbit 2 (by norm_num)
      (w.val (firstIndex j))).neg).const_smul
        (Complex.exp ((θ : ℂ) * Complex.I))

lemma orbit_l2_spatial_difference_bound (w : WeakSpace 1)
    (θ : ℝ) (a b : ℝ³) :
    ‖(orbitAction (θ, a) w).val (MultiIndex.zero 1) -
      (orbitAction (θ, b) w).val (MultiIndex.zero 1)‖ ≤
        gradientNorm w * ‖a - b‖ := by
  refine Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (𝕜 := ℝ)
    (f := fun x : ℝ³ =>
      (orbitAction (θ, x) w).val (MultiIndex.zero 1))
    (f' := fun x : ℝ³ => axisDerivativeCLM
      (fun j => l2SpatialDerivative w θ x j))
    (C := gradientNorm w) (x := b) (y := a)
    (s := univ) (fun x _ => (l2Orbit_spatial_hasFDerivAt w θ x).hasFDerivWithinAt)
    (fun x _ => ?_) convex_univ (mem_univ _) (mem_univ _)
  simpa only [l2SpatialDerivative_norm, gradientNorm] using
    l2_axis_norm_bound (fun j => l2SpatialDerivative w θ x j)

lemma orbit_l2_phase_difference_bound (w : WeakSpace 1)
    (θ η : ℝ) (a : ℝ³) :
    ‖(orbitAction (θ, a) w).val (MultiIndex.zero 1) -
      (orbitAction (η, a) w).val (MultiIndex.zero 1)‖ ≤
        ‖w.val (MultiIndex.zero 1)‖ * |θ - η| := by
  let Z : WeakSpace 1 →L[ℝ] L²₃ :=
    (coordinate 1 (MultiIndex.zero 1)).restrictScalars ℝ
  have hd (t : ℝ) : HasDerivAt (fun s : ℝ =>
      (orbitAction (s, a) w).val (MultiIndex.zero 1))
      ((orbitAction (t, a) (Complex.I • w)).val (MultiIndex.zero 1)) t :=
    Z.hasFDerivAt.comp_hasDerivAt t (orbitAction_phase_hasDerivAt w a t)
  have hb (t : ℝ) : ‖(orbitAction (t, a) (Complex.I • w)).val
      (MultiIndex.zero 1)‖ ≤ ‖w.val (MultiIndex.zero 1)‖ := by
    rw [orbitAction_zeroth_norm]
    change ‖Complex.I • w.val (MultiIndex.zero 1)‖ ≤ _
    rw [norm_smul, Complex.norm_I, one_mul]
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (s := (univ : Set ℝ)) (fun t _ => (hd t).hasDerivWithinAt) (fun t _ => hb t)
    convex_univ (mem_univ η) (mem_univ θ)
  simpa only [Real.norm_eq_abs] using h

/-- The exact Euclidean parameter estimate, with the H¹ norm
as coefficient, for any vector to which the contraction applies. -/
theorem orbit_l2_lipschitz (w : WeakSpace 1)
    (y z : ℝ × ℝ³) :
    ‖(orbitAction y w).val (MultiIndex.zero 1) -
      (orbitAction z w).val (MultiIndex.zero 1)‖ ≤
        ‖w‖ * Real.sqrt ((y.1 - z.1) ^ 2 + ‖y.2 - z.2‖ ^ 2) := by
  let p := ‖w.val (MultiIndex.zero 1)‖
  let S := gradientNorm w
  let t := |y.1 - z.1|
  let h := ‖y.2 - z.2‖
  have hp : 0 ≤ p := norm_nonneg _
  have hS : 0 ≤ S := Real.sqrt_nonneg _
  have ht : 0 ≤ t := abs_nonneg _
  have hh : 0 ≤ h := norm_nonneg _
  have hV : ‖w‖ ^ 2 = p ^ 2 + S ^ 2 := firstOrder_norm_sq w
  have hR : Real.sqrt ((y.1 - z.1) ^ 2 + ‖y.2 - z.2‖ ^ 2) ^ 2 = t ^ 2 + h ^ 2 := by
    rw [Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
    dsimp [t, h]
    rw [sq_abs]
  have hcs : p * t + S * h ≤ ‖w‖ * Real.sqrt ((y.1 - z.1) ^ 2 + ‖y.2 - z.2‖ ^ 2) := by
    apply (sq_le_sq₀ (add_nonneg (mul_nonneg hp ht) (mul_nonneg hS hh))
      (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))).mp
    rw [mul_pow, hV, hR]
    nlinarith [sq_nonneg (p * h - S * t)]
  calc
    _ ≤ ‖(orbitAction (y.1, y.2) w).val (MultiIndex.zero 1) -
          (orbitAction (z.1, y.2) w).val (MultiIndex.zero 1)‖ +
        ‖(orbitAction (z.1, y.2) w).val (MultiIndex.zero 1) -
          (orbitAction (z.1, z.2) w).val (MultiIndex.zero 1)‖ := by
      simpa only [dist_eq_norm] using dist_triangle
        ((orbitAction y w).val (MultiIndex.zero 1))
        ((orbitAction (z.1, y.2) w).val (MultiIndex.zero 1))
        ((orbitAction z w).val (MultiIndex.zero 1))
    _ ≤ p * t + S * h := add_le_add
      (orbit_l2_phase_difference_bound w y.1 z.1 y.2)
      (orbit_l2_spatial_difference_bound w z.1 y.2 z.2)
    _ ≤ _ := hcs

end StrongCoupling.Pekar

end
