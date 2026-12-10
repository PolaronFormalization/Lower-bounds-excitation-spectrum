module

public import StrongCoupling.Analysis.Compactness.WeakMaps
public import StrongCoupling.Analysis.Riesz.Homogeneous
public import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Quadratic defects under weak convergence

Mass and kinetic energy decouple along weakly convergent sequences.
For the interaction we also allow a perturbation tending strongly to zero.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter Set
open scoped Topology InnerProductSpace
open StrongCoupling.Analysis.Sobolev StrongCoupling.Analysis.Riesz

namespace StrongCoupling.Pekar

local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

private lemma norm_sq_splitting_of_inner_tendsto
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (v : ℕ → H) (x : H)
    (hx : Tendsto (fun k => ⟪v k, x⟫_ℂ) atTop (𝓝 ⟪x, x⟫_ℂ)) :
    Tendsto (fun k => ‖v k‖ ^ 2 - ‖x‖ ^ 2 - ‖v k - x‖ ^ 2) atTop (𝓝 0) := by
  have hself : RCLike.re (⟪x, x⟫_ℂ) = ‖x‖ ^ 2 := by
    exact (norm_sq_eq_re_inner (𝕜 := ℂ) x).symm
  have ht := (((Complex.continuous_re.tendsto _).comp hx).sub_const (‖x‖ ^ 2)).const_mul 2
  change Tendsto (fun k => 2 * (RCLike.re (⟪v k, x⟫_ℂ) - ‖x‖ ^ 2)) atTop
    (𝓝 (2 * (RCLike.re (⟪x, x⟫_ℂ) - ‖x‖ ^ 2))) at ht
  have he (k : ℕ) : ‖v k‖ ^ 2 - ‖x‖ ^ 2 - ‖v k - x‖ ^ 2 =
      2 * (RCLike.re (⟪v k, x⟫_ℂ) - ‖x‖ ^ 2) := by
    rw [norm_sub_sq (𝕜 := ℂ)]
    ring
  simpa only [Function.comp_def, he, hself, sub_self, mul_zero] using ht

/-- Weakly convergent sequences are uniformly bounded in H¹. -/
theorem norm_bounded_of_weak
    (v : ℕ → WeakSpace 1) (u : WeakSpace 1)
    (hw : ∀ y : WeakSpace 1,
      Tendsto (fun k => ⟪v k, y⟫_ℂ) atTop (𝓝 ⟪u, y⟫_ℂ)) :
    ∃ C : ℝ, ∀ k, ‖v k‖ ≤ C := by
  have hp : ∀ y : WeakSpace 1, ∃ C : ℝ,
      ∀ k, ‖innerSL ℂ (v k) y‖ ≤ C := by
    intro y
    obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ (hw y)).exists_norm_le
    exact ⟨C, fun k => hC _ (Set.mem_range_self k)⟩
  obtain ⟨C, hC⟩ := banach_steinhaus (g := fun k => innerSL ℂ (v k)) hp
  exact ⟨C, fun k => by simpa only [innerSL_apply_norm] using hC k⟩

/-- The mass defect tends to zero for the remainder vₖ − u. -/
theorem mass_splitting_of_weak
    (v : ℕ → WeakSpace 1) (u : WeakSpace 1)
    (hw : ∀ y : WeakSpace 1,
      Tendsto (fun k => ⟪v k, y⟫_ℂ) atTop (𝓝 ⟪u, y⟫_ℂ)) :
    Tendsto (fun k => ‖(v k).val (MultiIndex.zero 1)‖ ^ 2 -
      ‖u.val (MultiIndex.zero 1)‖ ^ 2 -
      ‖(v k - u).val (MultiIndex.zero 1)‖ ^ 2) atTop (𝓝 0) := by
  let L := coordinate 1 (MultiIndex.zero 1)
  have h := norm_sq_splitting_of_inner_tendsto (fun k => L (v k)) (L u)
    (L.tendsto_inner_map_of_weak hw (L u))
  change Tendsto (fun k => ‖L (v k)‖ ^ 2 - ‖L u‖ ^ 2 - ‖L (v k - u)‖ ^ 2)
    atTop (𝓝 0)
  simpa only [map_sub] using h

/-- Applying the gradient map gives the same splitting for the kinetic energy. -/
theorem kinetic_splitting_of_weak
    (v : ℕ → WeakSpace 1) (u : WeakSpace 1)
    (hw : ∀ y : WeakSpace 1,
      Tendsto (fun k => ⟪v k, y⟫_ℂ) atTop (𝓝 ⟪u, y⟫_ℂ)) :
    Tendsto (fun k => gradientNorm (v k) ^ 2 - gradientNorm u ^ 2 -
      gradientNorm (v k - u) ^ 2) atTop (𝓝 0) := by
  have h := norm_sq_splitting_of_inner_tendsto (fun k => gradientMap (v k))
    (gradientMap u) (gradientMap.tendsto_inner_map_of_weak hw (gradientMap u))
  simpa only [← gradientMap_norm, map_sub] using h

/-- A bounded remainder field, weakly orthogonal to the fixed field, and a
strongly vanishing density error give the exact interaction square splitting. -/
theorem field_norm_splitting (x : L²₃)
    (r e : ℕ → L²₃) (C : ℝ)
    (hr : ∀ n, ‖r n‖ ≤ C)
    (hw : Tendsto (fun n => ⟪x, r n⟫_ℂ) atTop (𝓝 0))
    (he : Tendsto e atTop (𝓝 0)) :
    Tendsto (fun n => ‖x + r n + e n‖ ^ 2 - ‖x‖ ^ 2 - ‖r n‖ ^ 2)
      atTop (𝓝 0) := by
  have hen : Tendsto (fun n => ‖e n‖) atTop (𝓝 0) := by
    simpa only [norm_zero] using he.norm
  have hb (n : ℕ) : ‖x + r n‖ ≤ ‖x‖ + C :=
    (norm_add_le _ _).trans (add_le_add le_rfl (hr n))
  have hip : Tendsto (fun n => ‖⟪x + r n, e n⟫_ℂ‖) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => norm_nonneg _) (fun n =>
      (norm_inner_le_norm (x + r n) (e n)).trans
        (mul_le_mul_of_nonneg_right (hb n) (norm_nonneg _)))
    simpa only [mul_zero] using hen.const_mul (‖x‖ + C)
  have hi : Tendsto (fun n => ⟪x + r n, e n⟫_ℂ) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa only [sub_zero] using hip)
  have hwr := (Complex.continuous_re.tendsto _).comp hw
  have hir := (Complex.continuous_re.tendsto _).comp hi
  change Tendsto (fun n => RCLike.re (⟪x, r n⟫_ℂ)) atTop (𝓝 0) at hwr
  change Tendsto (fun n => RCLike.re (⟪x + r n, e n⟫_ℂ)) atTop (𝓝 0) at hir
  have ht := ((hwr.const_mul 2).add (hir.const_mul 2)).add (hen.pow 2)
  have hid (n : ℕ) : ‖x + r n + e n‖ ^ 2 - ‖x‖ ^ 2 - ‖r n‖ ^ 2 =
      2 * RCLike.re (⟪x, r n⟫_ℂ) +
        2 * RCLike.re (⟪x + r n, e n⟫_ℂ) + ‖e n‖ ^ 2 := by
    rw [norm_add_sq (𝕜 := ℂ) (x + r n) (e n), norm_add_sq (𝕜 := ℂ) x (r n)]
    ring
  simpa only [Function.comp_def, Complex.zero_re, mul_zero, add_zero,
    zero_pow (by decide : (2 : ℕ) ≠ 0), hid] using ht

end StrongCoupling.Pekar
