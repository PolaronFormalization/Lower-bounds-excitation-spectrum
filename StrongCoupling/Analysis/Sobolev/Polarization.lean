module

public import StrongCoupling.Analysis.Sobolev.Lattice
public import StrongCoupling.Analysis.Sobolev.OddRestriction
public import StrongCoupling.Analysis.Sobolev.Reflection

/-!
# Polarization of a real Sobolev function

Reorder the reflected pair by placing the larger value on the positive side.
Restriction of the odd difference to the half-space gives the Sobolev
coordinates.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open Classical
open Set
namespace StrongCoupling.Analysis.Sobolev

def halfSpacePolarization (n : ℝ³) (b : ℝ)
    (u : ℝ³ → ℝ) (x : ℝ³) : ℝ :=
  if x ∈ affinePositiveHalfSpace n b then max (u x) (u (halfSpaceReflection n b x))
    else min (u x) (u (halfSpaceReflection n b x))

lemma halfSpacePolarization_nonneg (n : ℝ³) (b : ℝ)
    (u : ℝ³ → ℝ) (hu : ∀ x, 0 ≤ u x) (x : ℝ³) :
    0 ≤ halfSpacePolarization n b u x := by
  unfold halfSpacePolarization
  split_ifs
  · exact le_max_of_le_left (hu x)
  · exact le_min (hu x) (hu _)

lemma halfSpacePolarization_reflected_pair_sq (n : ℝ³)
    (hn : ‖n‖ = 1) (b : ℝ) (u : ℝ³ → ℝ)
    (x : ℝ³) (hx : x ∈ affinePositiveHalfSpace n b) :
    halfSpacePolarization n b u x ^ 2 +
      halfSpacePolarization n b u (halfSpaceReflection n b x) ^ 2 =
      u x ^ 2 + u (halfSpaceReflection n b x) ^ 2 := by
  have hs := (halfSpaceReflection_mem_negative_iff n hn b x).mpr hx
  have hs' : halfSpaceReflection n b x ∉ affinePositiveHalfSpace n b := by
    change ¬ b < inner ℝ n (halfSpaceReflection n b x)
    change inner ℝ n (halfSpaceReflection n b x) < b at hs
    exact not_lt_of_gt hs
  simp only [halfSpacePolarization, ite_eq_left hx, ite_eq_right hs',
    halfSpaceReflection_involutive n b x]
  rcases le_total (u x) (u (halfSpaceReflection n b x)) with h | h
  · rw [max_eq_right h, min_eq_right h]
    ring
  · rw [max_eq_left h, min_eq_left h]

end StrongCoupling.Analysis.Sobolev

end

section

open MeasureTheory Set Filter
namespace StrongCoupling.Analysis.Sobolev

lemma realNormalReflection_involutive (n : ℝ³)
    (u : RealWeakSpace 1) :
    realOrthogonalIsometry (normalReflection n)
      (realOrthogonalIsometry (normalReflection n) u) = u := by
  apply Subtype.ext
  change (orthogonalPullbackH1 (normalReflection n)
    (orthogonalPullbackH1 (normalReflection n) (RealWeakSpace.toComplex u))).val =
      (RealWeakSpace.toComplex u).val
  exact congrArg (fun v : WeakSpace 1 => v.val)
    (orthogonalPullbackH1_symm_apply (normalReflection n) (RealWeakSpace.toComplex u))

lemma realNormalDifference_odd (n : ℝ³)
    (u : RealWeakSpace 1) :
    realOrthogonalIsometry (normalReflection n)
      (u - realOrthogonalIsometry (normalReflection n) u) =
      -(u - realOrthogonalIsometry (normalReflection n) u) := by
  rw [map_sub, realNormalReflection_involutive]
  abel

def normalPolarizationMask (n : ℝ³) (hn : ‖n‖ = 1)
    (u : RealWeakSpace 1) : RealWeakSpace 1 :=
  (exists_realOddSobolev_positiveHalfSpace n hn
    (u - realOrthogonalIsometry (normalReflection n) u)
    (realNormalDifference_odd n u)).choose

lemma normalPolarizationMask_coordinate (n : ℝ³) (hn : ‖n‖ = 1)
    (u : RealWeakSpace 1) (β : MultiIndex 1) :
    (normalPolarizationMask n hn u).val β =
      positiveHalfSpaceLp n ((u - realOrthogonalIsometry (normalReflection n) u).val β) :=
  (exists_realOddSobolev_positiveHalfSpace n hn
    (u - realOrthogonalIsometry (normalReflection n) u)
    (realNormalDifference_odd n u)).choose_spec β

def normalPolarization (n : ℝ³) (hn : ‖n‖ = 1)
    (u : RealWeakSpace 1) : RealWeakSpace 1 :=
  latticeMin u (realOrthogonalIsometry (normalReflection n) u) +
    realAbs (normalPolarizationMask n hn u)

private lemma min_add_abs_sub (a b : ℝ) : min a b + |a - b| = max a b := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [min_eq_right h, max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring

lemma normalPolarization_zeroth_ae (n : ℝ³) (hn : ‖n‖ = 1)
    (u : RealWeakSpace 1) :
    (normalPolarization n hn u).val (MultiIndex.zero 1) =ᵐ[volume]
      (fun x => (halfSpacePolarization n 0
        (fun y => (u.val (MultiIndex.zero 1) y).re) x : ℂ)) := by
  let R := realOrthogonalIsometry (normalReflection n)
  let p := normalPolarizationMask n hn u
  have hp := positiveHalfSpaceLp_ae n ((u - R u).val (MultiIndex.zero 1))
  rw [← normalPolarizationMask_coordinate n hn u (MultiIndex.zero 1)] at hp
  have hr : (R u).val (MultiIndex.zero 1) =ᵐ[volume]
      (fun x => u.val (MultiIndex.zero 1) (normalReflection n x)) := by
    rw [realOrthogonalIsometry_zero]
    exact orthogonalPullback_ae _ _
  filter_upwards [Lp.coeFn_add ((latticeMin u (R u)).val (MultiIndex.zero 1))
      ((realAbs p).val (MultiIndex.zero 1)),
    latticeMin_zeroth_ae u (R u), realAbs_zeroth_ae p, hp,
    Lp.coeFn_sub (u.val (MultiIndex.zero 1)) ((R u).val (MultiIndex.zero 1)),
    hr] with x hw hmin hab hp hd hr
  change ((latticeMin u (R u)).val (MultiIndex.zero 1) +
    (realAbs p).val (MultiIndex.zero 1)) x = _
  change (u - R u).val (MultiIndex.zero 1) x = _ at hd
  change p.val (MultiIndex.zero 1) x =
    (affinePositiveHalfSpace n 0).indicator
      ((u - R u).val (MultiIndex.zero 1)) x at hp
  simp only [Pi.sub_apply] at hd
  rw [hw, Pi.add_apply, hmin, hab, hp]
  by_cases hx : x ∈ affinePositiveHalfSpace n 0
  · rw [Set.indicator_of_mem hx, hd, Complex.sub_re, hr]
    change ((min (u.val (MultiIndex.zero 1) x).re
      (u.val (MultiIndex.zero 1) (normalReflection n x)).re : ℝ) : ℂ) +
      ((|(u.val (MultiIndex.zero 1) x).re -
        (u.val (MultiIndex.zero 1) (normalReflection n x)).re| : ℝ) : ℂ) = _
    rw [← Complex.ofReal_add, min_add_abs_sub]
    simp only [halfSpacePolarization, ite_eq_left hx, halfSpaceReflection_apply,
      zero_smul, sub_zero, add_zero]
  · rw [Set.indicator_of_notMem hx, Complex.zero_re, abs_zero, Complex.ofReal_zero, add_zero, hr]
    simp only [halfSpacePolarization, ite_eq_right hx, halfSpaceReflection_apply,
      zero_smul, sub_zero, add_zero]

end StrongCoupling.Analysis.Sobolev

end

section

open Classical
open MeasureTheory Set Filter
namespace StrongCoupling.Analysis.Sobolev

lemma normalPolarizationAbsMask_coordinate_ae (n : ℝ³) (hn : ‖n‖ = 1)
    (u : RealWeakSpace 1) (β : MultiIndex 1) :
    (realAbs (normalPolarizationMask n hn u)).val β =ᵐ[volume]
      (positiveNormalHalfSpace n).indicator
        ((realAbs (u - realOrthogonalIsometry (normalReflection n) u)).val β) := by
  let d := u - realOrthogonalIsometry (normalReflection n) u
  let p := normalPolarizationMask n hn u
  have hp (γ : MultiIndex 1) : p.val γ =ᵐ[volume]
      (positiveNormalHalfSpace n).indicator (d.val γ) := by
    rw [normalPolarizationMask_coordinate]
    exact positiveHalfSpaceLp_ae n (d.val γ)
  obtain ⟨o, rfl⟩ := firstOrderIndexEquiv.surjective β
  cases o with
  | none =>
    change (realAbs p).val (MultiIndex.zero 1) =ᵐ[volume]
      (positiveNormalHalfSpace n).indicator ((realAbs d).val (MultiIndex.zero 1))
    filter_upwards [realAbs_zeroth_ae p, realAbs_zeroth_ae d,
      hp (MultiIndex.zero 1)] with x ha hb hc
    by_cases hx : x ∈ positiveNormalHalfSpace n
    · rw [Set.indicator_of_mem hx] at hc ⊢
      rw [ha, hc, hb]
    · rw [Set.indicator_of_notMem hx] at hc ⊢
      rw [ha, hc]
      simp
  | some j =>
    change (realAbs p).val (firstIndex j) =ᵐ[volume]
      (positiveNormalHalfSpace n).indicator ((realAbs d).val (firstIndex j))
    filter_upwards [realAbs_first_ae p j, realAbs_first_ae d j,
      hp (MultiIndex.zero 1), hp (firstIndex j)] with x ha hb hc hd
    by_cases hx : x ∈ positiveNormalHalfSpace n
    · rw [Set.indicator_of_mem hx] at hc hd ⊢
      rw [ha, hc, hd, hb]
    · rw [Set.indicator_of_notMem hx] at hc hd ⊢
      rw [ha, hd, mul_zero]

/-- The coordinate statement includes the value and each weak first derivative. -/
theorem normalPolarization_coordinate_ae (n : ℝ³) (hn : ‖n‖ = 1)
    (u : RealWeakSpace 1) (β : MultiIndex 1) :
    (normalPolarization n hn u).val β =ᵐ[volume]
      (fun x => if x ∈ positiveNormalHalfSpace n then
        (latticeMax u (realOrthogonalIsometry (normalReflection n) u)).val β x
      else (latticeMin u (realOrthogonalIsometry (normalReflection n) u)).val β x) := by
  let R := realOrthogonalIsometry (normalReflection n)
  have he : (latticeMax u (R u)).val β =
      (latticeMin u (R u)).val β + (realAbs (u - R u)).val β :=
    congrArg (fun g : RealWeakSpace 1 => g.val β) (latticeMax_eq_min_add_abs u (R u))
  have hmax : (latticeMax u (R u)).val β =ᵐ[volume]
      (fun x => (latticeMin u (R u)).val β x + (realAbs (u - R u)).val β x) := by
    rw [he]
    exact Lp.coeFn_add _ _
  have hw : (normalPolarization n hn u).val β =ᵐ[volume]
      (fun x => (latticeMin u (R u)).val β x +
        (realAbs (normalPolarizationMask n hn u)).val β x) :=
    Lp.coeFn_add _ _
  filter_upwards [hmax, hw, normalPolarizationAbsMask_coordinate_ae n hn u β] with x hm hw ha
  by_cases hx : x ∈ positiveNormalHalfSpace n
  · rw [ite_eq_left hx, hw, ha, Set.indicator_of_mem hx]
    exact hm.symm
  · rw [ite_eq_right hx, hw, ha, Set.indicator_of_notMem hx, add_zero]

end StrongCoupling.Analysis.Sobolev

end
