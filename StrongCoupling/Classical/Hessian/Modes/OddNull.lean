module

public import StrongCoupling.Analysis.Sobolev.OddGraph
public import StrongCoupling.Analysis.Sobolev.RealIsometries
public import StrongCoupling.Classical.Functional.Basic
public import StrongCoupling.Classical.Hessian.Modes.Equality

/-!
# Odd null vectors are multiples of the positive mode

Restrict a null vector to the half-space and use the equality case there. Odd
symmetry determines its values on the other side.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2
open StrongCoupling.Analysis.Sobolev StrongCoupling.Analysis.Riesz

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open MeasureTheory
namespace StrongCoupling.Pekar

theorem halfSpaceGround_realRestriction_fixed
    (n : ℝ³) (h : RealWeakSpace 1) :
    halfSpaceRealProjection n
      (halfSpaceSobolevRestriction n (RealWeakSpace.toComplex h)) =
      halfSpaceSobolevRestriction n (RealWeakSpace.toComplex h) := by
  ext β : 1
  apply Lp.ext
  let v := halfSpaceSobolevRestriction n (RealWeakSpace.toComplex h)
  have hp := halfSpaceRealProjection_coordinate_ae n v β
  have hr := LpToLpRestrictCLM_coeFn ℂ (positiveNormalHalfSpace n) (h.val β)
  have hh := ae_restrict_of_ae (s := positiveNormalHalfSpace n)
    (RealWeakSpace.coordinate_ae_real h β)
  filter_upwards [hp, hr, hh] with x hp hr hh
  change (halfSpaceRealProjection n v β) x = (v β) x
  rw [hp]
  have hr' : (v β) x = (h.val β) x := by
    change (v β) x = (h.val β) x at hr
    exact hr
  have hi : ((v β) x).im = 0 := by rw [hr']; exact hh
  apply Complex.ext <;> simp [hi]

def realOddRestriction
    (n : ℝ³) (hn : ‖n‖ = 1)
    (h : RealWeakSpace 1)
    (hodd : realOrthogonalIsometry (normalReflection n) h = -h) :
    HalfSpaceRealZeroBoundarySpace n := by
  have hc : orthogonalIsometry (normalReflection n)
      (RealWeakSpace.toComplex h) =
      -RealWeakSpace.toComplex h := by
    apply Subtype.ext
    change (realOrthogonalIsometry (normalReflection n) h).val = (-h).val
    exact congrArg (fun w : RealWeakSpace 1 => w.val) hodd
  exact ⟨⟨halfSpaceSobolevRestriction n (RealWeakSpace.toComplex h),
      odd_sobolev_restriction_mem_zeroBoundaryGraph n hn _ hc⟩,
    halfSpaceGround_realRestriction_fixed n h⟩

theorem realOddExtension_restrict
    (n : ℝ³) (hn : ‖n‖ = 1)
    (h : RealWeakSpace 1)
    (hodd : realOrthogonalIsometry (normalReflection n) h = -h) :
    realOddExtension n hn
      (realOddRestriction n hn h hodd) = h := by
  have hc : orthogonalIsometry (normalReflection n)
      (RealWeakSpace.toComplex h) =
      -RealWeakSpace.toComplex h := by
    apply Subtype.ext
    change (realOrthogonalIsometry (normalReflection n) h).val = (-h).val
    exact congrArg (fun w : RealWeakSpace 1 => w.val) hodd
  let g : ↥(oddSobolevGraph n) :=
    ⟨RealWeakSpace.toComplex h, (mem_oddSobolevGraph_iff n _).mpr hc⟩
  have heq : (oddHalfSpaceEquiv n hn).symm
      (realOddRestriction n hn h hodd).val = g := by
    apply (oddHalfSpaceEquiv n hn).injective
    rw [ContinuousLinearEquiv.apply_symm_apply]
    rfl
  apply Subtype.ext
  exact congrArg (fun w : ↥(oddSobolevGraph n) => w.val.val) heq

end StrongCoupling.Pekar

end

section

open MeasureTheory
namespace StrongCoupling.Pekar

theorem halfSpaceGround_odd_eq_of_restricted_zeroth_eq
    (n : ℝ³) (hn : ‖n‖ = 1)
    (g k : WeakSpace 1)
    (hg : orthogonalIsometry (normalReflection n) g = -g)
    (hk : orthogonalIsometry (normalReflection n) k = -k)
    (he : halfSpaceL2Restriction n (g.val (MultiIndex.zero 1)) =
      halfSpaceL2Restriction n (k.val (MultiIndex.zero 1))) :
    g = k := by
  let a := g.val (MultiIndex.zero 1)
  let b := k.val (MultiIndex.zero 1)
  have ha : orthogonalPullback (normalReflection n) a = -a := by
    have h := congrArg (fun w : WeakSpace 1 =>
      w.val (MultiIndex.zero 1)) hg
    rw [orthogonalIsometry_zero] at h
    exact h
  have hb : orthogonalPullback (normalReflection n) b = -b := by
    have h := congrArg (fun w : WeakSpace 1 =>
      w.val (MultiIndex.zero 1)) hk
    rw [orthogonalIsometry_zero] at h
    exact h
  have hhalf : halfSpaceL2Restriction n (a - b) = 0 := by
    rw [map_sub, he, sub_self]
  have hodd : orthogonalPullback (normalReflection n) (a - b) = -(a - b) := by
    rw [map_sub, ha, hb]
    abel
  have hs := halfSpaceL2_norm_sq_split n hn (a - b)
  change ‖a - b‖ ^ 2 =
      ‖halfSpaceL2Restriction n (a - b)‖ ^ 2 +
        ‖halfSpaceL2Restriction n
          (orthogonalPullback (normalReflection n) (a - b))‖ ^ 2 at hs
  rw [hhalf, hodd, map_neg, hhalf, norm_zero, norm_neg] at hs
  simp only [norm_zero] at hs
  have hz : ‖a - b‖ = 0 := by nlinarith [norm_nonneg (a - b)]
  have hab : a = b := sub_eq_zero.mp (norm_eq_zero.mp hz)
  exact weakSpace_zeroth_injective 1 hab

end StrongCoupling.Pekar

end

section

open MeasureTheory
namespace StrongCoupling.Pekar

theorem halfSpaceGround_realOddNull_half_mode_ae
    (n : ℝ³) (hn : ‖n‖ = 1)
    (h : RealWeakSpace 1)
    (hodd : realOrthogonalIsometry (normalReflection n) h = -h)
    (hnull : ∀ k : RealWeakSpace 1, unitLinearizedRealForm h k = 0) :
    ∃ c : ℝ,
      (realOddRestriction n hn h hodd).val.val
        (MultiIndex.zero 1) =ᵐ[
          (volume : Measure ℝ³).restrict
            (positiveNormalHalfSpace n)]
        (fun x => c • halfSpaceModeRepresentative n x) := by
  let v := realOddRestriction n hn h hodd
  have hz : halfSpaceForm n hn v = 0 := by
    unfold halfSpaceForm
    rw [realOddExtension_restrict n hn h hodd,
      hnull h, mul_zero]
  exact halfSpaceForm_eq_zero_iff_mode_ae n hn v hz

end StrongCoupling.Pekar

end

section

open MeasureTheory
namespace StrongCoupling.Pekar

theorem halfSpaceGround_realOddNull_full_mode
    (n : ℝ³) (hn : ‖n‖ = 1)
    (h : RealWeakSpace 1)
    (hodd : realOrthogonalIsometry (normalReflection n) h = -h)
    (hnull : ∀ k : RealWeakSpace 1, unitLinearizedRealForm h k = 0) :
    ∃ c : ℝ, RealWeakSpace.toComplex h =
      c • halfSpaceModeSobolev n := by
  obtain ⟨c, hhalf⟩ :=
    halfSpaceGround_realOddNull_half_mode_ae n hn h hodd hnull
  let H := positiveNormalHalfSpace n
  let ν : Measure ℝ³ := volume.restrict H
  have hhalf' : halfSpaceL2Restriction n (h.val (MultiIndex.zero 1)) =ᵐ[ν]
      (fun x => c • halfSpaceModeRepresentative n x) := by
    exact hhalf
  have hmode : halfSpaceL2Restriction n
      ((halfSpaceModeSobolev n).val (MultiIndex.zero 1)) =ᵐ[ν]
        halfSpaceModeRepresentative n := by
    have hr := LpToLpRestrictCLM_coeFn ℂ H
      ((halfSpaceModeSobolev n).val (MultiIndex.zero 1))
    have hm := ae_restrict_of_ae (s := H)
      (halfSpaceModeSobolev_zeroth_ae n)
    exact hr.trans hm
  have hres : halfSpaceL2Restriction n (h.val (MultiIndex.zero 1)) =
      c • halfSpaceL2Restriction n
        ((halfSpaceModeSobolev n).val (MultiIndex.zero 1)) := by
    apply Lp.ext
    filter_upwards [hhalf', hmode,
      Lp.coeFn_smul c (halfSpaceL2Restriction n
        ((halfSpaceModeSobolev n).val (MultiIndex.zero 1)))]
      with x hh hm hs
    rw [hh, hs]
    simp only [Pi.smul_apply]
    rw [hm]
  have hoddcomplex : orthogonalIsometry (normalReflection n)
      (RealWeakSpace.toComplex h) =
      -RealWeakSpace.toComplex h := by
    apply Subtype.ext
    change (realOrthogonalIsometry (normalReflection n) h).val = (-h).val
    exact congrArg (fun w : RealWeakSpace 1 => w.val) hodd
  have hoddmode : orthogonalIsometry (normalReflection n)
      (c • halfSpaceModeSobolev n) =
      -(c • halfSpaceModeSobolev n) := by
    change (orthogonalIsometry (normalReflection n)).toLinearIsometry.toContinuousLinearMap
      (c • halfSpaceModeSobolev n) = _
    rw [ContinuousLinearMap.map_smul_of_tower]
    change c • orthogonalIsometry (normalReflection n)
      (halfSpaceModeSobolev n) = _
    rw [halfSpaceModeSobolev_odd n hn, smul_neg]
  have hres' : halfSpaceL2Restriction n
      ((RealWeakSpace.toComplex h).val (MultiIndex.zero 1)) =
      halfSpaceL2Restriction n
        ((c • halfSpaceModeSobolev n).val (MultiIndex.zero 1)) := by
    change halfSpaceL2Restriction n (h.val (MultiIndex.zero 1)) =
      halfSpaceL2Restriction n
        (c • (halfSpaceModeSobolev n).val (MultiIndex.zero 1))
    rw [(halfSpaceL2Restriction n).map_smul_of_tower]
    exact hres
  exact ⟨c, halfSpaceGround_odd_eq_of_restricted_zeroth_eq
    n hn _ _ hoddcomplex hoddmode hres'⟩

end StrongCoupling.Pekar

end
