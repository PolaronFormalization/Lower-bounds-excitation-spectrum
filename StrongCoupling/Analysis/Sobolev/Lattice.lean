module

public import Mathlib.Basic.Real.Sign
public import StrongCoupling.Analysis.Sobolev.Modulus
public import StrongCoupling.Analysis.Sobolev.Truncation

/-!
# Lattice operations in real H¹

The positive and negative parts determine pointwise minima and maxima. On the set
where the two functions coincide, their weak gradients agree almost everywhere.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open MeasureTheory Filter
open scoped InnerProductSpace
namespace StrongCoupling.Analysis.Sobolev

private lemma modulusDifferential_real (z w : ℂ) (hz : z.im = 0) (hw : w.im = 0) :
    modulusDifferential z w = (Real.sign z.re : ℂ) * w := by
  have hscalar (r s : ℝ) : r * s / |r| = Real.sign r * s := by
    rcases lt_trichotomy r 0 with hn | he | hp
    · rw [abs_of_neg hn, Real.sign_of_neg hn]
      field_simp [hn.ne]
    · subst r
      simp
    · rw [abs_of_pos hp, Real.sign_of_pos hp]
      field_simp [hp.ne']
  have hz' : z = (z.re : ℂ) := by apply Complex.ext <;> simp [hz]
  have hw' : w = (w.re : ℂ) := by apply Complex.ext <;> simp [hw]
  by_cases h0 : z = 0
  · simp [modulusDifferential, h0]
  · have hr : z.re ≠ 0 := by intro h; apply h0; rw [hz', h]; rfl
    rw [modulusDifferential, ite_eq_right h0]
    have hn : (star z * w).re = z.re * w.re := by rw [hz', hw']; simp
    have hnorm : ‖z‖ = |z.re| := by
      rw [hz', Complex.norm_real, Real.norm_eq_abs]
      simp only [Complex.ofReal_re]
    rw [hn, hnorm, hscalar, Complex.ofReal_mul]
    exact congrArg (fun a : ℂ => (Real.sign z.re : ℂ) * a) hw'.symm

/-- The absolute value as a function on real H¹. -/
def realAbs (f : RealWeakSpace 1) : RealWeakSpace 1 :=
  (exists_modulus (RealWeakSpace.toComplex f)).choose

lemma realAbs_zeroth_ae (f : RealWeakSpace 1) :
    (realAbs f).val (MultiIndex.zero 1) =ᵐ[volume]
      (fun x => ((|((f.val (MultiIndex.zero 1)) x).re| : ℝ) : ℂ)) := by
  have hv := (exists_modulus (RealWeakSpace.toComplex f)).choose_spec.1
  filter_upwards [hv, RealWeakSpace.coordinate_ae_real f (MultiIndex.zero 1)] with x hx hr
  change (realAbs f).val (MultiIndex.zero 1) x =
    (‖f.val (MultiIndex.zero 1) x‖ : ℂ) at hx
  rw [hx]
  have he : f.val (MultiIndex.zero 1) x = ((f.val (MultiIndex.zero 1) x).re : ℂ) := by
    apply Complex.ext <;> simp [hr]
  change (‖f.val (MultiIndex.zero 1) x‖ : ℂ) = _
  rw [he]
  simp only [Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_re]

lemma realAbs_first_ae (f : RealWeakSpace 1) (j : Fin 3) :
    (realAbs f).val (firstIndex j) =ᵐ[volume]
      (fun x => (Real.sign (f.val (MultiIndex.zero 1) x).re : ℂ) *
        f.val (firstIndex j) x) := by
  have hv := (exists_modulus (RealWeakSpace.toComplex f)).choose_spec.2.1 j
  filter_upwards [hv, RealWeakSpace.coordinate_ae_real f (MultiIndex.zero 1),
    RealWeakSpace.coordinate_ae_real f (firstIndex j)] with x hx hr hd
  exact hx.trans (modulusDifferential_real _ _ hr hd)

/-- Positive part, as an operation on the real graph. -/
def positivePart (f : RealWeakSpace 1) : RealWeakSpace 1 :=
  (1 / 2 : ℝ) • (f + realAbs f)

/-- Negative part is nonnegative and satisfies f=f⁺−f⁻. -/
def negativePart (f : RealWeakSpace 1) : RealWeakSpace 1 :=
  (1 / 2 : ℝ) • (realAbs f - f)

private lemma half_add_ae (a b : L²₃) :
    ((1 / 2 : ℝ) • (a + b) : L²₃) =ᵐ[volume]
      (fun x => (1 / 2 : ℝ) • (a x + b x)) := by
  filter_upwards [Lp.coeFn_smul (1 / 2 : ℝ) (a + b), Lp.coeFn_add a b] with x hs ha
  simp only [Pi.smul_apply, Pi.add_apply] at hs ha
  rw [hs, ha]

private lemma half_sub_ae (a b : L²₃) :
    ((1 / 2 : ℝ) • (a - b) : L²₃) =ᵐ[volume]
      (fun x => (1 / 2 : ℝ) • (a x - b x)) := by
  filter_upwards [Lp.coeFn_smul (1 / 2 : ℝ) (a - b), Lp.coeFn_sub a b] with x hs ha
  simp only [Pi.smul_apply, Pi.sub_apply] at hs ha
  rw [hs, ha]

private lemma half_add_abs (r : ℝ) :
    (1 / 2 : ℝ) • ((r : ℂ) + ((|r| : ℝ) : ℂ)) = ((max r 0 : ℝ) : ℂ) := by
  rw [Complex.real_smul, ← Complex.ofReal_add, ← Complex.ofReal_mul]
  congr 1
  by_cases hr : 0 ≤ r
  · rw [abs_of_nonneg hr, max_eq_left hr]
    ring
  · rw [abs_of_neg (lt_of_not_ge hr), max_eq_right (le_of_lt (lt_of_not_ge hr))]
    ring

lemma positivePart_zeroth_ae (f : RealWeakSpace 1) :
    (positivePart f).val (MultiIndex.zero 1) =ᵐ[volume]
      (fun x => ((max (f.val (MultiIndex.zero 1) x).re 0 : ℝ) : ℂ)) := by
  have hs := half_add_ae (f.val (MultiIndex.zero 1)) ((realAbs f).val (MultiIndex.zero 1))
  filter_upwards [hs, realAbs_zeroth_ae f,
    RealWeakSpace.coordinate_ae_real f (MultiIndex.zero 1)] with x hx ha hr
  change ((1 / 2 : ℝ) • (f.val (MultiIndex.zero 1) +
    (realAbs f).val (MultiIndex.zero 1))) x = _
  rw [hx, ha]
  have he : f.val (MultiIndex.zero 1) x = ((f.val (MultiIndex.zero 1) x).re : ℂ) := by
    apply Complex.ext <;> simp [hr]
  rw [he]
  exact half_add_abs _

lemma negativePart_zeroth_ae (f : RealWeakSpace 1) :
    (negativePart f).val (MultiIndex.zero 1) =ᵐ[volume]
      (fun x => ((max (-(f.val (MultiIndex.zero 1) x).re) 0 : ℝ) : ℂ)) := by
  have hs := half_sub_ae ((realAbs f).val (MultiIndex.zero 1)) (f.val (MultiIndex.zero 1))
  filter_upwards [hs, realAbs_zeroth_ae f,
    RealWeakSpace.coordinate_ae_real f (MultiIndex.zero 1)] with x hx ha hr
  change ((1 / 2 : ℝ) • ((realAbs f).val (MultiIndex.zero 1) -
    f.val (MultiIndex.zero 1))) x = _
  rw [hx, ha]
  have he : f.val (MultiIndex.zero 1) x = ((f.val (MultiIndex.zero 1) x).re : ℂ) := by
    apply Complex.ext <;> simp [hr]
  rw [he]
  simpa only [abs_neg, Complex.ofReal_neg, Complex.ofReal_re, sub_eq_add_neg, add_comm] using half_add_abs (-(f.val (MultiIndex.zero 1) x).re)

private lemma half_add_sign (r : ℝ) (d : ℂ) (hz : r = 0 → d = 0) :
    (1 / 2 : ℝ) • (d + (Real.sign r : ℂ) * d) = if 0 < r then d else 0 := by
  rcases lt_trichotomy r 0 with hn | he | hp
  · rw [Real.sign_of_neg hn, ite_eq_right (not_lt.mpr hn.le)]
    simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul, add_neg_cancel, smul_zero]
  · subst r
    simp [hz rfl]
  · rw [Real.sign_of_pos hp, ite_eq_left hp]
    simp only [Complex.ofReal_one, one_mul, Complex.real_smul]
    norm_num
    ring

private lemma half_sub_sign (r : ℝ) (d : ℂ) (hz : r = 0 → d = 0) :
    (1 / 2 : ℝ) • ((Real.sign r : ℂ) * d - d) = if r < 0 then -d else 0 := by
  rcases lt_trichotomy r 0 with hn | he | hp
  · rw [Real.sign_of_neg hn, ite_eq_left hn]
    simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul, Complex.real_smul]
    norm_num
    ring
  · subst r
    simp [hz rfl]
  · rw [Real.sign_of_pos hp, ite_eq_right (not_lt.mpr hp.le)]
    simp only [Complex.ofReal_one, one_mul, sub_self, smul_zero]

lemma positivePart_first_ae (f : RealWeakSpace 1) (j : Fin 3) :
    (positivePart f).val (firstIndex j) =ᵐ[volume]
      (fun x => if 0 < (f.val (MultiIndex.zero 1) x).re then f.val (firstIndex j) x else 0) := by
  have hs := half_add_ae (f.val (firstIndex j)) ((realAbs f).val (firstIndex j))
  filter_upwards [hs, realAbs_first_ae f j,
    RealWeakSpace.coordinate_ae_real f (MultiIndex.zero 1),
    RealWeakSpace.first_coordinate_zero_on_zeroSet f j] with x hx ha hr hz
  change ((1 / 2 : ℝ) • (f.val (firstIndex j) + (realAbs f).val (firstIndex j))) x = _
  rw [hx, ha]
  apply half_add_sign
  intro hzero
  apply hz
  apply Complex.ext <;> simp [hzero, hr]

lemma negativePart_first_ae (f : RealWeakSpace 1) (j : Fin 3) :
    (negativePart f).val (firstIndex j) =ᵐ[volume]
      (fun x => if (f.val (MultiIndex.zero 1) x).re < 0 then -f.val (firstIndex j) x else 0) := by
  have hs := half_sub_ae ((realAbs f).val (firstIndex j)) (f.val (firstIndex j))
  filter_upwards [hs, realAbs_first_ae f j,
    RealWeakSpace.coordinate_ae_real f (MultiIndex.zero 1),
    RealWeakSpace.first_coordinate_zero_on_zeroSet f j] with x hx ha hr hz
  change ((1 / 2 : ℝ) • ((realAbs f).val (firstIndex j) - f.val (firstIndex j))) x = _
  rw [hx, ha]
  apply half_sub_sign
  intro hzero
  apply hz
  apply Complex.ext <;> simp [hzero, hr]

end StrongCoupling.Analysis.Sobolev

end

section

open MeasureTheory Filter
namespace StrongCoupling.Analysis.Sobolev

/-- Pointwise maximum of two real H¹ functions. -/
def latticeMax (f g : RealWeakSpace 1) : RealWeakSpace 1 :=
  g + positivePart (f - g)

/-- Pointwise minimum of two real H¹ functions. -/
def latticeMin (f g : RealWeakSpace 1) : RealWeakSpace 1 :=
  f - positivePart (f - g)

private lemma max_from_positive (r s : ℝ) : s + max (r - s) 0 = max r s := by
  by_cases h : r ≤ s
  · rw [max_eq_right (sub_nonpos.mpr h), max_eq_right h, add_zero]
  · have hs : s ≤ r := (lt_of_not_ge h).le
    rw [max_eq_left (sub_nonneg.mpr hs), max_eq_left hs]
    ring

private lemma min_from_positive (r s : ℝ) : r - max (r - s) 0 = min r s := by
  by_cases h : r ≤ s
  · rw [max_eq_right (sub_nonpos.mpr h), min_eq_left h, sub_zero]
  · have hs : s ≤ r := (lt_of_not_ge h).le
    rw [max_eq_left (sub_nonneg.mpr hs), min_eq_right hs]
    ring

lemma latticeMax_zeroth_ae (f g : RealWeakSpace 1) :
    (latticeMax f g).val (MultiIndex.zero 1) =ᵐ[volume]
      (fun x => ((max (f.val (MultiIndex.zero 1) x).re
        (g.val (MultiIndex.zero 1) x).re : ℝ) : ℂ)) := by
  have hsum := Lp.coeFn_add (g.val (MultiIndex.zero 1))
    ((positivePart (f - g)).val (MultiIndex.zero 1))
  have hsub := Lp.coeFn_sub (f.val (MultiIndex.zero 1)) (g.val (MultiIndex.zero 1))
  filter_upwards [hsum, hsub, positivePart_zeroth_ae (f - g),
    RealWeakSpace.coordinate_ae_real g (MultiIndex.zero 1)] with x hs hd hp hg
  simp only [Pi.add_apply, Pi.sub_apply] at hs hd
  change (g.val (MultiIndex.zero 1) +
    (positivePart (f - g)).val (MultiIndex.zero 1)) x = _
  change (f - g).val (MultiIndex.zero 1) x = _ at hd
  rw [hd, Complex.sub_re] at hp
  rw [hs, hp]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.ofReal_re]
    exact max_from_positive _ _
  · simp only [Complex.add_im, Complex.ofReal_im, hg, add_zero]

lemma latticeMin_zeroth_ae (f g : RealWeakSpace 1) :
    (latticeMin f g).val (MultiIndex.zero 1) =ᵐ[volume]
      (fun x => ((min (f.val (MultiIndex.zero 1) x).re
        (g.val (MultiIndex.zero 1) x).re : ℝ) : ℂ)) := by
  have hdiff := Lp.coeFn_sub (f.val (MultiIndex.zero 1))
    ((positivePart (f - g)).val (MultiIndex.zero 1))
  have hsub := Lp.coeFn_sub (f.val (MultiIndex.zero 1)) (g.val (MultiIndex.zero 1))
  filter_upwards [hdiff, hsub, positivePart_zeroth_ae (f - g),
    RealWeakSpace.coordinate_ae_real f (MultiIndex.zero 1)] with x hs hd hp hf
  simp only [Pi.sub_apply] at hs hd
  change (f.val (MultiIndex.zero 1) -
    (positivePart (f - g)).val (MultiIndex.zero 1)) x = _
  change (f - g).val (MultiIndex.zero 1) x = _ at hd
  rw [hd, Complex.sub_re] at hp
  rw [hs, hp]
  apply Complex.ext
  · simp only [Complex.sub_re, Complex.ofReal_re]
    exact min_from_positive _ _
  · simp only [Complex.sub_im, Complex.ofReal_im, hf, sub_zero]

/-- On the contact set the two weak derivatives agree almost everywhere, so the formula
may select the derivative of the second function. -/
lemma latticeMax_first_ae (f g : RealWeakSpace 1) (j : Fin 3) :
    (latticeMax f g).val (firstIndex j) =ᵐ[volume]
      (fun x => if (g.val (MultiIndex.zero 1) x).re < (f.val (MultiIndex.zero 1) x).re
        then f.val (firstIndex j) x else g.val (firstIndex j) x) := by
  have hsum := Lp.coeFn_add (g.val (firstIndex j))
    ((positivePart (f - g)).val (firstIndex j))
  have hsub := Lp.coeFn_sub (f.val (firstIndex j)) (g.val (firstIndex j))
  have hzero := Lp.coeFn_sub (f.val (MultiIndex.zero 1)) (g.val (MultiIndex.zero 1))
  filter_upwards [hsum, hsub, hzero, positivePart_first_ae (f - g) j] with x hs hd hz hp
  simp only [Pi.add_apply, Pi.sub_apply] at hs hd hz
  change (g.val (firstIndex j) + (positivePart (f - g)).val (firstIndex j)) x = _
  change (f - g).val (firstIndex j) x = _ at hd
  change (f - g).val (MultiIndex.zero 1) x = _ at hz
  rw [hz, Complex.sub_re, hd] at hp
  simp only [sub_pos] at hp
  rw [hs, hp]
  split_ifs <;> abel

lemma latticeMin_first_ae (f g : RealWeakSpace 1) (j : Fin 3) :
    (latticeMin f g).val (firstIndex j) =ᵐ[volume]
      (fun x => if (g.val (MultiIndex.zero 1) x).re < (f.val (MultiIndex.zero 1) x).re
        then g.val (firstIndex j) x else f.val (firstIndex j) x) := by
  have hdiff := Lp.coeFn_sub (f.val (firstIndex j))
    ((positivePart (f - g)).val (firstIndex j))
  have hsub := Lp.coeFn_sub (f.val (firstIndex j)) (g.val (firstIndex j))
  have hzero := Lp.coeFn_sub (f.val (MultiIndex.zero 1)) (g.val (MultiIndex.zero 1))
  filter_upwards [hdiff, hsub, hzero, positivePart_first_ae (f - g) j] with x hs hd hz hp
  simp only [Pi.sub_apply] at hs hd hz
  change (f.val (firstIndex j) - (positivePart (f - g)).val (firstIndex j)) x = _
  change (f - g).val (firstIndex j) x = _ at hd
  change (f - g).val (MultiIndex.zero 1) x = _ at hz
  rw [hz, Complex.sub_re, hd] at hp
  simp only [sub_pos] at hp
  rw [hs, hp]
  split_ifs <;> abel

/-- Pointwise conservation of the sum of the two squared gradient norms. -/
theorem latticeMaxMin_gradient_energy_ae (f g : RealWeakSpace 1) :
    ∀ᵐ x : ℝ³ ∂volume,
      (∑ j : Fin 3, ‖(latticeMax f g).val (firstIndex j) x‖^2) +
        (∑ j : Fin 3, ‖(latticeMin f g).val (firstIndex j) x‖^2) =
      (∑ j : Fin 3, ‖f.val (firstIndex j) x‖^2) +
        (∑ j : Fin 3, ‖g.val (firstIndex j) x‖^2) := by
  have hall : ∀ᵐ x : ℝ³ ∂volume, ∀ j : Fin 3,
      (latticeMax f g).val (firstIndex j) x =
        (if (g.val (MultiIndex.zero 1) x).re < (f.val (MultiIndex.zero 1) x).re
          then f.val (firstIndex j) x else g.val (firstIndex j) x) ∧
      (latticeMin f g).val (firstIndex j) x =
        (if (g.val (MultiIndex.zero 1) x).re < (f.val (MultiIndex.zero 1) x).re
          then g.val (firstIndex j) x else f.val (firstIndex j) x) := by
    rw [ae_all_iff]
    intro j
    filter_upwards [latticeMax_first_ae f g j, latticeMin_first_ae f g j] with x hx hy
    exact ⟨hx, hy⟩
  filter_upwards [hall] with x hx
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [(hx j).1, (hx j).2]
  split_ifs <;> ring

end StrongCoupling.Analysis.Sobolev

end

section

open MeasureTheory Filter
namespace StrongCoupling.Analysis.Sobolev

lemma latticeMax_eq_min_add_abs (f g : RealWeakSpace 1) :
    latticeMax f g = latticeMin f g + realAbs (f - g) := by
  have he : RealWeakSpace.toComplex (latticeMax f g) =
      RealWeakSpace.toComplex (latticeMin f g + realAbs (f - g)) := by
    apply weakSpace_zeroth_injective 1
    apply Lp.ext
    filter_upwards [latticeMax_zeroth_ae f g, latticeMin_zeroth_ae f g,
      realAbs_zeroth_ae (f - g),
      Lp.coeFn_sub (f.val (MultiIndex.zero 1)) (g.val (MultiIndex.zero 1)),
      Lp.coeFn_add ((latticeMin f g).val (MultiIndex.zero 1))
        ((realAbs (f - g)).val (MultiIndex.zero 1))] with x hmax hmin ha hd hs
    change (latticeMax f g).val (MultiIndex.zero 1) x =
      ((latticeMin f g).val (MultiIndex.zero 1) +
        (realAbs (f - g)).val (MultiIndex.zero 1)) x
    change (f - g).val (MultiIndex.zero 1) x =
      f.val (MultiIndex.zero 1) x - g.val (MultiIndex.zero 1) x at hd
    rw [hd, Complex.sub_re] at ha
    simp only [Pi.add_apply] at hs
    rw [hs, hmax, hmin, ha, ← Complex.ofReal_add]
    congr 1
    rcases le_total (f.val (MultiIndex.zero 1) x).re
      (g.val (MultiIndex.zero 1) x).re with h | h
    · rw [max_eq_right h, min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [max_eq_left h, min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  exact congrArg (fun v : WeakSpace 1 => v.val) he |> Subtype.ext

end StrongCoupling.Analysis.Sobolev

end
