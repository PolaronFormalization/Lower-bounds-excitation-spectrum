module

public import MathPhys.Analysis.Operators.NonrealResolvent
public import MathPhys.Analysis.Operators.Perturbation
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Relative perturbations composed with an imaginary resolvent

A relative operator bound makes `B (A - it)⁻¹` bounded, with norm at most
`a + b / |t|`. When this is below one, the Neumann inverse and the exact
factorization of the shifted sum prove surjectivity on the original domain.
-/

@[expose] public section

noncomputable section

namespace ContinuousLinearMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The Neumann inverse of identity plus an operator of norm below one. -/
theorem exists_add_one_inverse (C : H →L[ℂ] H) (hC : ‖C‖ < 1) :
    ∃ N : H →L[ℂ] H, (1 + C).comp N = 1 ∧ N.comp (1 + C) = 1 := by
  obtain ⟨u, hu⟩ := isUnit_one_sub_of_norm_lt_one (x := -C) (by simpa only [norm_neg] using hC)
  refine ⟨↑(u⁻¹), ?_, ?_⟩
  · have he := u.mul_inv
    rw [hu, sub_neg_eq_add] at he
    exact he
  · have he := u.inv_mul
    rw [hu, sub_neg_eq_add] at he
    exact he

theorem add_one_surjective (C : H →L[ℂ] H) (hC : ‖C‖ < 1) :
    Function.Surjective (1 + C : H →L[ℂ] H) := by
  obtain ⟨N, hN, _⟩ := C.exists_add_one_inverse hC
  intro f
  exact ⟨N f, congrArg (fun L : H →L[ℂ] H => L f) hN⟩

end ContinuousLinearMap

namespace LinearPMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem imaginary_nonreal {t : ℝ} (ht : t ≠ 0) :
    ((t : ℂ) * Complex.I).im ≠ 0 := by simpa using ht

theorem imaginary_resolvent_action_bound (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A)
    {t : ℝ} (ht : t ≠ 0) (f : H) :
    ‖A ((A.nonrealEquiv hA ((t : ℂ) * Complex.I) (imaginary_nonreal ht)).symm f)‖ ≤ ‖f‖ := by
  have hs : A.IsFormalAdjoint A := by
    simpa only [isSelfAdjoint_def.mp hA] using LinearPMap.adjoint_isFormalAdjoint hA.dense_domain
  have he := A.imaginary_shift_norm_sq hs t
    ((A.nonrealEquiv hA ((t : ℂ) * Complex.I) (imaginary_nonreal ht)).symm f)
  rw [← A.nonrealEquiv_apply hA _ (imaginary_nonreal ht), LinearEquiv.apply_symm_apply] at he
  have hp := mul_nonneg (sq_nonneg t)
    (sq_nonneg ‖((A.nonrealEquiv hA ((t : ℂ) * Complex.I) (imaginary_nonreal ht)).symm f : H)‖)
  nlinarith [norm_nonneg f,
    norm_nonneg (A ((A.nonrealEquiv hA ((t : ℂ) * Complex.I) (imaginary_nonreal ht)).symm f))]

theorem relative_resolvent_bound (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A)
    (B : A.domain →ₗ[ℂ] H) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hB : ∀ u, ‖B u‖ ≤ a * ‖A u‖ + b * ‖(u : H)‖)
    {t : ℝ} (ht : t ≠ 0) (f : H) :
    ‖B ((A.nonrealEquiv hA ((t : ℂ) * Complex.I) (imaginary_nonreal ht)).symm f)‖ ≤
      (a + b / |t|) * ‖f‖ := by
  let u := (A.nonrealEquiv hA ((t : ℂ) * Complex.I) (imaginary_nonreal ht)).symm f
  have hRF : ‖(u : H)‖ ≤ |t|⁻¹ * ‖f‖ := by
    simpa using A.nonrealEquiv_inverse_bound hA ((t : ℂ) * Complex.I) (imaginary_nonreal ht) f
  calc
    ‖B u‖ ≤ a * ‖A u‖ + b * ‖(u : H)‖ := hB u
    _ ≤ a * ‖f‖ + b * (|t|⁻¹ * ‖f‖) := add_le_add
      (mul_le_mul_of_nonneg_left (A.imaginary_resolvent_action_bound hA ht f) ha)
      (mul_le_mul_of_nonneg_left hRF hb)
    _ = (a + b / |t|) * ‖f‖ := by ring

/-- The bounded composition of a relative perturbation and an imaginary resolvent. -/
def relativeResolvent (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A)
    (B : A.domain →ₗ[ℂ] H) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hB : ∀ u, ‖B u‖ ≤ a * ‖A u‖ + b * ‖(u : H)‖) {t : ℝ} (ht : t ≠ 0) :
    H →L[ℂ] H :=
  (B.comp (A.nonrealEquiv hA ((t : ℂ) * Complex.I) (imaginary_nonreal ht)).symm.toLinearMap).mkContinuous
    (a + b / |t|) (A.relative_resolvent_bound hA B ha hb hB ht)

@[simp] theorem relativeResolvent_apply (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A)
    (B : A.domain →ₗ[ℂ] H) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hB : ∀ u, ‖B u‖ ≤ a * ‖A u‖ + b * ‖(u : H)‖) {t : ℝ} (ht : t ≠ 0) (f : H) :
    A.relativeResolvent hA B ha hb hB ht f =
      B ((A.nonrealEquiv hA ((t : ℂ) * Complex.I) (imaginary_nonreal ht)).symm f) := rfl

theorem relativeResolvent_norm_le (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A)
    (B : A.domain →ₗ[ℂ] H) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hB : ∀ u, ‖B u‖ ≤ a * ‖A u‖ + b * ‖(u : H)‖) {t : ℝ} (ht : t ≠ 0) :
    ‖A.relativeResolvent hA B ha hb hB ht‖ ≤ a + b / |t| := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  exact A.relative_resolvent_bound hA B ha hb hB ht

theorem perturb_shift_factorization (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A)
    (B : A.domain →ₗ[ℂ] H) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hB : ∀ u, ‖B u‖ ≤ a * ‖A u‖ + b * ‖(u : H)‖)
    {t : ℝ} (ht : t ≠ 0) (u : A.domain) :
    (A.perturb B).shift ((t : ℂ) * Complex.I) u =
      (1 + A.relativeResolvent hA B ha hb hB ht : H →L[ℂ] H)
        (A.shift ((t : ℂ) * Complex.I) u) := by
  change (A u + B u) - ((t : ℂ) * Complex.I) • (u : H) =
    A.shift ((t : ℂ) * Complex.I) u +
      B ((A.nonrealEquiv hA ((t : ℂ) * Complex.I) (imaginary_nonreal ht)).symm
        (A.nonrealEquiv hA ((t : ℂ) * Complex.I) (imaginary_nonreal ht) u))
  rw [LinearEquiv.symm_apply_apply, shift_apply]
  abel

theorem perturb_shift_surjective (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A)
    (B : A.domain →ₗ[ℂ] H) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hB : ∀ u, ‖B u‖ ≤ a * ‖A u‖ + b * ‖(u : H)‖)
    {t : ℝ} (ht : t ≠ 0) (hsmall : a + b / |t| < 1) :
    Function.Surjective ((A.perturb B).shift ((t : ℂ) * Complex.I)) := by
  have hnorm := (A.relativeResolvent_norm_le hA B ha hb hB ht).trans_lt hsmall
  intro f
  obtain ⟨g, hg⟩ := (A.relativeResolvent hA B ha hb hB ht).add_one_surjective hnorm f
  refine ⟨(A.nonrealEquiv hA ((t : ℂ) * Complex.I) (imaginary_nonreal ht)).symm g, ?_⟩
  rw [A.perturb_shift_factorization hA B ha hb hB ht,
    ← A.nonrealEquiv_apply hA _ (imaginary_nonreal ht),
    LinearEquiv.apply_symm_apply]
  exact hg

end LinearPMap
