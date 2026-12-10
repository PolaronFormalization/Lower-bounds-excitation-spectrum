module

public import MathPhys.Analysis.Operators.RelativeResolvent

/-!
# The Kato–Rellich theorem

A symmetric perturbation with relative operator bound strictly below one
preserves self-adjointness on the entire original domain. Large opposite
imaginary shifts are onto by a Neumann argument; the range criterion then
identifies the sum with its full adjoint.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace LinearPMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem perturb_parameter {a b : ℝ} (ha : a < 1) (hb : 0 ≤ b) :
    0 < b / (1 - a) + 1 ∧ a + b / (b / (1 - a) + 1) < 1 := by
  have hc : 0 < 1 - a := sub_pos.mpr ha
  let t := b / (1 - a) + 1
  have ht : 0 < t := by dsimp [t]; positivity
  have he : (1 - a) * t = b + (1 - a) := by dsimp [t]; field_simp [ne_of_gt hc]
  have hh : b / t < 1 - a := (div_lt_iff₀ ht).mpr (by nlinarith)
  exact ⟨ht, by change a + b / t < 1; linarith⟩

/-- Kato–Rellich self-adjointness, with no change to the original operator domain. -/
theorem perturb_isSelfAdjoint (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A)
    (B : A.domain →ₗ[ℂ] H)
    (hSym : ∀ u v : A.domain, ⟪B u, (v : H)⟫_ℂ = ⟪(u : H), B v⟫_ℂ)
    {a b : ℝ} (ha : 0 ≤ a) (ha1 : a < 1) (hb : 0 ≤ b)
    (hB : ∀ u, ‖B u‖ ≤ a * ‖A u‖ + b * ‖(u : H)‖) :
    IsSelfAdjoint (A.perturb B) := by
  have hs : A.IsFormalAdjoint A := by
    simpa only [isSelfAdjoint_def.mp hA] using LinearPMap.adjoint_isFormalAdjoint hA.dense_domain
  let t := b / (1 - a) + 1
  have ht : 0 < t := (perturb_parameter ha1 hb).1
  have hsmall : a + b / |t| < 1 := by
    rw [abs_of_pos ht]
    exact (perturb_parameter ha1 hb).2
  apply isSelfAdjoint_of_imaginary_ranges (A.perturb B) hA.dense_domain
    (A.perturb_symmetric hs B hSym) ht
  · exact A.perturb_shift_surjective hA B ha hb hB ht.ne' hsmall
  · have hm := A.perturb_shift_surjective hA B ha hb hB (neg_ne_zero.mpr ht.ne')
      (by simpa only [abs_neg] using hsmall : a + b / |-t| < 1)
    have he : (((-t : ℝ) : ℂ) * Complex.I) = -((t : ℂ) * Complex.I) := by push_cast; ring
    change Function.Surjective ((A.perturb B).shift (((-t : ℝ) : ℂ) * Complex.I)) at hm
    rwa [he] at hm

end LinearPMap
