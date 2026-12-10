module

public import MathPhys.Analysis.Forms.Basic

/-!
# Shifts of forms

For an embedding `J : Q → H`, pull the Hilbert-space inner product back
along `J`. Adding a real multiple of that pullback shifts the diagonal
energy by a multiple of the physical norm squared.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace MathPhys.Form

variable {Q H : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The ambient inner product pulled back to the form space. -/
def pullbackInner (J : Q →L[ℂ] H) : Form Q :=
  ((innerₛₗ ℂ).comp J.toLinearMap).compl₂ J.toLinearMap

@[simp] theorem pullbackInner_apply (J : Q →L[ℂ] H) (u v : Q) :
    pullbackInner J u v = ⟪J u, J v⟫_ℂ := rfl

/-- Addition of the real shift `c` to the form, using the physical embedding. -/
def shift (q : Form Q) (J : Q →L[ℂ] H) (c : ℝ) : Form Q :=
  q + (c : ℂ) • pullbackInner J

@[simp] theorem shift_apply (q : Form Q) (J : Q →L[ℂ] H) (c : ℝ) (u v : Q) :
    q.shift J c u v = q u v + (c : ℂ) * ⟪J u, J v⟫_ℂ := by
  simp only [shift, LinearMap.add_apply, LinearMap.smul_apply, pullbackInner_apply, smul_eq_mul]

/-- Real shifts preserve Hermiticity. -/
theorem IsHermitian.shift {q : Form Q} (h : q.IsHermitian) (J : Q →L[ℂ] H) (c : ℝ) :
    (q.shift J c).IsHermitian := by
  intro u v
  simp only [shift_apply, star_add, star_mul, Complex.star_def, Complex.conj_ofReal,
    inner_conj_symm, ← h u v, mul_comm]

end MathPhys.Form
