module

public import MathPhys.Analysis.Forms.Basic

/-!
# Pulling forms back along linear coordinates

A linear map of form domains pulls back both arguments of a sesquilinear
form. Hermiticity is preserved. These elementary identities separate the
algebra of coordinate changes from completeness and operator association.
-/

@[expose] public section

namespace MathPhys.Form

variable {Q R : Type*} [NormedAddCommGroup Q] [NormedSpace ℂ Q]
  [NormedAddCommGroup R] [NormedSpace ℂ R]

/-- Change both arguments of a form along a linear map. -/
def pullback (q : Form Q) (T : R →ₗ[ℂ] Q) : Form R := (q.comp T).compl₂ T

@[simp] theorem pullback_apply (q : Form Q) (T : R →ₗ[ℂ] Q) (u v : R) :
    q.pullback T u v = q (T u) (T v) := rfl

theorem IsHermitian.pullback {q : Form Q} (hq : q.IsHermitian) (T : R →ₗ[ℂ] Q) :
    (q.pullback T).IsHermitian := fun u v => hq (T u) (T v)

end MathPhys.Form
