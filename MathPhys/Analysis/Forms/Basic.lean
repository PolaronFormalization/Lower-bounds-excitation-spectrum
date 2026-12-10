module

public import Mathlib.Analysis.InnerProductSpace.LinearPMap

/-!
# Sesquilinear forms

A form on a complex vector space is conjugate-linear in its first argument
and linear in its second argument. No boundedness, Hermiticity or closedness
is built into the algebraic type. In applications the form is defined on a
separate energy space embedded in the ambient Hilbert space.
-/

@[expose] public section

namespace MathPhys

/-- Algebraic sesquilinear forms, with the conjugate-linear first-slot convention. -/
abbrev Form (Q : Type*) [NormedAddCommGroup Q] [NormedSpace ℂ Q] :=
  Q →ₗ⋆[ℂ] Q →ₗ[ℂ] ℂ

namespace Form

variable {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℂ Q]

/-- Hermiticity means `q(u,v) = conj(q(v,u))`. -/
def IsHermitian (q : Form Q) : Prop := ∀ u v, q u v = star (q v u)

/-- The real diagonal of a sesquilinear form. -/
def diagonal (q : Form Q) (u : Q) : ℝ := (q u u).re

theorem IsHermitian.add {q r : Form Q} (hq : q.IsHermitian) (hr : r.IsHermitian) :
    (q + r).IsHermitian := by
  intro u v
  change q u v + r u v = star (q v u + r v u)
  rw [star_add, ← hq u v, ← hr u v]

theorem IsHermitian.sub {q r : Form Q} (hq : q.IsHermitian) (hr : r.IsHermitian) :
    (q - r).IsHermitian := by
  intro u v
  change q u v - r u v = star (q v u - r v u)
  rw [star_sub, ← hq u v, ← hr u v]

end Form
end MathPhys
