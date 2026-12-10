module

public import Froehlich.Coupling.Coefficient
public import MathPhys.Analysis.Forms.Basic

/-!
# Signed form coefficients

Multiplication by the real coupling sign preserves Hermiticity and the
absolute value of every form pairing. These elementary identities allow
the signed physical models to use the same coercivity constants as the
canonical model at `α=g²`.
-/

@[expose] public section

noncomputable section

namespace Froehlich.Signed

variable {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℂ Q]

theorem scale_hermitian (g : ℝ) (b : MathPhys.Form Q) (hb : b.IsHermitian) :
    ((couplingSign g : ℂ) • b).IsHermitian := by
  intro u v
  change (couplingSign g : ℂ) * b u v = star ((couplingSign g : ℂ) * b v u)
  rw [star_mul, Complex.star_def, Complex.conj_ofReal, hb u v]
  exact mul_comm _ _

theorem scale_norm (g : ℝ) (b : MathPhys.Form Q) (u v : Q) :
    ‖((couplingSign g : ℂ) • b) u v‖ = ‖b u v‖ := by
  change ‖(couplingSign g : ℂ) * b u v‖ = _
  rw [norm_mul, couplingSign_norm, one_mul]

end Froehlich.Signed
