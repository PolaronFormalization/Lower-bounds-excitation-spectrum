module

public import MathPhys.Analysis.Spectral.Basic

/-!
# Eigenvalues

An eigenvector is a nonzero vector in the genuine operator domain, not merely
in a form domain. A real eigenvalue belongs to the real spectrum.
-/

@[expose] public section

namespace LinearPMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Existence of a nonzero operator-domain eigenvector with real eigenvalue `E`. -/
def HasEigenvalue (A : H →ₗ.[ℂ] H) (E : ℝ) : Prop :=
  ∃ u : A.domain, (u : H) ≠ 0 ∧ A u = (E : ℂ) • (u : H)

/-- An eigenvector prevents the shifted operator from having a left inverse. -/
theorem HasEigenvalue.mem_realSpectrum {A : H →ₗ.[ℂ] H} {E : ℝ}
    (h : A.HasEigenvalue E) : E ∈ A.realSpectrum := by
  intro hE
  change ∃ R : H →L[ℂ] H, A.IsResolvent (E : ℂ) R at hE
  obtain ⟨R, hR⟩ := hE
  obtain ⟨u, hne, hu⟩ := h
  have hz : A.shift (E : ℂ) u = 0 := by simp only [shift_apply, hu, sub_self]
  have he := hR.right_inv u
  rw [hz] at he
  exact hne (he.symm.trans R.map_zero)

end LinearPMap
