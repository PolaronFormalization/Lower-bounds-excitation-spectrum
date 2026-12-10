module

public import MathPhys.Analysis.Spectral.Basic
public import MathPhys.Analysis.Operators.NonrealResolvent

/-!
# Reality of the self-adjoint spectrum

Every nonreal spectral parameter has a bounded two-sided resolvent for a
self-adjoint operator, with the usual imaginary-part norm bound. Hence
the complex spectrum is exactly the image of its real spectrum. The
statement concerns the maximal operator domain, including unbounded
operators, and uses no spectral axiom.
-/

@[expose] public section

namespace LinearPMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem nonreal_mem_resolventSet (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A)
    (z : ℂ) (hz : z.im ≠ 0) : z ∈ A.complexResolventSet :=
  ⟨A.nonrealResolvent hA z hz, A.nonreal_isResolvent hA z hz⟩

theorem spectrum_im_eq_zero (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A)
    {z : ℂ} (hz : z ∈ A.complexSpectrum) : z.im = 0 := by
  by_contra hn
  exact hz (A.nonreal_mem_resolventSet hA z hn)

/-- Restriction to real parameters retains the entire self-adjoint spectrum. -/
theorem complexSpectrum_eq_image (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) :
    A.complexSpectrum = Complex.ofReal '' A.realSpectrum := by
  ext z
  constructor
  · intro hz
    have he : (z.re : ℂ) = z := by
      apply Complex.ext
      · rfl
      · exact (A.spectrum_im_eq_zero hA hz).symm
    refine ⟨z.re, ?_, he⟩
    change (z.re : ℂ) ∈ A.complexSpectrum
    rwa [he]
  · rintro ⟨x, hx, rfl⟩
    exact hx

end LinearPMap
