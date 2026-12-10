module

public import MathPhys.QFT.ParticleField.Gauge
public import MathPhys.Analysis.Fourier.Physical

/-!
# Lee–Low–Pines transformation

The transformation from particle position to total momentum is the
physical Fourier transform after the position-dependent field
translation `exp(i x · Pf)`. Both factors are genuine unitaries on the
full Hilbert space. This convention matches interaction phases
`exp(-i k · x)` and free fiber kinetic energy `(P - Pf)²`.

The gauge action is specified sectorwise in `Gauge`. Here the Fourier
integral formula is established on the dense family obtained by applying
the inverse gauge to Schwartz Fock-valued functions.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace ParticleField

/-- The unitary from particle position to total momentum. -/
def llp : Space ≃ₗᵢ[ℂ] Space :=
  gauge.trans (MathPhys.L2.physicalFourier Fock.Momentum Fock.Space)

theorem llp_apply (u : Space) :
    llp u = MathPhys.L2.physicalFourier Fock.Momentum Fock.Space (gauge u) := rfl

theorem llp_symm_apply (u : Space) :
    llp.symm u = gauge.symm
      ((MathPhys.L2.physicalFourier Fock.Momentum Fock.Space).symm u) := rfl

/-- The physical integral formula on a dense family of vectors. -/
theorem llp_schwartz_ae (f : SchwartzMap Fock.Momentum Fock.Space) :
    llp (gauge.symm (f.toLp 2)) =ᵐ[volume] MathPhys.L2.fourierIntegral (f : Fock.Momentum → Fock.Space) := by
  rw [llp_apply, gauge.apply_symm_apply]
  exact MathPhys.L2.physicalFourier_schwartz_ae f

/-- The vectors used in the integral formula are dense in the full Hilbert space. -/
theorem llp_test_dense : DenseRange (fun f : SchwartzMap Fock.Momentum Fock.Space =>
    gauge.symm (f.toLp 2)) := by
  exact gauge.symm.surjective.denseRange.comp
    (SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top) gauge.symm.continuous

end ParticleField
