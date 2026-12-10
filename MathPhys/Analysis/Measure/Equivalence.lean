module

public import MathPhys.Analysis.Measure.L2

/-!
# Unitary pullback by measure-preserving equivalences

A measure-preserving measurable equivalence induces an actual unitary on
Hilbert-valued L². Its inverse is pullback by the inverse equivalence.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace MathPhys.L2

variable {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {μ : Measure X} {ν : Measure Y}

omit [InnerProductSpace ℂ E] in
theorem pullback_inverse (e : X ≃ᵐ Y) (he : MeasurePreserving e μ ν) (u : Lp E 2 μ) :
    Lp.compMeasurePreserving e he
      (Lp.compMeasurePreserving e.symm (he.symm e) u) = u := by
  rw [← Lp.compMeasurePreserving_comp_apply]
  have hi : (e.symm : Y → X) ∘ e = id := funext e.symm_apply_apply
  simp only [hi,Lp.compMeasurePreserving_id_apply]

/-- The unitary pullback by a measure-preserving measurable equivalence. -/
def pullback (e : X ≃ᵐ Y) (he : MeasurePreserving e μ ν) :
    Lp E 2 ν ≃ₗᵢ[ℂ] Lp E 2 μ :=
  LinearIsometryEquiv.ofSurjective (Lp.compMeasurePreservingₗᵢ ℂ e he)
    (fun u => ⟨Lp.compMeasurePreserving e.symm (he.symm e) u, pullback_inverse e he u⟩)

theorem pullback_ae (e : X ≃ᵐ Y) (he : MeasurePreserving e μ ν) (u : Lp E 2 ν) :
    pullback e he u =ᵐ[μ] fun x => u (e x) := Lp.coeFn_compMeasurePreserving u he

theorem pullback_symm (e : X ≃ᵐ Y) (he : MeasurePreserving e μ ν) (u : Lp E 2 μ) :
    (pullback e he).symm u = pullback e.symm (he.symm e) u := by
  apply (pullback e he).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact (pullback_inverse e he u).symm

end MathPhys.L2
