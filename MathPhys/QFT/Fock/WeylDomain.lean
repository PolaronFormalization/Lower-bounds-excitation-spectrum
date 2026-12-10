module

public import MathPhys.QFT.Fock.WeylSecondQuantization
public import MathPhys.QFT.Fock.WeylNumberRoot

/-!
# Exact observable-domain invariance under Weyl displacement

A square-integrable displacement with square-integrable first observable
moment preserves the joint maximal domain of that observable and the
number square root. Applying the same proved graph identity to the
inverse displacement yields the converse, not only domain inclusion.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace Fock

/-- Negating a coefficient preserves its actual one-particle multiplication relation. -/
theorem realProduct_neg (m : Momentum → ℝ) (f mf : OneParticleSpace)
    (hf : (fun k => (m k : ℂ) * f k) =ᵐ[volume] mf) :
    (fun k => (m k : ℂ) * (-f) k) =ᵐ[volume] (-mf : OneParticleSpace) := by
  filter_upwards [hf,Lp.coeFn_neg f,Lp.coeFn_neg mf] with k hf hn hmn
  simp only [Pi.neg_apply] at hn hmn
  rw [hn,mul_neg,hf,hmn]

theorem weyl_mem_secondQuantization (m : Momentum → ℝ) (hm : Measurable m)
    (f mf : OneParticleSpace) (hf : (fun k => (m k : ℂ) * f k) =ᵐ[volume] mf)
    (u : NumberRoot) (hu : (u : Space) ∈ (secondQuantization m hm).domain) :
    weyl f (u : Space) ∈ (secondQuantization m hm).domain :=
  (secondQuantization m hm).mem_domain_of_mem_graph
    (weyl_secondQuantization_graph m hm f mf hf u _ ((secondQuantization m hm).mem_graph ⟨u,hu⟩))

/-- The transformed and original observable domains coincide inside the exact number-root domain. -/
theorem weyl_mem_secondQuantization_iff (m : Momentum → ℝ) (hm : Measurable m)
    (f mf : OneParticleSpace) (hf : (fun k => (m k : ℂ) * f k) =ᵐ[volume] mf) (u : NumberRoot) :
    weyl f (u : Space) ∈ (secondQuantization m hm).domain ↔
      (u : Space) ∈ (secondQuantization m hm).domain := by
  constructor
  · intro hu
    have h := weyl_mem_secondQuantization m hm (-f) (-mf) (realProduct_neg m f mf hf)
      (weylRootInput f u) hu
    rwa [weylRootInput_coe,← weyl_symm,LinearIsometryEquiv.symm_apply_apply] at h
  · exact weyl_mem_secondQuantization m hm f mf hf u

/-- Every field-momentum component has the same exact Weyl domain invariance. -/
theorem weyl_mem_momentum_iff (j : Fin 3) (f mf : OneParticleSpace)
    (hf : (fun k => (k j : ℂ) * f k) =ᵐ[volume] mf) (u : NumberRoot) :
    weyl f (u : Space) ∈ (momentum j).domain ↔ (u : Space) ∈ (momentum j).domain :=
  weyl_mem_secondQuantization_iff _ _ f mf hf u

end Fock
