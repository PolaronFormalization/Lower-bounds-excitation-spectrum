module

public import MathPhys.QFT.Fock.SecondQuantizationExponential
public import MathPhys.QFT.Fock.WeylCoherent

/-!
# Weyl conjugation of additive observables on exponentials

For a real one-particle multiplier `m`, displacement by `f` changes
`dΓ(m)` by `φ(mf)+⟪f,mf⟫`. This file proves the exact identity on
exponential vectors for which the multiplied one-particle functions
belong to L², using the genuine maximal multiplication graph.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace Fock

/-- Reality of a one-particle multiplier gives its precise sesquilinear pairing. -/
theorem realProduct_pairing (m : Momentum → ℝ) (f mf g mg : OneParticleSpace)
    (hf : (fun k => (m k : ℂ) * f k) =ᵐ[volume] mf)
    (hg : (fun k => (m k : ℂ) * g k) =ᵐ[volume] mg) :
    ⟪f,mg⟫_ℂ = ⟪mf,g⟫_ℂ := by
  rw [MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf,hg] with k hf hg
  rw [← hf,← hg]
  change ⟪f k,(m k : ℂ) • g k⟫_ℂ = ⟪(m k : ℂ) • f k,g k⟫_ℂ
  rw [inner_smul_left,inner_smul_right,Complex.conj_ofReal]

theorem realProduct_add (m : Momentum → ℝ) (f mf g mg : OneParticleSpace)
    (hf : (fun k => (m k : ℂ) * f k) =ᵐ[volume] mf)
    (hg : (fun k => (m k : ℂ) * g k) =ᵐ[volume] mg) :
    (fun k => (m k : ℂ) * (f+g) k) =ᵐ[volume] (mf+mg : OneParticleSpace) := by
  filter_upwards [hf,hg,Lp.coeFn_add f g,Lp.coeFn_add mf mg] with k hf hg hin hout
  simp only [Pi.add_apply] at hin hout
  rw [hin,mul_add,hf,hg,hout]

/-- Exact conjugated maximal graph on the coherent core. -/
theorem weyl_secondQuantization_exponential_graph (m : Momentum → ℝ) (hm : Measurable m)
    (f mf g mg : OneParticleSpace)
    (hf : (fun k => (m k : ℂ) * f k) =ᵐ[volume] mf)
    (hg : (fun k => (m k : ℂ) * g k) =ᵐ[volume] mg) :
    (weyl f (exponential g), weyl f
      (creationOnRoot mg (exponentialRoot g) + field mf (exponentialRoot g) +
        ⟪f,mf⟫_ℂ • exponential g)) ∈ (secondQuantization m hm).graph := by
  let v : NumberRoot := Weyl.coefficient f g • exponentialRoot (g+f)
  have hv : (v : Space) = weyl f (exponential g) := (weyl_exponential f g).symm
  have h := (secondQuantization m hm).graph.smul_mem (Weyl.coefficient f g)
    (secondQuantization_exponential_graph m hm (mg+mf) (g+f) (realProduct_add m g mg f mf hg hf))
  change (Weyl.coefficient f g • exponential (g+f),
    Weyl.coefficient f g • creationOnRoot (mg+mf) (exponentialRoot (g+f))) ∈ _ at h
  rw [← weyl_exponential] at h
  have hout : Weyl.coefficient f g • creationOnRoot (mg+mf) (exponentialRoot (g+f)) =
      weyl f (creationOnRoot mg (exponentialRoot g) + field mf (exponentialRoot g) +
        ⟪f,mf⟫_ℂ • exponential g) := by
    rw [← map_smul]
    change creationOnRoot (mg+mf) v = _
    rw [weyl_creation_exponential f (mg+mf) g (exponentialRoot g) v rfl hv]
    congr 1
    rw [creationOnRoot_add,LinearMap.add_apply,inner_add_right,add_smul,
      field_apply,annihilationOnRoot_exponential mf g (exponentialRoot g) rfl,
      realProduct_pairing m f mf g mg hf hg]
    abel
  rwa [hout] at h

end Fock
