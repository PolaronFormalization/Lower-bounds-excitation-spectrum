module

public import MathPhys.QFT.Fock.SecondQuantization
public import MathPhys.QFT.Fock.TensorInsertion
public import MathPhys.QFT.Fock.ExponentialSector
public import MathPhys.QFT.Fock.ExponentialNumber
public import MathPhys.QFT.Fock.Operators

/-!
# Additive observables on exponential vectors

If `m g` is a one-particle L² function, the genuine maximal
second-quantized multiplier acts on `e(g)` by creating that function.
This identifies both the operator domain and its action, including the
vacuum and all normalization factors, directly from sector formulas.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter

namespace Fock

/-- The coefficient of creation on an exponential sector is the normalized insertion sum. -/
theorem creation_exponential_embedding (n : ℕ) (f g : OneParticleSpace) :
    sectorEmbedding (n+1) (creationSector f n (exponentialSector g n)) =
      (((Real.sqrt ((n+1).factorial : ℝ))⁻¹ : ℝ) : ℂ) • tensorSum (n+1) f g := by
  rw [exponentialSector,map_smul,map_smul,creationSector_coe,tensorPower_embedding,
    tensorSum_succ,smul_smul,smul_smul]
  congr 1
  have h := congrArg (fun x : ℝ => (x : ℂ)) (exponentialCoefficient_creation n)
  push_cast at h ⊢
  simpa only [mul_comm] using h

/-- The exponential vector has precisely the predicted maximal multiplication graph. -/
theorem secondQuantization_exponential_graph (m : Momentum → ℝ) (hm : Measurable m)
    (f g : OneParticleSpace) (hfg : (fun k => (m k : ℂ) * g k) =ᵐ[volume] f) :
    (exponential g, creationOnRoot f (exponentialRoot g)) ∈
      (secondQuantization m hm).graph := by
  rw [secondQuantization_graph_iff]
  intro n
  cases n with
  | zero =>
    simp only [creationOnRoot_zero,map_zero]
    filter_upwards [Lp.coeFn_zero ℂ 2 (sectorMeasure 0)] with k hk
    simp only [additiveSymbol,Finset.univ_eq_empty,Finset.sum_empty,
      Complex.ofReal_zero,zero_smul,hk,Pi.zero_apply]
  | succ n =>
    have he : sectorEmbedding (n+1) (exponentialSector g (n+1)) =
        (((Real.sqrt ((n+1).factorial : ℝ))⁻¹ : ℝ) : ℂ) • tensor (n+1) (fun _ => g) := by
      rw [exponentialSector,map_smul,tensorPower_embedding]
    rw [exponential_apply,creationOnRoot_succ,exponentialRoot_coe,exponential_apply,
      creation_exponential_embedding,he]
    filter_upwards [Lp.coeFn_smul
      ((((Real.sqrt ((n+1).factorial : ℝ))⁻¹ : ℝ) : ℂ)) (tensorSum (n+1) f g),
      Lp.coeFn_smul ((((Real.sqrt ((n+1).factorial : ℝ))⁻¹ : ℝ) : ℂ))
        (tensor (n+1) (fun _ => g)),tensor_ae (n+1) (fun _ => g),
      tensorSum_ae (n+1) (fun k => (m k : ℂ)) f g hfg] with k hs ht hp hm
    rw [hs,ht]
    simp only [Pi.smul_apply]
    rw [hp,hm]
    simp only [smul_eq_mul,additiveSymbol]
    push_cast
    ring

/-- Exponential vectors with square-integrable multiplied coefficient lie in the maximal domain. -/
theorem exponential_mem_secondQuantization (m : Momentum → ℝ) (hm : Measurable m)
    (f g : OneParticleSpace) (hfg : (fun k => (m k : ℂ) * g k) =ᵐ[volume] f) :
    exponential g ∈ (secondQuantization m hm).domain :=
  (secondQuantization m hm).mem_domain_of_mem_graph
    (secondQuantization_exponential_graph m hm f g hfg)

/-- Exact additive-observable action on an exponential vector. -/
theorem secondQuantization_exponential (m : Momentum → ℝ) (hm : Measurable m)
    (f g : OneParticleSpace) (hfg : (fun k => (m k : ℂ) * g k) =ᵐ[volume] f) :
    secondQuantization m hm
      ⟨exponential g,exponential_mem_secondQuantization m hm f g hfg⟩ =
      creationOnRoot f (exponentialRoot g) :=
  (secondQuantization m hm).mem_graph_snd_inj
    ((secondQuantization m hm).mem_graph _)
    (secondQuantization_exponential_graph m hm f g hfg) rfl

end Fock
