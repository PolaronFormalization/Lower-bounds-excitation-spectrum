module

public import MathPhys.QFT.Fock.BoundedMultiplier
public import MathPhys.QFT.Fock.SecondQuantization
public import MathPhys.QFT.Fock.NumberGraph

/-!
# Bounded one-particle observables on the number domain

A real coefficient bounded by `C` has second quantization bounded by
`C N`. In complete number-graph coordinates its coefficient is the
configuration sum divided by `n+1`, giving an actual bounded Fock map.
This map specifies the maximal operator action on every vector in `D(N)`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter

namespace Fock

variable (m : Momentum → ℝ) (hm : Measurable m) {C : ℝ} (hC : 0 ≤ C)
  (hb : ∀ k, |m k| ≤ C)

include hb in
theorem additiveSymbol_bound (n : ℕ) (k : Configuration n) :
    |additiveSymbol m n k| ≤ (n : ℝ) * C := by
  calc
    _ ≤ ∑ i, |m (k i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin n, C := Finset.sum_le_sum (fun i _ => hb (k i))
    _ = _ := by simp

/-- The normalized second-quantized coefficient on complete number-graph coordinates. -/
def secondQuantizationRatio (n : ℕ) (k : Configuration n) : ℂ :=
  ((additiveSymbol m n k / ((n : ℝ)+1) : ℝ) : ℂ)

include hm in
theorem secondQuantizationRatio_measurable (n : ℕ) :
    Measurable (secondQuantizationRatio m n) :=
  Complex.continuous_ofReal.measurable.comp
    ((additiveSymbol_measurable m hm n).div_const _)

theorem secondQuantizationRatio_permutation (n : ℕ) (τ : Equiv.Perm (Fin n))
    (k : Configuration n) :
    secondQuantizationRatio m n (fun i => k (τ i)) = secondQuantizationRatio m n k := by
  rw [secondQuantizationRatio,additiveSymbol_permutation]
  rfl

include hC hb in
theorem secondQuantizationRatio_bound (n : ℕ) (k : Configuration n) :
    ‖secondQuantizationRatio m n k‖ ≤ C := by
  rw [secondQuantizationRatio,Complex.norm_real,Real.norm_eq_abs,abs_div,
    abs_of_pos (by positivity : 0 < (n : ℝ)+1)]
  apply (div_le_iff₀ (by positivity : 0 < (n : ℝ)+1)).mpr
  exact (additiveSymbol_bound m hb n k).trans (by nlinarith)

/-- Bounded action of `dΓ(m)` after `(N+1)⁻¹`. -/
def secondQuantizationGraphMap : Space →L[ℂ] Space :=
  boundedMultiplier (secondQuantizationRatio m) (secondQuantizationRatio_measurable m hm)
    (secondQuantizationRatio_permutation m) hC (secondQuantizationRatio_bound m hC hb)

theorem secondQuantizationGraphMap_norm (u : Space) :
    ‖secondQuantizationGraphMap m hm hC hb u‖ ≤ C * ‖u‖ :=
  boundedMultiplier_norm_le _ _ _ _ _ u

theorem secondQuantizationGraphMap_graph (u : Space) :
    (numberGraphEmbedding u,secondQuantizationGraphMap m hm hC hb u) ∈
      (secondQuantization m hm).graph := by
  rw [secondQuantization_graph_iff]
  intro n
  have he : sectorEmbedding n (numberGraphEmbedding u n) =
      (((((n : ℝ)+1)⁻¹) : ℝ) : ℂ) • sectorEmbedding n (u n) := by
    rw [numberGraphEmbedding_apply,map_smul]
  rw [he]
  filter_upwards [Lp.coeFn_smul (((((n : ℝ)+1)⁻¹) : ℝ) : ℂ)
    (sectorEmbedding n (u n)),boundedMultiplier_ae (secondQuantizationRatio m)
      (secondQuantizationRatio_measurable m hm) (secondQuantizationRatio_permutation m)
      hC (secondQuantizationRatio_bound m hC hb) u n] with k hj ha
  rw [hj]
  simp only [Pi.smul_apply,smul_smul]
  calc
    _ = secondQuantizationRatio m n k • sectorEmbedding n (u n) k := by
      congr 1
      simp only [secondQuantizationRatio,div_eq_mul_inv,Complex.ofReal_mul]
    _ = _ := ha

include hC hb in
/-- Every number-domain vector belongs to the domain of a bounded one-particle observable. -/
theorem number_domain_le_secondQuantization : number.domain ≤ (secondQuantization m hm).domain := by
  intro u hu
  have h := secondQuantizationGraphMap_graph m hm hC hb (numberGraphCoordinates ⟨u,hu⟩)
  rw [numberGraphEmbedding_coordinates] at h
  exact (secondQuantization m hm).mem_domain_of_mem_graph h

def secondQuantizationNumberInput : number.domain →ₗ[ℂ] (secondQuantization m hm).domain :=
  Submodule.inclusion (number_domain_le_secondQuantization m hm hC hb)

@[simp] theorem secondQuantizationNumberInput_coe (u : number.domain) :
    (secondQuantizationNumberInput m hm hC hb u : Space) = u := rfl

theorem secondQuantizationGraphMap_coordinates (u : number.domain) :
    secondQuantizationGraphMap m hm hC hb (numberGraphCoordinates u) =
      secondQuantization m hm (secondQuantizationNumberInput m hm hC hb u) := by
  have h := secondQuantizationGraphMap_graph m hm hC hb (numberGraphCoordinates u)
  rw [numberGraphEmbedding_coordinates] at h
  exact (secondQuantization m hm).mem_graph_snd_inj h ((secondQuantization m hm).mem_graph _) rfl

end Fock
