module

public import MathPhys.QFT.Fock.WeylNumberCore
public import MathPhys.QFT.Fock.ExponentialCore

/-!
# Weyl conjugation of the maximal number operator

Bounded number-graph coordinates extend the exponential identity to
every vector in `D(N)`. Closedness of the genuine maximal number operator
provides the domain assertion. Applying the inverse displacement gives
equality of the transported domain, and the full number conjugation formula.
-/

@[expose] public section

noncomputable section

open scoped Topology InnerProductSpace

namespace Fock

theorem numberGraphEmbedding_exponential (g : OneParticleSpace) :
    numberGraphEmbedding (weightedExponential 1 zero_le_one g) = exponential g := by
  apply lp.ext
  funext n
  rw [numberGraphEmbedding_apply, weightedExponential_apply, Real.rpow_one, smul_smul,
    ← Complex.ofReal_mul, inv_mul_cancel₀ (by positivity : (n : ℝ) + 1 ≠ 0),
    Complex.ofReal_one, one_smul, exponential_apply]

theorem numberGraphRoot_exponential (g : OneParticleSpace) :
    numberGraphRoot (weightedExponential 1 zero_le_one g) = exponentialRoot g :=
  Subtype.ext ((numberGraphRoot_coe _).trans (numberGraphEmbedding_exponential g))

theorem numberGraphAction_exponential (g : OneParticleSpace) :
    numberGraphAction (weightedExponential 1 zero_le_one g) =
      number ⟨exponential g, exponential_mem_number g⟩ := by
  rw [← numberGraphInput_action]
  congr 1
  exact Subtype.ext (numberGraphEmbedding_exponential g)

/-- Bounded right side of the number conjugation formula in complete graph coordinates. -/
def weylNumberRhs (f : OneParticleSpace) : Space →L[ℂ] Space :=
  (weyl f : Space →L[ℂ] Space).comp
    (numberGraphAction + numberGraphField f + ((‖f‖ ^ 2 : ℝ) : ℂ) • numberGraphEmbedding)

theorem weylNumberRhs_exponential (f g : OneParticleSpace) :
    weylNumberRhs f (weightedExponential 1 zero_le_one g) =
      number (weylExponentialNumber f g) := by
  rw [weyl_number_exponential]
  change weyl f (numberGraphAction _ + numberGraphField f _ +
    ((‖f‖ ^ 2 : ℝ) : ℂ) • numberGraphEmbedding _) = _
  rw [numberGraphAction_exponential, numberGraphField_apply, numberGraphRoot_exponential,
    numberGraphEmbedding_exponential]

theorem weyl_number_graph (f : OneParticleSpace) (u : Space) :
    (weyl f (numberGraphEmbedding u), weylNumberRhs f u) ∈ number.graph := by
  let U := (weyl f : Space →L[ℂ] Space).comp numberGraphEmbedding
  let K := number.graph.comap (U.prod (weylNumberRhs f)).toLinearMap
  have hspan : Submodule.span ℂ (Set.range
      (fun g : (⊤ : Submodule ℂ OneParticleSpace) => weightedExponential 1 zero_le_one g)) ≤ K := by
    apply Submodule.span_le.mpr
    rintro x ⟨g, rfl⟩
    change (weyl f (numberGraphEmbedding (weightedExponential 1 zero_le_one g)),
      weylNumberRhs f (weightedExponential 1 zero_le_one g)) ∈ number.graph
    rw [numberGraphEmbedding_exponential, weylNumberRhs_exponential]
    exact number.mem_graph (weylExponentialNumber f g)
  have hc : IsClosed (K : Set Space) := number_isClosed.preimage (U.prod (weylNumberRhs f)).continuous
  have hd : Dense (K : Set Space) :=
    (weightedExponential_span_dense 1 zero_le_one ⊤ (by simp)).mono hspan
  have he : (K : Set Space) = Set.univ := hc.closure_eq.symm.trans hd.closure_eq
  exact (Set.eq_univ_iff_forall.mp he) u

def weylNumberInput (f : OneParticleSpace) : number.domain →ₗ[ℂ] number.domain where
  toFun u := ⟨weyl f (u : Space), by
    have h := weyl_number_graph f (numberGraphCoordinates u)
    rw [numberGraphEmbedding_coordinates] at h
    obtain ⟨v, hv, _⟩ := number.mem_graph_iff.mp h
    change (v : Space) = weyl f (u : Space) at hv
    rw [← hv]
    exact v.property⟩
  map_add' u v := Subtype.ext ((weyl f).map_add (u : Space) (v : Space))
  map_smul' c u := Subtype.ext ((weyl f).map_smul c (u : Space))

@[simp] theorem weylNumberInput_coe (f : OneParticleSpace) (u : number.domain) :
    (weylNumberInput f u : Space) = weyl f (u : Space) := rfl

theorem weyl_number (f : OneParticleSpace) (u : number.domain) :
    number (weylNumberInput f u) = weyl f
      (number u + field f (numberRootInput u) + ((‖f‖ ^ 2 : ℝ) : ℂ) • (u : Space)) := by
  have h := weyl_number_graph f (numberGraphCoordinates u)
  rw [numberGraphEmbedding_coordinates] at h
  have he := number.mem_graph_snd_inj (number.mem_graph (weylNumberInput f u)) h rfl
  rw [he]
  change weyl f (numberGraphAction _ + numberGraphField f _ +
    ((‖f‖ ^ 2 : ℝ) : ℂ) • numberGraphEmbedding _) = _
  rw [numberGraphAction_coordinates, numberGraphField_apply, numberGraphEmbedding_coordinates]
  rfl

theorem weyl_number_conjugation (f : OneParticleSpace) (u : number.domain) :
    (weyl f).symm (number (weylNumberInput f u)) =
      number u + field f (numberRootInput u) + ((‖f‖ ^ 2 : ℝ) : ℂ) • (u : Space) := by
  rw [weyl_number, LinearIsometryEquiv.symm_apply_apply]

theorem weyl_mem_number_iff (f : OneParticleSpace) (u : Space) :
    weyl f u ∈ number.domain ↔ u ∈ number.domain := by
  constructor
  · intro hu
    have h := (weylNumberInput (-f) ⟨weyl f u, hu⟩).property
    change weyl (-f) (weyl f u) ∈ number.domain at h
    rw [← weyl_symm, LinearIsometryEquiv.symm_apply_apply] at h
    exact h
  · intro hu
    exact (weylNumberInput f ⟨u, hu⟩).property

theorem weyl_number_domain (f : OneParticleSpace) :
    (weyl f) '' (number.domain : Set Space) = (number.domain : Set Space) := by
  ext u
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact (weyl_mem_number_iff f v).mpr hv
  · intro hu
    refine ⟨(weyl f).symm u, ?_, (weyl f).apply_symm_apply u⟩
    rw [weyl_symm]
    exact (weyl_mem_number_iff (-f) u).mpr hu

end Fock
