module

public import MathPhys.QFT.Fock.FieldSelfAdjoint
public import MathPhys.Analysis.Operators.Core

/-!
# Concrete cores of the self-adjoint field

The finite-particle vectors and the span of exponential vectors over any
dense one-particle subspace are operator cores of the actual closed
field. Both follow from complete number-root coordinates: the physical
embedding and the field action are bounded on these coordinates, so
their simultaneous graph approximation follows from ordinary density.
-/

@[expose] public section

noncomputable section

open scoped Topology

namespace Fock

/-- A dense set of number-root coordinates supplies a core of the closed field. -/
theorem fieldClosure_core_of_coordinates (f : OneParticleSpace)
    (C D : Submodule ℂ Space) (hC : C ≤ (numberPower (1 / 2)).domain)
    (hD : Dense (D : Set Space)) (hmap : ∀ u ∈ D, numberEmbedding u ∈ C) :
    (fieldClosure f).HasCore C := by
  have hc : C ≤ (fieldClosure f).domain := hC.trans (field_le_closure f).1
  apply (LinearPMap.hasCore_iff_graph_closure _ _ (fieldClosure_isClosed f)).mpr
  refine ⟨hc, Set.Subset.antisymm
    (closure_minimal (LinearPMap.le_graph_of_le LinearPMap.domRestrict_le)
      (fieldClosure_isClosed f)) ?_⟩
  have hg : ((field f).graph : Set (Space × Space)) ⊆
      closure (((fieldClosure f).domRestrict C).graph : Set (Space × Space)) := by
    intro p hp
    obtain ⟨u,hu⟩ := (field f).mem_graph_iff'.mp hp
    change NumberRoot at u
    rw [← hu]
    let T : Space →L[ℂ] Space × Space :=
      numberEmbedding.prod (numberEnergy.creationMap f + numberEnergy.annihilationMap f)
    have hT (w : Space) : T w = ((numberInput w : Space),field f (numberInput w)) := rfl
    have hi : T (numberRootCoordinates u) ∈ closure (T '' (D : Set Space)) :=
      image_closure_subset_closure_image T.continuous ⟨_,hD _,rfl⟩
    rw [hT,numberInput_coordinates] at hi
    apply closure_mono (s := T '' (D : Set Space)) ?_ hi
    rintro p ⟨w,hw,rfl⟩
    rw [hT]
    obtain ⟨v,hv,hAv⟩ := (fieldClosure f).mem_graph_iff.mp
      (LinearPMap.le_graph_of_le (field_le_closure f) ((field f).mem_graph (numberInput w)))
    have hvC : (v : Space) ∈ C := by rw [hv]; exact hmap w hw
    exact ((fieldClosure f).domRestrict C).mem_graph_iff.mpr
      ⟨⟨(v : Space),hvC,v.property⟩,hv,(LinearPMap.domRestrict_apply rfl).trans hAv⟩
  rw [← fieldClosure_graph f]
  exact closure_minimal hg isClosed_closure

/-- Finite-particle vectors form a core of the self-adjoint field. -/
theorem fieldClosure_finiteParticle_core (f : OneParticleSpace) :
    (fieldClosure f).HasCore finiteParticle := by
  apply fieldClosure_core_of_coordinates f finiteParticle finiteParticle
    (finiteParticle_le_number_domain.trans number_domain_le_root) finiteParticle_dense
  intro u hu
  obtain ⟨R,hR⟩ := mem_finiteParticle u |>.mp hu
  exact (mem_finiteParticle _).mpr ⟨R,fun n hn => by rw [numberEmbedding_apply,hR n hn,smul_zero]⟩

/-- Exponential vectors over a dense one-particle subspace form a closed-field core. -/
theorem fieldClosure_exponential_core (f : OneParticleSpace)
    (D : Submodule ℂ OneParticleSpace) (hD : Dense (D : Set OneParticleSpace)) :
    (fieldClosure f).HasCore (exponentialSpan D) := by
  let S : Submodule ℂ Space := Submodule.span ℂ (Set.range
    (fun g : D => weightedExponential (1 / 2) (by norm_num) g))
  apply fieldClosure_core_of_coordinates f (exponentialSpan D) S
    (exponentialSpan_le_numberPower (1 / 2) (by norm_num) D)
    (weightedExponential_span_dense (1 / 2) (by norm_num) D hD)
  have hs : S ≤ (exponentialSpan D).comap numberEmbedding.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro u ⟨g,rfl⟩
    change numberEmbedding (weightedExponential (1 / 2) (by norm_num) g) ∈ exponentialSpan D
    rw [numberEmbedding_weightedExponential]
    exact Submodule.subset_span ⟨g,g.property,rfl⟩
  exact fun u hu => hs hu

end Fock
