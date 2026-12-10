module

public import MathPhys.Analysis.Forms.DirectIntegralForm
public import MathPhys.Analysis.Forms.Representation
public import MathPhys.Analysis.Operators.DirectIntegral

/-!
# Operators associated with integrated forms

The Riesz operator and its inverse act pointwise on the global energy
space. Hence the integrated form resolvent is multiplication by the actual
fiber resolvents. Its associated operator is the direct integral of the
fiber operators, with the exact almost-everywhere graph characterization.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace MathPhys.FormField

variable {X Q H : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (f : FormField μ Q H)

/-- The Riesz representative of the integrated shifted form acts fiberwise. -/
theorem integrated_riesz : f.integrated.riesz = f.rieszField.toL2 := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  exact (f.integrated.riesz_spec.1 u v).symm.trans (f.integrated_shifted u v)

/-- Pointwise inversion is also inversion on the global energy space. -/
theorem integrated_inverse : f.integrated.inverse = f.inverseField.toL2 := by
  have hr (u : L2 X Q μ) : f.rieszField.toL2 (f.inverseField.toL2 u) = u := by
    apply Lp.ext
    filter_upwards [f.rieszField.toL2_apply (f.inverseField.toL2 u),
      f.inverseField.toL2_apply u] with x hB hI
    rw [hB, hI]
    exact (f.fiber x).inverse_right (u x)
  apply ContinuousLinearMap.ext
  intro u
  calc
    f.integrated.inverse u =
        f.integrated.inverse (f.rieszField.toL2 (f.inverseField.toL2 u)) := by rw [hr]
    _ = f.inverseField.toL2 u := by
      rw [← f.integrated_riesz, f.integrated.inverse_left]

/-- The energy coordinate of each global weak solution is the fiber weak solution. -/
theorem integrated_solution_ae (u : L2 X H μ) :
    f.integrated.solution u =ᵐ[μ] fun x => (f.fiber x).solution (u x) := by
  change f.integrated.inverse (f.embeddingField.toL2.adjoint u) =ᵐ[μ] _
  rw [f.integrated_inverse, f.embeddingField.toL2_adjoint]
  filter_upwards [f.inverseField.toL2_apply (f.embeddingField.adjoint.toL2 u),
    f.embeddingField.adjoint.toL2_apply u] with x hI hJ
  rw [hI, hJ]
  rfl

/-- The resolvent of the integrated form acts by the actual fiber resolvents. -/
theorem integrated_resolvent_ae (u : L2 X H μ) :
    f.integrated.resolvent u =ᵐ[μ] fun x => (f.fiber x).resolvent (u x) := by
  change f.embeddingField.toL2 (f.integrated.solution u) =ᵐ[μ] _
  filter_upwards [f.embeddingField.toL2_apply (f.integrated.solution u),
    f.integrated_solution_ae u] with x hJ hs
  rw [hJ, hs]
  rfl

/-- Integrating the forms and integrating their resolvents agree. -/
theorem integrated_resolvent : f.integrated.resolvent = f.resolventField.toL2 := by
  apply ContinuousLinearMap.ext
  intro u
  exact Lp.ext ((f.integrated_resolvent_ae u).trans (f.resolventField.toL2_apply u).symm)

theorem resolventField_injective : ∀ᵐ x ∂μ, Function.Injective (f.resolventField x) :=
  Filter.Eventually.of_forall (fun x => (f.fiber x).resolvent_injective)

/-- The associated operator is the direct integral constructed from the same fiber forms. -/
theorem integrated_associatedOperator : f.integrated.associatedOperator =
    f.resolventField.directIntegral f.resolventField_injective f.shift := by
  unfold CoerciveForm.associatedOperator OperatorField.directIntegral
  simp only [f.integrated_resolvent, integrated_shift]

/-- Exact graph, with both its coordinates required to belong to the ambient L² space. -/
theorem integrated_graph_iff (u v : L2 X H μ) :
    (u, v) ∈ f.integrated.associatedOperator.graph ↔
      ∀ᵐ x ∂μ, (u x, v x) ∈ (f.fiber x).associatedOperator.graph := by
  rw [f.integrated_associatedOperator]
  apply f.resolventField.directIntegral_graph_iff
  apply Filter.Eventually.of_forall
  intro x
  have h := (f.fiber x).isResolvent
  rw [f.shift_eq x] at h
  exact h

end MathPhys.FormField
