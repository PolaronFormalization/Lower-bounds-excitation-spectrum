module

public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped ENNReal
namespace Spatial.Analysis

theorem closedSubmodule_integral_mem {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (μ : Measure X) (S : Submodule ℂ E) (hS : IsClosed (S : Set E))
    (f : X → E) (hf : Integrable f μ) (hm : ∀ᵐ x ∂μ, f x ∈ S) :
    (∫ x, f x ∂μ) ∈ S := by
  let : IsClosed (S : Set E) := hS
  have hz : (∫ x, S.mkQL (f x) ∂μ) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hm] with x hx
    exact (Submodule.Quotient.mk_eq_zero S).mpr hx
  rw [S.mkQL.integral_comp_comm hf] at hz
  exact (Submodule.Quotient.mk_eq_zero S).mp hz

end Spatial.Analysis
