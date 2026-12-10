module

public import MathPhys.Analysis.Measure.MultiplierCutoff

/-!
# Measurable L² cutoffs as orthogonal projections

An indicator cutoff is idempotent and symmetric for the Hilbert-space
inner product. Consequently, pairing a vector supported in the set
against another vector only depends on the latter's cutoff.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace MathPhys.L2

variable {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] {μ : Measure X}

@[simp] theorem cutoff_idempotent (s : Set X) (hs : MeasurableSet s) (u : Lp H 2 μ) :
    cutoff s hs (cutoff s hs u) = cutoff s hs u := by
  apply Lp.ext
  filter_upwards [cutoff_ae s hs u, cutoff_ae s hs (cutoff s hs u)] with x hu hv
  by_cases hx : x ∈ s
  · rw [← hv, Set.indicator_of_mem hx]
  · rw [← hv, Set.indicator_of_notMem hx, ← hu, Set.indicator_of_notMem hx]

theorem cutoff_pairing (s : Set X) (hs : MeasurableSet s) (u v : Lp H 2 μ) :
    ⟪cutoff s hs u, v⟫_ℂ = ⟪u, cutoff s hs v⟫_ℂ := by
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [cutoff_ae s hs u, cutoff_ae s hs v] with x hu hv
  rw [← hu, ← hv]
  by_cases hx : x ∈ s <;> simp [hx]

theorem cutoff_inner (s : Set X) (hs : MeasurableSet s) (u v : Lp H 2 μ) :
    ⟪cutoff s hs u, cutoff s hs v⟫_ℂ = ⟪cutoff s hs u, v⟫_ℂ := by
  rw [← cutoff_pairing, cutoff_idempotent]

end MathPhys.L2
