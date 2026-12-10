module

public import MathPhys.QFT.Fock.SupportCutoffGraph
public import MathPhys.Analysis.Measure.CutoffLimit
public import MathPhys.Analysis.Spaces.HilbertSumLimit

/-!
# Strong and graph convergence of support cutoffs

An exhausting measurable family of one-particle supports gives strong
convergence of its Fock projections. Their exact commutation with
number powers and real multipliers upgrades this to graph convergence.
Exhaustion is only required almost everywhere, along a countably
generated filter, and does not require monotonicity of the sets.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace Fock

variable {I : Type*} {l : Filter I} [l.IsCountablyGenerated]

omit [l.IsCountablyGenerated] in
theorem configurationSupport_exhaustion (s : I → Set Momentum)
    (hex : ∀ᵐ k : Momentum ∂volume, ∀ᶠ i in l, k ∈ s i) (n : ℕ) :
    ∀ᵐ k ∂sectorMeasure n, ∀ᶠ i in l, k ∈ configurationSupport (s i) n := by
  have h (j : Fin n) : ∀ᵐ k ∂sectorMeasure n, ∀ᶠ i in l, k j ∈ s i :=
    (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => (volume : Measure Momentum)) j).ae hex
  filter_upwards [ae_all_iff.mpr h] with k hk
  exact eventually_all.mpr hk

theorem supportCutoff_sector_tendsto (s : I → Set Momentum) (hs : ∀ i, MeasurableSet (s i))
    (hex : ∀ᵐ k : Momentum ∂volume, ∀ᶠ i in l, k ∈ s i) (u : Space) (n : ℕ) :
    Tendsto (fun i => supportCutoff (s i) (hs i) u n) l (𝓝 (u n)) := by
  apply (sectorEmbedding n).isometry.tendsto_nhds_iff.mpr
  change Tendsto (fun i => sectorEmbedding n (supportCutoff (s i) (hs i) u n)) l
    (𝓝 (sectorEmbedding n (u n)))
  simp only [supportCutoff_embedding]
  exact MathPhys.L2.cutoff_tendsto_filter (fun i => configurationSupport (s i) n)
    (fun i => configurationSupport_measurable (s i) (hs i) n)
    (configurationSupport_exhaustion s hex n) _

theorem supportCutoff_tendsto (s : I → Set Momentum) (hs : ∀ i, MeasurableSet (s i))
    (hex : ∀ᵐ k : Momentum ∂volume, ∀ᶠ i in l, k ∈ s i) (u : Space) :
    Tendsto (fun i => supportCutoff (s i) (hs i) u) l (𝓝 u) := by
  apply lp.tendsto_of_dominated _ u ((lp.memℓp_two_iff_sq _).mp u.property) _
    (fun _ => le_rfl) (supportCutoff_sector_tendsto s hs hex u)
  intro i n
  rw [← (sectorEmbedding n).norm_map, supportCutoff_embedding,
    ← (sectorEmbedding n).norm_map (u n)]
  exact MathPhys.L2.cutoff_norm_le _ _ _

theorem supportCutoffRoot_coordinates_tendsto (s : I → Set Momentum)
    (hs : ∀ i, MeasurableSet (s i))
    (hex : ∀ᵐ k : Momentum ∂volume, ∀ᶠ i in l, k ∈ s i) (u : NumberRoot) :
    Tendsto (fun i => numberRootCoordinates (supportCutoffRoot (s i) (hs i) u)) l
      (𝓝 (numberRootCoordinates u)) := by
  simp only [supportCutoffRoot_coordinates]
  exact supportCutoff_tendsto s hs hex _

theorem supportCutoffPower_graph_tendsto (s : I → Set Momentum)
    (hs : ∀ i, MeasurableSet (s i))
    (hex : ∀ᵐ k : Momentum ∂volume, ∀ᶠ i in l, k ∈ s i)
    (r : ℝ) (u : (numberPower r).domain) :
    Tendsto (fun i => ((supportCutoffPowerInput (s i) (hs i) r u : Space),
      numberPower r (supportCutoffPowerInput (s i) (hs i) r u))) l
      (𝓝 ((u : Space), numberPower r u)) := by
  simp only [supportCutoffPowerInput_coe, supportCutoffPowerInput_action]
  exact (supportCutoff_tendsto s hs hex _).prodMk_nhds (supportCutoff_tendsto s hs hex _)

theorem supportCutoffMultiplier_graph_tendsto (s : I → Set Momentum)
    (hs : ∀ i, MeasurableSet (s i))
    (hex : ∀ᵐ k : Momentum ∂volume, ∀ᶠ i in l, k ∈ s i)
    (m : ∀ n, Configuration n → ℝ) (hm : ∀ n, Measurable (m n))
    (hms : ∀ n (τ : Equiv.Perm (Fin n)) k, m n (fun i => k (τ i)) = m n k)
    (u : (realMultiplier m hm hms).domain) :
    Tendsto (fun i => ((supportCutoffMultiplierInput (s i) (hs i) m hm hms u : Space),
      realMultiplier m hm hms (supportCutoffMultiplierInput (s i) (hs i) m hm hms u))) l
      (𝓝 ((u : Space), realMultiplier m hm hms u)) := by
  simp only [supportCutoffMultiplierInput_coe, supportCutoffMultiplierInput_action]
  exact (supportCutoff_tendsto s hs hex _).prodMk_nhds (supportCutoff_tendsto s hs hex _)

end Fock
