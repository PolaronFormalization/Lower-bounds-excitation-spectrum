module

public import MathPhys.QFT.Fock.BoundedMultiplier
public import MathPhys.QFT.Fock.ExponentialSector
public import MathPhys.QFT.Fock.Weyl
public import MathPhys.Analysis.Measure.CutoffProjection

/-!
# Fock projections onto one-particle supports

For a measurable momentum set `s`, the projection `Γ(1_s)` retains a
configuration exactly when every particle momentum lies in `s`. It is
a contraction, sends `E(g)` to `E(1_s g)`, and commutes with Weyl
displacements supported in `s`. The literal sector multiplier also
preserves every real multiplication graph and every number-power graph.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped InnerProductSpace

namespace Fock

def configurationSupport (s : Set Momentum) (n : ℕ) : Set (Configuration n) := {k | ∀ i, k i ∈ s}

theorem configurationSupport_measurable (s : Set Momentum) (hs : MeasurableSet s) (n : ℕ) :
    MeasurableSet (configurationSupport s n) := by
  have he : configurationSupport s n = ⋂ i : Fin n, (fun k : Configuration n => k i) ⁻¹' s := by
    ext k
    simp [configurationSupport]
  rw [he]
  exact MeasurableSet.iInter (fun i => hs.preimage (measurable_pi_apply i))

def supportCoefficient (s : Set Momentum) (n : ℕ) : Configuration n → ℂ :=
  (configurationSupport s n).indicator (fun _ => 1)

theorem supportCoefficient_measurable (s : Set Momentum) (hs : MeasurableSet s) (n : ℕ) :
    Measurable (supportCoefficient s n) := measurable_const.indicator (configurationSupport_measurable s hs n)

theorem supportCoefficient_symmetric (s : Set Momentum) (n : ℕ) (τ : Equiv.Perm (Fin n))
    (k : Configuration n) : supportCoefficient s n (fun i => k (τ i)) = supportCoefficient s n k := by
  have he : (∀ i, k (τ i) ∈ s) ↔ ∀ i, k i ∈ s := by
    constructor
    · intro h i
      simpa only [τ.apply_symm_apply] using h (τ.symm i)
    · exact fun h i => h (τ i)
  by_cases hk : ∀ i, k i ∈ s
  · simp [supportCoefficient, configurationSupport, hk]
  · have hp : ¬ ∀ i, k (τ i) ∈ s := fun h => hk (he.mp h)
    simp [supportCoefficient, configurationSupport, hk, hp]

theorem supportCoefficient_bound (s : Set Momentum) (n : ℕ) (k : Configuration n) :
    ‖supportCoefficient s n k‖ ≤ 1 := by
  by_cases hk : k ∈ configurationSupport s n <;> simp [supportCoefficient, hk]

/-- The actual all-particle support projection `Γ(1_s)`. -/
def supportCutoff (s : Set Momentum) (hs : MeasurableSet s) : Space →L[ℂ] Space :=
  boundedMultiplier (supportCoefficient s) (supportCoefficient_measurable s hs)
    (supportCoefficient_symmetric s) zero_le_one (supportCoefficient_bound s)

theorem supportCutoff_ae (s : Set Momentum) (hs : MeasurableSet s) (u : Space) (n : ℕ) :
    (configurationSupport s n).indicator (sectorEmbedding n (u n) : Configuration n → ℂ) =ᵐ[sectorMeasure n]
      sectorEmbedding n (supportCutoff s hs u n) := by
  unfold supportCutoff
  have h := boundedMultiplier_ae (supportCoefficient s) (supportCoefficient_measurable s hs)
    (supportCoefficient_symmetric s) zero_le_one (supportCoefficient_bound s) u n
  convert h using 1
  funext k
  by_cases hk : k ∈ configurationSupport s n <;> simp [supportCoefficient, hk]

theorem supportCutoff_embedding (s : Set Momentum) (hs : MeasurableSet s) (u : Space) (n : ℕ) :
    sectorEmbedding n (supportCutoff s hs u n) =
      MathPhys.L2.cutoff (configurationSupport s n) (configurationSupport_measurable s hs n)
        (sectorEmbedding n (u n)) := by
  apply Lp.ext
  exact (supportCutoff_ae s hs u n).symm.trans
    (MathPhys.L2.cutoff_ae _ _ (sectorEmbedding n (u n)))

theorem supportCutoff_norm_le (s : Set Momentum) (hs : MeasurableSet s) (u : Space) :
    ‖supportCutoff s hs u‖ ≤ ‖u‖ := by
  unfold supportCutoff
  simpa only [one_mul] using boundedMultiplier_norm_le (supportCoefficient s)
    (supportCoefficient_measurable s hs) (supportCoefficient_symmetric s) zero_le_one
    (supportCoefficient_bound s) u

theorem supportCutoff_opNorm_le (s : Set Momentum) (hs : MeasurableSet s) : ‖supportCutoff s hs‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one (by
    intro u
    simpa only [one_mul] using supportCutoff_norm_le s hs u)

theorem tensor_cutoff (s : Set Momentum) (hs : MeasurableSet s) (n : ℕ) (g : OneParticleSpace) :
    MathPhys.L2.cutoff (configurationSupport s n) (configurationSupport_measurable s hs n)
      (tensor n (fun _ => g)) = tensor n (fun _ => MathPhys.L2.cutoff s hs g) := by
  apply Lp.ext
  have h := tensorRep_change n (fun _ => MathPhys.L2.cutoff s hs g)
    (fun _ => s.indicator (g : Momentum → ℂ)) (fun _ => (MathPhys.L2.cutoff_ae s hs g).symm)
  filter_upwards [MathPhys.L2.cutoff_ae _ _ (tensor n (fun _ => g)), tensor_ae n (fun _ => g),
    tensor_ae n (fun _ => MathPhys.L2.cutoff s hs g), h] with k hc hg hq hp
  rw [← hc, hq, hp]
  by_cases hk : ∀ i, k i ∈ s
  · rw [Set.indicator_of_mem hk, hg]
    exact Finset.prod_congr rfl (fun i _ => (Set.indicator_of_mem (hk i) _).symm)
  · rw [Set.indicator_of_notMem hk]
    obtain ⟨i, hi⟩ := not_forall.mp hk
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)).symm

theorem supportCutoff_exponential (s : Set Momentum) (hs : MeasurableSet s) (g : OneParticleSpace) :
    supportCutoff s hs (exponential g) = exponential (MathPhys.L2.cutoff s hs g) := by
  apply lp.ext
  funext n
  apply (sectorEmbedding n).injective
  rw [supportCutoff_embedding]
  simp only [exponential_apply, exponentialSector, map_smul, tensorPower_embedding]
  rw [tensor_cutoff]

theorem supportCutoff_idempotent (s : Set Momentum) (hs : MeasurableSet s) :
    (supportCutoff s hs).comp (supportCutoff s hs) = supportCutoff s hs := by
  apply exponential_ext
  intro g
  change supportCutoff s hs (supportCutoff s hs (exponential g)) = supportCutoff s hs (exponential g)
  rw [supportCutoff_exponential, supportCutoff_exponential, MathPhys.L2.cutoff_idempotent]

/-- A displacement with cutoff coefficient commutes with the all-particle support projection. -/
theorem supportCutoff_weyl (s : Set Momentum) (hs : MeasurableSet s) (f : OneParticleSpace) :
    (supportCutoff s hs).comp (weyl (MathPhys.L2.cutoff s hs f) : Space →L[ℂ] Space) =
      (weyl (MathPhys.L2.cutoff s hs f) : Space →L[ℂ] Space).comp (supportCutoff s hs) := by
  apply exponential_ext
  intro g
  change supportCutoff s hs (weyl (MathPhys.L2.cutoff s hs f) (exponential g)) =
    weyl (MathPhys.L2.cutoff s hs f) (supportCutoff s hs (exponential g))
  rw [weyl_exponential, map_smul, supportCutoff_exponential, supportCutoff_exponential,
    weyl_exponential, map_add, MathPhys.L2.cutoff_idempotent]
  congr 1
  unfold Weyl.coefficient
  rw [MathPhys.L2.cutoff_inner]

theorem supportCutoff_realMultiplier_graph (s : Set Momentum) (hs : MeasurableSet s)
    (m : ∀ n, Configuration n → ℝ) (hm : ∀ n, Measurable (m n))
    (hms : ∀ n (τ : Equiv.Perm (Fin n)) k, m n (fun i => k (τ i)) = m n k)
    {u v : Space} (hu : (u, v) ∈ (realMultiplier m hm hms).graph) :
    (supportCutoff s hs u, supportCutoff s hs v) ∈ (realMultiplier m hm hms).graph :=
  boundedMultiplier_realMultiplier_graph _ _ _ _ _ m hm hms hu

theorem supportCutoff_numberPower_graph (s : Set Momentum) (hs : MeasurableSet s) (r : ℝ)
    {u v : Space} (hu : (u, v) ∈ (numberPower r).graph) :
    (supportCutoff s hs u, supportCutoff s hs v) ∈ (numberPower r).graph :=
  boundedMultiplier_numberPower_graph _ _ _ _ _ r hu

end Fock
