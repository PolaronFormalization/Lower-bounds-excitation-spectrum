module

public import MathPhys.QFT.ParticleField.Basic
public import MathPhys.QFT.Fock.FiniteParticle
public import MathPhys.Analysis.Measure.MultiplierCutoff
public import MathPhys.Analysis.Fourier.Map

/-!
# Particle-number truncation in the full Hilbert space

The Fock number cutoff acts pointwise on the particle coordinate. It is a
contraction, converges strongly to the identity, and commutes with the
particle Fourier transform. Finite-particle vectors have a single finite
upper bound on their nonzero sectors, valid almost everywhere in position.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace ParticleField

/-- Projection onto boson sectors zero through `m`, at every particle position. -/
def cutoff (m : ℕ) : Space →L[ℂ] Space := (Fock.cutoff m).compLpL 2 volume

theorem cutoff_ae (m : ℕ) (u : Space) : cutoff m u =ᵐ[volume] fun x => Fock.cutoff m (u x) :=
  (Fock.cutoff m).coeFn_compLp u

theorem cutoff_norm_le (m : ℕ) (u : Space) : ‖cutoff m u‖ ≤ ‖u‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [cutoff_ae m u] with x hx
  rw [hx]
  exact Fock.cutoff_norm_le m (u x)

/-- Pointwise number truncation converges in the full Hilbert norm. -/
theorem cutoff_tendsto (u : Space) : Tendsto (fun m => cutoff m u) atTop (𝓝 u) := by
  apply MathPhys.L2.tendsto_of_dominated (g := fun x => ‖u x‖)
    ((memLp_two_iff_integrable_sq_norm (Lp.memLp u).aestronglyMeasurable).mp (Lp.memLp u))
  · intro m
    filter_upwards [cutoff_ae m u] with x hx
    rw [hx]
    exact Fock.cutoff_norm_le m (u x)
  · filter_upwards [ae_all_iff.mpr (fun m => cutoff_ae m u)] with x hx
    simpa only [hx] using Fock.cutoff_tendsto (u x)

/-- Full vectors with a uniform finite bound on their nonzero boson sectors. -/
def finiteParticle : Submodule ℂ Space where
  carrier := {u | ∃ m : ℕ, ∀ᵐ x ∂volume, ∀ n : ℕ, m < n → u x n = 0}
  zero_mem' := by
    refine ⟨0, ?_⟩
    filter_upwards [Lp.coeFn_zero Fock.Space 2 volume] with x hx
    intro n hn
    rw [hx]
    rfl
  add_mem' := by
    rintro u v ⟨m, hm⟩ ⟨k, hk⟩
    refine ⟨max m k, ?_⟩
    filter_upwards [hm, hk, Lp.coeFn_add u v] with x hm hk hx
    intro n hn
    rw [hx]
    change u x n + v x n = 0
    rw [hm n ((le_max_left m k).trans_lt hn), hk n ((le_max_right m k).trans_lt hn), add_zero]
  smul_mem' := by
    rintro c u ⟨m, hm⟩
    refine ⟨m, ?_⟩
    filter_upwards [hm, Lp.coeFn_smul c u] with x hm hx
    intro n hn
    rw [hx]
    change c • u x n = 0
    rw [hm n hn, smul_zero]

theorem cutoff_mem_finiteParticle (m : ℕ) (u : Space) : cutoff m u ∈ finiteParticle := by
  refine ⟨m, ?_⟩
  filter_upwards [cutoff_ae m u] with x hx
  intro n hn
  rw [hx, Fock.cutoff_apply, ite_eq_right (not_le.mpr hn)]

/-- Fourier transformation in the particle coordinate preserves number truncation. -/
theorem physicalFourier_cutoff (m : ℕ) (u : Space) :
    MathPhys.L2.physicalFourier Fock.Momentum Fock.Space (cutoff m u) =
      cutoff m (MathPhys.L2.physicalFourier Fock.Momentum Fock.Space u) :=
  MathPhys.L2.physicalFourier_map (Fock.cutoff m) u

end ParticleField
