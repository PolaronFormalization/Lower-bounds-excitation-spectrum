module

public import MathPhys.QFT.Fock.Vacuum
public import MathPhys.Analysis.Operators.Truncation

/-!
# Finite-particle vectors and projections

The projection onto one particle sector and the cutoff through finitely
many sectors are bounded operators on Fock space. Finite-particle vectors
are dense, and particle-number cutoffs converge in the Hilbert-space norm.
These are particle-number cutoffs, independent of momentum regularization.
-/

@[expose] public section

noncomputable section

open scoped Topology InnerProductSpace

namespace Fock

/-- The orthogonal projection onto the `n`-particle sector. -/
def sectorProjection (n : ℕ) : Space →L[ℂ] Space :=
  (lp.singleContinuousLinearMap ℂ Sector 2 n).comp (lp.evalCLM ℂ Sector 2 n)

@[simp] theorem sectorProjection_apply (n : ℕ) (u : Space) :
    sectorProjection n u = lp.single 2 n (u n) := rfl

@[simp] theorem sectorProjection_self (n : ℕ) (u : Space) :
    sectorProjection n u n = u n := lp.single_apply_self 2 n (u n)

@[simp] theorem sectorProjection_ne (n m : ℕ) (h : m ≠ n) (u : Space) :
    sectorProjection n u m = 0 := lp.single_apply_ne 2 n (u n) h

/-- The projection onto sectors zero through `m`. -/
abbrev cutoff (m : ℕ) : Space →L[ℂ] Space := lp.truncation Sector m

@[simp] theorem cutoff_apply (m : ℕ) (u : Space) (n : ℕ) :
    cutoff m u n = if n ≤ m then u n else 0 := lp.truncation_apply Sector m u n

theorem cutoff_norm_le (m : ℕ) (u : Space) : ‖cutoff m u‖ ≤ ‖u‖ :=
  lp.truncation_norm_le Sector m u

theorem cutoff_idempotent (m : ℕ) : (cutoff m).comp (cutoff m) = cutoff m :=
  lp.truncation_idempotent Sector m

/-- Number cutoffs converge strongly to the identity. -/
theorem cutoff_tendsto (u : Space) :
    Filter.Tendsto (fun m => cutoff m u) Filter.atTop (𝓝 u) :=
  lp.truncation_tendsto Sector u

/-- Vectors with only finitely many nonzero particle sectors. -/
abbrev finiteParticle : Submodule ℂ Space := lp.finiteSupport Sector

@[simp] theorem mem_finiteParticle (u : Space) :
    u ∈ finiteParticle ↔ ∃ m : ℕ, ∀ n : ℕ, m < n → u n = 0 := Iff.rfl

theorem cutoff_mem_finiteParticle (m : ℕ) (u : Space) : cutoff m u ∈ finiteParticle :=
  lp.truncation_mem_finiteSupport Sector m u

/-- Finite-particle vectors are dense in Fock space. -/
theorem finiteParticle_dense : Dense (finiteParticle : Set Space) :=
  lp.finiteSupport_dense Sector

@[simp] theorem cutoff_vacuum (m : ℕ) : cutoff m vacuum = vacuum := by
  apply lp.ext
  funext n
  cases n with
  | zero => exact (cutoff_apply m vacuum 0).trans (ite_eq_left (Nat.zero_le m))
  | succ n => simp only [cutoff_apply, vacuum_succ, ite_self]

/-- The number cutoff satisfies the orthogonal-projection pairing identity. -/
theorem cutoff_pairing (m : ℕ) (u v : Space) :
    ⟪cutoff m u, v⟫_ℂ = ⟪u, cutoff m v⟫_ℂ := by
  rw [Fock.inner_eq_tsum, Fock.inner_eq_tsum]
  apply tsum_congr
  intro n
  rw [cutoff_apply, cutoff_apply]
  by_cases hn : n ≤ m <;> simp [hn]

end Fock
