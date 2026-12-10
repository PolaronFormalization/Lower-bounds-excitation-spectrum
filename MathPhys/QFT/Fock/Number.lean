module

public import MathPhys.QFT.Fock.FiniteParticle
public import MathPhys.Analysis.Operators.DiagonalCore

/-!
# Number operator

The boson number operator acts as multiplication by `n` in the
`n`-particle sector. Its maximal domain is the weighted square-summability
condition `∑ n² ‖ψₙ‖² < ∞`. It is self-adjoint, and the finite-particle
restriction has the same graph closure.
-/

@[expose] public section

noncomputable section

open scoped Topology

namespace Fock

/-- The number operator on its maximal square-summable domain. -/
def number : Space →ₗ.[ℂ] Space := lp.diagonal Sector (fun n => (n : ℝ))

@[simp] theorem number_apply (u : number.domain) (n : ℕ) :
    number u n = (n : ℂ) • (u : Space) n := rfl

/-- Exact characterization of the operator domain of the number operator. -/
theorem number_domain_iff (u : Space) :
    u ∈ number.domain ↔ Summable (fun n : ℕ => (n : ℝ) ^ 2 * ‖u n‖ ^ 2) :=
  lp.diagonal_domain_iff Sector (fun n => (n : ℝ)) u

theorem number_isSelfAdjoint : IsSelfAdjoint number :=
  lp.diagonal_isSelfAdjoint Sector (fun n => (n : ℝ))

theorem number_isClosed : number.IsClosed :=
  lp.diagonal_isClosed Sector (fun n => (n : ℝ))

theorem number_dense : Dense (number.domain : Set Space) :=
  lp.diagonal_dense Sector (fun n => (n : ℝ))

theorem finiteParticle_le_number_domain : finiteParticle ≤ number.domain :=
  lp.finiteSupport_le_diagonal_domain Sector (fun n => (n : ℝ))

/-- Finite-particle vectors determine the full graph of the number operator. -/
theorem number_graph_closure :
    closure ((number.domRestrict finiteParticle).graph : Set (Space × Space)) =
      (number.graph : Set (Space × Space)) :=
  lp.diagonal_graph_closure Sector (fun n => (n : ℝ))

theorem vacuum_mem_number_domain : vacuum ∈ number.domain :=
  lp.single_mem_diagonal_domain Sector (fun n => (n : ℝ)) 0 (1 : ℂ)

@[simp] theorem number_vacuum : number ⟨vacuum, vacuum_mem_number_domain⟩ = 0 := by
  have h := lp.diagonal_single Sector (fun n => (n : ℝ)) 0 (1 : ℂ)
  simp only [Nat.cast_zero, Complex.ofReal_zero] at h
  exact h.trans ((congrArg (lp.single 2 0)
    (zero_smul ℂ (show Sector 0 from (1 : ℂ)))).trans (lp.single_zero 2 0))

/-- The graph norm contribution of the number operator, written by sectors. -/
theorem number_norm_sq (u : number.domain) :
    ‖number u‖ ^ 2 = ∑' n : ℕ, (n : ℝ) ^ 2 * ‖(u : Space) n‖ ^ 2 :=
  lp.diagonal_norm_sq Sector (fun n => (n : ℝ)) u

end Fock
