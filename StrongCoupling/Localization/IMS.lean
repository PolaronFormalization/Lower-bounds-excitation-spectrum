module

public import StrongCoupling.Localization.Interaction

/-!
# A number-localization IMS estimate for the scaled fiber

If the sum of squared adjacent differences of the two weights is bounded
by 2ε, the energy defect is at most ε times the total energy shifted by
twice the uniform relative-bound constant. The proof works on the full
physical form domain, without a prior cutoff in particle number.
-/

@[expose] public section

noncomputable section

open Froehlich.Fiber StrongCoupling.Hamiltonian

namespace StrongCoupling.Localization.NumberPartition

theorem fieldEnergy_bound_sum (p : NumberPartition) {α : ℝ} (hα : 1 ≤ α)
    (P : Fock.Momentum) (u : EnergySpace P) :
    |fieldEnergy α P (p.left.onEnergy P u) + fieldEnergy α P (p.right.onEnergy P u)| ≤
      freeEnergy α P u / 2 + relativeConstant * ‖energyEmbedding P u‖ ^ 2 := by
  apply (abs_add_le _ _).trans
  apply (add_le_add (fieldEnergy_bound hα P _) (fieldEnergy_bound hα P _)).trans
  rw [add_add_add_comm, ← add_div, ← mul_add, p.embedding_norm_sq, p.freeEnergy_split]

/-- The energy estimate on the complete free-energy space. -/
theorem ims_energy (p : NumberPartition) {ε : ℝ} (hε : 0 < ε)
    (hinc : ∀ n, |p.left (n + 1) - p.left n| ^ 2 +
      |p.right (n + 1) - p.right n| ^ 2 ≤ 2 * ε)
    {α : ℝ} (hα : 1 ≤ α) (P : Fock.Momentum) (u : EnergySpace P) :
    |(momentumForm α P).diagonal (p.left.onEnergy P u) +
      (momentumForm α P).diagonal (p.right.onEnergy P u) -
      (momentumForm α P).diagonal u| ≤
    ε * (freeEnergy α P u / 2 + relativeConstant * ‖energyEmbedding P u‖ ^ 2) := by
  obtain ⟨q,hq⟩ := p.exists_defect_partition hε hinc
  have hid :
      (momentumForm α P).diagonal (p.left.onEnergy P u) +
        (momentumForm α P).diagonal (p.right.onEnergy P u) -
        (momentumForm α P).diagonal u =
      ε * (fieldEnergy α P (q.left.onEnergy P u) + fieldEnergy α P (q.right.onEnergy P u)) := by
    simp only [momentumForm_eq]
    rw [← p.fieldEnergy_split P u q hq α, ← p.freeEnergy_split α P u]
    ring
  rw [hid, abs_mul, abs_of_pos hε]
  exact mul_le_mul_of_nonneg_left (q.fieldEnergy_bound_sum hα P u) hε.le

/-- Uniform IMS bound with the physical norm and the actual fiber form. -/
theorem ims (p : NumberPartition) {ε : ℝ} (hε : 0 < ε)
    (hinc : ∀ n, |p.left (n + 1) - p.left n| ^ 2 +
      |p.right (n + 1) - p.right n| ^ 2 ≤ 2 * ε)
    {α : ℝ} (hα : 1 ≤ α) (P : Fock.Momentum) (u : energyDomain P) :
    |(momentumDomainForm α P).diagonal (p.left.onDomain P u) +
      (momentumDomainForm α P).diagonal (p.right.onDomain P u) -
      (momentumDomainForm α P).diagonal u| ≤
    ε * ((momentumDomainForm α P).diagonal u + 2 * relativeConstant * ‖u‖ ^ 2) := by
  obtain ⟨v,rfl⟩ := (coordinates P).surjective u
  rw [NumberWeight.onDomain_coordinates, NumberWeight.onDomain_coordinates,
    coordinates_diagonal, coordinates_diagonal, coordinates_diagonal, coordinates_norm]
  exact (p.ims_energy hε hinc hα P v).trans
    (mul_le_mul_of_nonneg_left (by linarith only [freeEnergy_le hα P v]) hε.le)

end StrongCoupling.Localization.NumberPartition
