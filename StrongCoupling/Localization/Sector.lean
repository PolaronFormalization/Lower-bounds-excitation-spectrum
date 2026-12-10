module

public import StrongCoupling.Localization.RelativeBound
public import MathPhys.Analysis.Operators.ScalarDiagonal

/-!
# Bounded real particle-number weights

A sequence bounded by one acts on the energy coordinates and on the
physical domain by the same scalar in each sector. Since all three kinetic
actions and the number action preserve particle number, a partition of
unity splits the free part exactly.
-/

@[expose] public section

noncomputable section

open Froehlich.Fiber StrongCoupling.Hamiltonian

namespace StrongCoupling.Localization

/-- A real contraction on the particle-number axis. -/
structure NumberWeight where
  val : ℕ → ℝ
  bound : ∀ n, |val n| ≤ 1

instance : CoeFun NumberWeight (fun _ => ℕ → ℝ) := ⟨NumberWeight.val⟩

/-- A pair of real weights whose squares sum to one in every sector. -/
structure NumberPartition where
  left : NumberWeight
  right : NumberWeight
  identity : ∀ n, left n ^ 2 + right n ^ 2 = 1

/-- The energy coordinates of a vector in the ambient-norm domain. -/
def coordinates (P : Fock.Momentum) : EnergySpace P ≃ₗ[ℂ] energyDomain P :=
  LinearEquiv.ofInjective (energyEmbedding P).toLinearMap (energyEmbedding_injective P)

theorem coordinates_apply (P : Fock.Momentum) (u : EnergySpace P) :
    (coordinates P u).val = energyEmbedding P u := rfl

theorem coordinates_norm (P : Fock.Momentum) (u : EnergySpace P) :
    ‖coordinates P u‖ = ‖energyEmbedding P u‖ := rfl

theorem coordinates_diagonal (α : ℝ) (P : Fock.Momentum) (u : EnergySpace P) :
    (momentumDomainForm α P).diagonal (coordinates P u) =
      (momentumForm α P).diagonal u := by
  change (momentumForm α P).diagonal ((coordinates P).symm (coordinates P u)) = _
  rw [LinearEquiv.symm_apply_apply]

namespace NumberWeight

variable (w : NumberWeight)

/-- The corresponding diagonal Fock contraction. -/
def onFock : Fock.Space →L[ℂ] Fock.Space :=
  lp.scalarMap (fun n => (w n : ℂ)) zero_le_one
    (fun n => by simpa only [Complex.norm_real, Real.norm_eq_abs] using w.bound n)

theorem onFock_apply (u : Fock.Space) (n : ℕ) : w.onFock u n = (w n : ℂ) • u n := rfl

/-- The same multiplier acting on the complete energy space. -/
def onEnergy (P : Fock.Momentum) : EnergySpace P →ₗ[ℂ] EnergySpace P :=
  (energyCoordinates P).symm.toLinearMap.comp
    (w.onFock.toLinearMap.comp (energyCoordinates P).toLinearMap)

theorem onEnergy_apply (P : Fock.Momentum) (u : EnergySpace P) (n : ℕ) :
    energyCoordinates P (w.onEnergy P u) n = (w n : ℂ) • energyCoordinates P u n := rfl

theorem embedding_onEnergy (P : Fock.Momentum) (u : EnergySpace P) :
    energyEmbedding P (w.onEnergy P u) = w.onFock (energyEmbedding P u) := by
  apply lp.ext
  funext n
  rw [energyEmbedding_apply, onEnergy_apply, map_smul, onFock_apply, energyEmbedding_apply]

theorem kinetic_onEnergy (P : Fock.Momentum) (u : EnergySpace P) (j : Fin 3) :
    kinetic P j (w.onEnergy P u) = w.onFock (kinetic P j u) := by
  apply lp.ext
  funext n
  change kineticSector P j n ((w n : ℂ) • energyCoordinates P u n) =
    (w n : ℂ) • kineticSector P j n (energyCoordinates P u n)
  exact map_smul _ _ _

theorem number_onEnergy (P : Fock.Momentum) (u : EnergySpace P) :
    numberAction P (w.onEnergy P u) = w.onFock (numberAction P u) := by
  apply lp.ext
  funext n
  rw [numberAction_apply, embedding_onEnergy, onFock_apply, onFock_apply,
    numberAction_apply, smul_comm]

/-- The multiplier on the actual form domain with its ambient norm. -/
def onDomain (P : Fock.Momentum) : energyDomain P →ₗ[ℂ] energyDomain P :=
  (coordinates P).toLinearMap.comp ((w.onEnergy P).comp (coordinates P).symm.toLinearMap)

theorem onDomain_coordinates (P : Fock.Momentum) (u : EnergySpace P) :
    w.onDomain P (coordinates P u) = coordinates P (w.onEnergy P u) := by
  change coordinates P (w.onEnergy P ((coordinates P).symm (coordinates P u))) = _
  rw [LinearEquiv.symm_apply_apply]

theorem onDomain_apply (P : Fock.Momentum) (u : energyDomain P) (n : ℕ) :
    (w.onDomain P u).val n = (w n : ℂ) • u.val n := by
  obtain ⟨v,rfl⟩ := (coordinates P).surjective u
  rw [onDomain_coordinates, coordinates_apply, coordinates_apply, embedding_onEnergy, onFock_apply]

end NumberWeight

namespace NumberPartition

variable (p : NumberPartition)

theorem norm_sq (u : Fock.Space) :
    ‖p.left.onFock u‖ ^ 2 + ‖p.right.onFock u‖ ^ 2 = ‖u‖ ^ 2 := by
  have hs (w : NumberWeight) : Summable (fun n => ‖w.onFock u n‖ ^ 2) :=
    (lp.memℓp_two_iff_sq _).mp (w.onFock u).property
  rw [Fock.norm_sq_eq_tsum, Fock.norm_sq_eq_tsum, Fock.norm_sq_eq_tsum,
    ← (hs p.left).tsum_add (hs p.right)]
  apply tsum_congr
  intro n
  simp only [NumberWeight.onFock_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    mul_pow, sq_abs, ← add_mul, p.identity, one_mul]

theorem embedding_norm_sq (P : Fock.Momentum) (u : EnergySpace P) :
    ‖energyEmbedding P (p.left.onEnergy P u)‖ ^ 2 +
      ‖energyEmbedding P (p.right.onEnergy P u)‖ ^ 2 = ‖energyEmbedding P u‖ ^ 2 := by
  rw [NumberWeight.embedding_onEnergy, NumberWeight.embedding_onEnergy, p.norm_sq]

theorem domain_norm_sq (P : Fock.Momentum) (u : energyDomain P) :
    ‖p.left.onDomain P u‖ ^ 2 + ‖p.right.onDomain P u‖ ^ 2 = ‖u‖ ^ 2 := by
  obtain ⟨v,rfl⟩ := (coordinates P).surjective u
  rw [NumberWeight.onDomain_coordinates, NumberWeight.onDomain_coordinates]
  exact p.embedding_norm_sq P v

theorem number_norm_sq (P : Fock.Momentum) (u : EnergySpace P) :
    ‖numberAction P (p.left.onEnergy P u)‖ ^ 2 +
      ‖numberAction P (p.right.onEnergy P u)‖ ^ 2 = ‖numberAction P u‖ ^ 2 := by
  rw [NumberWeight.number_onEnergy, NumberWeight.number_onEnergy, p.norm_sq]

theorem freeEnergy_split (α : ℝ) (P : Fock.Momentum) (u : EnergySpace P) :
    freeEnergy α P (p.left.onEnergy P u) + freeEnergy α P (p.right.onEnergy P u) =
      freeEnergy α P u := by
  unfold freeEnergy
  rw [add_add_add_comm, ← mul_add, p.number_norm_sq, ← Finset.sum_add_distrib]
  simp only [NumberWeight.kinetic_onEnergy, p.norm_sq]

end NumberPartition
end StrongCoupling.Localization
