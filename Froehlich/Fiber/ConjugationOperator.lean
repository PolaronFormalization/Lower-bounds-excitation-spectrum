module

public import Froehlich.Fiber.Conjugation
public import Froehlich.Fiber.Free
public import Froehlich.Fiber.CutoffHamiltonian
public import MathPhys.Analysis.Forms.Conjugation
public import MathPhys.Analysis.Spectral.Eigenvalues

/-!
# Real fiber Hamiltonians and resolvents

At each fixed total momentum the free, cutoff and singular Hamiltonians
preserve the actual Fock real structure. The symmetry holds for the whole
operator graph, hence for the exact domain and action. The canonical real
resolvent commutes with conjugation, and conjugating an eigenvector keeps
its real eigenvalue.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace NNReal

namespace Froehlich.Fiber

theorem freeHamiltonian_graph_conjugation (P : Fock.Momentum) (u v : Fock.Space) :
    (Fock.conjugation u, Fock.conjugation v) ∈ (freeHamiltonian P).graph ↔
      (u, v) ∈ (freeHamiltonian P).graph :=
  (freeEnergyForm P).toCoerciveForm.associatedOperator_graph_conjugation
    (conjugationEnergy P) Fock.conjugation Fock.conjugation_involution Fock.conjugation_inner
    (energyEmbedding_conjugation P) (freeForm_conjugation P) u v

theorem cutoffHamiltonian_graph_conjugation (α : ℝ≥0) (Λ : ℝ) (P : Fock.Momentum) (u v : Fock.Space) :
    (Fock.conjugation u, Fock.conjugation v) ∈ (cutoffHamiltonian α Λ P).graph ↔
      (u, v) ∈ (cutoffHamiltonian α Λ P).graph := by
  apply (cutoffForm α Λ P).associatedOperator_graph_conjugation
    (conjugationEnergy P) Fock.conjugation Fock.conjugation_involution Fock.conjugation_inner
    (energyEmbedding_conjugation P) ?_ u v
  intro x y
  rw [cutoffForm_apply, cutoffForm_apply, freeForm_conjugation, cutoffInteraction_conjugation, map_add]

/-- Conjugation preserves the full interacting graph, without changing total momentum. -/
theorem hamiltonian_graph_conjugation (α : ℝ≥0) (P : Fock.Momentum) (u v : Fock.Space) :
    (Fock.conjugation u, Fock.conjugation v) ∈ (hamiltonian α P).graph ↔
      (u, v) ∈ (hamiltonian α P).graph :=
  (form α P).associatedOperator_graph_conjugation
    (conjugationEnergy P) Fock.conjugation Fock.conjugation_involution Fock.conjugation_inner
    (energyEmbedding_conjugation P) (form_conjugation α P) u v

theorem hamiltonian_mem_domain_conjugation_iff (α : ℝ≥0) (P : Fock.Momentum) (u : Fock.Space) :
    Fock.conjugation u ∈ (hamiltonian α P).domain ↔ u ∈ (hamiltonian α P).domain := by
  have forward (x : Fock.Space) (hx : x ∈ (hamiltonian α P).domain) :
      Fock.conjugation x ∈ (hamiltonian α P).domain :=
    (hamiltonian α P).mem_domain_of_mem_graph
      ((hamiltonian_graph_conjugation α P x _).mpr ((hamiltonian α P).mem_graph ⟨x, hx⟩))
  constructor
  · intro h
    simpa only [Fock.conjugation_involution] using forward (Fock.conjugation u) h
  · exact forward u

/-- The actual conjugation on the full interacting operator domain. -/
def hamiltonianConjugation (α : ℝ≥0) (P : Fock.Momentum) :
    (hamiltonian α P).domain →ₗ⋆[ℂ] (hamiltonian α P).domain where
  toFun u := ⟨Fock.conjugation (u : Fock.Space),
    (hamiltonian_mem_domain_conjugation_iff α P u).mpr u.property⟩
  map_add' u v := Subtype.ext (Fock.conjugation.map_add (u : Fock.Space) (v : Fock.Space))
  map_smul' c u := Subtype.ext (Fock.conjugation.map_smulₛₗ c (u : Fock.Space))

@[simp] theorem hamiltonianConjugation_coe (α : ℝ≥0) (P : Fock.Momentum) (u : (hamiltonian α P).domain) :
    (hamiltonianConjugation α P u : Fock.Space) = Fock.conjugation (u : Fock.Space) := rfl

theorem hamiltonian_conjugation (α : ℝ≥0) (P : Fock.Momentum) (u : (hamiltonian α P).domain) :
    hamiltonian α P (hamiltonianConjugation α P u) = Fock.conjugation (hamiltonian α P u) :=
  (hamiltonian α P).mem_graph_snd_inj ((hamiltonian α P).mem_graph (hamiltonianConjugation α P u))
    ((hamiltonian_graph_conjugation α P u _).mpr ((hamiltonian α P).mem_graph u)) rfl

/-- The bounded resolvent at the canonical real shift preserves the real structure. -/
theorem resolvent_conjugation (α : ℝ≥0) (P : Fock.Momentum) (u : Fock.Space) :
    resolvent α P (Fock.conjugation u) = Fock.conjugation (resolvent α P u) := by
  let x := (isResolvent α P).input u
  let y := hamiltonianConjugation α P x
  have hx := (isResolvent α P).shift_input u
  change hamiltonian α P x - (-(Interaction.remainder α + 1 : ℝ) : ℂ) •
    (x : Fock.Space) = u at hx
  have hy : (hamiltonian α P).shift (-(Interaction.remainder α + 1 : ℝ) : ℂ) y =
      Fock.conjugation u := by
    change hamiltonian α P (hamiltonianConjugation α P x) -
      (-(Interaction.remainder α + 1 : ℝ) : ℂ) • Fock.conjugation (x : Fock.Space) = _
    rw [hamiltonian_conjugation]
    have h := congrArg Fock.conjugation hx
    simpa only [map_sub, map_smulₛₗ, map_neg, Complex.conj_ofReal] using h
  have h := (isResolvent α P).right_inv y
  rw [hy] at h
  exact h

/-- Conjugation transports each genuine operator-domain eigenvector at the same real eigenvalue. -/
theorem eigenvector_conjugation (α : ℝ≥0) (P : Fock.Momentum) (E : ℝ)
    (u : (hamiltonian α P).domain) (hu : hamiltonian α P u = (E : ℂ) • (u : Fock.Space)) :
    hamiltonian α P (hamiltonianConjugation α P u) =
      (E : ℂ) • (hamiltonianConjugation α P u : Fock.Space) := by
  rw [hamiltonian_conjugation, hu, map_smulₛₗ, Complex.conj_ofReal, hamiltonianConjugation_coe]

end Froehlich.Fiber
