module

public import StrongCoupling.Localization.Adjacent

/-!
# Number localization of the singular interaction

The ordinary field only couples neighboring particle sectors. We compute
the localized pairings by summing those matrix elements and pass the
result to the ultraviolet limit. No summability assumption on the bare
singular coefficient is needed.
-/

@[expose] public section

noncomputable section

open Froehlich.Fiber StrongCoupling.Hamiltonian Filter
open scoped Topology InnerProductSpace

namespace StrongCoupling.Localization

variable (P : Fock.Momentum) (f : Fock.OneParticleSpace) (u v : EnergySpace P)

/-- Both directions of the matrix element on the n to n + 1 edge. -/
def fieldEdge (n : ℕ) : ℂ :=
  ⟪energyEmbedding P u n, Fock.annihilationOnRoot f (numberInput P v) n⟫_ℂ +
    ⟪Fock.annihilationOnRoot f (numberInput P u) n, energyEmbedding P v n⟫_ℂ

theorem fieldEdge_hasSum :
    HasSum (fieldEdge P f u v) ((kineticEnergy P).fieldForm f u v) :=
  (lp.hasSum_inner (energyEmbedding P u) (Fock.annihilationOnRoot f (numberInput P v))).add
    (lp.hasSum_inner (Fock.annihilationOnRoot f (numberInput P u)) (energyEmbedding P v))

theorem fieldEdge_onEnergy (w : NumberWeight) (n : ℕ) :
    fieldEdge P f (w.onEnergy P u) (w.onEnergy P v) n =
      ((w n * w (n + 1) : ℝ) : ℂ) * fieldEdge P f u v n := by
  simp only [fieldEdge, Fock.annihilationOnRoot_apply, numberInput_coe, w.embedding_onEnergy,
    w.onFock_apply, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    Complex.ofReal_mul]
  ring

namespace NumberPartition

theorem fieldForm_hasSum (p : NumberPartition) :
    HasSum (fun n => (p.adjacent n : ℂ) * fieldEdge P f u v n)
      ((kineticEnergy P).fieldForm f (p.left.onEnergy P u) (p.left.onEnergy P v) +
       (kineticEnergy P).fieldForm f (p.right.onEnergy P u) (p.right.onEnergy P v)) := by
  convert (fieldEdge_hasSum P f (p.left.onEnergy P u) (p.left.onEnergy P v)).add
    (fieldEdge_hasSum P f (p.right.onEnergy P u) (p.right.onEnergy P v)) using 1
  funext n
  simp only [fieldEdge_onEnergy, adjacent, Complex.ofReal_add, add_mul]

variable (p q : NumberPartition) {ε : ℝ}
  (h : ∀ n, 1 - p.adjacent n = ε * q.adjacent n)

include h

theorem fieldForm_split :
    (kineticEnergy P).fieldForm f u v -
      ((kineticEnergy P).fieldForm f (p.left.onEnergy P u) (p.left.onEnergy P v) +
       (kineticEnergy P).fieldForm f (p.right.onEnergy P u) (p.right.onEnergy P v)) =
    (ε : ℂ) *
      ((kineticEnergy P).fieldForm f (q.left.onEnergy P u) (q.left.onEnergy P v) +
       (kineticEnergy P).fieldForm f (q.right.onEnergy P u) (q.right.onEnergy P v)) := by
  have hs := (fieldEdge_hasSum P f u v).sub (p.fieldForm_hasSum P f u v)
  apply hs.unique
  convert (q.fieldForm_hasSum P f u v).mul_left (ε : ℂ) using 1
  funext n
  change fieldEdge P f u v n - _ = _
  rw [← mul_assoc, ← Complex.ofReal_mul, ← h, Complex.ofReal_sub, Complex.ofReal_one, sub_mul,
    one_mul]

open Froehlich.Signed.Fiber

/-- Exact sesquilinear identity, with the same partition for every cutoff. -/
theorem interaction_split (g : ℝ) :
    interaction g P u v -
      (interaction g P (p.left.onEnergy P u) (p.left.onEnergy P v) +
       interaction g P (p.right.onEnergy P u) (p.right.onEnergy P v)) =
    (ε : ℂ) *
      (interaction g P (q.left.onEnergy P u) (q.left.onEnergy P v) +
       interaction g P (q.right.onEnergy P u) (q.right.onEnergy P v)) := by
  have hlim (w : NumberWeight) :=
    cutoffInteraction_tendsto g P (w.onEnergy P u) (w.onEnergy P v)
  have hp := (cutoffInteraction_tendsto g P u v).sub ((hlim p.left).add (hlim p.right))
  have hq := ((hlim q.left).add (hlim q.right)).const_mul (ε : ℂ)
  exact tendsto_nhds_unique (hp.congr' (Eventually.of_forall fun Λ =>
    fieldForm_split P (Froehlich.Signed.cutoffL2 g Λ) u v p q h)) hq

theorem fieldEnergy_split (α : ℝ) :
    fieldEnergy α P u -
      (fieldEnergy α P (p.left.onEnergy P u) + fieldEnergy α P (p.right.onEnergy P u)) =
    ε * (fieldEnergy α P (q.left.onEnergy P u) + fieldEnergy α P (q.right.onEnergy P u)) := by
  have he := congrArg Complex.re (interaction_split P u u p q h fourierConstant)
  simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero] at he
  unfold fieldEnergy MathPhys.Form.diagonal
  rw [← mul_add, ← mul_sub, he, ← mul_add, mul_left_comm]

end NumberPartition

end StrongCoupling.Localization
