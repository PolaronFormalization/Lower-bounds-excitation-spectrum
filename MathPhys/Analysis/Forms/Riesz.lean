module

public import MathPhys.Analysis.Forms.Polarization
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Bounded representation of Hermitian forms

The product norm bound makes an algebraic form continuous in both slots.
The Riesz representation theorem then yields a unique bounded self-adjoint
operator with `q(u,v) = ⟪u, A v⟫`, with the same norm bound as the diagonal.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace MathPhys.Form

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- A bounded algebraic form as a continuous sesquilinear map. -/
def toBounded (b : Form E) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ u v, ‖b u v‖ ≤ C * ‖u‖ * ‖v‖) : E →L⋆[ℂ] E →L[ℂ] ℂ := by
  let L : E →ₗ⋆[ℂ] E →L[ℂ] ℂ :=
    { toFun u := (b u).mkContinuous (C * ‖u‖) (hb u)
      map_add' u v := by
        ext z
        change b (u+v) z = b u z + b v z
        simp only [map_add, LinearMap.add_apply]
      map_smul' c u := by
        ext z
        change b (c • u) z = (starRingEnd ℂ c) • b u z
        simp only [map_smulₛₗ, LinearMap.smul_apply] }
  apply L.mkContinuous C
  intro u
  exact (L u).opNorm_le_bound (mul_nonneg hC (norm_nonneg u)) (hb u)

theorem toBounded_apply (b : Form E) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ u v, ‖b u v‖ ≤ C * ‖u‖ * ‖v‖) (u v : E) :
    toBounded b hC hb u v = b u v := rfl

variable [CompleteSpace E]

/-- A bounded Hermitian form is represented uniquely by a bounded self-adjoint operator. -/
theorem existsUnique_representation (b : Form E)
    (hs : b.IsHermitian) {C : ℝ} (hC : 0 ≤ C)
    (hd : ∀ u, ‖b u u‖ ≤ C * ‖u‖ ^ 2) :
    ∃! B : E →L[ℂ] E, (∀ u v, b u v = ⟪u, B v⟫_ℂ) ∧ B.adjoint = B ∧ ‖B‖ ≤ C := by
  have hb := norm_le_of_diagonal_bound b hs hC hd
  let bc := toBounded b hC hb
  let B := InnerProductSpace.continuousLinearMapOfBilin bc
  have hleft (u v : E) : ⟪B u, v⟫_ℂ = b u v :=
    InnerProductSpace.continuousLinearMapOfBilin_apply bc u v
  have hrep (u v : E) : b u v = ⟪u, B v⟫_ℂ := by
    rw [hs u v, ← hleft v u]
    simp only [Complex.star_def, inner_conj_symm]
  have hself : B.adjoint = B := by
    apply Eq.symm
    apply (ContinuousLinearMap.eq_adjoint_iff B B).mpr
    intro u v
    exact (hleft u v).trans (hrep u v)
  have hnorm : ‖B‖ ≤ C := by
    apply B.opNorm_le_bound hC
    intro v
    have hp := hb (B v) v
    rw [hrep, inner_self_eq_norm_sq_to_K] at hp
    change ‖((‖B v‖ : ℂ) ^ 2)‖ ≤ C * ‖B v‖ * ‖v‖ at hp
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_norm] at hp
    by_cases hz : B v = 0
    · simp only [hz, norm_zero]
      exact mul_nonneg hC (norm_nonneg v)
    · have hn : 0 < ‖B v‖ := norm_pos_iff.mpr hz
      nlinarith
  refine ⟨B, ⟨hrep, hself, hnorm⟩, ?_⟩
  intro B' hB'
  ext v
  exact ext_inner_left ℂ (fun u => (hB'.1 u v).symm.trans (hrep u v))

end MathPhys.Form
