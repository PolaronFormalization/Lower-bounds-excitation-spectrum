module

public import StrongCoupling.Fock.FiniteMode.Graph

/-!
# The mixed finite-mode form and polarization
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys
open scoped InnerProductSpace

namespace Fock

variable {K : Type*} {M : ℕ}

/-- The finite-mode form, using only the continuous number
and ordinary field maps on the complete number graph. -/
def finiteModeQuadraticPairing (b : HilbertBasis (Fin M ⊕ K) ℂ OneParticleSpace)
    (κ : Fin M → ℝ) : Form Space :=
  ((innerₛₗ ℂ).comp numberRootMap.toLinearMap).compl₂ numberRootMap.toLinearMap -
    (1 / 4 : ℂ) • ∑ i : Fin M, (κ i : ℂ) •
      (((innerₛₗ ℂ).comp (numberEnergy.fieldMap (b (Sum.inl i))).toLinearMap).compl₂
        (numberEnergy.fieldMap (b (Sum.inl i))).toLinearMap)

theorem finiteModeQuadraticPairing_apply (b : HilbertBasis (Fin M ⊕ K) ℂ OneParticleSpace)
    (κ : Fin M → ℝ) (u v : Space) :
    finiteModeQuadraticPairing b κ u v =
      inner ℂ (numberRootMap u) (numberRootMap v) - (1 / 4 : ℂ) *
        ∑ i : Fin M, (κ i : ℂ) *
          inner ℂ (numberEnergy.fieldMap (b (Sum.inl i)) u) (numberEnergy.fieldMap (b (Sum.inl i)) v) := by
  simp [finiteModeQuadraticPairing, Finset.sum_apply, inner_add_left, mul_add]

/-- The mixed pairing has the prescribed quadratic energy on its diagonal. -/
theorem finiteModeQuadraticPairing_self (b : HilbertBasis (Fin M ⊕ K) ℂ OneParticleSpace)
    (κ : Fin M → ℝ) (u : Space) :
    finiteModeQuadraticPairing b κ u u = (finiteModeQuadraticEnergy b κ u : ℂ) := by
  rw [finiteModeQuadraticPairing_apply]
  simp only [inner_self_eq_norm_sq_to_K]
  unfold finiteModeQuadraticEnergy
  push_cast
  rfl

/-- The exact Hermitian pairing. -/
theorem finiteModeQuadraticPairing_hermitian (b : HilbertBasis (Fin M ⊕ K) ℂ OneParticleSpace)
    (κ : Fin M → ℝ) (u v : Space) :
    finiteModeQuadraticPairing b κ u v = star (finiteModeQuadraticPairing b κ v u) := by
  have hc : (starRingEnd ℂ) (1 / 4 : ℂ) = (1 / 4 : ℂ) := by
    rw [show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by norm_num]
    exact Complex.conj_ofReal _
  simp only [finiteModeQuadraticPairing_apply, ← starRingEnd_apply, map_sub, map_mul,
    map_sum, Complex.conj_ofReal, inner_conj_symm, hc]

/-- The four-point polarization, with the convention linear in the second slot. -/
theorem finiteModeQuadraticPairing_polarization (b : HilbertBasis (Fin M ⊕ K) ℂ OneParticleSpace)
    (κ : Fin M → ℝ) (u v : Space) :
    finiteModeQuadraticPairing b κ u v =
      (finiteModeQuadraticPairing b κ (u + v) (u + v) -
        finiteModeQuadraticPairing b κ (u - v) (u - v) +
        Complex.I * finiteModeQuadraticPairing b κ (u - Complex.I • v) (u - Complex.I • v) -
        Complex.I * finiteModeQuadraticPairing b κ (u + Complex.I • v) (u + Complex.I • v)) / 4 := by
  simp only [map_add, map_sub, map_smulₛₗ, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply, Complex.conj_I]
  ring_nf
  simp only [Complex.I_sq]; ring

end Fock

end
