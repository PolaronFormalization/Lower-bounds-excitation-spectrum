module

public import StrongCoupling.Bogoliubov.FiniteDiagonal

/-!
# Convergence of the mixed forms and eigenvectors of the truncations

The diagonal remainder bound polarizes on the fixed number graph. Testing
against the entire graph gives the eigenvector equation needed in the limit.
-/

@[expose] public section

noncomputable section

open MathPhys Fock StrongCoupling.Pekar
open scoped InnerProductSpace
namespace StrongCoupling.Bogoliubov

theorem quadraticCoerciveForm_self (u : Space) :
    quadraticCoerciveForm.form u u = (quadraticEnergy u : ℂ) :=
  numberQuadraticPairing_self _ _ quadraticFieldWeight_nonneg quadraticFieldWeight_summable u

theorem truncatedQuadraticCoerciveForm_pairing (M : ℕ) :
    (truncatedQuadraticCoerciveForm M).form =
      finiteModeQuadraticPairing (finiteModeBasis M) (finiteModeCoupling M) := by
  apply Form.eq_of_diagonal _ _ (truncatedQuadraticCoerciveForm M).hermitian
    (finiteModeQuadraticPairing_hermitian _ _)
  intro u
  rw [Form.diagonal, Form.diagonal, truncatedQuadraticCoerciveForm_diagonal,
    finiteModeQuadraticPairing_self, finiteModeQuadraticEnergy_eq, Complex.ofReal_re]

theorem quadratic_pairing_tail (M : ℕ) (u v : Space) :
    ‖quadraticCoerciveForm.form u v - (truncatedQuadraticCoerciveForm M).form u v‖ ≤
      quadraticTail M * ‖u‖ * ‖v‖ := by
  refine Form.norm_le_of_diagonal_bound _
    (quadraticCoerciveForm.hermitian.sub (truncatedQuadraticCoerciveForm M).hermitian)
    (quadraticTail_nonneg M) ?_ u v
  intro w
  change ‖quadraticCoerciveForm.form w w - (truncatedQuadraticCoerciveForm M).form w w‖ ≤ _
  rw [truncatedQuadraticCoerciveForm_pairing, finiteModeQuadraticPairing_self,
    finiteModeQuadraticEnergy_eq, quadraticCoerciveForm_self, norm_sub_rev,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (quadraticEnergy_tail M w).1, numberCoordinates_norm_sq, add_comm]
  exact (quadraticEnergy_tail M w).2

theorem finite_eigenvector (M : ℕ) (p : FiniteOccupation M) :
    let e := occupationFockVector (finiteModeBasis M)
      ((finiteModeOccupationEquiv M (Fin 3 ⊕ ℕ)).symm p)
    ∃ w : Space, numberEmbedding w = finiteSqueezing M e ∧
      ∀ v, (truncatedQuadraticCoerciveForm M).form w v =
        (finiteModeDiagonalWeight (finiteModeCoupling M) p : ℂ) *
          inner ℂ (finiteSqueezing M e) (numberEmbedding v) := by
  intro e
  let D := finiteModeDilationGraphMap (finiteModeBasis M) (finiteModeCoupling M)
    (finiteModeCoupling_lt_one M)
  have hD (u : Space) : numberEmbedding (D u) = finiteSqueezing M (numberEmbedding u) :=
    finiteModeDilationGraph_embedding _ _ _ _
  let x := occupationNumberGraphVector (finiteModeBasis M)
    ((finiteModeOccupationEquiv M (Fin 3 ⊕ ℕ)).symm p)
  refine ⟨D x, (hD x).trans (congrArg (finiteSqueezing M)
    (numberEmbedding_occupationNumberGraphVector _ _)), ?_⟩
  intro v
  let y := numberRootCoordinates (finiteModePhysicalInverseNumberInput (finiteModeBasis M)
    (finiteModeCoupling M) (finiteModeCoupling_lt_one M) (numberInput v))
  have hy : numberEmbedding y = (finiteSqueezing M).symm (numberEmbedding v) :=
    numberEmbedding_coordinates _
  have hv : D y = v := by
    apply quadraticCoerciveForm.embedding_injective
    change numberEmbedding (D y) = numberEmbedding v
    rw [hD, hy, LinearIsometryEquiv.apply_symm_apply]
  rw [← hv, truncatedQuadraticCoerciveForm_pairing, hD,
    LinearIsometryEquiv.inner_map_map]
  exact (finiteModeDilation_pairing _ _ (finiteModeCoupling_lt_one M) x y).trans
    (finiteModeDiagonalPairing_occupation_row _ _ p.1 p.2 y)

end StrongCoupling.Bogoliubov

end
