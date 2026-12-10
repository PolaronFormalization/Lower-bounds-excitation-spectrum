module

public import MathPhys.QFT.Fock.KineticEnergy
public import MathPhys.Analysis.Operators.ScalarDiagonal
public import MathPhys.Analysis.Operators.Inverse

/-!
# Complete coordinates for the number form domain

Multiplication by `(n + 1)⁻¹ᐟ²` identifies Fock space isometrically with
the number form domain equipped with its graph norm. Its inverse is the
shifted square-root number action. This supplies a number-only instance
of the kinetic-energy interface and bounded normalized field maps.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace Fock

def numberWeight (n : ℕ) : ℝ := Real.sqrt ((n : ℝ) + 1)

theorem one_le_numberWeight (n : ℕ) : 1 ≤ numberWeight n := by
  apply Real.le_sqrt_of_sq_le
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

theorem numberWeight_pos (n : ℕ) : 0 < numberWeight n := zero_lt_one.trans_le (one_le_numberWeight n)

theorem numberWeight_sq (n : ℕ) : numberWeight n ^ 2 = (n : ℝ) + 1 :=
  Real.sq_sqrt (by positivity)

theorem inverse_numberWeight_bound (n : ℕ) : ‖(((numberWeight n)⁻¹ : ℝ) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (numberWeight_pos n).le)]
  exact inv_le_one_of_one_le₀ (one_le_numberWeight n)

/-- The reciprocal shifted-number weight on Fock space. -/
def numberEmbedding : Space →L[ℂ] Space :=
  lp.scalarMap (fun n => (((numberWeight n)⁻¹ : ℝ) : ℂ)) zero_le_one inverse_numberWeight_bound

@[simp] theorem numberEmbedding_apply (u : Space) (n : ℕ) :
    numberEmbedding u n = (((numberWeight n)⁻¹ : ℝ) : ℂ) • u n := rfl

theorem numberEmbedding_norm_le (u : Space) : ‖numberEmbedding u‖ ≤ ‖u‖ := by
  have h := numberEmbedding.le_of_opNorm_le
    (lp.scalarMap_norm_le _ zero_le_one inverse_numberWeight_bound) u
  simpa only [one_mul] using h

theorem numberEmbedding_injective : Function.Injective numberEmbedding := by
  apply lp.scalarMap_injective _ _ _
  intro n
  exact_mod_cast inv_ne_zero (numberWeight_pos n).ne'

theorem numberEmbedding_adjoint : numberEmbedding.adjoint = numberEmbedding := by
  apply Eq.symm
  apply (ContinuousLinearMap.eq_adjoint_iff numberEmbedding numberEmbedding).mpr
  intro u v
  exact lp.scalarMap_symmetric (fun n => (numberWeight n)⁻¹) zero_le_one
    inverse_numberWeight_bound u v

theorem numberEmbedding_dense : DenseRange numberEmbedding :=
  numberEmbedding.inverseOperator_dense numberEmbedding_injective numberEmbedding_adjoint

theorem numberEmbedding_weighted (u : Space) (n : ℕ) :
    (numberWeight n : ℂ) • numberEmbedding u n = u n := by
  rw [numberEmbedding_apply, smul_smul]
  simp [(numberWeight_pos n).ne']

theorem numberEmbedding_mem_shiftedRoot (u : Space) :
    numberEmbedding u ∈ (shiftedNumberPower (1 / 2)).domain := by
  rw [shiftedRoot_domain_iff]
  apply ((lp.memℓp_two_iff_sq _).mp u.property).congr
  intro n
  have h := congrArg (fun w : Sector n => ‖w‖ ^ 2) (numberEmbedding_weighted u n)
  rw [norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, numberWeight_sq] at h
  exact h.symm

/-- Every Fock coordinate vector defines an actual number-domain vector. -/
def numberInput : Space →ₗ[ℂ] NumberRoot :=
  numberEmbedding.toLinearMap.codRestrict _ (fun u => by
    change numberEmbedding u ∈ (numberPower (1 / 2)).domain
    rw [numberRoot_domain_eq]
    exact numberEmbedding_mem_shiftedRoot u)

@[simp] theorem numberInput_coe (u : Space) : (numberInput u : Space) = numberEmbedding u := rfl

theorem numberInput_shifted (u : Space) :
    shiftedNumberPower (1 / 2) (shiftedRootInput (numberInput u)) = u := by
  apply lp.ext
  funext n
  rw [shiftedRoot_apply]
  simpa only [shiftedRootInput_coe, numberInput_coe, Nat.cast_add, Nat.cast_one, numberWeight]
    using numberEmbedding_weighted u n

/-- The nonnegative number form in complete normalized coordinates. -/
def numberForm : MathPhys.Form Space := innerₛₗ ℂ - MathPhys.Form.pullbackInner numberEmbedding

theorem numberForm_diagonal (u : Space) :
    numberForm.diagonal u = ‖u‖ ^ 2 - ‖numberEmbedding u‖ ^ 2 := by
  change (⟪u, u⟫_ℂ - ⟪numberEmbedding u, numberEmbedding u⟫_ℂ).re = _
  rw [Complex.sub_re]
  have hu : ‖u‖ ^ 2 = (⟪u, u⟫_ℂ).re := norm_sq_eq_re_inner (𝕜 := ℂ) u
  have hj : ‖numberEmbedding u‖ ^ 2 = (⟪numberEmbedding u, numberEmbedding u⟫_ℂ).re :=
    norm_sq_eq_re_inner (𝕜 := ℂ) (numberEmbedding u)
  rw [← hu, ← hj]

def numberEnergyForm : MathPhys.EnergyForm Space Space where
  embedding := numberEmbedding
  embedding_injective := numberEmbedding_injective
  embedding_dense := numberEmbedding_dense
  form := numberForm
  hermitian u v := by
    change (⟪u, v⟫_ℂ - ⟪numberEmbedding u, numberEmbedding v⟫_ℂ) =
      star (⟪v, u⟫_ℂ - ⟪numberEmbedding v, numberEmbedding u⟫_ℂ)
    simp only [star_sub, Complex.star_def, inner_conj_symm]
  nonnegative u := by
    rw [numberForm_diagonal]
    exact sub_nonneg.mpr (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mpr
      (numberEmbedding_norm_le u))
  norm_sq u := by rw [numberForm_diagonal]; ring

/-- Number energy is the kinetic-energy interface with no momentum components. -/
def numberEnergy : KineticEnergy Space (Fin 0) where
  energy := numberEnergyForm
  numberInput := numberInput
  numberInput_coe := numberInput_coe
  momentum j := Fin.elim0 j
  energy_identity u := by
    change numberForm.diagonal u = _
    simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add]
    rw [numberForm_diagonal]
    have h := shiftedRoot_norm_sq_eq (numberInput u)
    rw [numberInput_shifted, numberInput_coe] at h
    linarith

@[simp] theorem numberEnergy_shifted (u : Space) : numberEnergy.shiftedRoot u = u :=
  numberInput_shifted u

end Fock
