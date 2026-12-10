module

public import StrongCoupling.Fock.FiniteMode.MatrixElements

/-!
# Diagonal expansion with the residual number energy
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys
open scoped InnerProductSpace ENNReal
namespace Fock
variable {K : Type*} {M : ℕ}

/-- diagonal coefficient from finite-mode squeezing. -/
def finiteModeDiagonalWeight (κ : Fin M → ℝ) (p : (Fin M → ℕ) × (K →₀ ℕ)) : ℝ :=
  (1/2 : ℝ) * (∑ i : Fin M, (Real.sqrt (1 - κ i) - 1)) +
    (∑ i : Fin M, Real.sqrt (1 - κ i) * p.1 i) + ((p.2.sum (fun _ n => n) : ℕ) : ℝ)

/-- This identity is the exact algebraic reason the diagonal form needs only
finitely many existing operator graph bounds. -/
theorem finiteModeDiagonalWeight_eq_number (κ : Fin M → ℝ)
    (p : (Fin M → ℕ) × (K →₀ ℕ)) :
    finiteModeDiagonalWeight κ p =
      (StrongCoupling.Oscillator.finiteModeNumber (fun q : K →₀ ℕ => q.sum (fun _ n => n)) p : ℝ) +
      (∑ i : Fin M, (Real.sqrt (1 - κ i) - 1) * p.1 i) +
      (1/2 : ℝ) * ∑ i : Fin M, (Real.sqrt (1 - κ i) - 1) := by
  unfold finiteModeDiagonalWeight StrongCoupling.Oscillator.finiteModeNumber
  push_cast
  simp_rw [sub_mul, one_mul]
  simp_rw [Finset.sum_sub_distrib]
  ring

/-- The diagonal energy on the full number graph. Its
coefficient series is established from the exact number pairings. -/
def finiteModeDiagonalEnergy (b : HilbertBasis (Fin M ⊕ K) ℂ OneParticleSpace)
    (κ : Fin M → ℝ) (u : Space) : ℝ :=
  ‖numberRootMap u‖ ^ 2 +
    (∑ i : Fin M, (Real.sqrt (1 - κ i) - 1) * ‖numberEnergy.annihilationMap (b (Sum.inl i)) u‖ ^ 2) +
    ((1/2 : ℝ) * ∑ i : Fin M, (Real.sqrt (1 - κ i) - 1)) *
      ‖numberEmbedding u‖ ^ 2

/-- Exactly the diagonal graph continuity required for the finite-core extension. -/
theorem finiteModeDiagonalEnergy_continuous (b : HilbertBasis (Fin M ⊕ K) ℂ OneParticleSpace)
    (κ : Fin M → ℝ) : Continuous (finiteModeDiagonalEnergy b κ) := by
  unfold finiteModeDiagonalEnergy
  fun_prop

/-- The diagonal form is exactly the weighted coefficient series,
throughout the complete number domain. -/
theorem finiteModeDiagonalEnergy_hasSum (b : HilbertBasis (Fin M ⊕ K) ℂ OneParticleSpace)
    (κ : Fin M → ℝ) (u : Space) :
    HasSum (fun p : (Fin M → ℕ) × (K →₀ ℕ) => finiteModeDiagonalWeight κ p *
      ‖finiteModeCoordinateUnitary b (numberEmbedding u) p‖ ^ 2)
      (finiteModeDiagonalEnergy b κ u) := by
  have hA (i : Fin M) : HasSum (fun p : (Fin M → ℕ) × (K →₀ ℕ) => (p.1 i : ℝ) *
      ‖finiteModeCoordinateUnitary b (numberEmbedding u) p‖ ^ 2)
      (‖numberEnergy.annihilationMap (b (Sum.inl i)) u‖ ^ 2) := by
    have h := ((finiteModeOccupationEquiv M K).symm.hasSum_iff).mpr
      (occupation_annihilation_number_hasSum b (Sum.inl i) (numberInput u))
    convert h using 1
    · funext p
      rcases p with ⟨m,q⟩
      simp only [Function.comp_def, finiteModeOccupationEquiv_symm_inl,
        finiteModeCoordinateUnitary_apply]
      rfl
    · rfl
  have h0 : HasSum (fun p : (Fin M → ℕ) × (K →₀ ℕ) =>
      ‖finiteModeCoordinateUnitary b (numberEmbedding u) p‖ ^ 2)
      (‖numberEmbedding u‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map] using
      lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
        (finiteModeCoordinateUnitary b (numberEmbedding u))
  have hN := finiteModeCoordinateUnitary_number_hasSum b (numberInput u)
  change HasSum (fun p : (Fin M → ℕ) × (K →₀ ℕ) =>
    (StrongCoupling.Oscillator.finiteModeNumber (fun q : K →₀ ℕ => q.sum (fun _ n => n)) p : ℝ) *
      ‖finiteModeCoordinateUnitary b (numberEmbedding u) p‖ ^ 2)
    (‖numberRootMap u‖ ^ 2) at hN
  have hF := hasSum_sum (s := Finset.univ)
    (fun i _ => (hA i).mul_left (Real.sqrt (1 - κ i) - 1))
  have h := (hN.add hF).add (h0.mul_left ((1/2 : ℝ) * ∑ i : Fin M, (Real.sqrt (1 - κ i) - 1)))
  change HasSum _ (finiteModeDiagonalEnergy b κ u) at h
  convert h using 1
  funext p
  rw [finiteModeDiagonalWeight_eq_number]
  change (_ + _ + _) * _ = _ + (∑ i : Fin M, (Real.sqrt (1 - κ i) - 1) *
    ((p.1 i : ℝ) * ‖finiteModeCoordinateUnitary b (numberEmbedding u) p‖ ^ 2)) + _
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul]
  ring

/-- The sesquilinear diagonal form, using the very same graph maps
as the diagonal energy and needed for the finite-core comparison. -/
def finiteModeDiagonalPairing (b : HilbertBasis (Fin M ⊕ K) ℂ OneParticleSpace)
    (κ : Fin M → ℝ) : Form Space :=
  ((innerₛₗ ℂ).comp numberRootMap.toLinearMap).compl₂ numberRootMap.toLinearMap +
    (∑ i : Fin M, (((Real.sqrt (1 - κ i) - 1 : ℝ) : ℂ)) •
      (((innerₛₗ ℂ).comp (numberEnergy.annihilationMap (b (Sum.inl i))).toLinearMap).compl₂
        (numberEnergy.annihilationMap (b (Sum.inl i))).toLinearMap)) +
    ((((1/2 : ℝ) * ∑ i : Fin M, (Real.sqrt (1 - κ i) - 1) : ℝ) : ℂ)) •
      (((innerₛₗ ℂ).comp numberEmbedding.toLinearMap).compl₂ numberEmbedding.toLinearMap)

theorem finiteModeDiagonalPairing_apply (b : HilbertBasis (Fin M ⊕ K) ℂ OneParticleSpace)
    (κ : Fin M → ℝ) (u v : Space) :
    finiteModeDiagonalPairing b κ u v = inner ℂ (numberRootMap u) (numberRootMap v) +
      (∑ i : Fin M, (((Real.sqrt (1 - κ i) - 1 : ℝ) : ℂ)) *
        inner ℂ (numberEnergy.annihilationMap (b (Sum.inl i)) u) (numberEnergy.annihilationMap (b (Sum.inl i)) v)) +
      ((((1/2 : ℝ) * ∑ i : Fin M, (Real.sqrt (1 - κ i) - 1) : ℝ) : ℂ)) *
        inner ℂ (numberEmbedding u) (numberEmbedding v) := by
  simp [finiteModeDiagonalPairing, numberEmbedding, Finset.sum_apply]

/-- Its diagonal is exactly the already established diagonal energy. -/
theorem finiteModeDiagonalPairing_self (b : HilbertBasis (Fin M ⊕ K) ℂ OneParticleSpace)
    (κ : Fin M → ℝ) (u : Space) :
    finiteModeDiagonalPairing b κ u u = (finiteModeDiagonalEnergy b κ u : ℂ) := by
  have hi (x : Space) : inner ℂ x x = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
    rfl
  rw [finiteModeDiagonalPairing_apply]
  simp_rw [hi]
  unfold finiteModeDiagonalEnergy
  push_cast
  rfl

/-- Continuity in both entries uses only finite sums of continuous maps. -/
theorem finiteModeDiagonalPairing_continuous (b : HilbertBasis (Fin M ⊕ K) ℂ OneParticleSpace)
    (κ : Fin M → ℝ) :
    Continuous (fun p : Space × Space =>
      finiteModeDiagonalPairing b κ p.1 p.2) := by
  simp only [finiteModeDiagonalPairing_apply]
  fun_prop

/-- The mixed diagonal series needed to compare the two forms on the occupation core. -/
theorem finiteModeDiagonalPairing_hasSum (b : HilbertBasis (Fin M ⊕ K) ℂ OneParticleSpace)
    (κ : Fin M → ℝ) (u v : Space) :
    HasSum (fun p : (Fin M → ℕ) × (K →₀ ℕ) => (finiteModeDiagonalWeight κ p : ℂ) *
      inner ℂ (finiteModeCoordinateUnitary b (numberEmbedding u) p)
        (finiteModeCoordinateUnitary b (numberEmbedding v) p))
      (finiteModeDiagonalPairing b κ u v) := by
  have hA (i : Fin M) : HasSum (fun p : (Fin M → ℕ) × (K →₀ ℕ) => (p.1 i : ℂ) *
      inner ℂ (finiteModeCoordinateUnitary b (numberEmbedding u) p)
        (finiteModeCoordinateUnitary b (numberEmbedding v) p))
      (inner ℂ (numberEnergy.annihilationMap (b (Sum.inl i)) u) (numberEnergy.annihilationMap (b (Sum.inl i)) v)) := by
    rw [KineticEnergy.annihilationMap_apply, KineticEnergy.annihilationMap_apply]
    have h := finiteMode_annihilation_pairing_hasSum b i (numberInput u) (numberInput v)
    convert h using 1
    funext p
    rfl
    rfl
  have h0 : HasSum (fun p : (Fin M → ℕ) × (K →₀ ℕ) =>
      inner ℂ (finiteModeCoordinateUnitary b (numberEmbedding u) p)
        (finiteModeCoordinateUnitary b (numberEmbedding v) p))
      (inner ℂ (numberEmbedding u) (numberEmbedding v)) := by
    rw [← (finiteModeCoordinateUnitary b).inner_map_map
      (numberEmbedding u)
      (numberEmbedding v), lp.inner_eq_tsum]
    exact (lp.summable_inner (𝕜 := ℂ) _ _).hasSum
  have hN := finiteMode_numberRoot_pairing_hasSum b (numberInput u) (numberInput v)
  change HasSum (fun p : (Fin M → ℕ) × (K →₀ ℕ) =>
    ((StrongCoupling.Oscillator.finiteModeNumber (fun q : K →₀ ℕ => q.sum (fun _ n => n)) p : ℕ) : ℂ) *
      inner ℂ (finiteModeCoordinateUnitary b (numberEmbedding u) p)
        (finiteModeCoordinateUnitary b (numberEmbedding v) p))
    (inner ℂ (numberRootMap u) (numberRootMap v)) at hN
  have hF := hasSum_sum (s := Finset.univ)
    (fun i _ => (hA i).mul_left (((Real.sqrt (1 - κ i) - 1 : ℝ) : ℂ)))
  have h := (hN.add hF).add (h0.mul_left
    ((((1/2 : ℝ) * ∑ i : Fin M, (Real.sqrt (1 - κ i) - 1) : ℝ) : ℂ)))
  rw [finiteModeDiagonalPairing_apply]
  apply h.congr_fun
  intro p
  have hc : (finiteModeDiagonalWeight κ p : ℂ) =
      ((StrongCoupling.Oscillator.finiteModeNumber (fun q : K →₀ ℕ => q.sum (fun _ n => n)) p : ℕ) : ℂ) +
      (∑ i : Fin M, (((Real.sqrt (1 - κ i) - 1 : ℝ) : ℂ)) * (p.1 i : ℂ)) +
      ((((1/2 : ℝ) * ∑ i : Fin M, (Real.sqrt (1 - κ i) - 1) : ℝ) : ℂ)) := by
    exact_mod_cast finiteModeDiagonalWeight_eq_number (K := K) κ p
  rw [hc]
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul]
  ring

/-- The empty finite product leaves precisely the residual number weight. -/
theorem finiteModeDiagonalWeight_zero (κ : Fin 0 → ℝ) (p : (Fin 0 → ℕ) × (K →₀ ℕ)) :
    finiteModeDiagonalWeight κ p = ((p.2.sum (fun _ n => n) : ℕ) : ℝ) := by
  simp [finiteModeDiagonalWeight]

/-- Exact diagonal row on the occupation core, against an arbitrary
vector of the full number graph. -/
theorem finiteModeDiagonalPairing_occupation_row
    (b : HilbertBasis (Fin M ⊕ K) ℂ OneParticleSpace) (κ : Fin M → ℝ)
    (m : Fin M → ℕ) (j : K →₀ ℕ) (v : Space) :
    finiteModeDiagonalPairing b κ
      (occupationNumberGraphVector b ((finiteModeOccupationEquiv M K).symm (m,j))) v =
    (finiteModeDiagonalWeight κ (m,j) : ℂ) *
      inner ℂ (occupationFockVector b ((finiteModeOccupationEquiv M K).symm (m,j)))
        (numberEmbedding v) := by
  classical
  have h := finiteModeDiagonalPairing_hasSum b κ
    (occupationNumberGraphVector b ((finiteModeOccupationEquiv M K).symm (m,j))) v
  rw [numberEmbedding_occupationNumberGraphVector, finiteModeCoordinateUnitary_occupation] at h
  have hp : HasSum (fun p : (Fin M → ℕ) × (K →₀ ℕ) => (finiteModeDiagonalWeight κ p : ℂ) *
      inner ℂ ((lp.single 2 (m,j) (1 : ℂ) : StrongCoupling.Oscillator.FiniteModeCoordinates M (K →₀ ℕ)) p)
        (finiteModeCoordinateUnitary b (numberEmbedding v) p))
      ((finiteModeDiagonalWeight κ (m,j) : ℂ) * inner ℂ (1 : ℂ)
        (finiteModeCoordinateUnitary b (numberEmbedding v) (m,j))) := by
    apply (hasSum_ite_eq (m,j) ((finiteModeDiagonalWeight κ (m,j) : ℂ) * inner ℂ (1 : ℂ)
      (finiteModeCoordinateUnitary b (numberEmbedding v) (m,j)))).congr_fun
    intro p
    by_cases he : p = (m,j)
    · subst p
      simp
    · simp [lp.single_apply, he]
  have hi : inner ℂ (occupationFockVector b ((finiteModeOccupationEquiv M K).symm (m,j)))
      (numberEmbedding v) = inner ℂ (1 : ℂ)
        (finiteModeCoordinateUnitary b (numberEmbedding v) (m,j)) := by
    rw [← (finiteModeCoordinateUnitary b).inner_map_map
      (occupationFockVector b ((finiteModeOccupationEquiv M K).symm (m,j)))
      (numberEmbedding v),
      finiteModeCoordinateUnitary_occupation, lp.inner_single_left]
  rw [hi]
  exact h.unique hp

end Fock

end
