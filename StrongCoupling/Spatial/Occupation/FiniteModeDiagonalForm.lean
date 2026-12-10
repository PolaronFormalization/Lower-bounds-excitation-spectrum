import StrongCoupling.Analysis.Oscillator.FiniteMode.Dilation
import StrongCoupling.Spatial.Occupation.FiniteModeQuadraticForm

/-!
# Finite Mode Diagonal Form
-/

section

/-! The source diagonal form as a finite combination of original number forms. -/
noncomputable section
open scoped InnerProductSpace ENNReal
namespace Spatial.Bosons
variable {K : Type*} {M : ℕ}

open scoped Classical in
/-- Occupation vectors give the unit coordinate vectors. -/
theorem finiteModeCoordinateUnitary_occupation
    (b : HilbertBasis (Fin M ⊕ K) ℂ OneBoson) (m : Fin M → ℕ) (j : K →₀ ℕ) :
    finiteModeCoordinateUnitary b
      (occupationFockVector b ((finiteModeOccupationEquiv M K).symm (m,j))) =
        lp.single 2 (m,j) (1 : ℂ) := by
  have hr := (occupationFockHilbertBasis b).repr_self ((finiteModeOccupationEquiv M K).symm (m,j))
  rw [occupationFockHilbertBasis_apply] at hr
  apply lp.ext
  funext p
  rw [finiteModeCoordinateUnitary_apply, hr]
  by_cases hp : p = (m,j)
  · subst p
    simp
  · have he : (finiteModeOccupationEquiv M K).symm p ≠
        (finiteModeOccupationEquiv M K).symm (m,j) :=
      fun h => hp ((finiteModeOccupationEquiv M K).symm.injective h)
    simp [lp.single_apply, hp, he]

/-- The original annihilator restricted to the existing complete number graph. -/
def ordinaryAnnihilationHalfInputLinear (f : OneBoson) :
    PhononNumberFormGraph →ₗ[ℂ] (ordinaryAnnihilation f).domain where
  toFun u := ordinaryAnnihilationRootInput f (numberHalfWeightedInput u)
  map_add' u v := by
    apply Subtype.ext
    exact (numberDomainEmbedding (1/2) (by norm_num)).map_add u v
  map_smul' a u := by
    apply Subtype.ext
    exact (numberDomainEmbedding (1/2) (by norm_num)).map_smul a u

def ordinaryAnnihilationHalfLinear (f : OneBoson) : PhononNumberFormGraph →ₗ[ℂ] BosonicFockSpace :=
  (ordinaryAnnihilation f).toFun.comp (ordinaryAnnihilationHalfInputLinear f)

/-- The already proved annihilation root estimate supplies exactly the needed graph bound. -/
theorem ordinaryAnnihilationHalfLinear_norm (f : OneBoson) (u : PhononNumberFormGraph) :
    ‖ordinaryAnnihilationHalfLinear f u‖ ≤ ‖f‖ * ‖u‖ := by
  have h := annihilation_root_norm ordinarySectorKernel (ordinaryKernel f) (numberHalfWeightedInput u)
  rw [ordinaryKernel_opNorm] at h
  exact h.trans (mul_le_mul_of_nonneg_left (numberHalfLinear_norm u) (norm_nonneg f))

/-- Continuous original annihilation, without changing either Fock space or domain. -/
def ordinaryAnnihilationHalfMap (f : OneBoson) : PhononNumberFormGraph →L[ℂ] BosonicFockSpace :=
  (ordinaryAnnihilationHalfLinear f).mkContinuous ‖f‖ (ordinaryAnnihilationHalfLinear_norm f)

@[simp] theorem ordinaryAnnihilationHalfMap_apply (f : OneBoson) (u : PhononNumberFormGraph) :
    ordinaryAnnihilationHalfMap f u =
      ordinaryAnnihilation f (ordinaryAnnihilationRootInput f (numberHalfWeightedInput u)) := rfl

private def numberGraphEmbedding : PhononNumberFormGraph →L[ℂ] BosonicFockSpace :=
  numberDomainEmbedding (1/2) (by norm_num)

/-- Literal diagonal coefficient from the manuscript finite-mode squeezing lemma. -/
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

/-- The source diagonal energy on the original full number graph. Its
coefficient series is established from the exact original number pairings. -/
def finiteModeDiagonalEnergy (b : HilbertBasis (Fin M ⊕ K) ℂ OneBoson)
    (κ : Fin M → ℝ) (u : PhononNumberFormGraph) : ℝ :=
  ‖numberHalfMap u‖ ^ 2 +
    (∑ i : Fin M, (Real.sqrt (1 - κ i) - 1) * ‖ordinaryAnnihilationHalfMap (b (Sum.inl i)) u‖ ^ 2) +
    ((1/2 : ℝ) * ∑ i : Fin M, (Real.sqrt (1 - κ i) - 1)) *
      ‖numberDomainEmbedding (1/2) (by norm_num) u‖ ^ 2

/-- Exactly the diagonal graph continuity required for the finite-core extension. -/
theorem finiteModeDiagonalEnergy_continuous (b : HilbertBasis (Fin M ⊕ K) ℂ OneBoson)
    (κ : Fin M → ℝ) : Continuous (finiteModeDiagonalEnergy b κ) := by
  unfold finiteModeDiagonalEnergy
  fun_prop

/-- The diagonal form is exactly the source weighted coefficient series,
throughout the original complete number domain. -/
theorem finiteModeDiagonalEnergy_hasSum (b : HilbertBasis (Fin M ⊕ K) ℂ OneBoson)
    (κ : Fin M → ℝ) (u : PhononNumberFormGraph) :
    HasSum (fun p : (Fin M → ℕ) × (K →₀ ℕ) => finiteModeDiagonalWeight κ p *
      ‖finiteModeCoordinateUnitary b (numberDomainEmbedding (1/2) (by norm_num) u) p‖ ^ 2)
      (finiteModeDiagonalEnergy b κ u) := by
  have hA (i : Fin M) : HasSum (fun p : (Fin M → ℕ) × (K →₀ ℕ) => (p.1 i : ℝ) *
      ‖finiteModeCoordinateUnitary b (numberDomainEmbedding (1/2) (by norm_num) u) p‖ ^ 2)
      (‖ordinaryAnnihilationHalfMap (b (Sum.inl i)) u‖ ^ 2) := by
    have h := ((finiteModeOccupationEquiv M K).symm.hasSum_iff).mpr
      (occupation_annihilation_number_hasSum b (Sum.inl i) (numberHalfWeightedInput u))
    convert h using 1
    · funext p
      rcases p with ⟨m,q⟩
      simp only [Function.comp_def, finiteModeOccupationEquiv_symm_inl,
        finiteModeCoordinateUnitary_apply]
      rfl
    · rfl
  have h0 : HasSum (fun p : (Fin M → ℕ) × (K →₀ ℕ) =>
      ‖finiteModeCoordinateUnitary b (numberDomainEmbedding (1/2) (by norm_num) u) p‖ ^ 2)
      (‖numberDomainEmbedding (1/2) (by norm_num) u‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map] using
      lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
        (finiteModeCoordinateUnitary b (numberDomainEmbedding (1/2) (by norm_num) u))
  have hN := finiteModeCoordinateUnitary_number_hasSum b (numberHalfWeightedInput u)
  change HasSum (fun p : (Fin M → ℕ) × (K →₀ ℕ) =>
    (StrongCoupling.Oscillator.finiteModeNumber (fun q : K →₀ ℕ => q.sum (fun _ n => n)) p : ℝ) *
      ‖finiteModeCoordinateUnitary b (numberDomainEmbedding (1/2) (by norm_num) u) p‖ ^ 2)
    (‖numberHalfMap u‖ ^ 2) at hN
  have hF := hasSum_sum (s := Finset.univ)
    (fun i _ => (hA i).mul_left (Real.sqrt (1 - κ i) - 1))
  have h := (hN.add hF).add (h0.mul_left ((1/2 : ℝ) * ∑ i : Fin M, (Real.sqrt (1 - κ i) - 1)))
  change HasSum _ (finiteModeDiagonalEnergy b κ u) at h
  convert h using 1
  funext p
  rw [finiteModeDiagonalWeight_eq_number]
  change (_ + _ + _) * _ = _ + (∑ i : Fin M, (Real.sqrt (1 - κ i) - 1) *
    ((p.1 i : ℝ) * ‖finiteModeCoordinateUnitary b (numberDomainEmbedding (1/2) (by norm_num) u) p‖ ^ 2)) + _
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul]
  ring

/-- The sesquilinear diagonal form, using the very same original graph maps
as the diagonal energy; needed for the finite-core comparison. -/
def finiteModeDiagonalPairing (b : HilbertBasis (Fin M ⊕ K) ℂ OneBoson)
    (κ : Fin M → ℝ) : Spatial.Operators.AlgebraicForm PhononNumberFormGraph :=
  ((innerₛₗ ℂ).comp numberHalfMap.toLinearMap).compl₂ numberHalfMap.toLinearMap +
    (∑ i : Fin M, (((Real.sqrt (1 - κ i) - 1 : ℝ) : ℂ)) •
      (((innerₛₗ ℂ).comp (ordinaryAnnihilationHalfMap (b (Sum.inl i))).toLinearMap).compl₂
        (ordinaryAnnihilationHalfMap (b (Sum.inl i))).toLinearMap)) +
    ((((1/2 : ℝ) * ∑ i : Fin M, (Real.sqrt (1 - κ i) - 1) : ℝ) : ℂ)) •
      (((innerₛₗ ℂ).comp numberGraphEmbedding.toLinearMap).compl₂ numberGraphEmbedding.toLinearMap)

theorem finiteModeDiagonalPairing_apply (b : HilbertBasis (Fin M ⊕ K) ℂ OneBoson)
    (κ : Fin M → ℝ) (u v : PhononNumberFormGraph) :
    finiteModeDiagonalPairing b κ u v = inner ℂ (numberHalfMap u) (numberHalfMap v) +
      (∑ i : Fin M, (((Real.sqrt (1 - κ i) - 1 : ℝ) : ℂ)) *
        inner ℂ (ordinaryAnnihilationHalfMap (b (Sum.inl i)) u) (ordinaryAnnihilationHalfMap (b (Sum.inl i)) v)) +
      ((((1/2 : ℝ) * ∑ i : Fin M, (Real.sqrt (1 - κ i) - 1) : ℝ) : ℂ)) *
        inner ℂ (numberDomainEmbedding (1/2) (by norm_num) u) (numberDomainEmbedding (1/2) (by norm_num) v) := by
  simp [finiteModeDiagonalPairing, numberGraphEmbedding, Finset.sum_apply]

/-- Its diagonal is exactly the already established source diagonal energy. -/
theorem finiteModeDiagonalPairing_self (b : HilbertBasis (Fin M ⊕ K) ℂ OneBoson)
    (κ : Fin M → ℝ) (u : PhononNumberFormGraph) :
    finiteModeDiagonalPairing b κ u u = (finiteModeDiagonalEnergy b κ u : ℂ) := by
  have hi (x : BosonicFockSpace) : inner ℂ x x = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
    rfl
  rw [finiteModeDiagonalPairing_apply]
  simp_rw [hi]
  unfold finiteModeDiagonalEnergy
  push_cast
  rfl

/-- Continuity in both entries uses only finite sums of original continuous maps. -/
theorem finiteModeDiagonalPairing_continuous (b : HilbertBasis (Fin M ⊕ K) ℂ OneBoson)
    (κ : Fin M → ℝ) :
    Continuous (fun p : PhononNumberFormGraph × PhononNumberFormGraph =>
      finiteModeDiagonalPairing b κ p.1 p.2) := by
  simp only [finiteModeDiagonalPairing_apply]
  fun_prop

/-- The mixed diagonal series needed to compare the two forms on the occupation core. -/
theorem finiteModeDiagonalPairing_hasSum (b : HilbertBasis (Fin M ⊕ K) ℂ OneBoson)
    (κ : Fin M → ℝ) (u v : PhononNumberFormGraph) :
    HasSum (fun p : (Fin M → ℕ) × (K →₀ ℕ) => (finiteModeDiagonalWeight κ p : ℂ) *
      inner ℂ (finiteModeCoordinateUnitary b (numberDomainEmbedding (1/2) (by norm_num) u) p)
        (finiteModeCoordinateUnitary b (numberDomainEmbedding (1/2) (by norm_num) v) p))
      (finiteModeDiagonalPairing b κ u v) := by
  have hA (i : Fin M) : HasSum (fun p : (Fin M → ℕ) × (K →₀ ℕ) => (p.1 i : ℂ) *
      inner ℂ (finiteModeCoordinateUnitary b (numberDomainEmbedding (1/2) (by norm_num) u) p)
        (finiteModeCoordinateUnitary b (numberDomainEmbedding (1/2) (by norm_num) v) p))
      (inner ℂ (ordinaryAnnihilationHalfMap (b (Sum.inl i)) u) (ordinaryAnnihilationHalfMap (b (Sum.inl i)) v)) := by
    rw [ordinaryAnnihilationHalfMap_apply, ordinaryAnnihilationHalfMap_apply]
    have h := finiteMode_annihilation_pairing_hasSum b i (numberHalfWeightedInput u) (numberHalfWeightedInput v)
    convert h using 1
    funext p
    rfl
  have h0 : HasSum (fun p : (Fin M → ℕ) × (K →₀ ℕ) =>
      inner ℂ (finiteModeCoordinateUnitary b (numberDomainEmbedding (1/2) (by norm_num) u) p)
        (finiteModeCoordinateUnitary b (numberDomainEmbedding (1/2) (by norm_num) v) p))
      (inner ℂ (numberDomainEmbedding (1/2) (by norm_num) u) (numberDomainEmbedding (1/2) (by norm_num) v)) := by
    rw [← (finiteModeCoordinateUnitary b).inner_map_map
      (numberDomainEmbedding (1/2) (by norm_num) u)
      (numberDomainEmbedding (1/2) (by norm_num) v), lp.inner_eq_tsum]
    exact (lp.summable_inner (𝕜 := ℂ) _ _).hasSum
  have hN := finiteMode_numberHalf_pairing_hasSum b (numberHalfWeightedInput u) (numberHalfWeightedInput v)
  change HasSum (fun p : (Fin M → ℕ) × (K →₀ ℕ) =>
    ((StrongCoupling.Oscillator.finiteModeNumber (fun q : K →₀ ℕ => q.sum (fun _ n => n)) p : ℕ) : ℂ) *
      inner ℂ (finiteModeCoordinateUnitary b (numberDomainEmbedding (1/2) (by norm_num) u) p)
        (finiteModeCoordinateUnitary b (numberDomainEmbedding (1/2) (by norm_num) v) p))
    (inner ℂ (numberHalfMap u) (numberHalfMap v)) at hN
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

/-- The original graph embedding of an occupation vector is that exact Fock vector. -/
theorem numberDomainEmbedding_occupationNumberGraphVector {L : Type*}
    (b : HilbertBasis L ℂ OneBoson) (x : L →₀ ℕ) :
    numberDomainEmbedding (1/2) (by norm_num) (occupationNumberGraphVector b x) =
      occupationFockVector b x := by
  rw [numberDomainEmbedding_apply]
  rfl

/-- Exact diagonal row on the original occupation core, against an arbitrary
vector of the full number graph. -/
theorem finiteModeDiagonalPairing_occupation_row
    (b : HilbertBasis (Fin M ⊕ K) ℂ OneBoson) (κ : Fin M → ℝ)
    (m : Fin M → ℕ) (j : K →₀ ℕ) (v : PhononNumberFormGraph) :
    finiteModeDiagonalPairing b κ
      (occupationNumberGraphVector b ((finiteModeOccupationEquiv M K).symm (m,j))) v =
    (finiteModeDiagonalWeight κ (m,j) : ℂ) *
      inner ℂ (occupationFockVector b ((finiteModeOccupationEquiv M K).symm (m,j)))
        (numberDomainEmbedding (1/2) (by norm_num) v) := by
  classical
  have h := finiteModeDiagonalPairing_hasSum b κ
    (occupationNumberGraphVector b ((finiteModeOccupationEquiv M K).symm (m,j))) v
  rw [numberDomainEmbedding_occupationNumberGraphVector, finiteModeCoordinateUnitary_occupation] at h
  have hp : HasSum (fun p : (Fin M → ℕ) × (K →₀ ℕ) => (finiteModeDiagonalWeight κ p : ℂ) *
      inner ℂ ((lp.single 2 (m,j) (1 : ℂ) : StrongCoupling.Oscillator.FiniteModeCoordinates M (K →₀ ℕ)) p)
        (finiteModeCoordinateUnitary b (numberDomainEmbedding (1/2) (by norm_num) v) p))
      ((finiteModeDiagonalWeight κ (m,j) : ℂ) * inner ℂ (1 : ℂ)
        (finiteModeCoordinateUnitary b (numberDomainEmbedding (1/2) (by norm_num) v) (m,j))) := by
    apply (hasSum_ite_eq (m,j) ((finiteModeDiagonalWeight κ (m,j) : ℂ) * inner ℂ (1 : ℂ)
      (finiteModeCoordinateUnitary b (numberDomainEmbedding (1/2) (by norm_num) v) (m,j)))).congr_fun
    intro p
    by_cases he : p = (m,j)
    · subst p
      simp
    · simp [lp.single_apply, he]
  have hi : inner ℂ (occupationFockVector b ((finiteModeOccupationEquiv M K).symm (m,j)))
      (numberDomainEmbedding (1/2) (by norm_num) v) = inner ℂ (1 : ℂ)
        (finiteModeCoordinateUnitary b (numberDomainEmbedding (1/2) (by norm_num) v) (m,j)) := by
    rw [← (finiteModeCoordinateUnitary b).inner_map_map
      (occupationFockVector b ((finiteModeOccupationEquiv M K).symm (m,j)))
      (numberDomainEmbedding (1/2) (by norm_num) v),
      finiteModeCoordinateUnitary_occupation, lp.inner_single_left]
  rw [hi]
  exact h.unique hp

end Spatial.Bosons

end
end
