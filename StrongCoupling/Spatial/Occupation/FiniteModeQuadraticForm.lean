import StrongCoupling.Analysis.Oscillator.FiniteMode.Blocks
import StrongCoupling.Analysis.Oscillator.FiniteMode.Dilation
import StrongCoupling.Spatial.Fock.FieldSelfAdjointness
import StrongCoupling.Spatial.Occupation.FiniteModeCoordinates

/-!
# Finite Mode Quadratic Form
-/

section

/-! The actual annihilator norms as partial occupation-number forms. -/

noncomputable section
open scoped ENNReal InnerProductSpace Classical

namespace Spatial.Bosons

variable {L : Type*}

private theorem sqrt_mul_norm_sq (k : ℕ) (z : ℂ) :
    ‖((Real.sqrt (k + 1 : ℝ) : ℝ) : ℂ) * z‖ ^ 2 = (k + 1 : ℝ) * ‖z‖ ^ 2 := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    mul_pow, Real.sq_sqrt (by positivity)]

/-- Parseval for the original annihilator, on its actual number-half input.
The increment reindexing restores precisely the zero-occupation terms. -/
theorem occupation_annihilation_number_hasSum (b : HilbertBasis L ℂ OneBoson)
    (j : L) (u : (numberPower Sector (1/2)).domain) :
    HasSum (fun m : L →₀ ℕ => (m j : ℝ) * ‖(occupationFockHilbertBasis b).repr u.val m‖ ^ 2)
      (‖ordinaryAnnihilation (b j) (ordinaryAnnihilationRootInput (b j) u)‖ ^ 2) := by
  have hs := lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    ((occupationFockHilbertBasis b).repr
      (ordinaryAnnihilation (b j) (ordinaryAnnihilationRootInput (b j) u)))
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, (occupationFockHilbertBasis b).repr.norm_map,
    occupation_annihilation_number_coefficient, sqrt_mul_norm_sq] at hs
  have hinj : Function.Injective (fun m : L →₀ ℕ => m + Finsupp.single j 1) := by
    intro m n h
    exact add_right_cancel h
  have hoff (m : L →₀ ℕ) (hm : m ∉ Set.range (fun n : L →₀ ℕ => n + Finsupp.single j 1)) :
      (m j : ℝ) * ‖(occupationFockHilbertBasis b).repr u.val m‖ ^ 2 = 0 := by
    have hz : m j = 0 := by
      by_contra hj
      exact hm ⟨m - Finsupp.single j 1, Finsupp.sub_add_single_one_cancel hj⟩
    simp only [hz, Nat.cast_zero, zero_mul]
  apply (hinj.hasSum_iff (f := fun m : L →₀ ℕ => (m j : ℝ) *
      ‖(occupationFockHilbertBasis b).repr u.val m‖ ^ 2)
    (a := ‖ordinaryAnnihilation (b j) (ordinaryAnnihilationRootInput (b j) u)‖ ^ 2) hoff).mp
  simpa only [Function.comp_def, Finsupp.add_apply, Finsupp.single_eq_same,
    Nat.cast_add, Nat.cast_one] using hs

/-- The ordinary annihilator is exactly the partial number quadratic form. -/
theorem occupation_annihilation_norm_sq (b : HilbertBasis L ℂ OneBoson)
    (j : L) (u : (numberPower Sector (1/2)).domain) :
    ‖ordinaryAnnihilation (b j) (ordinaryAnnihilationRootInput (b j) u)‖ ^ 2 =
      ∑' m : L →₀ ℕ, (m j : ℝ) * ‖(occupationFockHilbertBasis b).repr u.val m‖ ^ 2 :=
  (occupation_annihilation_number_hasSum b j u).tsum_eq.symm

private theorem sqrt_real_inner (x : ℝ) (hx : 0 ≤ x) (z w : ℂ) :
    inner ℂ (((Real.sqrt x : ℝ) : ℂ) * z) (((Real.sqrt x : ℝ) : ℂ) * w) =
      (x : ℂ) * inner ℂ z w := by
  have hs : (((Real.sqrt x : ℝ) : ℂ)) * (((Real.sqrt x : ℝ) : ℂ)) = (x : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hx
  simp only [RCLike.inner_apply', map_mul, Complex.conj_ofReal]
  calc
    _ = ((((Real.sqrt x : ℝ) : ℂ)) * (((Real.sqrt x : ℝ) : ℂ))) *
        ((starRingEnd ℂ) z * w) := by ring
    _ = _ := by rw [hs]

private theorem sqrt_nat_inner (k : ℕ) (z w : ℂ) :
    inner ℂ (((Real.sqrt (k : ℝ) : ℝ) : ℂ) * z) (((Real.sqrt (k : ℝ) : ℝ) : ℂ) * w) =
      (k : ℂ) * inner ℂ z w := by
  simpa using sqrt_real_inner (k : ℝ) (Nat.cast_nonneg k) z w

private theorem sqrt_succ_inner (k : ℕ) (z w : ℂ) :
    inner ℂ (((Real.sqrt (k + 1 : ℝ) : ℝ) : ℂ) * z) (((Real.sqrt (k + 1 : ℝ) : ℝ) : ℂ) * w) =
      ((k + 1 : ℕ) : ℂ) * inner ℂ z w := by
  simpa using sqrt_real_inner (k + 1 : ℝ) (by positivity) z w

private theorem occupation_inner_hasSum (b : HilbertBasis L ℂ OneBoson) (u v : BosonicFockSpace) :
    HasSum (fun m : L →₀ ℕ => inner ℂ ((occupationFockHilbertBasis b).repr u m)
      ((occupationFockHilbertBasis b).repr v m)) (inner ℂ u v) := by
  rw [← (occupationFockHilbertBasis b).repr.inner_map_map u v, lp.inner_eq_tsum]
  exact (lp.summable_inner (𝕜 := ℂ) ((occupationFockHilbertBasis b).repr u)
    ((occupationFockHilbertBasis b).repr v)).hasSum

/-- The exact mixed number-half pairing, not merely its diagonal value. -/
theorem occupation_numberHalf_pairing_hasSum (b : HilbertBasis L ℂ OneBoson)
    (u v : (numberPower Sector (1/2)).domain) :
    HasSum (fun m : L →₀ ℕ => ((m.sum (fun _ n => n) : ℕ) : ℂ) *
      inner ℂ ((occupationFockHilbertBasis b).repr u.val m) ((occupationFockHilbertBasis b).repr v.val m))
      (inner ℂ (numberPower Sector (1/2) u) (numberPower Sector (1/2) v)) := by
  have h := occupation_inner_hasSum b (numberPower Sector (1/2) u) (numberPower Sector (1/2) v)
  simpa only [numberHalf_occupation_coordinate, ← Real.sqrt_eq_rpow, sqrt_nat_inner] using h

/-- The exact mixed partial-number pairing of the original annihilators,
with injective reindexing on precisely the positive-occupation range. -/
theorem occupation_annihilation_pairing_hasSum (b : HilbertBasis L ℂ OneBoson)
    (j : L) (u v : (numberPower Sector (1/2)).domain) :
    HasSum (fun m : L →₀ ℕ => (m j : ℂ) *
      inner ℂ ((occupationFockHilbertBasis b).repr u.val m) ((occupationFockHilbertBasis b).repr v.val m))
      (inner ℂ (ordinaryAnnihilation (b j) (ordinaryAnnihilationRootInput (b j) u))
        (ordinaryAnnihilation (b j) (ordinaryAnnihilationRootInput (b j) v))) := by
  have h := occupation_inner_hasSum b
    (ordinaryAnnihilation (b j) (ordinaryAnnihilationRootInput (b j) u))
    (ordinaryAnnihilation (b j) (ordinaryAnnihilationRootInput (b j) v))
  simp only [occupation_annihilation_number_coefficient, sqrt_succ_inner] at h
  have hinj : Function.Injective (fun m : L →₀ ℕ => m + Finsupp.single j 1) := by
    intro m n h
    exact add_right_cancel h
  have hoff (m : L →₀ ℕ) (hm : m ∉ Set.range (fun n : L →₀ ℕ => n + Finsupp.single j 1)) :
      (m j : ℂ) * inner ℂ ((occupationFockHilbertBasis b).repr u.val m)
        ((occupationFockHilbertBasis b).repr v.val m) = 0 := by
    have hz : m j = 0 := by
      by_contra hj
      exact hm ⟨m - Finsupp.single j 1, Finsupp.sub_add_single_one_cancel hj⟩
    simp only [hz, Nat.cast_zero, zero_mul]
  apply (hinj.hasSum_iff (f := fun m : L →₀ ℕ => (m j : ℂ) *
      inner ℂ ((occupationFockHilbertBasis b).repr u.val m) ((occupationFockHilbertBasis b).repr v.val m))
    (a := inner ℂ (ordinaryAnnihilation (b j) (ordinaryAnnihilationRootInput (b j) u))
      (ordinaryAnnihilation (b j) (ordinaryAnnihilationRootInput (b j) v))) hoff).mp
  simpa only [Function.comp_def, Finsupp.add_apply, Finsupp.single_eq_same] using h

end Spatial.Bosons

end
end

section

/-! The original creation and annihilation operators in joint finite-mode coordinates. -/
noncomputable section
open scoped InnerProductSpace Classical
namespace Spatial.Bosons
variable {K : Type*} {M : ℕ}

/-- Removing a selected particle changes no residual occupation. -/
theorem finiteModeOccupation_decrement_inl (m : Fin M → ℕ) (q : K →₀ ℕ) (i : Fin M) :
    (finiteModeOccupationEquiv M K).symm (m,q) - Finsupp.single (Sum.inl i) 1 =
      (finiteModeOccupationEquiv M K).symm (Function.update m i (m i - 1),q) := by
  apply Finsupp.ext
  intro k
  cases k with
  | inl l =>
    by_cases h : l = i
    · subst l
      simp [finiteModeOccupationEquiv_symm_inl]
    · simp [finiteModeOccupationEquiv_symm_inl, h]
  | inr l => simp [finiteModeOccupationEquiv_symm_inr]

/-- Exact annihilation coefficients on the entire original number-form domain. -/
theorem finiteMode_annihilation_coefficient (b : HilbertBasis (Fin M ⊕ K) ℂ OneBoson)
    (i : Fin M) (m : Fin M → ℕ) (q : K →₀ ℕ) (u : (numberPower Sector (1/2)).domain) :
    finiteModeCoordinateUnitary b
      (ordinaryAnnihilation (b (Sum.inl i)) (ordinaryAnnihilationRootInput (b (Sum.inl i)) u)) (m,q) =
      (Real.sqrt (m i + 1 : ℝ) : ℂ) *
        finiteModeCoordinateUnitary b u.val (Function.update m i (m i + 1),q) := by
  simp only [finiteModeCoordinateUnitary_apply, occupation_annihilation_number_coefficient,
    finiteModeOccupationEquiv_symm_inl, finiteModeOccupation_increment_inl]

/-- Exact creation coefficients, with the vacuum boundary made explicit. -/
theorem finiteMode_creation_coefficient (b : HilbertBasis (Fin M ⊕ K) ℂ OneBoson)
    (i : Fin M) (m : Fin M → ℕ) (q : K →₀ ℕ) (u : (numberPower Sector (1/2)).domain) :
    finiteModeCoordinateUnitary b
      (ordinaryCreation (b (Sum.inl i)) (ordinaryCreationRootInput (b (Sum.inl i)) u)) (m,q) =
      if m i = 0 then 0 else (Real.sqrt (m i : ℝ) : ℂ) *
        finiteModeCoordinateUnitary b u.val (Function.update m i (m i - 1),q) := by
  simp only [finiteModeCoordinateUnitary_apply, occupation_creation_number_coefficient,
    finiteModeOccupationEquiv_symm_inl, finiteModeOccupation_decrement_inl]

/-- Exact field coefficients of the physical field on its original full domain. -/
theorem finiteMode_field_coefficient (b : HilbertBasis (Fin M ⊕ K) ℂ OneBoson)
    (i : Fin M) (m : Fin M → ℕ) (q : K →₀ ℕ) (u : (ordinaryField (b (Sum.inl i))).domain) :
    finiteModeCoordinateUnitary b (ordinaryField (b (Sum.inl i)) u) (m,q) =
      (Real.sqrt (m i + 1 : ℝ) : ℂ) *
        finiteModeCoordinateUnitary b u.val (Function.update m i (m i + 1),q) +
      (if m i = 0 then 0 else (Real.sqrt (m i : ℝ) : ℂ) *
        finiteModeCoordinateUnitary b u.val (Function.update m i (m i - 1),q)) := by
  simp only [finiteModeCoordinateUnitary_apply, occupation_field_number_coefficient,
    finiteModeOccupationEquiv_symm_inl, finiteModeOccupation_increment_inl,
    finiteModeOccupation_decrement_inl]

/-- Mixed partial number in the actual joint coordinates. -/
theorem finiteMode_annihilation_pairing_hasSum (b : HilbertBasis (Fin M ⊕ K) ℂ OneBoson)
    (i : Fin M) (u v : (numberPower Sector (1/2)).domain) :
    HasSum (fun p : (Fin M → ℕ) × (K →₀ ℕ) => (p.1 i : ℂ) *
      inner ℂ (finiteModeCoordinateUnitary b u.val p) (finiteModeCoordinateUnitary b v.val p))
      (inner ℂ (ordinaryAnnihilation (b (Sum.inl i)) (ordinaryAnnihilationRootInput (b (Sum.inl i)) u))
        (ordinaryAnnihilation (b (Sum.inl i)) (ordinaryAnnihilationRootInput (b (Sum.inl i)) v))) := by
  have h := ((finiteModeOccupationEquiv M K).symm.hasSum_iff).mpr
    (occupation_annihilation_pairing_hasSum b (Sum.inl i) u v)
  convert h using 1
  funext p
  rcases p with ⟨m,q⟩
  simp only [Function.comp_def, finiteModeOccupationEquiv_symm_inl,
    finiteModeCoordinateUnitary_apply]

/-- Mixed total number in the actual joint coordinates, with no change of N. -/
theorem finiteMode_numberHalf_pairing_hasSum (b : HilbertBasis (Fin M ⊕ K) ℂ OneBoson)
    (u v : (numberPower Sector (1/2)).domain) :
    HasSum (fun p : (Fin M → ℕ) × (K →₀ ℕ) =>
      ((StrongCoupling.Oscillator.finiteModeNumber (fun q : K →₀ ℕ => q.sum (fun _ n => n)) p : ℕ) : ℂ) *
      inner ℂ (finiteModeCoordinateUnitary b u.val p) (finiteModeCoordinateUnitary b v.val p))
      (inner ℂ (numberPower Sector (1/2) u) (numberPower Sector (1/2) v)) := by
  have h := ((finiteModeOccupationEquiv M K).symm.hasSum_iff).mpr
    (occupation_numberHalf_pairing_hasSum b u v)
  convert h using 1
  funext p
  rcases p with ⟨m,q⟩
  simp only [Function.comp_def, finiteModeOccupation_particle_number,
    StrongCoupling.Oscillator.finiteModeNumber, finiteModeCoordinateUnitary_apply]

end Spatial.Bosons

end
end

section

/-! The source finite-mode quadratic form on the original complete number graph. -/

noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology InnerProductSpace

namespace Spatial.Bosons

variable {K : Type*} {M : ℕ}

/-- The existing complete number graph has exactly the source graph norm. -/
theorem phononNumberFormGraph_norm_energy (u : PhononNumberFormGraph) :
    ‖u‖ ^ 2 = ‖numberDomainEmbedding (1/2) (by norm_num) u‖ ^ 2 + ‖numberHalfMap u‖ ^ 2 := by
  let v : BosonicFockSpace := (numberWeightedGraph Sector (1/2) (by norm_num)).domain.subtype u
  let w := numberHalfWeightedInput u
  have hv : (w : BosonicFockSpace) = v := numberDomainEmbedding_apply (1/2) (by norm_num) u
  have hw : v ∈ (numberPower Sector (1/2)).domain := by rw [← hv]; exact w.property
  have hn := (phononNumberHalf_domain_iff v).mp hw
  have hb := lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) v
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hb
  have hN := numberPower_norm_sq Sector (1/2) (by norm_num) w
  have hp (n : ℕ) : ((n : ℝ) ^ (1/2 : ℝ)) ^ 2 = n := by
    rw [rpow_square _ _ (Nat.cast_nonneg _)]
    norm_num
  simp only [hp] at hN
  rw [hv] at hN
  have hg := phononNumberFormGraph_norm_sq u
  change ‖u‖ ^ 2 = ∑' n : ℕ, ((n : ℝ) + 1) * ‖v n‖ ^ 2 at hg
  calc
    ‖u‖ ^ 2 = _ := hg
    _ = (∑' n : ℕ, (n : ℝ) * ‖v n‖ ^ 2) + ∑' n : ℕ, ‖v n‖ ^ 2 := by
      simp_rw [add_mul, one_mul]
      rw [hn.tsum_add hb.summable]
    _ = ‖v‖ ^ 2 + ‖numberPower Sector (1/2) w‖ ^ 2 := by rw [← hN, hb.tsum_eq]; ring
    _ = _ := by rw [numberDomainEmbedding_apply]; rfl

/-- Literal n−(1/4)ΣκᵢΦ(bᵢ)² on the original complete number form domain. -/
def finiteModeQuadraticEnergy (b : HilbertBasis (Fin M ⊕ K) ℂ OneBoson)
    (κ : Fin M → ℝ) (u : PhononNumberFormGraph) : ℝ :=
  ‖numberHalfMap u‖ ^ 2 - (1 / 4 : ℝ) *
    ∑ i : Fin M, κ i * ‖ordinaryFieldHalfMap (b (Sum.inl i)) u‖ ^ 2

/-- The original finite-mode form is graph continuous, using existing field maps. -/
theorem finiteModeQuadraticEnergy_continuous (b : HilbertBasis (Fin M ⊕ K) ℂ OneBoson)
    (κ : Fin M → ℝ) : Continuous (finiteModeQuadraticEnergy b κ) := by
  unfold finiteModeQuadraticEnergy
  fun_prop

/-- The verified physical unitary restricted to the existing complete number graph. -/
def finiteModeDilationGraphInput (b : HilbertBasis (Fin M ⊕ K) ℂ OneBoson)
    (κ : Fin M → ℝ) (hκ : ∀ i, κ i < 1) (u : PhononNumberFormGraph) : PhononNumberFormGraph :=
  show (numberWeightedGraph Sector (1/2) (by norm_num)).domain from
    ⟨finiteModePhysicalDilation b κ hκ (numberDomainEmbedding (1/2) (by norm_num) u), by
      rw [phononNumberFormGraph_domain]
      exact (finiteModePhysicalDilation_number_domain b κ hκ _).mpr (numberHalfWeightedInput u).property⟩

/-- Linearity follows on the original Fock carrier, with all domains already established. -/
def finiteModeDilationGraphLinear (b : HilbertBasis (Fin M ⊕ K) ℂ OneBoson)
    (κ : Fin M → ℝ) (hκ : ∀ i, κ i < 1) : PhononNumberFormGraph →ₗ[ℂ] PhononNumberFormGraph where
  toFun := finiteModeDilationGraphInput b κ hκ
  map_add' u v := by
    apply Subtype.ext
    change finiteModePhysicalDilation b κ hκ (numberDomainEmbedding (1/2) (by norm_num) (u + v)) = _
    rw [map_add, map_add]
    rfl
  map_smul' a u := by
    apply Subtype.ext
    change finiteModePhysicalDilation b κ hκ (numberDomainEmbedding (1/2) (by norm_num) (a • u)) = _
    rw [map_smul, map_smul]
    rfl

@[simp] theorem finiteModeDilationGraph_embedding (b : HilbertBasis (Fin M ⊕ K) ℂ OneBoson)
    (κ : Fin M → ℝ) (hκ : ∀ i, κ i < 1) (u : PhononNumberFormGraph) :
    numberDomainEmbedding (1/2) (by norm_num) (finiteModeDilationGraphLinear b κ hκ u) =
      finiteModePhysicalDilation b κ hκ (numberDomainEmbedding (1/2) (by norm_num) u) :=
  numberDomainEmbedding_apply (1/2) (by norm_num) _

/-- The graph estimate uses the original number operator values on both sides. -/
theorem finiteModeDilationGraph_norm_sq_le (b : HilbertBasis (Fin M ⊕ K) ℂ OneBoson)
    (κ : Fin M → ℝ) (hκ : ∀ i, κ i < 1) (u : PhononNumberFormGraph) :
    ‖finiteModeDilationGraphLinear b κ hκ u‖ ^ 2 ≤
      (∏ i, max 1 (max (Real.sqrt (1 - κ i)) (Real.sqrt (1 - κ i))⁻¹)) * ‖u‖ ^ 2 := by
  have hi : numberHalfWeightedInput (finiteModeDilationGraphLinear b κ hκ u) =
      finiteModePhysicalDilationNumberInput b κ hκ (numberHalfWeightedInput u) := by
    apply Subtype.ext
    exact finiteModeDilationGraph_embedding b κ hκ u
  have he : ‖finiteModeDilationGraphLinear b κ hκ u‖ ^ 2 =
      ‖finiteModePhysicalDilation b κ hκ (numberDomainEmbedding (1/2) (by norm_num) u)‖ ^ 2 +
      ‖numberPower Sector (1/2) (finiteModePhysicalDilationNumberInput b κ hκ (numberHalfWeightedInput u))‖ ^ 2 := by
    rw [phononNumberFormGraph_norm_energy, finiteModeDilationGraph_embedding]
    change _ + ‖numberPower Sector (1/2) (numberHalfWeightedInput (finiteModeDilationGraphLinear b κ hκ u))‖ ^ 2 = _
    rw [hi]
  have hu : ‖u‖ ^ 2 = ‖numberDomainEmbedding (1/2) (by norm_num) u‖ ^ 2 +
      ‖numberPower Sector (1/2) (numberHalfWeightedInput u)‖ ^ 2 :=
    phononNumberFormGraph_norm_energy u
  have h := finiteModePhysicalDilation_number_bound b κ hκ (numberHalfWeightedInput u)
  change ‖finiteModePhysicalDilation b κ hκ (numberDomainEmbedding (1/2) (by norm_num) u)‖ ^ 2 + _ ≤
    _ * (‖numberDomainEmbedding (1/2) (by norm_num) u‖ ^ 2 + _) at h
  rw [← he, ← hu] at h
  exact h

private theorem finiteMode_bound_nonneg (κ : Fin M → ℝ) :
    0 ≤ ∏ i, max 1 (max (Real.sqrt (1 - κ i)) (Real.sqrt (1 - κ i))⁻¹) :=
  Finset.prod_nonneg (fun i _ => zero_le_one.trans (le_max_left _ _))

/-- The physical product map is continuous in the complete original number graph. -/
def finiteModeDilationGraphMap (b : HilbertBasis (Fin M ⊕ K) ℂ OneBoson)
    (κ : Fin M → ℝ) (hκ : ∀ i, κ i < 1) : PhononNumberFormGraph →L[ℂ] PhononNumberFormGraph :=
  (finiteModeDilationGraphLinear b κ hκ).mkContinuous
    (Real.sqrt (∏ i, max 1 (max (Real.sqrt (1 - κ i)) (Real.sqrt (1 - κ i))⁻¹))) (by
      intro u
      apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
      rw [mul_pow, Real.sq_sqrt (finiteMode_bound_nonneg κ)]
      exact finiteModeDilationGraph_norm_sq_le b κ hκ u)

/-- This is the precise continuity needed for the source finite-core extension. -/
theorem finiteModeQuadraticEnergy_dilated_continuous (b : HilbertBasis (Fin M ⊕ K) ℂ OneBoson)
    (κ : Fin M → ℝ) (hκ : ∀ i, κ i < 1) :
    Continuous (fun u : PhononNumberFormGraph =>
      finiteModeQuadraticEnergy b κ (finiteModeDilationGraphMap b κ hκ u)) :=
  (finiteModeQuadraticEnergy_continuous b κ).comp (finiteModeDilationGraphMap b κ hκ).continuous

end Spatial.Bosons

end
end
