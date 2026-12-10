import StrongCoupling.Analysis.Oscillator.FiniteMode.Dilation
import StrongCoupling.Spatial.Coherent.CoherentMomentTransport
import StrongCoupling.Spatial.Coherent.ComplexGaussianMonomials
import StrongCoupling.Spatial.Occupation.FiniteModeCoordinates

/-!
# Finite Mode Hard Support
-/

section

/-! Coherent moment identities on the original Fock carrier and the maximal
physical annihilators, through the verified finite-mode factorization. -/
noncomputable section
open MeasureTheory Filter
open scoped BigOperators InnerProductSpace ENNReal Topology Classical
namespace Spatial.Bosons
variable {J : Type*} {d : ℕ}

theorem finiteModeFockFactorization_coefficient (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson)
    (u : BosonicFockSpace) (p : Fin d → ℕ) (q : J →₀ ℕ) :
    (occupationFockHilbertBasis b).repr u ((finiteModeOccupationEquiv d J).symm (p,q)) =
      complementOccupationCoordinates b (finiteModeFockFactorization b u p) q := by
  have hb := finiteModeFockFactorization_basis b p q
  rw [finiteModeBlockFamily] at hb
  rw [(occupationFockHilbertBasis b).repr_apply_apply,occupationFockHilbertBasis_apply,
    ← (finiteModeFockFactorization b).inner_map_map,hb,lp.inner_single_left,
    ← (complementOccupationCoordinates b).inner_map_map,LinearIsometryEquiv.apply_symm_apply,
    lp.inner_single_left]
  simp

private theorem selected_occupation_moment {H : Type*} [NormedAddCommGroup H]
    (v : lp (fun _ : Fin d → ℕ => H) 2)
    (hv : Summable (fun p : Fin d → ℕ => ((∑ k, p k):ℝ) * ‖v p‖^2)) (j : Fin d) :
    Summable (fun p : Fin d → ℕ => (p j:ℝ) * ‖v p‖^2) := by
  apply hv.of_nonneg_of_le (fun p => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
  intro p
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact_mod_cast Finset.single_le_sum (fun k _ => Nat.zero_le (p k)) (Finset.mem_univ j)

private theorem occupation_block_partial_series
    (w : (Fin d → ℕ) → ℝ) (C : (Fin d → ℕ) → lp (fun _ : J →₀ ℕ => ℂ) 2)
    (hw : ∀ p, 0 ≤ w p) (hC : Summable (fun p => w p * ‖C p‖^2)) :
    Summable (fun pq : (Fin d → ℕ) × (J →₀ ℕ) => w pq.1 * ‖C pq.1 pq.2‖^2) := by
  have hq (p : Fin d → ℕ) : HasSum (fun q : J →₀ ℕ => ‖C p q‖^2) (‖C p‖^2) := by
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using
      lp.hasSum_norm (by norm_num : 0 < (2:ℝ≥0∞).toReal) (C p)
  apply (summable_prod_of_nonneg (fun pq => mul_nonneg (hw pq.1) (sq_nonneg ‖C pq.1 pq.2‖))).mpr
  refine ⟨fun p => (hq p).summable.mul_left (w p), ?_⟩
  convert hC using 1
  funext p
  change (∑' q : J →₀ ℕ, w p * ‖C p q‖^2) = w p * ‖C p‖^2
  rw [(hq p).summable.tsum_mul_left,(hq p).tsum_eq]

/-- A finite-mode half-number moment implies the original single-mode
occupation criterion, without any residual number moment. -/
theorem finiteModeFockFactorization_partial_moment (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson)
    (u : BosonicFockSpace)
    (hu : Summable (fun p : Fin d → ℕ => ((∑ k, p k):ℝ) * ‖finiteModeFockFactorization b u p‖^2))
    (j : Fin d) :
    Summable (fun m : Fin d ⊕ J →₀ ℕ => (m (Sum.inl j):ℝ) *
      ‖(occupationFockHilbertBasis b).repr u m‖^2) := by
  have hp := selected_occupation_moment (finiteModeFockFactorization b u) hu j
  have hc : Summable (fun p : Fin d → ℕ => (p j:ℝ) *
      ‖complementOccupationCoordinates b (finiteModeFockFactorization b u p)‖^2) := by
    simpa only [LinearIsometryEquiv.norm_map] using hp
  have hprod := occupation_block_partial_series (fun p : Fin d → ℕ => (p j:ℝ))
    (fun p => complementOccupationCoordinates b (finiteModeFockFactorization b u p))
    (fun p => Nat.cast_nonneg (p j)) hc
  apply (finiteModeOccupationEquiv d J).symm.summable_iff.mp
  convert hprod using 1
  funext pq
  rcases pq with ⟨p,q⟩
  change (((finiteModeOccupationEquiv d J).symm (p,q)) (Sum.inl j):ℝ) *
    ‖(occupationFockHilbertBasis b).repr u ((finiteModeOccupationEquiv d J).symm (p,q))‖^2 = _
  rw [finiteModeOccupationEquiv_symm_inl,finiteModeFockFactorization_coefficient]

/-- Input for the original physical annihilator, derived on the partial
number-half domain of the selected modes. -/
def finiteModeAnnihilationInput (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson)
    (u : BosonicFockSpace)
    (hu : Summable (fun p : Fin d → ℕ => ((∑ k, p k):ℝ) * ‖finiteModeFockFactorization b u p‖^2))
    (j : Fin d) : (ordinaryAnnihilation (b (Sum.inl j))).domain :=
  occupationPartialAnnihilationInput b (Sum.inl j) u (finiteModeFockFactorization_partial_moment b u hu j)

/-- The actual original annihilator acts on the finite occupation coordinate
through its maximal domain, with arbitrary residual Hilbert vectors. -/
theorem finiteModeFockFactorization_partial_annihilation
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (u : BosonicFockSpace)
    (hu : Summable (fun p : Fin d → ℕ => ((∑ k, p k):ℝ) * ‖finiteModeFockFactorization b u p‖^2))
    (j : Fin d) (p : Fin d → ℕ) :
    finiteModeFockFactorization b (ordinaryAnnihilation (b (Sum.inl j)) (finiteModeAnnihilationInput b u hu j)) p =
      (Real.sqrt (p j+1:ℕ):ℂ) • finiteModeFockFactorization b u (Function.update p j (p j+1)) := by
  apply (complementOccupationCoordinates b).injective
  apply lp.ext
  funext q
  rw [← finiteModeFockFactorization_coefficient]
  change (occupationFockHilbertBasis b).repr
    (ordinaryAnnihilation (b (Sum.inl j))
      (occupationPartialAnnihilationInput b (Sum.inl j) u
        (finiteModeFockFactorization_partial_moment b u hu j)))
      ((finiteModeOccupationEquiv d J).symm (p,q)) = _
  rw [occupation_partial_annihilation_coefficient,finiteModeOccupationEquiv_symm_inl,
    finiteModeOccupation_increment_inl,finiteModeFockFactorization_coefficient]
  simp only [map_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]

theorem finiteModeFockFactorization_partial_annihilation_pairing
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (u : BosonicFockSpace)
    (hu : Summable (fun p : Fin d → ℕ => ((∑ k, p k):ℝ) * ‖finiteModeFockFactorization b u p‖^2))
    (j : Fin d) :
    ⟪u,ordinaryAnnihilation (b (Sum.inl j)) (finiteModeAnnihilationInput b u hu j)⟫_ℂ =
      ∑' p, (Real.sqrt (p j+1:ℕ):ℂ) *
        ⟪finiteModeFockFactorization b u p,
          finiteModeFockFactorization b u (Function.update p j (p j+1))⟫_ℂ := by
  rw [← (finiteModeFockFactorization b).inner_map_map,lp.inner_eq_tsum]
  simp_rw [finiteModeFockFactorization_partial_annihilation,inner_smul_right]

/-- The source coherent evaluation inside the original Fock carrier,
with the actual complementary Fock space as its residual Hilbert space. -/
def finiteModeCoherentEvaluation (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson)
    (α : ℝ) (u : BosonicFockSpace) (z : Fin d → ℂ) : complementOccupationFock b :=
  Spatial.Analysis.coherentOccupationEvaluation (α • z) (finiteModeFockFactorization b u)

theorem finiteModeCoherentEvaluation_norm_le (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson)
    (α : ℝ) (u : BosonicFockSpace) (z : Fin d → ℂ) :
    ‖finiteModeCoherentEvaluation b α u z‖ ≤ ‖u‖ := by
  have he := Spatial.Analysis.coherentOccupationEvaluation_norm_le (α • z) (finiteModeFockFactorization b u)
  simpa only [finiteModeCoherentEvaluation,LinearIsometryEquiv.norm_map] using he

theorem finiteModeCoherentEvaluation_resolution (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson)
    (α : ℝ) (hα : 0 < α) (u : BosonicFockSpace) :
    Integrable (fun z : Fin d → ℂ => ‖finiteModeCoherentEvaluation b α u z‖^2) volume ∧
      (α^2/Real.pi)^d * (∫ z : Fin d → ℂ, ‖finiteModeCoherentEvaluation b α u z‖^2) = ‖u‖^2 := by
  simpa only [finiteModeCoherentEvaluation,LinearIsometryEquiv.norm_map] using
    Spatial.Analysis.coherentOccupationEvaluation_resolution_scaled α hα (finiteModeFockFactorization b u)

theorem finiteModeCoherentEvaluation_radial (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson)
    (m : ℕ) (α : ℝ) (hα : 0 < α) (u : BosonicFockSpace) :
    ENNReal.ofReal ((α^2/Real.pi)^d) * (∫⁻ z : Fin d → ℂ, ENNReal.ofReal
      ((∑ k, ‖z k‖^2)^m * ‖finiteModeCoherentEvaluation b α u z‖^2)) =
      (ENNReal.ofReal ((α^2)^m))⁻¹ * ∑' p,
        ENNReal.ofReal (Spatial.Analysis.coherentRadialOccupationFactor m p *
          ‖finiteModeFockFactorization b u p‖^2) :=
  Spatial.Analysis.coherentOccupationEvaluation_radial_lintegral_scaled m α hα (finiteModeFockFactorization b u)

/-- Exact physical first moment, with the unchanged maximal annihilator
and its domain proved from the source partial-number-half criterion. -/
theorem finiteModeCoherentEvaluation_first_moment (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson)
    (j : Fin d) (α : ℝ) (hα : 0 < α) (u : BosonicFockSpace)
    (hu : Summable (fun p : Fin d → ℕ => ((∑ k, p k):ℝ) * ‖finiteModeFockFactorization b u p‖^2)) :
    Integrable (fun z : Fin d → ℂ => z j * Complex.ofReal (‖finiteModeCoherentEvaluation b α u z‖^2)) volume ∧
    ((α^2/Real.pi)^d:ℂ) * (∫ z : Fin d → ℂ, z j * Complex.ofReal (‖finiteModeCoherentEvaluation b α u z‖^2)) =
      (α:ℂ)⁻¹ * ⟪u,ordinaryAnnihilation (b (Sum.inl j)) (finiteModeAnnihilationInput b u hu j)⟫_ℂ := by
  have he := Spatial.Analysis.coherentOccupationEvaluation_first_moment_scaled j α hα
    (finiteModeFockFactorization b u) hu
  rw [← finiteModeFockFactorization_partial_annihilation_pairing b u hu j] at he
  exact he

private theorem occupation_block_partial_series_iff
    (w : (Fin d → ℕ) → ℝ) (C : (Fin d → ℕ) → lp (fun _ : J →₀ ℕ => ℂ) 2)
    (hw : ∀ p, 0 ≤ w p) :
    Summable (fun pq : (Fin d → ℕ) × (J →₀ ℕ) => w pq.1 * ‖C pq.1 pq.2‖^2) ↔
      Summable (fun p => w p * ‖C p‖^2) := by
  constructor
  · intro hs
    have ho := ((summable_prod_of_nonneg
      (fun pq => mul_nonneg (hw pq.1) (sq_nonneg ‖C pq.1 pq.2‖))).mp hs).2
    have hq (p : Fin d → ℕ) : HasSum (fun q : J →₀ ℕ => ‖C p q‖^2) (‖C p‖^2) := by
      simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using
        lp.hasSum_norm (by norm_num : 0 < (2:ℝ≥0∞).toReal) (C p)
    convert ho using 1
    funext p
    change w p * ‖C p‖^2 = ∑' q : J →₀ ℕ, w p * ‖C p q‖^2
    rw [(hq p).summable.tsum_mul_left,(hq p).tsum_eq]
  · exact occupation_block_partial_series w C hw

/-- The existing finite-mode number-form domain with residual weight zero
is exactly the source partial-number-half domain, on the original Fock space. -/
theorem finiteMode_partial_number_domain_iff
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (u : BosonicFockSpace) :
    StrongCoupling.Oscillator.HasFiniteTotalNumber (fun _ : J →₀ ℕ => 0) (finiteModeCoordinateUnitary b u) ↔
      Summable (fun p : Fin d → ℕ => ((∑ k, p k):ℝ) * ‖finiteModeFockFactorization b u p‖^2) := by
  have hcoef (pq : (Fin d → ℕ) × (J →₀ ℕ)) : finiteModeCoordinateUnitary b u pq =
      complementOccupationCoordinates b (finiteModeFockFactorization b u pq.1) pq.2 := by
    rcases pq with ⟨p,q⟩
    rw [finiteModeCoordinateUnitary_apply,finiteModeFockFactorization_coefficient]
  unfold StrongCoupling.Oscillator.HasFiniteTotalNumber StrongCoupling.Oscillator.finiteModeNumber
  simp_rw [add_zero,hcoef]
  have he := occupation_block_partial_series_iff (fun p : Fin d → ℕ => ((∑ k, p k):ℝ))
    (fun p => complementOccupationCoordinates b (finiteModeFockFactorization b u p))
    (fun p => Finset.sum_nonneg (fun k _ => Nat.cast_nonneg (p k)))
  simpa only [LinearIsometryEquiv.norm_map,Nat.cast_sum] using he

/-- The source first moment on the existing partial-number form domain,
with an explicit witness for the original maximal annihilator domain. -/
theorem finiteModeCoherentEvaluation_first_moment_on_domain
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (j : Fin d) (α : ℝ) (hα : 0 < α)
    (u : BosonicFockSpace)
    (hu : StrongCoupling.Oscillator.HasFiniteTotalNumber (fun _ : J →₀ ℕ => 0) (finiteModeCoordinateUnitary b u)) :
    ∃ ha : u ∈ (ordinaryAnnihilation (b (Sum.inl j))).domain,
      Integrable (fun z : Fin d → ℂ => z j * Complex.ofReal (‖finiteModeCoherentEvaluation b α u z‖^2)) volume ∧
      ((α^2/Real.pi)^d:ℂ) * (∫ z : Fin d → ℂ, z j * Complex.ofReal (‖finiteModeCoherentEvaluation b α u z‖^2)) =
        (α:ℂ)⁻¹ * ⟪u,ordinaryAnnihilation (b (Sum.inl j)) ⟨u,ha⟩⟫_ℂ := by
  let hp := (finiteMode_partial_number_domain_iff b u).mp hu
  refine ⟨(finiteModeAnnihilationInput b u hp j).property, ?_⟩
  exact finiteModeCoherentEvaluation_first_moment b j α hα u hp

theorem finiteModeCoherentEvaluation_basis
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (α : ℝ)
    (p : Fin d → ℕ) (q : J →₀ ℕ) (z : Fin d → ℂ) :
    finiteModeCoherentEvaluation b α (finiteModeBlockFamily b p q) z =
      Spatial.Analysis.finiteGaussianOccupationAmplitude p (α • z) •
        (complementOccupationCoordinates b).symm (lp.single 2 q 1) := by
  unfold finiteModeCoherentEvaluation
  rw [finiteModeFockFactorization_basis,Spatial.Analysis.coherentOccupationEvaluation_single]

/-- The bounded residual-operator identity on the actual complementary Fock
space, preserving the source's exact partial-number domain. -/
theorem finiteModeCoherentEvaluation_residual_first_moment
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (j : Fin d) (α : ℝ) (hα : 0 < α)
    (A : complementOccupationFock b →L[ℂ] complementOccupationFock b) (u : BosonicFockSpace)
    (hu : StrongCoupling.Oscillator.HasFiniteTotalNumber (fun _ : J →₀ ℕ => 0) (finiteModeCoordinateUnitary b u)) :
    Integrable (fun z : Fin d → ℂ => z j *
      ⟪finiteModeCoherentEvaluation b α u z,A (finiteModeCoherentEvaluation b α u z)⟫_ℂ) volume ∧
    ((α^2/Real.pi)^d:ℂ) * (∫ z : Fin d → ℂ, z j *
      ⟪finiteModeCoherentEvaluation b α u z,A (finiteModeCoherentEvaluation b α u z)⟫_ℂ) =
      (α:ℂ)⁻¹ * ∑' p, (Real.sqrt (p j+1:ℕ):ℂ) *
        ⟪finiteModeFockFactorization b u p,
          A (finiteModeFockFactorization b u (Function.update p j (p j+1)))⟫_ℂ :=
  Spatial.Analysis.coherentOccupationEvaluation_residual_first_moment_scaled j α hα A
    (finiteModeFockFactorization b u) ((finiteMode_partial_number_domain_iff b u).mp hu)

/-- The canonical residual Hilbert-sum annihilation vector is the unchanged
original maximal annihilator under the actual Fock factorization. -/
theorem finiteModeFockFactorization_annihilation_vector
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (u : BosonicFockSpace)
    (hu : Summable (fun p : Fin d → ℕ => ((∑ k, p k):ℝ) * ‖finiteModeFockFactorization b u p‖^2))
    (j : Fin d) :
    finiteModeFockFactorization b (ordinaryAnnihilation (b (Sum.inl j)) (finiteModeAnnihilationInput b u hu j)) =
      Spatial.Analysis.coherentOccupationAnnihilationVector j (finiteModeFockFactorization b u) hu := by
  apply lp.ext
  funext p
  rw [finiteModeFockFactorization_partial_annihilation,
    Spatial.Analysis.coherentOccupationAnnihilationVector_apply]

end Spatial.Bosons

end
end

section

/-! Exact finite and residual occupation support of the original hard-sector
cutoff state under its original finite-mode Fock factorization. -/
noncomputable section
open scoped BigOperators InnerProductSpace Classical
namespace Spatial.Bosons
variable {J : Type*} {d : ℕ}

/-- A coefficient of an actual high-particle occupation vector vanishes. -/
theorem occupation_coordinate_eq_zero_of_sector_support
    (b : HilbertBasis J ℂ OneBoson) (N : ℕ) (u : BosonicFockSpace)
    (hu : ∀ r : ℕ, N < r → u r = 0) (m : J →₀ ℕ)
    (hm : N < m.sum (fun _ k => k)) :
    (occupationFockHilbertBasis b).repr u m = 0 := by
  rw [occupation_coordinate_sector b (m.sum (fun _ k => k)) ⟨m,rfl⟩ u,hu _ hm,inner_zero_right]

/-- The joint coefficient retains the exact total particle cutoff. -/
theorem finiteModeFockFactorization_coefficient_eq_zero_of_sector_support
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (N : ℕ) (u : BosonicFockSpace)
    (hu : ∀ r : ℕ, N < r → u r = 0) (p : Fin d → ℕ) (q : J →₀ ℕ)
    (hpq : N < (∑ i, p i)+q.sum (fun _ k => k)) :
    complementOccupationCoordinates b (finiteModeFockFactorization b u p) q = 0 := by
  rw [← finiteModeFockFactorization_coefficient]
  apply occupation_coordinate_eq_zero_of_sector_support b N u hu
  simpa only [finiteModeOccupation_particle_number] using hpq

/-- Only the finitely many mode occupations of total degree at most N survive. -/
theorem finiteModeFockFactorization_eq_zero_of_sector_support
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (N : ℕ) (u : BosonicFockSpace)
    (hu : ∀ r : ℕ, N < r → u r = 0) (p : Fin d → ℕ) (hp : N < ∑ i, p i) :
    finiteModeFockFactorization b u p = 0 := by
  apply (complementOccupationCoordinates b).injective
  rw [map_zero]
  apply lp.ext
  funext q
  exact finiteModeFockFactorization_coefficient_eq_zero_of_sector_support b N u hu p q
    (lt_of_lt_of_le hp (Nat.le_add_right _ _))

private def boundedModeOccupationEmbedding (d N : ℕ) :
    (Fin d → Fin (N+1)) ↪ (Fin d → ℕ) where
  toFun p i := p i
  inj' := by
    intro p q h
    funext i
    apply Fin.ext
    exact congrFun h i

/-- The precise finite set in the hard-cutoff coherent polynomial. -/
def finiteModeHardOccupations (d N : ℕ) : Finset (Fin d → ℕ) :=
  (Finset.univ.map (boundedModeOccupationEmbedding d N)).filter (fun p => ∑ i, p i ≤ N)

@[simp] theorem mem_finiteModeHardOccupations (N : ℕ) (p : Fin d → ℕ) :
    p ∈ finiteModeHardOccupations d N ↔ (∑ i, p i) ≤ N := by
  simp only [finiteModeHardOccupations,Finset.mem_filter]
  constructor
  · exact fun h => h.2
  · intro hp
    refine ⟨?_,hp⟩
    let q : Fin d → Fin (N+1) := fun i => ⟨p i,Nat.lt_succ_of_le
      ((Finset.single_le_sum (fun j _ => Nat.zero_le (p j)) (Finset.mem_univ i)).trans hp)⟩
    exact Finset.mem_map.mpr ⟨q,Finset.mem_univ q,rfl⟩

theorem finiteModeHardOccupations_card_le (d N : ℕ) :
    (finiteModeHardOccupations d N).card ≤ (N+1)^d := by
  calc
    _ ≤ (Finset.univ.map (boundedModeOccupationEmbedding d N)).card := Finset.card_filter_le _ _
    _ = _ := by simp

/-- The fixed point of the original cutoff has exactly the finite support above. -/
theorem finiteModeFockFactorization_eq_zero_of_cutoff
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (N : ℕ) (u : BosonicFockSpace)
    (hu : cutoff Sector N u = u) (p : Fin d → ℕ)
    (hp : p ∉ finiteModeHardOccupations d N) :
    finiteModeFockFactorization b u p = 0 := by
  have hz (r : ℕ) (hr : N < r) : u r = 0 := by
    have h := congrArg (fun v : BosonicFockSpace => v r) hu
    rw [cutoff_apply,ite_eq_right (by omega : ¬r ≤ N)] at h
    exact h.symm
  exact finiteModeFockFactorization_eq_zero_of_sector_support b N u hz p
    (Nat.lt_of_not_ge (fun h => hp ((mem_finiteModeHardOccupations N p).mpr h)))

/-- The actual coherent coefficient of the original cutoff state is the
genuinely finite polynomial, at the exact alpha scaling. -/
theorem finiteModeCoherentEvaluation_eq_finite_of_cutoff
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (N : ℕ) (u : BosonicFockSpace)
    (hu : cutoff Sector N u = u) (α : ℝ) (z : Fin d → ℂ) :
    finiteModeCoherentEvaluation b α u z =
      Spatial.Analysis.finiteCoherentExpansion (finiteModeHardOccupations d N)
        (fun p => finiteModeFockFactorization b u p) (α • z) := by
  unfold finiteModeCoherentEvaluation Spatial.Analysis.coherentOccupationEvaluation
    Spatial.Analysis.finiteCoherentExpansion
  apply tsum_eq_sum
  intro p hp
  rw [finiteModeFockFactorization_eq_zero_of_cutoff b N u hu p hp,smul_zero]

end Spatial.Bosons

end
end
