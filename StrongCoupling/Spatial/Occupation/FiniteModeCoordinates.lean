import StrongCoupling.Analysis.Oscillator.FiniteMode.Dilation
import StrongCoupling.Analysis.Oscillator.OneMode.Slices
import StrongCoupling.Spatial.Fock.Fields
import StrongCoupling.Spatial.Occupation.OccupationFactorization

/-!
# Finite Mode Coordinates
-/

section

/-! The original square-root number graph on the actual complementary Fock
factor, identified with its right occupation coordinates. -/
noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace BigOperators ENNReal Classical
namespace Spatial.Bosons
variable {J : Type*} {d : ℕ}

def complementOccupationIndex (q : J →₀ ℕ) : Fin d ⊕ J →₀ ℕ :=
  (finiteModeOccupationEquiv d J).symm (0,q)

lemma complementOccupationIndex_injective :
    Function.Injective (complementOccupationIndex (d := d) (J := J)) := by
  intro q q' h
  have hh := congrArg (finiteModeOccupationEquiv d J) h
  simpa only [complementOccupationIndex,Equiv.apply_symm_apply,Prod.mk.injEq,true_and] using hh

lemma complementOccupationIndex_range (m : Fin d ⊕ J →₀ ℕ) :
    m ∈ Set.range (complementOccupationIndex (d := d)) ↔ (finiteModeOccupationEquiv d J m).1 = 0 := by
  constructor
  · rintro ⟨q,rfl⟩
    simp only [complementOccupationIndex,Equiv.apply_symm_apply]
  · intro h
    refine ⟨(finiteModeOccupationEquiv d J m).2,?_⟩
    change (finiteModeOccupationEquiv d J).symm (0,(finiteModeOccupationEquiv d J m).2) = m
    rw [← h,Prod.mk.eta,Equiv.symm_apply_apply]

lemma complementOccupationCoordinates_embedding (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson)
    (u : complementOccupationFock b) :
    finiteModeBlockMap b 0 (complementOccupationCoordinates b u) = u.val := by
  have hh := congrArg Subtype.val ((finiteModeBlockMap b 0).equivRange.apply_symm_apply u)
  exact hh

lemma finiteModeFockFactorization_right (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson)
    (u : complementOccupationFock b) :
    finiteModeFockFactorization b u.val = lp.single 2 0 u := by
  apply (finiteModeFockFactorization b).symm.injective
  rw [LinearIsometryEquiv.symm_apply_apply]
  change _ = (finiteModeOccupationHilbertSum b).linearIsometryEquiv.symm _
  rw [IsHilbertSum.linearIsometryEquiv_symm_apply_single]
  exact (complementOccupationCoordinates_embedding b u).symm

/-- The actual full-Fock coefficients have support exactly in the zero-left
block, and agree there with the complementary coordinates. -/
theorem complementOccupation_coefficient (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson)
    (u : complementOccupationFock b) (m : Fin d ⊕ J →₀ ℕ) :
    (occupationFockHilbertBasis b).repr u.val m =
      if (finiteModeOccupationEquiv d J m).1 = 0 then
        complementOccupationCoordinates b u (finiteModeOccupationEquiv d J m).2 else 0 := by
  let p := (finiteModeOccupationEquiv d J m).1
  let q := (finiteModeOccupationEquiv d J m).2
  have hb : finiteModeFockFactorization b (occupationFockVector b m) =
      lp.single 2 p ((complementOccupationCoordinates b).symm (lp.single 2 q 1)) := by
    have h := finiteModeFockFactorization_basis b p q
    simpa only [finiteModeBlockFamily,p,q,Prod.mk.eta,Equiv.symm_apply_apply] using h
  rw [(occupationFockHilbertBasis b).repr_apply_apply,occupationFockHilbertBasis_apply,
    ← (finiteModeFockFactorization b).inner_map_map,hb,finiteModeFockFactorization_right,lp.inner_single_left]
  change _ = if p = 0 then complementOccupationCoordinates b u q else 0
  by_cases hp : p = 0
  · rw [hp,lp.single_apply_self,ite_eq_left rfl,
      ← (complementOccupationCoordinates b).inner_map_map,LinearIsometryEquiv.apply_symm_apply,
      lp.inner_single_left]
    simp
  · rw [lp.single_apply_ne _ _ _ hp,inner_zero_right,ite_eq_right hp]

lemma complementOccupation_coefficient_index (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson)
    (u : complementOccupationFock b) (q : J →₀ ℕ) :
    (occupationFockHilbertBasis b).repr u.val (complementOccupationIndex (d := d) q) =
      complementOccupationCoordinates b u q := by
  rw [complementOccupation_coefficient]
  simp only [complementOccupationIndex,Equiv.apply_symm_apply,ite_true]

lemma complementOccupationIndex_particle_number (q : J →₀ ℕ) :
    (complementOccupationIndex (d := d) q).sum (fun _ k => k) = q.sum (fun _ k => k) := by
  simpa only [complementOccupationIndex,Pi.zero_apply,Finset.sum_const_zero,zero_add] using
    finiteModeOccupation_particle_number (0 : Fin d → ℕ) q

/-- Parseval for the actual unscaled square-root number operator. -/
theorem occupationNumberHalf_hasSum {K : Type*} (b : HilbertBasis K ℂ OneBoson)
    (u : (numberPower Sector (1/2)).domain) :
    HasSum (fun m : K →₀ ℕ => ((m.sum (fun _ k => k) : ℕ) : ℝ)*‖(occupationFockHilbertBasis b).repr u.val m‖^2)
      (‖numberPower Sector (1/2) u‖^2) := by
  have hs : HasSum (fun m => ‖(occupationFockHilbertBasis b).repr (numberPower Sector (1/2) u) m‖^2)
      (‖numberPower Sector (1/2) u‖^2) := by
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two,(occupationFockHilbertBasis b).repr.norm_map] using
      lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
        ((occupationFockHilbertBasis b).repr (numberPower Sector (1/2) u))
  have ht (m : K →₀ ℕ) : ‖(occupationFockHilbertBasis b).repr (numberPower Sector (1/2) u) m‖^2 =
      ((m.sum (fun _ k => k) : ℕ) : ℝ)*‖(occupationFockHilbertBasis b).repr u.val m‖^2 := by
    rw [numberHalf_occupation_coordinate,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),mul_pow,
      rpow_square _ _ (Nat.cast_nonneg _)]
    norm_num
  simpa only [ht] using hs

private lemma complement_number_weight_zero (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson)
    (u : complementOccupationFock b) (m : Fin d ⊕ J →₀ ℕ)
    (hm : m ∉ Set.range (complementOccupationIndex (d := d))) :
    ((m.sum (fun _ k => k) : ℕ) : ℝ)*‖(occupationFockHilbertBasis b).repr u.val m‖^2 = 0 := by
  have hp : (finiteModeOccupationEquiv d J m).1 ≠ 0 :=
    fun h => hm ((complementOccupationIndex_range m).2 h)
  rw [complementOccupation_coefficient,ite_eq_right hp]
  simp

theorem complementNumberHalf_domain_iff (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson)
    (u : complementOccupationFock b) :
    u.val ∈ (numberPower Sector (1/2)).domain ↔
      Summable (fun q : J →₀ ℕ => ((q.sum (fun _ k => k) : ℕ) : ℝ)*‖complementOccupationCoordinates b u q‖^2) := by
  rw [phononNumberHalf_domain_occupation_iff b]
  have hh := complementOccupationIndex_injective (d := d) (J := J) |>.summable_iff
    (complement_number_weight_zero b u)
  simpa only [Function.comp_def,complementOccupationIndex_particle_number,
    complementOccupation_coefficient_index] using hh.symm

/-- Exact literal number-form value on the physical complementary factor. -/
theorem complementNumberHalf_hasSum (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson)
    (u : complementOccupationFock b) (hu : u.val ∈ (numberPower Sector (1/2)).domain) :
    HasSum (fun q : J →₀ ℕ => ((q.sum (fun _ k => k) : ℕ) : ℝ)*‖complementOccupationCoordinates b u q‖^2)
      (‖numberPower Sector (1/2) ⟨u.val,hu⟩‖^2) := by
  have hh := (complementOccupationIndex_injective (d := d) (J := J)).hasSum_iff
    (a := ‖numberPower Sector (1/2) ⟨u.val,hu⟩‖^2) (complement_number_weight_zero b u)
  have hs := hh.2 (occupationNumberHalf_hasSum b ⟨u.val,hu⟩)
  simpa only [Function.comp_def,complementOccupationIndex_particle_number,
    complementOccupation_coefficient_index] using hs

end Spatial.Bosons

end
end

section

/-! Joint finite-mode coordinates on the original Fock space and number domain. -/

noncomputable section
open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace Spatial.Bosons

variable {K : Type*} {M : ℕ}

/-- Joint occupation coordinates, on the original Fock carrier. -/
def finiteModeCoordinateUnitary (b : HilbertBasis (Fin M ⊕ K) ℂ OneBoson) :
    BosonicFockSpace ≃ₗᵢ[ℂ] StrongCoupling.Oscillator.FiniteModeCoordinates M (K →₀ ℕ) :=
  (occupationFockHilbertBasis b).repr.trans
    (StrongCoupling.Oscillator.relabelCoordinates (finiteModeOccupationEquiv M K))

@[simp] theorem finiteModeCoordinateUnitary_apply (b : HilbertBasis (Fin M ⊕ K) ℂ OneBoson)
    (u : BosonicFockSpace) (p : (Fin M → ℕ) × (K →₀ ℕ)) :
    finiteModeCoordinateUnitary b u p =
      (occupationFockHilbertBasis b).repr u ((finiteModeOccupationEquiv M K).symm p) := rfl

private theorem finiteMode_number_term (b : HilbertBasis (Fin M ⊕ K) ℂ OneBoson)
    (u : BosonicFockSpace) (p : (Fin M → ℕ) × (K →₀ ℕ)) :
    (StrongCoupling.Oscillator.finiteModeNumber (fun q : K →₀ ℕ => q.sum (fun _ n => n)) p : ℝ) *
      ‖finiteModeCoordinateUnitary b u p‖ ^ 2 =
    ((((finiteModeOccupationEquiv M K).symm p).sum (fun _ n => n) : ℕ) : ℝ) *
      ‖(occupationFockHilbertBasis b).repr u ((finiteModeOccupationEquiv M K).symm p)‖ ^ 2 := by
  rw [finiteModeCoordinateUnitary_apply]
  congr 1
  exact congrArg (fun n : ℕ => (n : ℝ))
    (finiteModeOccupation_particle_number p.1 p.2).symm

/-- The joint coefficient domain is exactly the original unscaled N-half domain. -/
theorem finiteModeCoordinateUnitary_number_domain (b : HilbertBasis (Fin M ⊕ K) ℂ OneBoson)
    (u : BosonicFockSpace) :
    u ∈ (numberPower Sector (1/2)).domain ↔
      StrongCoupling.Oscillator.HasFiniteTotalNumber (fun q : K →₀ ℕ => q.sum (fun _ n => n))
        (finiteModeCoordinateUnitary b u) := by
  rw [phononNumberHalf_domain_occupation_iff b]
  unfold StrongCoupling.Oscillator.HasFiniteTotalNumber
  simp_rw [finiteMode_number_term]
  change Summable (fun m : Fin M ⊕ K →₀ ℕ => ((m.sum (fun _ n => n) : ℕ) : ℝ) *
      ‖(occupationFockHilbertBasis b).repr u m‖ ^ 2) ↔
    Summable ((fun m : Fin M ⊕ K →₀ ℕ => ((m.sum (fun _ n => n) : ℕ) : ℝ) *
      ‖(occupationFockHilbertBasis b).repr u m‖ ^ 2) ∘ (finiteModeOccupationEquiv M K).symm)
  exact ((finiteModeOccupationEquiv M K).symm.summable_iff
    (f := fun m : Fin M ⊕ K →₀ ℕ => ((m.sum (fun _ n => n) : ℕ) : ℝ) *
      ‖(occupationFockHilbertBasis b).repr u m‖ ^ 2)).symm

/-- The number form has its literal original operator value in joint coordinates. -/
theorem finiteModeCoordinateUnitary_number_hasSum (b : HilbertBasis (Fin M ⊕ K) ℂ OneBoson)
    (u : (numberPower Sector (1/2)).domain) :
    HasSum (fun p : (Fin M → ℕ) × (K →₀ ℕ) =>
      (StrongCoupling.Oscillator.finiteModeNumber (fun q : K →₀ ℕ => q.sum (fun _ n => n)) p : ℝ) *
        ‖finiteModeCoordinateUnitary b u.val p‖ ^ 2)
      (‖numberPower Sector (1/2) u‖ ^ 2) := by
  simp_rw [finiteMode_number_term]
  change HasSum ((fun m : Fin M ⊕ K →₀ ℕ => ((m.sum (fun _ n => n) : ℕ) : ℝ) *
    ‖(occupationFockHilbertBasis b).repr u.val m‖ ^ 2) ∘ (finiteModeOccupationEquiv M K).symm) _
  exact ((finiteModeOccupationEquiv M K).symm.hasSum_iff).mpr (occupationNumberHalf_hasSum b u)

/-- Exact original number-graph squared norm, without rescaling N. -/
theorem finiteModeCoordinateUnitary_number_norm (b : HilbertBasis (Fin M ⊕ K) ℂ OneBoson)
    (u : (numberPower Sector (1/2)).domain) :
    StrongCoupling.Oscillator.finiteModeNumberGraphNormSq
      (fun q : K →₀ ℕ => q.sum (fun _ n => n)) (finiteModeCoordinateUnitary b u.val) =
      ‖u.val‖ ^ 2 + ‖numberPower Sector (1/2) u‖ ^ 2 := by
  unfold StrongCoupling.Oscillator.finiteModeNumberGraphNormSq
  rw [LinearIsometryEquiv.norm_map, (finiteModeCoordinateUnitary_number_hasSum b u).tsum_eq]

/-- The source finite squeezing unitary on the original physical Fock space. -/
def finiteModePhysicalDilation (b : HilbertBasis (Fin M ⊕ K) ℂ OneBoson)
    (κ : Fin M → ℝ) (hκ : ∀ i, κ i < 1) : BosonicFockSpace ≃ₗᵢ[ℂ] BosonicFockSpace :=
  (finiteModeCoordinateUnitary b).trans
    ((StrongCoupling.Oscillator.finiteModeDilationUnitary κ hκ).trans (finiteModeCoordinateUnitary b).symm)

theorem finiteModePhysicalDilation_coordinates (b : HilbertBasis (Fin M ⊕ K) ℂ OneBoson)
    (κ : Fin M → ℝ) (hκ : ∀ i, κ i < 1) (u : BosonicFockSpace) :
    finiteModeCoordinateUnitary b (finiteModePhysicalDilation b κ hκ u) =
      StrongCoupling.Oscillator.finiteModeDilationUnitary κ hκ (finiteModeCoordinateUnitary b u) := by
  simp only [finiteModePhysicalDilation, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.apply_symm_apply]

/-- Bijective preservation of the literal original unscaled square-root number domain. -/
theorem finiteModePhysicalDilation_number_domain (b : HilbertBasis (Fin M ⊕ K) ℂ OneBoson)
    (κ : Fin M → ℝ) (hκ : ∀ i, κ i < 1) (u : BosonicFockSpace) :
    finiteModePhysicalDilation b κ hκ u ∈ (numberPower Sector (1/2)).domain ↔
      u ∈ (numberPower Sector (1/2)).domain := by
  rw [finiteModeCoordinateUnitary_number_domain b, finiteModePhysicalDilation_coordinates,
    StrongCoupling.Oscillator.finiteModeDilation_mem_number_iff, ← finiteModeCoordinateUnitary_number_domain b]

/-- Domain input to the original number operator, not a substituted diagonal operator. -/
def finiteModePhysicalDilationNumberInput (b : HilbertBasis (Fin M ⊕ K) ℂ OneBoson)
    (κ : Fin M → ℝ) (hκ : ∀ i, κ i < 1) (u : (numberPower Sector (1/2)).domain) :
    (numberPower Sector (1/2)).domain :=
  ⟨finiteModePhysicalDilation b κ hκ u.val,
    (finiteModePhysicalDilation_number_domain b κ hκ u.val).mpr u.property⟩

theorem finiteModePhysicalDilation_number_bound (b : HilbertBasis (Fin M ⊕ K) ℂ OneBoson)
    (κ : Fin M → ℝ) (hκ : ∀ i, κ i < 1) (u : (numberPower Sector (1/2)).domain) :
    ‖finiteModePhysicalDilation b κ hκ u.val‖ ^ 2 +
      ‖numberPower Sector (1/2) (finiteModePhysicalDilationNumberInput b κ hκ u)‖ ^ 2 ≤
      (∏ i, max 1 (max (Real.sqrt (1 - κ i)) (Real.sqrt (1 - κ i))⁻¹)) *
        (‖u.val‖ ^ 2 + ‖numberPower Sector (1/2) u‖ ^ 2) := by
  have h := (StrongCoupling.Oscillator.finiteModeDilation_number_bounds
    (fun q : K →₀ ℕ => q.sum (fun _ n => n)) κ hκ (finiteModeCoordinateUnitary b u.val)
      ((finiteModeCoordinateUnitary_number_domain b u.val).mp u.property)).1.2
  have hn := finiteModeCoordinateUnitary_number_norm b (finiteModePhysicalDilationNumberInput b κ hκ u)
  change StrongCoupling.Oscillator.finiteModeNumberGraphNormSq
    (fun q : K →₀ ℕ => q.sum (fun _ n => n))
      (finiteModeCoordinateUnitary b (finiteModePhysicalDilation b κ hκ u.val)) =
    ‖finiteModePhysicalDilation b κ hκ u.val‖ ^ 2 +
      ‖numberPower Sector (1/2) (finiteModePhysicalDilationNumberInput b κ hκ u)‖ ^ 2 at hn
  rw [← finiteModePhysicalDilation_coordinates b κ hκ u.val, hn,
    finiteModeCoordinateUnitary_number_norm b u] at h
  exact h

/-- Exact canonical annihilation coefficients on the entire original number domain,
obtained directly from the existing adjoint pairing and verified basis action. -/
theorem occupation_annihilation_number_coefficient {L : Type*} (b : HilbertBasis L ℂ OneBoson)
    (j : L) (m : L →₀ ℕ) (u : (numberPower Sector (1/2)).domain) :
    (occupationFockHilbertBasis b).repr
      (ordinaryAnnihilation (b j) (ordinaryAnnihilationRootInput (b j) u)) m =
      ((Real.sqrt (m j + 1 : ℝ) : ℝ) : ℂ) *
        (occupationFockHilbertBasis b).repr u.val (m + Finsupp.single j 1) := by
  have hg := occupationFock_creation_graph b m j
  let x : (ordinaryCreation (b j)).domain :=
    ⟨occupationFockVector b m, (ordinaryCreation (b j)).mem_domain_of_mem_graph hg⟩
  have hx := (ordinaryCreation (b j)).mem_graph_snd_inj
    ((ordinaryCreation (b j)).mem_graph x) hg rfl
  have hp := creation_annihilation_pairing
    (sectorCreation ordinarySectorKernel (ordinaryKernel (b j)))
    (sectorAnnihilation ordinarySectorKernel (ordinaryKernel (b j)))
    (sectorCreation_pairing ordinarySectorKernel (ordinaryKernel (b j))) x
    (ordinaryAnnihilationRootInput (b j) u)
  change inner ℂ (ordinaryCreation (b j) x) u.val =
    inner ℂ (occupationFockVector b m)
      (ordinaryAnnihilation (b j) (ordinaryAnnihilationRootInput (b j) u)) at hp
  rw [hx, inner_smul_left, Complex.conj_ofReal] at hp
  rw [(occupationFockHilbertBasis b).repr_apply_apply, occupationFockHilbertBasis_apply]
  conv_rhs => rw [(occupationFockHilbertBasis b).repr_apply_apply, occupationFockHilbertBasis_apply]
  simpa only [Nat.cast_add, Nat.cast_one] using hp.symm

/-- The original creator has the canonical predecessor coefficient on its
whole number domain, including zero-occupation coefficients. -/
theorem occupation_creation_number_coefficient {L : Type*} (b : HilbertBasis L ℂ OneBoson)
    (j : L) (m : L →₀ ℕ) (u : (numberPower Sector (1/2)).domain) :
    (occupationFockHilbertBasis b).repr
      (ordinaryCreation (b j) (ordinaryCreationRootInput (b j) u)) m =
      if m j = 0 then 0 else ((Real.sqrt (m j : ℝ) : ℝ) : ℂ) *
        (occupationFockHilbertBasis b).repr u.val (m - Finsupp.single j 1) := by
  have hg := occupationFock_annihilation_graph b m j
  let x : (ordinaryAnnihilation (b j)).domain :=
    ⟨occupationFockVector b m, (ordinaryAnnihilation (b j)).mem_domain_of_mem_graph hg⟩
  have hx := (ordinaryAnnihilation (b j)).mem_graph_snd_inj
    ((ordinaryAnnihilation (b j)).mem_graph x) hg rfl
  have hp := annihilation_creation_pairing
    (sectorCreation ordinarySectorKernel (ordinaryKernel (b j)))
    (sectorAnnihilation ordinarySectorKernel (ordinaryKernel (b j)))
    (sectorCreation_pairing ordinarySectorKernel (ordinaryKernel (b j))) x
    (ordinaryCreationRootInput (b j) u)
  change inner ℂ (ordinaryAnnihilation (b j) x) u.val =
    inner ℂ (occupationFockVector b m)
      (ordinaryCreation (b j) (ordinaryCreationRootInput (b j) u)) at hp
  rw [hx] at hp
  rw [(occupationFockHilbertBasis b).repr_apply_apply, occupationFockHilbertBasis_apply]
  by_cases hj : m j = 0
  · simp only [ite_eq_left hj, inner_zero_left] at hp ⊢
    exact hp.symm
  · simp only [ite_eq_right hj] at hp ⊢
    rw [inner_smul_left, Complex.conj_ofReal] at hp
    conv_rhs => rw [(occupationFockHilbertBasis b).repr_apply_apply, occupationFockHilbertBasis_apply]
    exact hp.symm

/-- The actual ordinary field is the canonical coordinate a+a† on its
literal original number-half domain, with no core restriction. -/
theorem occupation_field_number_coefficient {L : Type*} (b : HilbertBasis L ℂ OneBoson)
    (j : L) (m : L →₀ ℕ) (u : (ordinaryField (b j)).domain) :
    (occupationFockHilbertBasis b).repr (ordinaryField (b j) u) m =
      ((Real.sqrt (m j + 1 : ℝ) : ℝ) : ℂ) *
        (occupationFockHilbertBasis b).repr u.val (m + Finsupp.single j 1) +
      (if m j = 0 then 0 else ((Real.sqrt (m j : ℝ) : ℝ) : ℂ) *
        (occupationFockHilbertBasis b).repr u.val (m - Finsupp.single j 1)) := by
  rw [ordinaryField_action, map_add]
  change (occupationFockHilbertBasis b).repr
    (ordinaryAnnihilation (b j) (ordinaryAnnihilationRootInput (b j) u)) m +
    (occupationFockHilbertBasis b).repr
    (ordinaryCreation (b j) (ordinaryCreationRootInput (b j) u)) m = _
  exact congrArg₂ (fun a b : ℂ => a + b) (occupation_annihilation_number_coefficient b j m u)
    (occupation_creation_number_coefficient b j m u)

/-- The physical inverse has the actual inverse coordinate action. -/
theorem finiteModePhysicalInverseDilation_coordinates (b : HilbertBasis (Fin M ⊕ K) ℂ OneBoson)
    (κ : Fin M → ℝ) (hκ : ∀ i, κ i < 1) (u : BosonicFockSpace) :
    finiteModeCoordinateUnitary b ((finiteModePhysicalDilation b κ hκ).symm u) =
      (StrongCoupling.Oscillator.finiteModeDilationUnitary κ hκ).symm (finiteModeCoordinateUnitary b u) := by
  apply (StrongCoupling.Oscillator.finiteModeDilationUnitary κ hκ).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  have h := finiteModePhysicalDilation_coordinates b κ hκ ((finiteModePhysicalDilation b κ hκ).symm u)
  rw [LinearIsometryEquiv.apply_symm_apply] at h
  exact h.symm

def finiteModePhysicalInverseNumberInput (b : HilbertBasis (Fin M ⊕ K) ℂ OneBoson)
    (κ : Fin M → ℝ) (hκ : ∀ i, κ i < 1) (u : (numberPower Sector (1/2)).domain) :
    (numberPower Sector (1/2)).domain :=
  ⟨(finiteModePhysicalDilation b κ hκ).symm u.val, by
    apply (finiteModePhysicalDilation_number_domain b κ hκ _).mp
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact u.property⟩

/-- The same product constant bounds the original number graph of the physical inverse. -/
theorem finiteModePhysicalInverseDilation_number_bound (b : HilbertBasis (Fin M ⊕ K) ℂ OneBoson)
    (κ : Fin M → ℝ) (hκ : ∀ i, κ i < 1) (u : (numberPower Sector (1/2)).domain) :
    ‖(finiteModePhysicalDilation b κ hκ).symm u.val‖ ^ 2 +
      ‖numberPower Sector (1/2) (finiteModePhysicalInverseNumberInput b κ hκ u)‖ ^ 2 ≤
      (∏ i, max 1 (max (Real.sqrt (1 - κ i)) (Real.sqrt (1 - κ i))⁻¹)) *
        (‖u.val‖ ^ 2 + ‖numberPower Sector (1/2) u‖ ^ 2) := by
  have h := (StrongCoupling.Oscillator.finiteModeDilation_number_bounds
    (fun q : K →₀ ℕ => q.sum (fun _ n => n)) κ hκ (finiteModeCoordinateUnitary b u.val)
      ((finiteModeCoordinateUnitary_number_domain b u.val).mp u.property)).2.2
  have hn := finiteModeCoordinateUnitary_number_norm b (finiteModePhysicalInverseNumberInput b κ hκ u)
  change StrongCoupling.Oscillator.finiteModeNumberGraphNormSq
    (fun q : K →₀ ℕ => q.sum (fun _ n => n))
      (finiteModeCoordinateUnitary b ((finiteModePhysicalDilation b κ hκ).symm u.val)) =
    ‖(finiteModePhysicalDilation b κ hκ).symm u.val‖ ^ 2 +
      ‖numberPower Sector (1/2) (finiteModePhysicalInverseNumberInput b κ hκ u)‖ ^ 2 at hn
  rw [← finiteModePhysicalInverseDilation_coordinates b κ hκ u.val, hn,
    finiteModeCoordinateUnitary_number_norm b u] at h
  exact h

end Spatial.Bosons

end
end
