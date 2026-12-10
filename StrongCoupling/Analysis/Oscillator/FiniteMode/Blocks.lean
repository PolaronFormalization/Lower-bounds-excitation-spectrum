module

public import StrongCoupling.Analysis.Oscillator.FiniteMode.Products

/-!
# Isometric one-mode blocks in joint occupation coordinates
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
open scoped ENNReal InnerProductSpace Classical

namespace StrongCoupling.Oscillator

variable {M : ℕ} {J : Type*}

/-- Slice coordinates oriented to insert a selected mode. -/
def modeBlockUnitary (i : Fin M) :
    NestedSliceCoordinates (({k : Fin M // k ≠ i} → ℕ) × J) ≃ₗᵢ[ℂ] FiniteModeCoordinates M J :=
  oneModeSliceUnitary.symm.trans (relabelCoordinates (splitModeIndex i)).symm

/-- Insert a one-mode vector with all other occupation coordinates fixed. -/
def modeBlockVector (i : Fin M) (q : ({k : Fin M // k ≠ i} → ℕ) × J)
    (z : OneModeCoordinates) : FiniteModeCoordinates M J :=
  modeBlockUnitary i (lp.single 2 q z)

/-- The block insertion is isometric in its one-mode vector. -/
theorem modeBlockVector_norm (i : Fin M) (q : ({k : Fin M // k ≠ i} → ℕ) × J)
    (z : OneModeCoordinates) : ‖modeBlockVector i q z‖ = ‖z‖ := by
  rw [modeBlockVector, LinearIsometryEquiv.norm_map, lp.norm_single (by norm_num)]

/-- Different blocks are orthogonal. Within a block insertion preserves the inner product. -/
theorem modeBlockVector_inner (i : Fin M) (q q' : ({k : Fin M // k ≠ i} → ℕ) × J)
    (z z' : OneModeCoordinates) :
    inner ℂ (modeBlockVector i q z) (modeBlockVector i q' z') =
      if q = q' then inner ℂ z z' else 0 := by
  rw [modeBlockVector, modeBlockVector, LinearIsometryEquiv.inner_map_map, lp.inner_single_left]
  by_cases h : q = q'
  · subst q'
    simp
  · simp [lp.single_apply, h]

/-- Coefficients of an arbitrary one-mode vector in a fixed block. -/
theorem modeBlockVector_coefficient (i : Fin M)
    (q : ({k : Fin M // k ≠ i} → ℕ) × J) (z : OneModeCoordinates)
    (p : (Fin M → ℕ) × J) :
    modeBlockVector i q z p =
      if ((fun k : {k : Fin M // k ≠ i} => p.1 k), p.2) = q then z (p.1 i) else 0 := by
  have he : oneModeSliceUnitary
      (relabelCoordinates (splitModeIndex i) (modeBlockVector i q z)) = lp.single 2 q z := by
    simp only [modeBlockVector, modeBlockUnitary, LinearIsometryEquiv.trans_apply,
      LinearIsometryEquiv.apply_symm_apply]
  have hx := congrArg (fun f : NestedSliceCoordinates (({k : Fin M // k ≠ i} → ℕ) × J) =>
    f ((fun k : {k : Fin M // k ≠ i} => p.1 k), p.2) (p.1 i)) he
  change modeBlockVector i q z ((splitModeIndex i).symm
    (((fun k : {k : Fin M // k ≠ i} => p.1 k), p.2), p.1 i)) = _ at hx
  have hinv : (splitModeIndex (J := J) i).symm
      (((fun k : {k : Fin M // k ≠ i} => p.1 k), p.2), p.1 i) = p :=
    (splitModeIndex (J := J) i).symm_apply_apply p
  rw [hinv] at hx
  by_cases h : ((fun k : {k : Fin M // k ≠ i} => p.1 k), p.2) = q
  · simpa [lp.single_apply, h] using hx
  · simpa [lp.single_apply, h] using hx

/-- A product profile determines the joint vector uniquely. -/
theorem product_profile_unique {f : Fin M → OneModeCoordinates} {j : J}
    {u v : FiniteModeCoordinates M J} (hu : HasModeProductCoefficients f j u)
    (hv : HasModeProductCoefficients f j v) : u = v := by
  apply lp.ext
  funext p
  exact (hu p.1 p.2).trans (hv p.1 p.2).symm

/-- A fixed block has an arbitrary one-mode factor and basis vectors in every other mode. -/
theorem modeBlockVector_profile (i : Fin M) (m : Fin M → ℕ) (j : J) (z : OneModeCoordinates) :
    HasModeProductCoefficients (Function.update (fun l => lp.single 2 (m l) (1 : ℂ)) i z) j
      (modeBlockVector i ((fun l : {l : Fin M // l ≠ i} => m l), j) z) := by
  intro p k
  rw [modeBlockVector_coefficient]
  rw [← Finset.mul_prod_erase Finset.univ
    (fun l => Function.update (fun l => lp.single 2 (m l) (1 : ℂ)) i z l (p l)) (Finset.mem_univ i)]
  rw [Function.update_self]
  have hp : (∏ l ∈ Finset.univ.erase i,
      Function.update (fun l => lp.single 2 (m l) (1 : ℂ)) i z l (p l)) =
      ∏ l ∈ Finset.univ.erase i, (lp.single 2 (m l) (1 : ℂ) : OneModeCoordinates) (p l) := by
    apply Finset.prod_congr rfl
    intro l hl
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
  rw [hp]
  by_cases hq : ((fun l : {l : Fin M // l ≠ i} => p l), k) =
      ((fun l : {l : Fin M // l ≠ i} => m l), j)
  · have hk : k = j := congrArg Prod.snd hq
    have hprod : (∏ l ∈ Finset.univ.erase i,
        (lp.single 2 (m l) (1 : ℂ) : OneModeCoordinates) (p l)) = 1 := by
      apply Finset.prod_eq_one
      intro l hl
      have he := congrArg (fun q : ({l : Fin M // l ≠ i} → ℕ) × J =>
        q.1 ⟨l, Finset.ne_of_mem_erase hl⟩) hq
      rw [show p l = m l from he]
      simp
    rw [ite_eq_left hq, ite_eq_left hk, hprod]
    ring
  · by_cases hk : k = j
    · have hfun : (fun l : {l : Fin M // l ≠ i} => p l) ≠
          (fun l : {l : Fin M // l ≠ i} => m l) := fun h => hq (Prod.ext h hk)
      obtain ⟨l, hl⟩ : ∃ l : {l : Fin M // l ≠ i}, p l ≠ m l := by
        by_contra h
        apply hfun
        funext l
        exact not_ne_iff.mp (not_exists.mp h l)
      have hprod : (∏ l ∈ Finset.univ.erase i,
          (lp.single 2 (m l) (1 : ℂ) : OneModeCoordinates) (p l)) = 0 := by
        apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨l.property, Finset.mem_univ l.val⟩)
        simp [lp.single_apply, hl]
      rw [ite_eq_right hq, ite_eq_left hk, hprod]
      ring
    · rw [ite_eq_right hq, ite_eq_right hk, zero_mul]

/-- Replacing the selected factor preserves every other transformed factor. -/
theorem finiteModeDilation_modeBlock_profile (κ : Fin M → ℝ) (hκ : ∀ l, κ l < 1)
    (i : Fin M) (m : Fin M → ℕ) (j : J) (z : OneModeCoordinates) :
    HasModeProductCoefficients
      (Function.update (fun l => oneModeDilationUnitary (κ l) (hκ l) (lp.single 2 (m l) (1 : ℂ)))
        i (oneModeDilationUnitary (κ i) (hκ i) z)) j
      (finiteModeDilationUnitary κ hκ (modeBlockVector i ((fun l : {l : Fin M // l ≠ i} => m l), j) z)) := by
  have h := finiteModeDilation_product_profile κ hκ _ j _ (modeBlockVector_profile i m j z)
  have hf : (fun l => oneModeDilationUnitary (κ l) (hκ l)
      (Function.update (fun l => lp.single 2 (m l) (1 : ℂ)) i z l)) =
      Function.update (fun l => oneModeDilationUnitary (κ l) (hκ l) (lp.single 2 (m l) (1 : ℂ)))
        i (oneModeDilationUnitary (κ i) (hκ i) z) := by
    funext l
    by_cases hl : l = i
    · subst l
      simp
    · simp [hl]
  rw [hf] at h
  exact h

/-- Unitarity reduces transformed block pairings to inner products of single coordinates. -/
theorem finiteModeDilation_modeBlock_inner (κ : Fin M → ℝ) (hκ : ∀ l, κ l < 1)
    (i : Fin M) (q q' : ({l : Fin M // l ≠ i} → ℕ) × J) (z z' : OneModeCoordinates) :
    inner ℂ (finiteModeDilationUnitary κ hκ (modeBlockVector i q z))
      (finiteModeDilationUnitary κ hκ (modeBlockVector i q' z')) =
      if q = q' then inner ℂ z z' else 0 := by
  rw [LinearIsometryEquiv.inner_map_map, modeBlockVector_inner]

end StrongCoupling.Oscillator
