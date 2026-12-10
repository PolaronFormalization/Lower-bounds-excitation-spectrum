module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Logic.Equiv.Prod
public import StrongCoupling.Analysis.Oscillator.OneMode.Slices

/-!
# Finite families of dilations and the total number domain
-/

@[expose] public section

set_option autoImplicit false

open scoped ENNReal BigOperators
noncomputable section

namespace StrongCoupling.Oscillator

variable {I K J : Type*} {M : ℕ}

/-- Relabel square-summable coefficients along an equivalence of index sets. -/
def relabelCoordinatesIsometry (e : I ≃ K) :
    lp (fun _ : I => ℂ) 2 →ₗᵢ[ℂ] lp (fun _ : K => ℂ) 2 where
  toLinearMap :=
    { toFun := fun f => ⟨fun k => f (e.symm k), (memℓp_two_iff_summable_sq _).mpr
        (e.symm.summable_iff.mpr ((memℓp_two_iff_summable_sq _).mp f.property))⟩
      map_add' := by intro f g; apply lp.ext; funext k; rfl
      map_smul' := by intro a f; apply lp.ext; funext k; rfl }
  norm_map' f := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [lp_norm_sq_eq_tsum, lp_norm_sq_eq_tsum]
    exact e.symm.tsum_eq (fun i => ‖f i‖ ^ 2)

def relabelCoordinates (e : I ≃ K) :
    lp (fun _ : I => ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : K => ℂ) 2 :=
  LinearIsometryEquiv.ofSurjective (relabelCoordinatesIsometry e) (by
    intro f
    refine ⟨⟨fun i => f (e i), (memℓp_two_iff_summable_sq _).mpr
      (e.summable_iff.mpr ((memℓp_two_iff_summable_sq _).mp f.property))⟩, ?_⟩
    apply lp.ext
    funext k
    exact congrArg (fun i => f i) (e.apply_symm_apply k))

@[simp] theorem relabelCoordinates_apply (e : I ≃ K) (f : lp (fun _ : I => ℂ) 2) (k : K) :
    relabelCoordinates e f k = f (e.symm k) := rfl

abbrev FiniteModeCoordinates (M : ℕ) (J : Type*) := lp (fun _ : (Fin M → ℕ) × J => ℂ) 2

/-- Separate one occupation number from the remaining indices. -/
def splitModeIndex (i : Fin M) : ((Fin M → ℕ) × J) ≃
    (({k : Fin M // k ≠ i} → ℕ) × J) × ℕ :=
  ((Equiv.funSplitAt i ℕ).prodCongr (Equiv.refl J)).trans
    ((Equiv.prodAssoc ℕ ({k : Fin M // k ≠ i} → ℕ) J).trans
      (Equiv.prodComm ℕ (({k : Fin M // k ≠ i} → ℕ) × J)))

@[simp] theorem splitModeIndex_apply (i : Fin M) (m : Fin M → ℕ) (j : J) :
    splitModeIndex i (m, j) = ((fun k : {k : Fin M // k ≠ i} => m k, j), m i) := rfl

/-- The total count is the sum of the selected occupation and the remaining count. -/
theorem sum_modes_split (i : Fin M) (m : Fin M → ℕ) :
    (∑ k, m k) = m i + ∑ k : {k : Fin M // k ≠ i}, m k := by
  classical
  let : Fintype {k : Fin M // k = i} := Subtype.fintype (fun k => k = i)
  let : Subsingleton {k : Fin M // k = i} :=
    ⟨fun a b => Subtype.ext (a.property.trans b.property.symm)⟩
  have h := Fintype.sum_subtype_add_sum_subtype (fun k : Fin M => k = i) m
  change (∑ k : {k : Fin M // k = i}, m k) +
    (∑ k : {k : Fin M // k ≠ i}, m k) = ∑ k, m k at h
  have hi : (∑ k : {k : Fin M // k = i}, m k) = m i :=
    Fintype.sum_subsingleton (fun k : {k : Fin M // k = i} => m k) ⟨i, rfl⟩
  rw [hi] at h
  exact h.symm

/-- The remaining count includes the other selected modes and the external residual count. -/
def remainingNumber (r : J → ℕ) (i : Fin M)
    (p : ({k : Fin M // k ≠ i} → ℕ) × J) : ℕ := (∑ k, p.1 k) + r p.2

def finiteModeNumber (r : J → ℕ) (p : (Fin M → ℕ) × J) : ℕ := (∑ k, p.1 k) + r p.2

theorem finiteModeNumber_split (r : J → ℕ) (i : Fin M) (p : (Fin M → ℕ) × J) :
    finiteModeNumber r p = (splitModeIndex i p).2 + remainingNumber r i (splitModeIndex i p).1 := by
  rcases p with ⟨m, j⟩
  simp only [finiteModeNumber, splitModeIndex_apply, remainingNumber]
  rw [sum_modes_split i m]
  omega

/-- Squeeze the selected mode by relabelling, acting on slices and relabelling back. -/
def finiteModeCoordinateDilation (i : Fin M) (κ : ℝ) (hκ : κ < 1) :
    FiniteModeCoordinates M J ≃ₗᵢ[ℂ] FiniteModeCoordinates M J :=
  (relabelCoordinates (splitModeIndex i)).trans
    ((oneModeSliceDilation κ hκ).trans (relabelCoordinates (splitModeIndex i)).symm)

/-- The total number form domain in joint occupation coordinates. -/
def HasFiniteTotalNumber (r : J → ℕ) (f : FiniteModeCoordinates M J) : Prop :=
  Summable (fun p : (Fin M → ℕ) × J => (finiteModeNumber r p : ℝ) * ‖f p‖ ^ 2)

def finiteModeNumberGraphNormSq (r : J → ℕ) (f : FiniteModeCoordinates M J) : ℝ :=
  ‖f‖ ^ 2 + ∑' p : (Fin M → ℕ) × J, (finiteModeNumber r p : ℝ) * ‖f p‖ ^ 2

private theorem relabel_number_term (r : J → ℕ) (i : Fin M) (f : FiniteModeCoordinates M J)
    (q : (({k : Fin M // k ≠ i} → ℕ) × J) × ℕ) :
    (((q.2 + remainingNumber r i q.1 : ℕ) : ℝ)) *
        ‖relabelCoordinates (splitModeIndex i) f q‖ ^ 2 =
      (finiteModeNumber r ((splitModeIndex i).symm q) : ℝ) *
        ‖f ((splitModeIndex i).symm q)‖ ^ 2 := by
  rw [relabelCoordinates_apply]
  congr 1
  exact congrArg (fun n : ℕ => (n : ℝ))
    (by simpa only [Equiv.apply_symm_apply] using
      (finiteModeNumber_split r i ((splitModeIndex i).symm q)).symm)

/-- Splitting one coordinate preserves the total number form domain. -/
theorem totalNumber_relabel_iff (r : J → ℕ) (i : Fin M) (f : FiniteModeCoordinates M J) :
    HasFiniteSliceNumber (remainingNumber r i) (relabelCoordinates (splitModeIndex i) f) ↔
      HasFiniteTotalNumber r f := by
  rw [hasFiniteSliceNumber_iff]
  simp_rw [relabel_number_term]
  change Summable (fun q => (finiteModeNumber r ((splitModeIndex (J := J) i).symm q) : ℝ) *
    ‖f ((splitModeIndex (J := J) i).symm q)‖ ^ 2) ↔
    Summable (fun p => (finiteModeNumber r p : ℝ) * ‖f p‖ ^ 2)
  change Summable ((fun p : (Fin M → ℕ) × J => (finiteModeNumber r p : ℝ) * ‖f p‖ ^ 2) ∘
    (splitModeIndex (J := J) i).symm) ↔ _
  exact (splitModeIndex (J := J) i).symm.summable_iff
    (f := fun p : (Fin M → ℕ) × J => (finiteModeNumber r p : ℝ) * ‖f p‖ ^ 2)

/-- Relabelling preserves the weighted sum. -/
theorem totalNumber_relabel_norm (r : J → ℕ) (i : Fin M) (f : FiniteModeCoordinates M J)
    (hf : HasFiniteTotalNumber r f) :
    sliceNumberGraphNormSq (remainingNumber r i) (relabelCoordinates (splitModeIndex i) f) =
      finiteModeNumberGraphNormSq r f := by
  rw [sliceNumberGraphNormSq_eq _ _ ((totalNumber_relabel_iff r i f).mpr hf),
    LinearIsometryEquiv.norm_map]
  unfold sliceTotalNumber finiteModeNumberGraphNormSq
  simp_rw [relabel_number_term]
  congr 1
  exact (splitModeIndex (J := J) i).symm.tsum_eq
    (fun p : (Fin M → ℕ) × J => (finiteModeNumber r p : ℝ) * ‖f p‖ ^ 2)

/-- The selected-mode action after splitting coordinates. -/
theorem finiteModeCoordinateDilation_relabel (i : Fin M) (κ : ℝ) (hκ : κ < 1)
    (f : FiniteModeCoordinates M J) :
    relabelCoordinates (splitModeIndex i) (finiteModeCoordinateDilation i κ hκ f) =
      oneModeSliceDilation κ hκ (relabelCoordinates (splitModeIndex i) f) := by
  simp only [finiteModeCoordinateDilation, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.apply_symm_apply]

/-- One-coordinate graph estimate including all residual occupations. -/
theorem finiteModeCoordinateDilation_number_bound (r : J → ℕ) (i : Fin M)
    (κ : ℝ) (hκ : κ < 1) (f : FiniteModeCoordinates M J) (hf : HasFiniteTotalNumber r f) :
    HasFiniteTotalNumber r (finiteModeCoordinateDilation i κ hκ f) ∧
      finiteModeNumberGraphNormSq r (finiteModeCoordinateDilation i κ hκ f) ≤
        max 1 (max (Real.sqrt (1 - κ)) (Real.sqrt (1 - κ))⁻¹) * finiteModeNumberGraphNormSq r f := by
  have h := oneModeSliceDilation_number_bound κ hκ (remainingNumber r i)
    (relabelCoordinates (splitModeIndex i) f) ((totalNumber_relabel_iff r i f).mpr hf)
  have hout : HasFiniteTotalNumber r (finiteModeCoordinateDilation i κ hκ f) := by
    apply (totalNumber_relabel_iff r i _).mp
    rw [finiteModeCoordinateDilation_relabel]
    exact h.1
  refine ⟨hout, ?_⟩
  rw [← finiteModeCoordinateDilation_relabel,
    totalNumber_relabel_norm r i _ hout, totalNumber_relabel_norm r i f hf] at h
  exact h.2

/-- The inverse action in split coordinates. -/
theorem finiteModeCoordinateDilation_inverse_relabel (i : Fin M) (κ : ℝ) (hκ : κ < 1)
    (f : FiniteModeCoordinates M J) :
    relabelCoordinates (splitModeIndex i) ((finiteModeCoordinateDilation i κ hκ).symm f) =
      (oneModeSliceDilation κ hκ).symm (relabelCoordinates (splitModeIndex i) f) := by
  apply (oneModeSliceDilation κ hκ).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  have h := finiteModeCoordinateDilation_relabel i κ hκ
    ((finiteModeCoordinateDilation i κ hκ).symm f)
  rw [LinearIsometryEquiv.apply_symm_apply] at h
  exact h.symm

/-- The inverse coordinate map satisfies the same total number bound. -/
theorem finiteModeCoordinateDilation_inverse_number_bound (r : J → ℕ) (i : Fin M)
    (κ : ℝ) (hκ : κ < 1) (f : FiniteModeCoordinates M J) (hf : HasFiniteTotalNumber r f) :
    HasFiniteTotalNumber r ((finiteModeCoordinateDilation i κ hκ).symm f) ∧
      finiteModeNumberGraphNormSq r ((finiteModeCoordinateDilation i κ hκ).symm f) ≤
        max 1 (max (Real.sqrt (1 - κ)) (Real.sqrt (1 - κ))⁻¹) * finiteModeNumberGraphNormSq r f := by
  have h := oneModeSliceInverseDilation_number_bound κ hκ (remainingNumber r i)
    (relabelCoordinates (splitModeIndex i) f) ((totalNumber_relabel_iff r i f).mpr hf)
  have he : sliceTransform (oneModeDilationUnitary κ hκ).symm (relabelCoordinates (splitModeIndex i) f) =
      relabelCoordinates (splitModeIndex i) ((finiteModeCoordinateDilation i κ hκ).symm f) := by
    rw [finiteModeCoordinateDilation_inverse_relabel]
    exact (sliceTransform_symm_apply _ _).symm
  rw [he] at h
  have hout := (totalNumber_relabel_iff r i _).mp h.1
  refine ⟨hout, ?_⟩
  rw [totalNumber_relabel_norm r i _ hout, totalNumber_relabel_norm r i f hf] at h
  exact h.2

/-- Successive coordinate dilations in list order. -/
def modeDilationList (κ : Fin M → ℝ) (hκ : ∀ i, κ i < 1) :
    List (Fin M) → (FiniteModeCoordinates M J ≃ₗᵢ[ℂ] FiniteModeCoordinates M J)
  | [] => LinearIsometryEquiv.refl ℂ _
  | i :: L => (finiteModeCoordinateDilation i (κ i) (hκ i)).trans (modeDilationList κ hκ L)

private def modeBoundList (κ : Fin M → ℝ) (L : List (Fin M)) : ℝ :=
  (L.map (fun i => max 1 (max (Real.sqrt (1 - κ i)) (Real.sqrt (1 - κ i))⁻¹))).prod

private theorem modeBoundList_ge_one (κ : Fin M → ℝ) (L : List (Fin M)) : 1 ≤ modeBoundList κ L := by
  induction L with
  | nil => exact le_rfl
  | cons i L ih =>
    change 1 ≤ max 1 (max (Real.sqrt (1 - κ i)) (Real.sqrt (1 - κ i))⁻¹) * modeBoundList κ L
    exact ih.trans (by
      have hC : 1 ≤ max 1 (max (Real.sqrt (1 - κ i)) (Real.sqrt (1 - κ i))⁻¹) := le_max_left _ _
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hC (zero_le_one.trans ih))

private theorem modeDilationList_number_bound (r : J → ℕ) (κ : Fin M → ℝ) (hκ : ∀ i, κ i < 1)
    (L : List (Fin M)) (f : FiniteModeCoordinates M J) (hf : HasFiniteTotalNumber r f) :
    HasFiniteTotalNumber r (modeDilationList κ hκ L f) ∧
      finiteModeNumberGraphNormSq r (modeDilationList κ hκ L f) ≤
        modeBoundList κ L * finiteModeNumberGraphNormSq r f := by
  induction L generalizing f with
  | nil =>
    refine ⟨hf, ?_⟩
    change finiteModeNumberGraphNormSq r f ≤ 1 * finiteModeNumberGraphNormSq r f
    simp only [one_mul, le_refl]
  | cons i L ih =>
    have hi := finiteModeCoordinateDilation_number_bound r i (κ i) (hκ i) f hf
    have hL := ih _ hi.1
    refine ⟨hL.1, ?_⟩
    change finiteModeNumberGraphNormSq r
      (modeDilationList κ hκ L (finiteModeCoordinateDilation i (κ i) (hκ i) f)) ≤ _
    calc
      _ ≤ modeBoundList κ L * finiteModeNumberGraphNormSq r
          (finiteModeCoordinateDilation i (κ i) (hκ i) f) := hL.2
      _ ≤ modeBoundList κ L * (max 1 (max (Real.sqrt (1 - κ i))
          (Real.sqrt (1 - κ i))⁻¹) * finiteModeNumberGraphNormSq r f) :=
        mul_le_mul_of_nonneg_left hi.2 (zero_le_one.trans (modeBoundList_ge_one κ L))
      _ = _ := by change _ = (_ * modeBoundList κ L) * _; ring

private theorem modeDilationList_inverse_number_bound (r : J → ℕ) (κ : Fin M → ℝ)
    (hκ : ∀ i, κ i < 1) (L : List (Fin M)) (f : FiniteModeCoordinates M J)
    (hf : HasFiniteTotalNumber r f) :
    HasFiniteTotalNumber r ((modeDilationList κ hκ L).symm f) ∧
      finiteModeNumberGraphNormSq r ((modeDilationList κ hκ L).symm f) ≤
        modeBoundList κ L * finiteModeNumberGraphNormSq r f := by
  induction L generalizing f with
  | nil =>
    refine ⟨hf, ?_⟩
    change finiteModeNumberGraphNormSq r f ≤ 1 * finiteModeNumberGraphNormSq r f
    simp only [one_mul, le_refl]
  | cons i L ih =>
    have hL := ih f hf
    have hi := finiteModeCoordinateDilation_inverse_number_bound r i (κ i) (hκ i) _ hL.1
    refine ⟨hi.1, ?_⟩
    change finiteModeNumberGraphNormSq r
      ((finiteModeCoordinateDilation i (κ i) (hκ i)).symm ((modeDilationList κ hκ L).symm f)) ≤ _
    calc
      _ ≤ max 1 (max (Real.sqrt (1 - κ i)) (Real.sqrt (1 - κ i))⁻¹) *
          finiteModeNumberGraphNormSq r ((modeDilationList κ hκ L).symm f) := hi.2
      _ ≤ max 1 (max (Real.sqrt (1 - κ i)) (Real.sqrt (1 - κ i))⁻¹) *
          (modeBoundList κ L * finiteModeNumberGraphNormSq r f) :=
        mul_le_mul_of_nonneg_left hL.2 (zero_le_one.trans (le_max_left _ _))
      _ = _ := by change _ = (_ * modeBoundList κ L) * _; ring

/-- Product of coordinate dilations, including the identity for zero modes. -/
def finiteModeDilationUnitary (κ : Fin M → ℝ) (hκ : ∀ i, κ i < 1) :
    FiniteModeCoordinates M J ≃ₗᵢ[ℂ] FiniteModeCoordinates M J :=
  modeDilationList κ hκ (List.finRange M)

/-- The product of the one-mode graph constants controls both directions. -/
theorem finiteModeDilation_number_bounds (r : J → ℕ) (κ : Fin M → ℝ) (hκ : ∀ i, κ i < 1)
    (f : FiniteModeCoordinates M J) (hf : HasFiniteTotalNumber r f) :
    (HasFiniteTotalNumber r (finiteModeDilationUnitary κ hκ f) ∧
      finiteModeNumberGraphNormSq r (finiteModeDilationUnitary κ hκ f) ≤
        (∏ i, max 1 (max (Real.sqrt (1 - κ i)) (Real.sqrt (1 - κ i))⁻¹)) *
          finiteModeNumberGraphNormSq r f) ∧
    (HasFiniteTotalNumber r ((finiteModeDilationUnitary κ hκ).symm f) ∧
      finiteModeNumberGraphNormSq r ((finiteModeDilationUnitary κ hκ).symm f) ≤
        (∏ i, max 1 (max (Real.sqrt (1 - κ i)) (Real.sqrt (1 - κ i))⁻¹)) *
          finiteModeNumberGraphNormSq r f) := by
  have h := modeDilationList_number_bound r κ hκ (List.finRange M) f hf
  have hi := modeDilationList_inverse_number_bound r κ hκ (List.finRange M) f hf
  simpa only [finiteModeDilationUnitary, modeBoundList, ← Fin.prod_univ_def] using And.intro h hi

@[simp] theorem finiteModeDilationUnitary_zero (κ : Fin 0 → ℝ) (hκ : ∀ i, κ i < 1) :
    finiteModeDilationUnitary (J := J) κ hκ = LinearIsometryEquiv.refl ℂ _ := rfl

/-- The finite product preserves the total number form domain in both directions. -/
theorem finiteModeDilation_mem_number_iff (r : J → ℕ) (κ : Fin M → ℝ) (hκ : ∀ i, κ i < 1)
    (f : FiniteModeCoordinates M J) :
    HasFiniteTotalNumber r (finiteModeDilationUnitary κ hκ f) ↔ HasFiniteTotalNumber r f := by
  constructor
  · intro hf
    have h := (finiteModeDilation_number_bounds r κ hκ _ hf).2.1
    rw [LinearIsometryEquiv.symm_apply_apply] at h
    exact h
  · exact fun hf => (finiteModeDilation_number_bounds r κ hκ f hf).1.1

end StrongCoupling.Oscillator
