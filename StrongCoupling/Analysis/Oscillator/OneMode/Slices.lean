module

public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import StrongCoupling.Analysis.Oscillator.OneMode.Dilation

/-!
# Slicing a coefficient array along one occupation index
-/

@[expose] public section

set_option autoImplicit false

open scoped ENNReal
noncomputable section

namespace StrongCoupling.Oscillator

variable {J : Type*}

abbrev SliceCoordinates (J : Type*) := lp (fun _ : J × ℕ => ℂ) 2
abbrev NestedSliceCoordinates (J : Type*) := lp (fun _ : J => OneModeCoordinates) 2

theorem memℓp_two_iff_summable_sq {I E : Type*} [NormedAddCommGroup E] (f : I → E) :
    Memℓp f 2 ↔ Summable (fun i => ‖f i‖ ^ 2) := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (f := f))

theorem lp_norm_sq_eq_tsum {I E : Type*} [NormedAddCommGroup E]
    (f : lp (fun _ : I => E) 2) : ‖f‖ ^ 2 = ∑' i, ‖f i‖ ^ 2 := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    (lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) f).tsum_eq.symm

/-- Tonelli's theorem gives square summability for each one-mode slice. -/
def oneModeSlice (f : SliceCoordinates J) (j : J) : OneModeCoordinates :=
  ⟨fun n => f (j, n), (memℓp_two_iff_summable_sq _).mpr
    (((summable_prod_of_nonneg (fun _ => sq_nonneg _)).mp
      ((memℓp_two_iff_summable_sq _).mp f.property)).1 j)⟩

@[simp] theorem oneModeSlice_apply (f : SliceCoordinates J) (j : J) (n : ℕ) :
    oneModeSlice f j n = f (j, n) := rfl

theorem nested_mem (f : SliceCoordinates J) : Memℓp (oneModeSlice f) 2 := by
  apply (memℓp_two_iff_summable_sq _).mpr
  have h := ((summable_prod_of_nonneg (fun _ => sq_nonneg _)).mp
    ((memℓp_two_iff_summable_sq _).mp f.property)).2
  simpa only [lp_norm_sq_eq_tsum, oneModeSlice_apply] using h

/-- View joint coefficients as a square-summable family of one-mode sequences. -/
def sliceLinearMap : SliceCoordinates J →ₗ[ℂ] NestedSliceCoordinates J where
  toFun f := ⟨oneModeSlice f, nested_mem f⟩
  map_add' f g := by
    apply lp.ext
    funext j
    apply lp.ext
    funext n
    rfl
  map_smul' a f := by
    apply lp.ext
    funext j
    apply lp.ext
    funext n
    rfl

@[simp] theorem sliceLinearMap_apply (f : SliceCoordinates J) (j : J) (n : ℕ) :
    sliceLinearMap f j n = f (j, n) := rfl

/-- Tonelli's theorem gives equality of the joint and nested norms. -/
def sliceIsometry : SliceCoordinates J →ₗᵢ[ℂ] NestedSliceCoordinates J where
  toLinearMap := sliceLinearMap
  norm_map' f := by
    have h := (memℓp_two_iff_summable_sq _).mp f.property
    have he : ‖sliceLinearMap f‖ ^ 2 = ‖f‖ ^ 2 := by
      rw [lp_norm_sq_eq_tsum, lp_norm_sq_eq_tsum, h.tsum_prod]
      congr 1
      funext j
      rw [lp_norm_sq_eq_tsum]
      rfl
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he

theorem uncurry_mem (f : NestedSliceCoordinates J) :
    Memℓp (fun p : J × ℕ => f p.1 p.2) 2 := by
  apply (memℓp_two_iff_summable_sq _).mpr
  apply (summable_prod_of_nonneg (fun _ => sq_nonneg _)).mpr
  refine ⟨fun j => (memℓp_two_iff_summable_sq _).mp (f j).property, ?_⟩
  simpa only [← lp_norm_sq_eq_tsum] using (memℓp_two_iff_summable_sq _).mp f.property

/-- Reassembly inverts the slicing isometry. -/
def oneModeSliceUnitary : SliceCoordinates J ≃ₗᵢ[ℂ] NestedSliceCoordinates J :=
  LinearIsometryEquiv.ofSurjective sliceIsometry (by
    intro f
    refine ⟨⟨fun p => f p.1 p.2, uncurry_mem f⟩, ?_⟩
    apply lp.ext
    funext j
    apply lp.ext
    funext n
    rfl)

@[simp] theorem oneModeSliceUnitary_apply (f : SliceCoordinates J) (j : J) (n : ℕ) :
    oneModeSliceUnitary f j n = f (j, n) := rfl

/-- Apply one unitary to each one-mode slice. -/
def sliceBlockIsometry (U : OneModeCoordinates ≃ₗᵢ[ℂ] OneModeCoordinates) :
    NestedSliceCoordinates J →ₗᵢ[ℂ] NestedSliceCoordinates J where
  toLinearMap :=
    { toFun := fun f => ⟨fun j => U (f j), (memℓp_two_iff_summable_sq _).mpr (by
        simpa only [LinearIsometryEquiv.norm_map] using (memℓp_two_iff_summable_sq _).mp f.property)⟩
      map_add' := by
        intro f g
        apply lp.ext
        funext j
        exact U.map_add _ _
      map_smul' := by
        intro a f
        apply lp.ext
        funext j
        exact U.map_smul _ _ }
  norm_map' f := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [lp_norm_sq_eq_tsum, lp_norm_sq_eq_tsum]
    congr 1
    funext j
    exact congrArg (fun x : ℝ => x ^ 2) (U.norm_map (f j))

def sliceBlockUnitary (U : OneModeCoordinates ≃ₗᵢ[ℂ] OneModeCoordinates) :
    NestedSliceCoordinates J ≃ₗᵢ[ℂ] NestedSliceCoordinates J :=
  LinearIsometryEquiv.ofSurjective (sliceBlockIsometry U) (by
    intro f
    refine ⟨⟨fun j => U.symm (f j), (memℓp_two_iff_summable_sq _).mpr ?_⟩, ?_⟩
    · simpa only [LinearIsometryEquiv.norm_map] using (memℓp_two_iff_summable_sq _).mp f.property
    · apply lp.ext
      funext j
      exact U.apply_symm_apply (f j))

@[simp] theorem sliceBlockUnitary_apply (U : OneModeCoordinates ≃ₗᵢ[ℂ] OneModeCoordinates)
    (f : NestedSliceCoordinates J) (j : J) : sliceBlockUnitary U f j = U (f j) := rfl

/-- Lift a one-mode unitary to joint coordinates by slicing. -/
def sliceTransform (U : OneModeCoordinates ≃ₗᵢ[ℂ] OneModeCoordinates) :
    SliceCoordinates J ≃ₗᵢ[ℂ] SliceCoordinates J :=
  oneModeSliceUnitary.trans ((sliceBlockUnitary U).trans oneModeSliceUnitary.symm)

theorem sliceTransform_slice (U : OneModeCoordinates ≃ₗᵢ[ℂ] OneModeCoordinates)
    (f : SliceCoordinates J) (j : J) :
    oneModeSlice (sliceTransform U f) j = U (oneModeSlice f j) := by
  have he : oneModeSliceUnitary (sliceTransform U f) =
      sliceBlockUnitary U (oneModeSliceUnitary f) := by
    simp only [sliceTransform, LinearIsometryEquiv.trans_apply,
      LinearIsometryEquiv.apply_symm_apply]
  exact congrArg (fun g : NestedSliceCoordinates J => g j) he

/-- Squeeze a single coordinate while fixing all residual indices. -/
def oneModeSliceDilation (κ : ℝ) (hκ : κ < 1) : SliceCoordinates J ≃ₗᵢ[ℂ] SliceCoordinates J :=
  sliceTransform (oneModeDilationUnitary κ hκ)

theorem oneModeSliceDilation_slice (κ : ℝ) (hκ : κ < 1) (f : SliceCoordinates J) (j : J) :
    oneModeSlice (oneModeSliceDilation κ hκ f) j = oneModeDilationUnitary κ hκ (oneModeSlice f j) :=
  sliceTransform_slice _ _ _

/-- The graph weight counts the selected and residual occupations. -/
def sliceNumberWeight (r : J → ℕ) (p : J × ℕ) : ℝ := 1 + p.2 + r p.1

def HasFiniteSliceNumber (r : J → ℕ) (f : SliceCoordinates J) : Prop :=
  Summable (fun p : J × ℕ => sliceNumberWeight r p * ‖f p‖ ^ 2)

def sliceNumberGraphNormSq (r : J → ℕ) (f : SliceCoordinates J) : ℝ :=
  ∑' p : J × ℕ, sliceNumberWeight r p * ‖f p‖ ^ 2

private theorem slice_weight_nonneg (r : J → ℕ) (p : J × ℕ) : 0 ≤ sliceNumberWeight r p := by
  unfold sliceNumberWeight
  positivity

/-- Every slice of a vector with finite total number belongs to the one-mode form domain. -/
theorem slice_mem_numberDomain (r : J → ℕ) (f : SliceCoordinates J)
    (hf : HasFiniteSliceNumber r f) (j : J) : oneModeSlice f j ∈ oneModeNumberDomain := by
  apply (mem_oneModeNumberDomain_iff _).mpr
  have hrow := ((summable_prod_of_nonneg (fun p =>
    mul_nonneg (slice_weight_nonneg r p) (sq_nonneg _))).mp hf).1 j
  apply Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hrow
  change (n : ℝ) * ‖f (j, n)‖ ^ 2 ≤ sliceNumberWeight r (j, n) * ‖f (j, n)‖ ^ 2
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  unfold sliceNumberWeight
  have hr : (0 : ℝ) ≤ r j := by positivity
  linarith

private theorem slice_number_hasSum (r : J → ℕ) (c : oneModeNumberDomain) (j : J) :
    HasSum (fun n : ℕ => sliceNumberWeight r (j, n) * ‖c.val n‖ ^ 2)
      (oneModeNumberGraphNormSq c + (r j : ℝ) * ‖c.val‖ ^ 2) := by
  have hnorm := lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) c.val
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hnorm
  have hn := ((mem_oneModeNumberDomain_iff c.val).mp c.property).hasSum
  convert (hnorm.add hn).add (hnorm.mul_left (r j : ℝ)) using 1
  · funext n
    unfold sliceNumberWeight
    ring
  · rfl

/-- A graph norm bound on one mode lifts to all slices because the residual count stays fixed. -/
private theorem transformed_slice_control
    (U : OneModeCoordinates ≃ₗᵢ[ℂ] OneModeCoordinates)
    (P : oneModeNumberDomain → oneModeNumberDomain)
    (hP : ∀ c, (P c).val = U c.val) (C : ℝ) (hC : 1 ≤ C)
    (hbound : ∀ c, oneModeNumberGraphNormSq (P c) ≤ C * oneModeNumberGraphNormSq c)
    (r : J → ℕ) (f : SliceCoordinates J) (hf : HasFiniteSliceNumber r f) (j : J) :
    Summable (fun n : ℕ => sliceNumberWeight r (j, n) * ‖sliceTransform U f (j, n)‖ ^ 2) ∧
      (∑' n : ℕ, sliceNumberWeight r (j, n) * ‖sliceTransform U f (j, n)‖ ^ 2) ≤
        C * (∑' n : ℕ, sliceNumberWeight r (j, n) * ‖f (j, n)‖ ^ 2) := by
  let c : oneModeNumberDomain := ⟨oneModeSlice f j, slice_mem_numberDomain r f hf j⟩
  have hcoeff (n : ℕ) : (P c).val n = sliceTransform U f (j, n) := by
    rw [hP]
    exact congrArg (fun v : OneModeCoordinates => v n) (sliceTransform_slice U f j).symm
  have hnorm : ‖(P c).val‖ ^ 2 = ‖c.val‖ ^ 2 := by rw [hP, U.norm_map]
  have ho := slice_number_hasSum r c j
  have hn := slice_number_hasSum r (P c) j
  constructor
  · simpa only [hcoeff] using hn.summable
  · calc
      _ = oneModeNumberGraphNormSq (P c) + (r j : ℝ) * ‖c.val‖ ^ 2 := by
        simpa only [hcoeff, hnorm] using hn.tsum_eq
      _ ≤ C * oneModeNumberGraphNormSq c + (r j : ℝ) * ‖c.val‖ ^ 2 :=
        add_le_add_left (hbound c) _
      _ ≤ C * oneModeNumberGraphNormSq c + C * ((r j : ℝ) * ‖c.val‖ ^ 2) := by
        apply add_le_add_right
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hC
          (show 0 ≤ (r j : ℝ) * ‖c.val‖ ^ 2 by positivity)
      _ = C * (oneModeNumberGraphNormSq c + (r j : ℝ) * ‖c.val‖ ^ 2) := by ring
      _ = _ := congrArg (fun x : ℝ => C * x) ho.tsum_eq.symm

private theorem sliceTransform_number_bound
    (U : OneModeCoordinates ≃ₗᵢ[ℂ] OneModeCoordinates)
    (P : oneModeNumberDomain → oneModeNumberDomain)
    (hP : ∀ c, (P c).val = U c.val) (C : ℝ) (hC : 1 ≤ C)
    (hbound : ∀ c, oneModeNumberGraphNormSq (P c) ≤ C * oneModeNumberGraphNormSq c)
    (r : J → ℕ) (f : SliceCoordinates J) (hf : HasFiniteSliceNumber r f) :
    HasFiniteSliceNumber r (sliceTransform U f) ∧
      sliceNumberGraphNormSq r (sliceTransform U f) ≤ C * sliceNumberGraphNormSq r f := by
  have ho := ((summable_prod_of_nonneg (fun p =>
    mul_nonneg (slice_weight_nonneg r p) (sq_nonneg _))).mp hf).2
  have hr := transformed_slice_control U P hP C hC hbound r f hf
  have hs : Summable (fun j : J => ∑' n : ℕ,
      sliceNumberWeight r (j, n) * ‖sliceTransform U f (j, n)‖ ^ 2) := by
    apply Summable.of_nonneg_of_le (fun j => tsum_nonneg (fun n =>
      mul_nonneg (slice_weight_nonneg r _) (sq_nonneg _))) (fun j => (hr j).2) (ho.mul_left C)
  have hn : HasFiniteSliceNumber r (sliceTransform U f) :=
    (summable_prod_of_nonneg (fun p => mul_nonneg (slice_weight_nonneg r p) (sq_nonneg _))).mpr
      ⟨fun j => (hr j).1, hs⟩
  refine ⟨hn, ?_⟩
  unfold sliceNumberGraphNormSq
  rw [hn.tsum_prod, hf.tsum_prod]
  calc
    _ ≤ ∑' j : J, C * (∑' n : ℕ, sliceNumberWeight r (j, n) * ‖f (j, n)‖ ^ 2) :=
      hs.tsum_le_tsum (fun j => (hr j).2) (ho.mul_left C)
    _ = _ := tsum_mul_left

/-- The one-mode graph norm bound extends to joint coefficients. -/
theorem oneModeSliceDilation_number_bound (κ : ℝ) (hκ : κ < 1)
    (r : J → ℕ) (f : SliceCoordinates J) (hf : HasFiniteSliceNumber r f) :
    HasFiniteSliceNumber r (oneModeSliceDilation κ hκ f) ∧
      sliceNumberGraphNormSq r (oneModeSliceDilation κ hκ f) ≤
        max 1 (max (Real.sqrt (1 - κ)) (Real.sqrt (1 - κ))⁻¹) * sliceNumberGraphNormSq r f :=
  sliceTransform_number_bound (oneModeDilationUnitary κ hκ) (oneModeDilationInput κ hκ)
    (fun _ => rfl) _ (le_max_left _ _) (oneModeDilation_number_graph_bound κ hκ) r f hf

/-- Inverse squeezing satisfies the same bound on joint coefficients. -/
theorem oneModeSliceInverseDilation_number_bound (κ : ℝ) (hκ : κ < 1)
    (r : J → ℕ) (f : SliceCoordinates J) (hf : HasFiniteSliceNumber r f) :
    HasFiniteSliceNumber r (sliceTransform (oneModeDilationUnitary κ hκ).symm f) ∧
      sliceNumberGraphNormSq r (sliceTransform (oneModeDilationUnitary κ hκ).symm f) ≤
        max 1 (max (Real.sqrt (1 - κ)) (Real.sqrt (1 - κ))⁻¹) * sliceNumberGraphNormSq r f :=
  sliceTransform_number_bound (oneModeDilationUnitary κ hκ).symm (oneModeInverseDilationInput κ hκ)
    (fun _ => rfl) _ (le_max_left _ _) (oneModeInverseDilation_number_graph_bound κ hκ) r f hf

/-- Slice transformations invert each other on the full coefficient space. -/
theorem sliceTransform_inverse (U : OneModeCoordinates ≃ₗᵢ[ℂ] OneModeCoordinates)
    (f : SliceCoordinates J) : sliceTransform U.symm (sliceTransform U f) = f := by
  apply lp.ext
  funext p
  have h := sliceTransform_slice U.symm (sliceTransform U f) p.1
  rw [sliceTransform_slice U f p.1, LinearIsometryEquiv.symm_apply_apply] at h
  exact congrArg (fun c : OneModeCoordinates => c p.2) h

theorem sliceTransform_symm_apply (U : OneModeCoordinates ≃ₗᵢ[ℂ] OneModeCoordinates)
    (f : SliceCoordinates J) : (sliceTransform U).symm f = sliceTransform U.symm f := by
  apply (sliceTransform U).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  simpa only [LinearIsometryEquiv.symm_symm] using (sliceTransform_inverse U.symm f).symm

theorem oneModeSliceDilation_mem_number_iff (κ : ℝ) (hκ : κ < 1)
    (r : J → ℕ) (f : SliceCoordinates J) :
    HasFiniteSliceNumber r (oneModeSliceDilation κ hκ f) ↔ HasFiniteSliceNumber r f := by
  constructor
  · intro hf
    have h := (oneModeSliceInverseDilation_number_bound κ hκ r _ hf).1
    change HasFiniteSliceNumber r (sliceTransform (oneModeDilationUnitary κ hκ).symm
      (sliceTransform (oneModeDilationUnitary κ hκ) f)) at h
    rw [sliceTransform_inverse] at h
    exact h
  · exact fun hf => (oneModeSliceDilation_number_bound κ hκ r f hf).1

/-- Expected total occupation, excluding the state norm term. -/
def sliceTotalNumber (r : J → ℕ) (f : SliceCoordinates J) : ℝ :=
  ∑' p : J × ℕ, (((p.2 + r p.1 : ℕ) : ℝ)) * ‖f p‖ ^ 2

theorem hasFiniteSliceNumber_iff (r : J → ℕ) (f : SliceCoordinates J) :
    HasFiniteSliceNumber r f ↔
      Summable (fun p : J × ℕ => (((p.2 + r p.1 : ℕ) : ℝ)) * ‖f p‖ ^ 2) := by
  constructor
  · intro h
    apply Summable.of_nonneg_of_le (fun p => by positivity) (fun p => ?_) h
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    unfold sliceNumberWeight
    push_cast
    linarith
  · intro h
    have hs := ((memℓp_two_iff_summable_sq _).mp f.property).add h
    change Summable (fun p : J × ℕ => sliceNumberWeight r p * ‖f p‖ ^ 2)
    convert hs using 1
    funext p
    unfold sliceNumberWeight
    push_cast
    ring

theorem sliceNumberGraphNormSq_eq (r : J → ℕ) (f : SliceCoordinates J)
    (hf : HasFiniteSliceNumber r f) :
    sliceNumberGraphNormSq r f = ‖f‖ ^ 2 + sliceTotalNumber r f := by
  have hn := (hasFiniteSliceNumber_iff r f).mp hf
  have hb := (memℓp_two_iff_summable_sq _).mp f.property
  have he (p : J × ℕ) : sliceNumberWeight r p * ‖f p‖ ^ 2 =
      ‖f p‖ ^ 2 + (((p.2 + r p.1 : ℕ) : ℝ)) * ‖f p‖ ^ 2 := by
    unfold sliceNumberWeight
    push_cast
    ring
  unfold sliceNumberGraphNormSq
  simp_rw [he]
  rw [hb.tsum_add hn, ← lp_norm_sq_eq_tsum]
  rfl

/-- The graph bound in terms of total occupation and the state norm. -/
theorem oneModeSliceDilation_total_number_bound (κ : ℝ) (hκ : κ < 1)
    (r : J → ℕ) (f : SliceCoordinates J)
    (hf : Summable (fun p : J × ℕ => (((p.2 + r p.1 : ℕ) : ℝ)) * ‖f p‖ ^ 2)) :
    Summable (fun p : J × ℕ => (((p.2 + r p.1 : ℕ) : ℝ)) *
      ‖oneModeSliceDilation κ hκ f p‖ ^ 2) ∧
    ‖oneModeSliceDilation κ hκ f‖ ^ 2 + sliceTotalNumber r (oneModeSliceDilation κ hκ f) ≤
      max 1 (max (Real.sqrt (1 - κ)) (Real.sqrt (1 - κ))⁻¹) *
        (‖f‖ ^ 2 + sliceTotalNumber r f) := by
  have hfin := (hasFiniteSliceNumber_iff r f).mpr hf
  have h := oneModeSliceDilation_number_bound κ hκ r f hfin
  refine ⟨(hasFiniteSliceNumber_iff _ _).mp h.1, ?_⟩
  rw [← sliceNumberGraphNormSq_eq _ _ h.1, ← sliceNumberGraphNormSq_eq _ _ hfin]
  exact h.2

end StrongCoupling.Oscillator
