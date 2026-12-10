module

public import StrongCoupling.Analysis.Oscillator.FiniteMode.Dilation

/-!
# Dilation of products of one-mode coefficients
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
open scoped Classical BigOperators

namespace StrongCoupling.Oscillator

variable {M : ℕ} {J : Type*}

/-- Factorization of joint coefficients into a product and a fixed residual coordinate. -/
def HasModeProductCoefficients (f : Fin M → OneModeCoordinates) (j : J)
    (u : FiniteModeCoordinates M J) : Prop :=
  ∀ (m : Fin M → ℕ) (k : J), u (m, k) =
    (if k = j then (1 : ℂ) else 0) * ∏ i : Fin M, f i (m i)

/-- The joint occupation vector factors into one-mode occupation vectors. -/
theorem single_hasModeProductCoefficients (m : Fin M → ℕ) (j : J) :
    HasModeProductCoefficients (fun i => lp.single 2 (m i) (1 : ℂ)) j
      (lp.single 2 (m, j) (1 : ℂ)) := by
  intro p k
  by_cases hp : p = m
  · subst p
    simp [lp.single_apply, Pi.single_apply]
  · obtain ⟨i, hi⟩ : ∃ i, p i ≠ m i := by
      by_contra h
      apply hp
      funext i
      exact not_ne_iff.mp (not_exists.mp h i)
    have hz : (∏ i : Fin M, (lp.single 2 (m i) (1 : ℂ) : OneModeCoordinates) (p i)) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [lp.single_apply, hi]
    have hpair : (p, k) ≠ (m, j) := fun h => hp (congrArg Prod.fst h)
    rw [hz]
    simp [lp.single_apply, hpair]

/-- Separate a one-mode factor in split coordinates for arbitrary square-summable vectors. -/
def HasSeparatedMode (i : Fin M)
    (a : (({k : Fin M // k ≠ i} → ℕ) × J) → ℂ)
    (f : OneModeCoordinates) (u : FiniteModeCoordinates M J) : Prop :=
  ∀ q n, relabelCoordinates (splitModeIndex i) u (q, n) = a q * f n

/-- A slice transformation changes only the selected factor. -/
theorem HasSeparatedMode.dilation {i : Fin M}
    {a : (({k : Fin M // k ≠ i} → ℕ) × J) → ℂ}
    {f : OneModeCoordinates} {u : FiniteModeCoordinates M J}
    (h : HasSeparatedMode i a f u) (κ : ℝ) (hκ : κ < 1) :
    HasSeparatedMode i a (oneModeDilationUnitary κ hκ f) (finiteModeCoordinateDilation i κ hκ u) := by
  intro q n
  have hr : oneModeSlice (relabelCoordinates (splitModeIndex i) u) q = a q • f := by
    apply lp.ext
    funext n
    exact h q n
  have he := oneModeSliceDilation_slice κ hκ (relabelCoordinates (splitModeIndex i) u) q
  rw [hr, map_smul] at he
  rw [finiteModeCoordinateDilation_relabel]
  exact congrArg (fun c : OneModeCoordinates => c n) he

private theorem split_inverse_mode (i : Fin M)
    (q : ({k : Fin M // k ≠ i} → ℕ) × J) (n : ℕ) :
    ((splitModeIndex i).symm (q, n)).1 i = n := by
  have h := congrArg Prod.snd ((splitModeIndex (J := J) i).apply_symm_apply (q, n))
  exact h

private theorem split_inverse_residual (i : Fin M)
    (q : ({k : Fin M // k ≠ i} → ℕ) × J) (n : ℕ) :
    ((splitModeIndex i).symm (q, n)).2 = q.2 := by
  have h := congrArg (fun p => p.1.2) ((splitModeIndex (J := J) i).apply_symm_apply (q, n))
  exact h

private theorem split_inverse_other (i k : Fin M) (hk : k ≠ i)
    (q : ({l : Fin M // l ≠ i} → ℕ) × J) (n : ℕ) :
    ((splitModeIndex i).symm (q, n)).1 k = q.1 ⟨k, hk⟩ := by
  have h := congrArg (fun p => p.1.1 ⟨k, hk⟩) ((splitModeIndex (J := J) i).apply_symm_apply (q, n))
  exact h

/-- Product of the remaining amplitudes after extracting mode i. -/
def modeAmplitude (i : Fin M) (f : Fin M → OneModeCoordinates) (j : J)
    (q : ({k : Fin M // k ≠ i} → ℕ) × J) : ℂ :=
  (if q.2 = j then 1 else 0) * ∏ k ∈ Finset.univ.erase i,
    f k (((splitModeIndex (J := J) i).symm (q, 0)).1 k)

/-- Separate the selected mode on each slice by factoring a finite product. -/
theorem HasModeProductCoefficients.separated {f : Fin M → OneModeCoordinates} {j : J}
    {u : FiniteModeCoordinates M J} (h : HasModeProductCoefficients f j u) (i : Fin M) :
    HasSeparatedMode i (modeAmplitude i f j) (f i) u := by
  intro q n
  rw [relabelCoordinates_apply]
  change u (((splitModeIndex i).symm (q, n)).1, ((splitModeIndex i).symm (q, n)).2) = _
  rw [h, split_inverse_residual]
  rw [← Finset.mul_prod_erase Finset.univ
    (fun k => f k (((splitModeIndex i).symm (q, n)).1 k)) (Finset.mem_univ i), split_inverse_mode]
  have hp : (∏ k ∈ Finset.univ.erase i, f k (((splitModeIndex i).symm (q, n)).1 k)) =
      ∏ k ∈ Finset.univ.erase i, f k (((splitModeIndex i).symm (q, 0)).1 k) := by
    apply Finset.prod_congr rfl
    intro k hk
    rw [split_inverse_other i k (Finset.ne_of_mem_erase hk),
      split_inverse_other i k (Finset.ne_of_mem_erase hk)]
  rw [hp]
  unfold modeAmplitude
  ring

private theorem modeAmplitude_apply (i : Fin M) (f : Fin M → OneModeCoordinates) (j k : J)
    (m : Fin M → ℕ) :
    modeAmplitude i f j ((fun l : {l : Fin M // l ≠ i} => m l), k) =
      (if k = j then 1 else 0) * ∏ l ∈ Finset.univ.erase i, f l (m l) := by
  unfold modeAmplitude
  congr 1
  apply Finset.prod_congr rfl
  intro l hl
  rw [split_inverse_other i l (Finset.ne_of_mem_erase hl)]

/-- Applying a selected coordinate replaces only that factor in the full product profile. -/
theorem HasModeProductCoefficients.dilation {f : Fin M → OneModeCoordinates} {j : J}
    {u : FiniteModeCoordinates M J} (h : HasModeProductCoefficients f j u)
    (i : Fin M) (κ : ℝ) (hκ : κ < 1) :
    HasModeProductCoefficients (Function.update f i (oneModeDilationUnitary κ hκ (f i))) j
      (finiteModeCoordinateDilation i κ hκ u) := by
  have hs := (h.separated i).dilation κ hκ
  intro m k
  have he := hs ((fun l : {l : Fin M // l ≠ i} => m l), k) (m i)
  rw [relabelCoordinates_apply] at he
  have hinv : (splitModeIndex (J := J) i).symm
      (((fun l : {l : Fin M // l ≠ i} => m l), k), m i) = (m, k) :=
    (splitModeIndex (J := J) i).symm_apply_apply (m, k)
  rw [hinv, modeAmplitude_apply] at he
  rw [he]
  rw [← Finset.mul_prod_erase Finset.univ
    (fun l => Function.update f i (oneModeDilationUnitary κ hκ (f i)) l (m l)) (Finset.mem_univ i)]
  rw [Function.update_self]
  have hp : (∏ l ∈ Finset.univ.erase i,
      Function.update f i (oneModeDilationUnitary κ hκ (f i)) l (m l)) =
      ∏ l ∈ Finset.univ.erase i, f l (m l) := by
    apply Finset.prod_congr rfl
    intro l hl
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
  rw [hp]
  ring

private def familyFold (κ : Fin M → ℝ) (hκ : ∀ i, κ i < 1) (L : List (Fin M))
    (f : Fin M → OneModeCoordinates) : Fin M → OneModeCoordinates :=
  L.foldl (fun g i => Function.update g i (oneModeDilationUnitary (κ i) (hκ i) (g i))) f

private theorem modeDilationList_profile (κ : Fin M → ℝ) (hκ : ∀ i, κ i < 1)
    (L : List (Fin M)) (f : Fin M → OneModeCoordinates) (j : J) (u : FiniteModeCoordinates M J)
    (h : HasModeProductCoefficients f j u) :
    HasModeProductCoefficients (familyFold κ hκ L f) j (modeDilationList κ hκ L u) := by
  induction L generalizing f u with
  | nil => exact h
  | cons i L ih =>
    exact ih _ _ (h.dilation i (κ i) (hκ i))

private theorem familyFold_apply (κ : Fin M → ℝ) (hκ : ∀ i, κ i < 1)
    (L : List (Fin M)) (hL : L.Nodup) (f : Fin M → OneModeCoordinates) (i : Fin M) :
    familyFold κ hκ L f i = if i ∈ L then oneModeDilationUnitary (κ i) (hκ i) (f i) else f i := by
  induction L generalizing f with
  | nil => rfl
  | cons k L ih =>
    have hk := List.nodup_cons.mp hL
    change familyFold κ hκ L
      (Function.update f k (oneModeDilationUnitary (κ k) (hκ k) (f k))) i = _
    rw [ih hk.2]
    by_cases hi : i = k
    · subst i
      simp [hk.1]
    · simp [hi]

/-- The image of a joint occupation vector has a product of one-mode coefficients. -/
theorem finiteModeDilation_single_profile (κ : Fin M → ℝ) (hκ : ∀ i, κ i < 1)
    (m : Fin M → ℕ) (j : J) :
    HasModeProductCoefficients
      (fun i => oneModeDilationUnitary (κ i) (hκ i) (lp.single 2 (m i) (1 : ℂ))) j
      (finiteModeDilationUnitary κ hκ (lp.single 2 (m, j) (1 : ℂ))) := by
  have h := modeDilationList_profile κ hκ (List.finRange M)
    (fun i => lp.single 2 (m i) (1 : ℂ)) j (lp.single 2 (m, j) (1 : ℂ))
      (single_hasModeProductCoefficients m j)
  have hf : familyFold κ hκ (List.finRange M) (fun i => lp.single 2 (m i) (1 : ℂ)) =
      (fun i => oneModeDilationUnitary (κ i) (hκ i) (lp.single 2 (m i) (1 : ℂ))) := by
    funext i
    rw [familyFold_apply κ hκ _ (List.nodup_finRange M)]
    simp
  rw [hf] at h
  exact h

/-- Matrix coefficients of the finite product, with the residual vector fixed. -/
theorem finiteModeDilation_matrix_coefficient (κ : Fin M → ℝ) (hκ : ∀ i, κ i < 1)
    (m p : Fin M → ℕ) (j k : J) :
    finiteModeDilationUnitary κ hκ (lp.single 2 (m, j) (1 : ℂ)) (p, k) =
      (if k = j then 1 else 0) * ∏ i : Fin M,
        oneModeDilationUnitary (κ i) (hκ i) (lp.single 2 (m i) (1 : ℂ)) (p i) :=
  finiteModeDilation_single_profile κ hκ m j p k

/-- Squeeze an arbitrary product profile by acting separately on all its factors. -/
theorem finiteModeDilation_product_profile (κ : Fin M → ℝ) (hκ : ∀ i, κ i < 1)
    (f : Fin M → OneModeCoordinates) (j : J) (u : FiniteModeCoordinates M J)
    (hu : HasModeProductCoefficients f j u) :
    HasModeProductCoefficients (fun i => oneModeDilationUnitary (κ i) (hκ i) (f i)) j
      (finiteModeDilationUnitary κ hκ u) := by
  have h := modeDilationList_profile κ hκ (List.finRange M) f j u hu
  have hf : familyFold κ hκ (List.finRange M) f =
      (fun i => oneModeDilationUnitary (κ i) (hκ i) (f i)) := by
    funext i
    rw [familyFold_apply κ hκ _ (List.nodup_finRange M)]
    simp
  rw [hf] at h
  exact h

end StrongCoupling.Oscillator
