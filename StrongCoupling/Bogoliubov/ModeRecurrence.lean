module

public import StrongCoupling.Analysis.Oscillator.OneMode.Transform
public import StrongCoupling.Bogoliubov.DiagonalEnergy

/-!
# The squeezing recurrence in occupation coordinates

For an internal mode, isolate its one-mode matrix entry. All remaining
factors are unchanged by shifting the input or output in that mode.
The translation directions are fixed by the squeezing. Passing to the
strong limit yields the recurrence on the full occupation basis.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open MathPhys Fock Filter
open StrongCoupling.Pekar StrongCoupling.Oscillator
open scoped Topology InnerProductSpace

namespace StrongCoupling.Bogoliubov

/-- Matrix entry of a Fock unitary with input occupation `x` and output `y`. -/
def squeezingEntry (U : Space ≃ₗᵢ[ℂ] Space) (x y : (Fin 3 ⊕ ℕ) →₀ ℕ) : ℂ :=
  (occupationFockHilbertBasis hessianComplexBasis).repr
    (U (occupationFockHilbertBasis hessianComplexBasis x)) y

theorem squeezingEntry_tendsto (x y : (Fin 3 ⊕ ℕ) →₀ ℕ) :
    Tendsto (fun M => squeezingEntry (finiteSqueezing M) x y) atTop
      (𝓝 (squeezingEntry squeezing x y)) := by
  simp only [squeezingEntry, HilbertBasis.repr_apply_apply]
  exact tendsto_const_nhds.inner (𝕜 := ℂ) (finiteSqueezing_tendsto _)

/-- A single scalar contains all other modes, for any occupations agreeing
away from the selected mode. -/
private theorem internal_factor (M i : ℕ) (hi : i < M) (m n : (Fin 3 ⊕ ℕ) →₀ ℕ) :
    ∃ c : ℂ, ∀ x y : (Fin 3 ⊕ ℕ) →₀ ℕ,
      (∀ j, j ≠ Sum.inr i → x j = m j) → (∀ j, j ≠ Sum.inr i → y j = n j) →
      squeezingEntry (finiteSqueezing M) x y =
        oneModeDilationUnitary (internalResponseEigenvalue i) (internalResponseEigenvalue_lt_one i)
          (lp.single 2 (x (Sum.inr i)) (1 : ℂ)) (y (Sum.inr i)) * c := by
  let d (k a b : ℕ) : ℂ := oneModeDilationUnitary (internalResponseEigenvalue k)
    (internalResponseEigenvalue_lt_one k) (lp.single 2 a (1 : ℂ)) b
  let p (x y : (Fin 3 ⊕ ℕ) →₀ ℕ) (k : ℕ) : ℂ := d k (x (Sum.inr k)) (y (Sum.inr k))
  refine ⟨(if residualOccupation M n = residualOccupation M m then (1 : ℂ) else 0) *
    ∏ k ∈ (Finset.range M).erase i, p m n k, ?_⟩
  intro x y hx hy
  have hres (a b : (Fin 3 ⊕ ℕ) →₀ ℕ) (h : ∀ j, j ≠ Sum.inr i → a j = b j) :
      residualOccupation M a = residualOccupation M b := by
    rw [residualOccupation_eq_iff]
    refine ⟨fun j => h _ (by simp), fun k hk => h _ ?_⟩
    exact fun he => (ne_of_lt (hi.trans_le hk)) (Sum.inr.inj he).symm
  have hrest : ∏ k ∈ (Finset.range M).erase i, p x y k =
      ∏ k ∈ (Finset.range M).erase i, p m n k := by
    apply Finset.prod_congr rfl
    intro k hk
    have hki : (Sum.inr k : Fin 3 ⊕ ℕ) ≠ Sum.inr i :=
      fun he => Finset.ne_of_mem_erase hk (Sum.inr.inj he)
    simp only [p, hx _ hki, hy _ hki]
  rw [squeezingEntry, finiteSqueezing_coefficient, hres x m hx, hres y n hy]
  change _ * (∏ k ∈ Finset.range M, p x y k) = p x y i * _
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_range.mpr hi), hrest, ← mul_assoc, mul_comm]

private theorem internal_recurrence (M i : ℕ) (hi : i < M) (m n : (Fin 3 ⊕ ℕ) →₀ ℕ) :
    let j : Fin 3 ⊕ ℕ := Sum.inr i
    let t := Real.sqrt (fullModeFrequency j)
    let U := finiteSqueezing M
    (Real.sqrt (n j + 1 : ℝ) : ℂ) * squeezingEntry U m (n + Finsupp.single j 1) =
      (((t⁻¹ + t) / 2 : ℝ) : ℂ) * (Real.sqrt (m j : ℝ) : ℂ) *
        squeezingEntry U (m - Finsupp.single j 1) n +
      (((t⁻¹ - t) / 2 : ℝ) : ℂ) * (Real.sqrt (m j + 1 : ℝ) : ℂ) *
        squeezingEntry U (m + Finsupp.single j 1) n := by
  dsimp only
  obtain ⟨c, hc⟩ := internal_factor M i hi m n
  have hplus (x : (Fin 3 ⊕ ℕ) →₀ ℕ) (j : Fin 3 ⊕ ℕ) (hj : j ≠ Sum.inr i) :
      (x + Finsupp.single (Sum.inr i) 1 : (Fin 3 ⊕ ℕ) →₀ ℕ) j = x j := by
    rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hj, add_zero]
  have hminus (j : Fin 3 ⊕ ℕ) (hj : j ≠ Sum.inr i) :
      (m - Finsupp.single (Sum.inr i) 1 : (Fin 3 ⊕ ℕ) →₀ ℕ) j = m j := by
    rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hj, tsub_zero]
  rw [hc m _ (fun _ _ => rfl) (hplus n), hc _ n hminus (fun _ _ => rfl),
    hc _ n (hplus m) (fun _ _ => rfl)]
  simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same, ← mul_assoc,
    ← add_mul]
  exact congrArg (fun z : ℂ => z * c) (oneModeDilation_recurrence (internalResponseEigenvalue i)
    (internalResponseEigenvalue_lt_one i) (m (Sum.inr i)) (n (Sum.inr i)))

private theorem translation_recurrence (M : ℕ) (i : Fin 3) (m n : (Fin 3 ⊕ ℕ) →₀ ℕ) :
    let j : Fin 3 ⊕ ℕ := Sum.inl i
    let U := finiteSqueezing M
    (Real.sqrt (n j + 1 : ℝ) : ℂ) * squeezingEntry U m (n + Finsupp.single j 1) =
      (Real.sqrt (m j : ℝ) : ℂ) * squeezingEntry U (m - Finsupp.single j 1) n := by
  intro j U
  let δ : (Fin 3 ⊕ ℕ) →₀ ℕ := Finsupp.single j 1
  have hres (x : (Fin 3 ⊕ ℕ) →₀ ℕ) :
      residualOccupation M (x + δ) = residualOccupation M x + δ := by
    ext (k | k)
    · rfl
    · simp [δ, j]
  have hshift (x y : (Fin 3 ⊕ ℕ) →₀ ℕ) :
      squeezingEntry U (x + δ) (y + δ) = squeezingEntry U x y := by
    simp only [U, squeezingEntry, finiteSqueezing_coefficient, hres, add_left_inj]
    simp [δ, j]
  change _ * squeezingEntry U m (n + δ) = _ * squeezingEntry U (m - δ) n
  by_cases h : m j = n j + 1
  · have hle : δ ≤ m := Finsupp.single_le_iff.mpr (by rw [h]; omega)
    have he := hshift (m - δ) n
    rw [tsub_add_cancel_of_le hle] at he
    rw [he, h, Nat.cast_add, Nat.cast_one]
  · have he : squeezingEntry U m (n + δ) = 0 := by
      have hne : residualOccupation M (n + δ) ≠ residualOccupation M m := by
        intro he
        apply h
        have he' := DFunLike.congr_fun he.symm (Sum.inl i)
        simpa only [δ, j, residualOccupation_translation, Finsupp.add_apply,
          Finsupp.single_eq_same] using he'
      rw [squeezingEntry, finiteSqueezing_coefficient, ite_eq_right hne, zero_mul]
    rw [he, mul_zero]
    by_cases hm : m j = 0
    · simp [hm]
    · have hle : δ ≤ m := Finsupp.single_le_iff.mpr (by omega)
      have he' := hshift (m - δ) n
      rw [tsub_add_cancel_of_le hle] at he'
      rw [← he', he, mul_zero]

/-- Occupation form of the Bogoliubov annihilation identity, including the
translation directions with unit frequency. -/
theorem squeezingEntry_recurrence (j : Fin 3 ⊕ ℕ) (m n : (Fin 3 ⊕ ℕ) →₀ ℕ) :
    let t := Real.sqrt (fullModeFrequency j)
    (Real.sqrt (n j + 1 : ℝ) : ℂ) * squeezingEntry squeezing m (n + Finsupp.single j 1) =
      (((t⁻¹ + t) / 2 : ℝ) : ℂ) * (Real.sqrt (m j : ℝ) : ℂ) *
        squeezingEntry squeezing (m - Finsupp.single j 1) n +
      (((t⁻¹ - t) / 2 : ℝ) : ℂ) * (Real.sqrt (m j + 1 : ℝ) : ℂ) *
        squeezingEntry squeezing (m + Finsupp.single j 1) n := by
  intro t
  refine tendsto_nhds_unique_of_eventuallyEq
    ((squeezingEntry_tendsto m (n + Finsupp.single j 1)).const_mul _)
    (((squeezingEntry_tendsto (m - Finsupp.single j 1) n).const_mul _).add
      ((squeezingEntry_tendsto (m + Finsupp.single j 1) n).const_mul _)) ?_
  cases j with
  | inr i =>
      filter_upwards [eventually_gt_atTop i] with M hM
      exact internal_recurrence M i hM m n
  | inl i =>
      filter_upwards with M
      have ht : t = 1 := Real.sqrt_one
      norm_num [ht]
      exact translation_recurrence M i m n

end StrongCoupling.Bogoliubov

end
