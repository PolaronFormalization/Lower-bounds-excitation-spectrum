module

public import StrongCoupling.Bogoliubov.FiniteDiagonal

/-!
# Variational levels of the quadratic form

At each fixed index the finitely many low occupations fit into a large
enough block. The cutoff estimates then identify the limiting min–max value.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys StrongCoupling.Pekar
open Fock StrongCoupling.Oscillator Filter
open scoped InnerProductSpace Classical
namespace StrongCoupling.Bogoliubov

private def finiteLevelIndex (M n : ℕ) (i : Fin (n+1)) : FiniteOccupation M :=
  (fun j : Fin M => orderedOccupation i.val j.val, 0)

private lemma finiteLevelIndex_injective (M n : ℕ)
    (hM : ∀ k < n+1, (orderedOccupation k).support ⊆ Finset.range M) :
    Function.Injective (finiteLevelIndex M n) := by
  intro i j hij
  apply Fin.ext
  apply orderedOccupation_injective
  have h := congrArg (fun p : FiniteOccupation M => finiteOccupationExtension M p.1) hij
  simpa only [finiteLevelIndex, finiteOccupationExtension_restrict M _ (hM i.val i.isLt),
    finiteOccupationExtension_restrict M _ (hM j.val j.isLt)] using h

private lemma residual_number_ge_one (q : (Fin 3 ⊕ ℕ) →₀ ℕ) (hq : q ≠ 0) :
    (1 : ℝ) ≤ ((q.sum (fun _ n => n) : ℕ) : ℝ) := by
  have hex : ∃ j, q j ≠ 0 := by
    by_contra h
    apply hq
    ext j
    exact not_not.mp (not_exists.mp h j)
  obtain ⟨j,hj⟩ := hex
  have hmem : j ∈ q.support := Finsupp.mem_support_iff.mpr hj
  have hsum : q j ≤ q.sum (fun _ n => n) :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
  have hnat : 1 ≤ q.sum (fun _ n => n) := (Nat.one_le_iff_ne_zero.mpr hj).trans hsum
  exact_mod_cast hnat

/-- Once the first n+1 occupations fit in M modes, finite squeezing
has precisely their ordered energies, with multiplicities. -/
theorem truncatedQuadratic_value_eq (M n : ℕ)
    (hM : ∀ k < n+1, (orderedOccupation k).support ⊆ Finset.range M) :
    StrongCoupling.MinMax.value (truncatedQuadraticForm M) (n+1) =
      finiteBogoliubovCorrection M + occupationLevel n := by
  let idx := finiteLevelIndex M n
  let x := fun i : Fin (n+1) => (finiteModeOccupationEquiv M (Fin 3 ⊕ ℕ)).symm (idx i)
  let e := fun i : Fin (n+1) => finiteModeDilationOccupationInput (finiteModeBasis M)
    (finiteModeCoupling M) (finiteModeCoupling_lt_one M) (x i)
  have hi : Function.Injective idx := finiteLevelIndex_injective M n hM
  have hx : Function.Injective x := (finiteModeOccupationEquiv M (Fin 3 ⊕ ℕ)).symm.injective.comp hi
  have he : LinearIndependent ℂ e := by
    let f := (finiteSqueezing M).symm.toLinearMap.comp (numberPower (1/2)).domain.subtype
    apply LinearIndependent.of_comp f
    have heq : f ∘ e = (occupationFockVector (finiteModeBasis M)) ∘ x := by
      funext i
      change (finiteSqueezing M).symm (e i).val = _
      rw [finiteModeDilationOccupationInput_val]
      exact (finiteSqueezing M).symm_apply_apply _
    rw [heq]
    exact (occupationFockVector_orthonormal (finiteModeBasis M)).linearIndependent.comp x hx
  apply StrongCoupling.MinMax.value_eq_of_diagonal (truncatedQuadraticForm M)
    (finiteDiagonalCoordinates M) (finiteModeDiagonalWeight (finiteModeCoupling M))
    (finiteDiagonalCoordinates_norm_hasSum M) (finiteDiagonalCoordinates_diagonal_hasSum M)
    (finiteBogoliubovCorrection M) (finiteDiagonalWeight_lower M) n idx e he
  · intro i p
    exact finiteDiagonalCoordinates_single M _ _ p
  · intro i
    rw [finiteDiagonalWeight_eq]
    change finiteBogoliubovCorrection M +
      occupationEnergy (finiteOccupationExtension M (fun j : Fin M => orderedOccupation i.val j.val)) +
      (((0 : (Fin 3 ⊕ ℕ) →₀ ℕ).sum (fun _ n => (n : ℕ)) : ℕ) : ℝ) ≤ _
    rw [finiteOccupationExtension_restrict M _ (hM i.val i.isLt)]
    have h := occupationLevel_monotone (Nat.le_of_lt_succ i.isLt)
    simpa [occupationLevel] using add_le_add_left h (finiteBogoliubovCorrection M)
  · intro p hp
    rw [finiteDiagonalWeight_eq]
    by_cases hq : p.2 = 0
    · have hlev : occupationLevel n ≤ occupationEnergy (finiteOccupationExtension M p.1) := by
        apply occupationLevel_le_unused n _
        intro k hk hext
        apply hp ⟨k,hk⟩
        apply Prod.ext
        · funext j
          have h := congrArg (fun m : Occupation => m j.val) hext
          change p.1 j = orderedOccupation k j.val
          simpa only [finiteOccupationExtension_apply] using h.symm
        · exact hq
      simpa [hq] using add_le_add_left hlev (finiteBogoliubovCorrection M)
    · have hN := residual_number_ge_one p.2 hq
      have hE := occupationEnergy_nonneg (finiteOccupationExtension M p.1)
      have hl := occupationLevel_lt_one n
      linarith

/-- The exact internal quadratic identity of the finite-mode formula, with the vacuum at
one-based index one and the three translation modes accounted for explicitly. -/
theorem quadratic_value_eq (n : ℕ) :
    StrongCoupling.MinMax.value quadraticForm (n+1) =
      bogoliubovCorrection + 3/2 + occupationLevel n := by
  obtain ⟨M,hM⟩ := occupationLevels_finite_mode_stabilization (n+1)
  have heq : ∀ᶠ L in atTop,
      StrongCoupling.MinMax.value (truncatedQuadraticForm L) (n+1) =
        finiteBogoliubovCorrection L + occupationLevel n := by
    filter_upwards [eventually_ge_atTop M] with L hL
    apply truncatedQuadratic_value_eq
    exact (hM L hL).1
  have hc := finiteBogoliubovCorrection_tendsto.add_const (occupationLevel n)
  have hl := quadratic_value_tendsto (n+1) (Nat.succ_pos n)
  apply tendsto_nhds_unique hl
  apply hc.congr'
  filter_upwards [heq] with L h
  exact h.symm

/-- Semiboundedness and the manuscript's one-based quadratic variational identity.
The domain D(N^(1/2)) carries the ambient Fock norm. -/
theorem quadratic_variational_identity (n : ℕ) (hn : 1 ≤ n) :
    (∀ u : NumberRoot,
      -(quadraticTrace / 2) * ‖u.val‖ ^ 2 ≤ Form.diagonal quadraticForm u) ∧
    StrongCoupling.MinMax.value quadraticForm n =
      bogoliubovCorrection + 3/2 + occupationLevel (n-1) := by
  constructor
  · intro u
    have h := quadraticForm_coercive u
    have hpos := mul_nonneg (sq_nonneg internalHessianFrequency)
      (sq_nonneg ‖numberPower (1/2) u‖)
    linarith
  · convert quadratic_value_eq (n-1) using 1; congr 1; omega

end StrongCoupling.Bogoliubov

end
