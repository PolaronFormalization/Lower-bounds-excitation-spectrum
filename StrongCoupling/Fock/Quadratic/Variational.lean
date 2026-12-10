module

public import StrongCoupling.Analysis.MinMax.Invariance
public import StrongCoupling.Fock.Quadratic.Closed

/-!
# Variational comparison in the physical Fock norm

The truncation error is controlled by a positive affine change of the
full quadratic form. Vanishing trace tails give convergence at every index.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys
open scoped InnerProductSpace Classical
namespace Fock
variable {L : Type*}

/-- The quadratic form on the inherited, ambient-norm square-root number domain. -/
def quadraticFormOnRoot (b : HilbertBasis L ℂ OneParticleSpace) (t : L → ℝ) :
    Form NumberRoot :=
  ((numberQuadraticPairing b t).comp numberRootEquiv.toLinearMap).compl₂ numberRootEquiv.toLinearMap

/-- A finite cutoff is the same form with the mode weights retained. -/
def truncatedQuadraticFormOnRoot (b : HilbertBasis L ℂ OneParticleSpace) (t : L → ℝ) (s : Finset L) :
    Form NumberRoot :=
  quadraticFormOnRoot b (fieldWeightCutoff t s)

theorem quadraticFormOnRoot_diagonal (b : HilbertBasis L ℂ OneParticleSpace)
    (t : L → ℝ) (ht : ∀ j, 0 ≤ t j) (hs : Summable t) (u : NumberRoot) :
    Form.diagonal (quadraticFormOnRoot b t) u =
      numberQuadraticEnergy b t (numberRootEquiv u) := by
  unfold Form.diagonal
  change (numberQuadraticPairing b t (numberRootEquiv u) (numberRootEquiv u)).re = _
  rw [numberQuadraticPairing_self b t ht hs, Complex.ofReal_re]

theorem truncatedQuadraticFormOnRoot_diagonal (b : HilbertBasis L ℂ OneParticleSpace)
    (t : L → ℝ) (ht : ∀ j, 0 ≤ t j) (hs : Summable t) (s : Finset L)
    (u : NumberRoot) :
    Form.diagonal (truncatedQuadraticFormOnRoot b t s) u =
      truncatedNumberQuadraticEnergy b t s (numberRootEquiv u) := by
  rw [truncatedQuadraticFormOnRoot, quadraticFormOnRoot_diagonal b _
    (fieldWeightCutoff_nonneg t ht s) (fieldWeightCutoff_summable t ht hs s)]
  unfold numberQuadraticEnergy truncatedNumberQuadraticEnergy
  rw [weightedFieldEnergy_cutoff b t ht hs]

def occupationNumberDomainVector (b : HilbertBasis L ℂ OneParticleSpace) (x : L →₀ ℕ) :
    NumberRoot := numberInput (occupationNumberGraphVector b x)

private theorem occupationNumberDomainVector_val (b : HilbertBasis L ℂ OneParticleSpace) (x : L →₀ ℕ) :
    (occupationNumberDomainVector b x).val = occupationFockVector b x :=
  numberEmbedding_occupationNumberGraphVector b x

/-- Finite occupation vectors supply every required trial dimension in the domain. -/
theorem numberDomain_trialSubspaces_nonempty (b : HilbertBasis L ℂ OneParticleSpace) (j : L) (n : ℕ) :
    (StrongCoupling.MinMax.trialSubspaces (E := NumberRoot) n).Nonempty := by
  have hi : Function.Injective (fun i : Fin n => Finsupp.single j i.val) := by
    intro i k h
    apply Fin.ext
    simpa only [Finsupp.single_eq_same] using congrArg (fun x : L →₀ ℕ => x j) h
  have hli := ((occupationFockVector_orthonormal b).comp (fun i : Fin n => Finsupp.single j i.val) hi).linearIndependent
  have hdom : LinearIndependent ℂ (fun i : Fin n => occupationNumberDomainVector b (Finsupp.single j i.val)) := by
    apply LinearIndependent.of_comp (numberPower (1/2)).domain.subtype
    simpa only [Function.comp_def, Submodule.subtype_apply, occupationNumberDomainVector_val] using hli
  exact StrongCoupling.MinMax.trialSubspaces_nonempty_of_linearIndependent hdom

/-- The semiboundedness estimate uses the ambient norm, as required by variational values. -/
theorem quadraticFormOnRoot_lower (b : HilbertBasis L ℂ OneParticleSpace)
    (t : L → ℝ) (ht : ∀ j, 0 ≤ t j) (hs : Summable t)
    (c : ℝ) (hc : 0 ≤ c) (hc1 : c < 1) (htc : ∀ j, t j ≤ c)
    (u : NumberRoot) :
    (-(1/2 : ℝ) * (∑' j, t j)) * ‖u‖ ^ 2 ≤ Form.diagonal (quadraticFormOnRoot b t) u := by
  rw [quadraticFormOnRoot_diagonal b t ht hs]
  have h := numberQuadraticEnergy_lower b t ht hs c hc htc (numberRootEquiv u)
  rw [numberEmbedding_equiv] at h
  have hN := mul_nonneg (sub_pos.mpr hc1).le (sq_nonneg ‖numberRootMap (numberRootEquiv u)‖)
  change (-(1/2 : ℝ) * (∑' j, t j)) * ‖u.val‖ ^ 2 ≤ _
  nlinarith

/-- Full-versus-finite form order on the exact same ambient-norm domain. -/
theorem quadraticFormOnRoot_order (b : HilbertBasis L ℂ OneParticleSpace)
    (t : L → ℝ) (ht : ∀ j, 0 ≤ t j) (hs : Summable t) (s : Finset L)
    (u : NumberRoot) :
    Form.diagonal (quadraticFormOnRoot b t) u ≤
      Form.diagonal (truncatedQuadraticFormOnRoot b t s) u := by
  rw [quadraticFormOnRoot_diagonal b t ht hs,
    truncatedQuadraticFormOnRoot_diagonal b t ht hs s]
  exact (numberQuadraticEnergy_order b t ht hs s (numberRootEquiv u)).1

/-- The pointwise affine comparison used by the min–max convergence argument.
It remains valid when the full quadratic energy is negative. -/
theorem quadraticFormOnRoot_affine_upper (b : HilbertBasis L ℂ OneParticleSpace)
    (t : L → ℝ) (ht : ∀ j, 0 ≤ t j) (hs : Summable t) (s : Finset L)
    (c : ℝ) (hc : 0 ≤ c) (hc1 : c < 1) (htc : ∀ j, t j ≤ c)
    (u : NumberRoot) :
    Form.diagonal (truncatedQuadraticFormOnRoot b t s) u ≤
      (1 + fieldTraceTail t s / (1-c)) * Form.diagonal (quadraticFormOnRoot b t) u +
        fieldTraceTail t s * (1 + (∑' j, t j) / (2 * (1-c))) * ‖u‖ ^ 2 := by
  rw [truncatedQuadraticFormOnRoot_diagonal b t ht hs s, quadraticFormOnRoot_diagonal b t ht hs]
  let δ := fieldTraceTail t s
  let η := 1-c
  let T := ∑' j, t j
  let N := ‖numberRootMap (numberRootEquiv u)‖ ^ 2
  let r := ‖u.val‖ ^ 2
  let e := numberQuadraticEnergy b t (numberRootEquiv u)
  change truncatedNumberQuadraticEnergy b t s (numberRootEquiv u) ≤
    (1 + δ/η) * e + δ * (1 + T/(2*η)) * r
  have hη : 0 < η := sub_pos.mpr hc1
  have hδ : 0 ≤ δ := fieldTraceTail_nonneg t ht s
  have hL := numberQuadraticEnergy_lower b t ht hs c hc htc (numberRootEquiv u)
  have htail := (numberQuadraticEnergy_tail b t ht hs s (numberRootEquiv u)).2
  rw [numberEmbedding_equiv] at hL htail
  change η*N - (1/2 : ℝ)*T*r ≤ e at hL
  change truncatedNumberQuadraticEnergy b t s (numberRootEquiv u) - e ≤ δ*(N+r) at htail
  have hN : N ≤ (e + (1/2 : ℝ)*T*r)/η :=
    (le_div_iff₀ hη).mpr (by nlinarith)
  have hm := mul_le_mul_of_nonneg_left
    (show N+r ≤ (e + (1/2 : ℝ)*T*r)/η+r by linarith) hδ
  calc
    _ ≤ e + δ*((e + (1/2 : ℝ)*T*r)/η+r) := by linarith
    _ = _ := by field_simp [ne_of_gt hη]; ring

/-- Compare the full and truncated min–max values in the ambient norm. -/
theorem quadraticFormOnRoot_value_bounds (b : HilbertBasis L ℂ OneParticleSpace) (j : L)
    (t : L → ℝ) (ht : ∀ i, 0 ≤ t i) (hs : Summable t) (s : Finset L)
    (c : ℝ) (hc : 0 ≤ c) (hc1 : c < 1) (htc : ∀ i, t i ≤ c) (n : ℕ) (hn : 0 < n) :
    StrongCoupling.MinMax.value (quadraticFormOnRoot b t) n ≤
      StrongCoupling.MinMax.value (truncatedQuadraticFormOnRoot b t s) n ∧
    StrongCoupling.MinMax.value (truncatedQuadraticFormOnRoot b t s) n ≤
      (1 + fieldTraceTail t s / (1-c)) * StrongCoupling.MinMax.value (quadraticFormOnRoot b t) n +
        fieldTraceTail t s * (1 + (∑' i, t i) / (2*(1-c))) := by
  have htrial := numberDomain_trialSubspaces_nonempty b j n
  have hb := quadraticFormOnRoot_lower b t ht hs c hc hc1 htc
  have horder := quadraticFormOnRoot_order b t ht hs s
  constructor
  · exact StrongCoupling.MinMax.value_mono hb hn htrial horder
  · let a := 1 + fieldTraceTail t s / (1-c)
    let C := fieldTraceTail t s * (1 + (∑' i, t i)/(2*(1-c)))
    have ha : 0 < a := by
      have hδ := fieldTraceTail_nonneg t ht s
      have hη : 0 < 1-c := sub_pos.mpr hc1
      dsimp [a]
      positivity
    have hbM (u : NumberRoot) :
        (-(1/2 : ℝ) * (∑' i, t i)) * ‖u‖ ^ 2 ≤
          Form.diagonal (truncatedQuadraticFormOnRoot b t s) u := (hb u).trans (horder u)
    have hp (u : NumberRoot) :
        Form.diagonal (truncatedQuadraticFormOnRoot b t s) u ≤
          Form.diagonal (StrongCoupling.MinMax.affineForm (quadraticFormOnRoot b t) a C) u := by
      rw [StrongCoupling.MinMax.diagonal_affineForm]
      exact quadraticFormOnRoot_affine_upper b t ht hs s c hc hc1 htc u
    have hm := StrongCoupling.MinMax.value_mono hbM hn htrial hp
    rw [StrongCoupling.MinMax.value_affineForm (quadraticFormOnRoot b t) ha C hb hn htrial] at hm
    exact hm

/-- Min–max values converge for any sequence of cutoffs with vanishing trace tail. -/
theorem quadraticFormOnRoot_value_tendsto (b : HilbertBasis L ℂ OneParticleSpace) (j : L)
    (t : L → ℝ) (ht : ∀ i, 0 ≤ t i) (hs : Summable t)
    (c : ℝ) (hc : 0 ≤ c) (hc1 : c < 1) (htc : ∀ i, t i ≤ c)
    (S : ℕ → Finset L)
    (hδ : Filter.Tendsto (fun M => fieldTraceTail t (S M)) Filter.atTop (nhds 0))
    (n : ℕ) (hn : 0 < n) :
    Filter.Tendsto (fun M => StrongCoupling.MinMax.value (truncatedQuadraticFormOnRoot b t (S M)) n)
      Filter.atTop (nhds (StrongCoupling.MinMax.value (quadraticFormOnRoot b t) n)) := by
  let μ := StrongCoupling.MinMax.value (quadraticFormOnRoot b t) n
  let C := 1 + (∑' i, t i)/(2*(1-c))
  have hcont : Continuous (fun x : ℝ => (1+x/(1-c))*μ + x*C) := by fun_prop
  have hupper : Filter.Tendsto (fun M => (1+fieldTraceTail t (S M)/(1-c))*μ + fieldTraceTail t (S M)*C)
      Filter.atTop (nhds μ) := by
    simpa only [Function.comp_def, zero_div, add_zero, one_mul, zero_mul] using (hcont.tendsto 0).comp hδ
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
  · intro M
    exact (quadraticFormOnRoot_value_bounds b j t ht hs (S M) c hc hc1 htc n hn).1
  · intro M
    exact (quadraticFormOnRoot_value_bounds b j t ht hs (S M) c hc hc1 htc n hn).2

/-- The series for the full form in terms of the number and field operators. -/
theorem quadraticFormOnRoot_diagonal_eq_series (b : HilbertBasis L ℂ OneParticleSpace)
    (t : L → ℝ) (ht : ∀ j, 0 ≤ t j) (hs : Summable t) (u : NumberRoot) :
    Form.diagonal (quadraticFormOnRoot b t) u = ‖numberPower (1/2) u‖ ^ 2 -
      (1/4 : ℝ) * ∑' j, t j * ‖field (b j) u‖ ^ 2 := by
  have h := weightedFieldEnergy_hasSum b t ht hs (numberRootEquiv u)
  simp_rw [numberEnergy_field_coordinates] at h
  rw [quadraticFormOnRoot_diagonal b t ht hs, numberQuadraticEnergy,
    numberRootMap_equiv, ← h.tsum_eq]

/-- The finite sum on the same form domain. -/
theorem truncatedQuadraticFormOnRoot_diagonal_eq_sum (b : HilbertBasis L ℂ OneParticleSpace)
    (t : L → ℝ) (ht : ∀ j, 0 ≤ t j) (hs : Summable t) (s : Finset L)
    (u : NumberRoot) :
    Form.diagonal (truncatedQuadraticFormOnRoot b t s) u = ‖numberPower (1/2) u‖ ^ 2 -
      (1/4 : ℝ) * ∑ j ∈ s, t j * ‖field (b j) u‖ ^ 2 := by
  rw [truncatedQuadraticFormOnRoot_diagonal b t ht hs s, truncatedNumberQuadraticEnergy,
    numberRootMap_equiv]
  unfold truncatedFieldEnergy
  simp_rw [numberEnergy_field_coordinates]

end Fock

end
