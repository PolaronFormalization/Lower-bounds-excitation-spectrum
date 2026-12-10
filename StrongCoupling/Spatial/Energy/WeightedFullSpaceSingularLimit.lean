import StrongCoupling.Spatial.Energy.HermitianCutoffForms

/-!
# Weighted Full Space Singular Limit
-/

section

/-! The norm limit of actual weighted full-space ultraviolet cutoff
operators on the original exact alpha form graph. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace ENNReal Classical
namespace Spatial.Bosons
open Spatial.Analysis Spatial.Operators
variable (m : ∀ n, Coordinates (n+1) → ℂ) (hm : ∀ n, Measurable (m n))
  {r : ℝ} (hr : 0 ≤ r) (hb : ∀ n, ∀ᵐ K ∂sectorMeasure (n+1), ‖m n K‖ ≤ r)
  (hp : ∀ n (τ : Equiv.Perm (Fin n)) K,
    m n (coordinatePermutation (n+1) (extendSpectator n τ) K) = m n K)

def weightedFullAlphaCutoffOperator (α : ℝ) (hα : 1 ≤ α) (c : ℝ) (ℓ : PositiveCutoff) :
    AlphaFullFormDomain α →L[ℂ] AlphaFullFormDomain α :=
  weightedFullAlphaAnnihilationOperator m hm hr hb hp α hα
    (physicalInverseNormCutoffSmearing c ℓ.val ℓ.property)

def weightedFullAlphaCutoffError (r c R : ℝ) : ℝ :=
  6*r*Real.sqrt (14*unitBallVolume)*|c|/Real.sqrt R

variable (α : ℝ) (hα : 1 ≤ α) (c : ℝ)

theorem weightedFullAlphaCutoffOperator_difference (R : ℝ) (hR : 0 < R)
    (ℓ μ : PositiveCutoff) (hℓ : R ≤ ℓ.val) (hμ : R ≤ μ.val) :
    ‖weightedFullAlphaCutoffOperator m hm hr hb hp α hα c ℓ-
      weightedFullAlphaCutoffOperator m hm hr hb hp α hα c μ‖ ≤ weightedFullAlphaCutoffError r c R := by
  have hc : 0 ≤ 6*r*Real.sqrt (14*unitBallVolume)*|c| := by positivity
  have hord (L M : PositiveCutoff) (h : L.val ≤ M.val) :
      ‖weightedFullAlphaCutoffOperator m hm hr hb hp α hα c M-
        weightedFullAlphaCutoffOperator m hm hr hb hp α hα c L‖ ≤ weightedFullAlphaCutoffError r c L.val := by
    calc
      _ ≤ 6*r*(Real.sqrt (14*unitBallVolume)*|c|/Real.sqrt L.val) :=
        weightedFullAlphaAnnihilationOperator_cutoff_difference m hm hr hb hp α hα c L.val M.val L.property h
      _ = _ := by unfold weightedFullAlphaCutoffError; ring
  by_cases h : ℓ.val ≤ μ.val
  · calc
      _ = ‖weightedFullAlphaCutoffOperator m hm hr hb hp α hα c μ-
          weightedFullAlphaCutoffOperator m hm hr hb hp α hα c ℓ‖ :=
        norm_sub_rev (weightedFullAlphaCutoffOperator m hm hr hb hp α hα c ℓ)
          (weightedFullAlphaCutoffOperator m hm hr hb hp α hα c μ)
      _ ≤ _ := (hord ℓ μ h).trans
        (div_le_div_of_nonneg_left hc (Real.sqrt_pos.mpr hR) (Real.sqrt_le_sqrt hℓ))
  · exact (hord μ ℓ (le_of_not_ge h)).trans
      (div_le_div_of_nonneg_left hc (Real.sqrt_pos.mpr hR) (Real.sqrt_le_sqrt hμ))

theorem weightedFullAlphaCutoffOperator_cauchy :
    CauchySeq (fun n => weightedFullAlphaCutoffOperator m hm hr hb hp α hα c (positiveNatCutoff n)) := by
  have herr : Tendsto (weightedFullAlphaCutoffError r c) atTop (𝓝 0) :=
    Real.tendsto_sqrt_atTop.const_div_atTop _
  apply (Metric.cauchySeq_iff (u := fun n => weightedFullAlphaCutoffOperator m hm hr hb hp α hα c (positiveNatCutoff n))).mpr
  intro ε hε
  obtain ⟨R₀,hR₀⟩ := eventually_atTop.mp ((tendsto_order.mp herr).2 ε hε)
  let R := max R₀ 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨N,hN⟩ := exists_nat_ge R
  refine ⟨N,fun n hn k hk => ?_⟩
  have hℓ : R ≤ (positiveNatCutoff n).val := by
    change R ≤ (n:ℝ)+1
    have hh : (N:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hμ : R ≤ (positiveNatCutoff k).val := by
    change R ≤ (k:ℝ)+1
    have hh : (N:ℝ) ≤ k := by exact_mod_cast hk
    linarith
  rw [dist_eq_norm (weightedFullAlphaCutoffOperator m hm hr hb hp α hα c (positiveNatCutoff n))
    (weightedFullAlphaCutoffOperator m hm hr hb hp α hα c (positiveNatCutoff k))]
  exact (weightedFullAlphaCutoffOperator_difference m hm hr hb hp α hα c R hR _ _ hℓ hμ).trans_lt
    (hR₀ R (le_max_left _ _))

/-- The limit is an operator on the exact COMPLETE form graph, not an
uncut Fock annihilator with an imaginary L2 form factor. -/
def weightedFullAlphaSingularAnnihilationOperator : AlphaFullFormDomain α →L[ℂ] AlphaFullFormDomain α :=
  (cauchySeq_tendsto_of_complete (weightedFullAlphaCutoffOperator_cauchy m hm hr hb hp α hα c)).choose

theorem weightedFullAlphaSingularAnnihilationOperator_nat_tendsto :
    Tendsto (fun n => weightedFullAlphaCutoffOperator m hm hr hb hp α hα c (positiveNatCutoff n)) atTop
      (𝓝 (weightedFullAlphaSingularAnnihilationOperator m hm hr hb hp α hα c)) :=
  (cauchySeq_tendsto_of_complete (weightedFullAlphaCutoffOperator_cauchy m hm hr hb hp α hα c)).choose_spec

theorem weightedFullAlphaSingularAnnihilationOperator_error (R : ℝ) (hR : 0 < R)
    (ℓ : PositiveCutoff) (hℓ : R ≤ ℓ.val) :
    ‖weightedFullAlphaCutoffOperator m hm hr hb hp α hα c ℓ-
      weightedFullAlphaSingularAnnihilationOperator m hm hr hb hp α hα c‖ ≤ weightedFullAlphaCutoffError r c R := by
  have hc : Continuous (fun B : AlphaFullFormDomain α →L[ℂ] AlphaFullFormDomain α =>
      ‖weightedFullAlphaCutoffOperator m hm hr hb hp α hα c ℓ-B‖) := by
    have h := Continuous.dist (α := AlphaFullFormDomain α →L[ℂ] AlphaFullFormDomain α)
      (β := AlphaFullFormDomain α →L[ℂ] AlphaFullFormDomain α)
      (f := fun _ => weightedFullAlphaCutoffOperator m hm hr hb hp α hα c ℓ) (g := id)
      continuous_const continuous_id
    have he : (fun B : AlphaFullFormDomain α →L[ℂ] AlphaFullFormDomain α =>
        dist (weightedFullAlphaCutoffOperator m hm hr hb hp α hα c ℓ) B) =
        (fun B => ‖weightedFullAlphaCutoffOperator m hm hr hb hp α hα c ℓ-B‖) := by
      funext B
      exact dist_eq_norm (weightedFullAlphaCutoffOperator m hm hr hb hp α hα c ℓ) B
    change Continuous (fun B : AlphaFullFormDomain α →L[ℂ] AlphaFullFormDomain α =>
      dist (weightedFullAlphaCutoffOperator m hm hr hb hp α hα c ℓ) B) at h
    rw [he] at h
    exact h
  have ht := (hc.tendsto _).comp (weightedFullAlphaSingularAnnihilationOperator_nat_tendsto m hm hr hb hp α hα c)
  apply le_of_tendsto ht
  obtain ⟨N,hN⟩ := exists_nat_ge R
  refine eventually_atTop.mpr ⟨N,fun n hn => ?_⟩
  apply weightedFullAlphaCutoffOperator_difference m hm hr hb hp α hα c R hR ℓ (positiveNatCutoff n) hℓ
  change R ≤ (n:ℝ)+1
  have hh : (N:ℝ) ≤ n := by exact_mod_cast hn
  linarith

/-- Convergence through all positive REAL cutoffs. -/
theorem weightedFullAlphaSingularAnnihilationOperator_tendsto :
    Tendsto (weightedFullAlphaCutoffOperator m hm hr hb hp α hα c) atTop
      (𝓝 (weightedFullAlphaSingularAnnihilationOperator m hm hr hb hp α hα c)) := by
  have herr : Tendsto (weightedFullAlphaCutoffError r c) atTop (𝓝 0) :=
    Real.tendsto_sqrt_atTop.const_div_atTop _
  apply (Metric.tendsto_atTop (u := weightedFullAlphaCutoffOperator m hm hr hb hp α hα c)
    (a := weightedFullAlphaSingularAnnihilationOperator m hm hr hb hp α hα c)).mpr
  intro ε hε
  obtain ⟨R₀,hR₀⟩ := eventually_atTop.mp ((tendsto_order.mp herr).2 ε hε)
  let R := max R₀ 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨⟨R,hR⟩,fun ℓ hℓ => ?_⟩
  rw [dist_eq_norm (weightedFullAlphaCutoffOperator m hm hr hb hp α hα c ℓ)
    (weightedFullAlphaSingularAnnihilationOperator m hm hr hb hp α hα c)]
  exact (weightedFullAlphaSingularAnnihilationOperator_error m hm hr hb hp α hα c R hR ℓ hℓ).trans_lt
    (hR₀ R (le_max_left _ _))

/-- The singular annihilation form on the original full alpha graph. -/
def weightedFullAlphaSingularAnnihilationForm : BoundedForm (AlphaFullFormDomain α) :=
  operatorBoundedForm (Q := AlphaFullFormDomain α)
    (weightedFullAlphaSingularAnnihilationOperator m hm hr hb hp α hα c)

theorem weightedFullAlphaSingularAnnihilationForm_tendsto :
    Tendsto (fun ℓ : PositiveCutoff => weightedFullAlphaAnnihilationForm m hm hr hb hp α hα
      (physicalInverseNormCutoffSmearing c ℓ.val ℓ.property)) atTop
      (𝓝 (weightedFullAlphaSingularAnnihilationForm m hm hr hb hp α hα c)) := by
  have h := ((operatorFormIsometry (Q := AlphaFullFormDomain α)).continuous.tendsto
    (weightedFullAlphaSingularAnnihilationOperator m hm hr hb hp α hα c)).comp
      (weightedFullAlphaSingularAnnihilationOperator_tendsto m hm hr hb hp α hα c)
  exact h

theorem weightedFullAlphaSingularAnnihilationForm_unique
    (B : BoundedForm (AlphaFullFormDomain α))
    (hB : Tendsto (fun ℓ : PositiveCutoff => weightedFullAlphaAnnihilationForm m hm hr hb hp α hα
      (physicalInverseNormCutoffSmearing c ℓ.val ℓ.property)) atTop (𝓝 B)) :
    B = weightedFullAlphaSingularAnnihilationForm m hm hr hb hp α hα c :=
  tendsto_nhds_unique hB (weightedFullAlphaSingularAnnihilationForm_tendsto m hm hr hb hp α hα c)

theorem alphaFullNumberMap_ambient (u : AlphaFullFormDomain α) :
    (show (physicalShiftedNumberPower (1/2)).domain from alphaFullNumberMap α hα u).val =
      alphaFullPhysicalInclusion α u :=
  (freeFormNumberMap_ambient (alphaFullToFreeForm α hα u)).trans (alphaFullToFreeForm_ambient α hα u)

def weightedFullAlphaCutoffHermitianForm (ℓ : PositiveCutoff) : BoundedForm (AlphaFullFormDomain α) :=
  hermitianOperatorBoundedForm (E := AlphaFullFormDomain α)
    (weightedFullAlphaCutoffOperator m hm hr hb hp α hα c ℓ)

def weightedFullAlphaSingularHermitianForm : BoundedForm (AlphaFullFormDomain α) :=
  hermitianOperatorBoundedForm (E := AlphaFullFormDomain α)
    (weightedFullAlphaSingularAnnihilationOperator m hm hr hb hp α hα c)

theorem weightedFullAlphaSingularHermitianForm_hermitian (s t : AlphaFullFormDomain α) :
    weightedFullAlphaSingularHermitianForm m hm hr hb hp α hα c s t =
      star (weightedFullAlphaSingularHermitianForm m hm hr hb hp α hα c t s) :=
  hermitianOperatorBoundedForm_hermitian (E := AlphaFullFormDomain α) _ s t

theorem weightedFullAlphaSingularHermitianForm_tendsto :
    Tendsto (weightedFullAlphaCutoffHermitianForm m hm hr hb hp α hα c) atTop
      (𝓝 (weightedFullAlphaSingularHermitianForm m hm hr hb hp α hα c)) := by
  exact hermitianOperatorBoundedForm_tendsto (E := AlphaFullFormDomain α)
    (weightedFullAlphaSingularAnnihilationOperator_tendsto m hm hr hb hp α hα c)

/-- The finite Hermitian approximants are precisely the original full-space
annihilation-plus-creation field pairing, with alpha^(-1) outside the field. -/
theorem weightedFullAlphaCutoffHermitianForm_apply (ℓ : PositiveCutoff) (s t : AlphaFullFormDomain α) :
    weightedFullAlphaCutoffHermitianForm m hm hr hb hp α hα c ℓ s t =
      ((α⁻¹ : ℝ) : ℂ)*⟪alphaFullPhysicalInclusion α s,
        configurationWeightedTranslatedAnnihilation m hm hr hb hp (physicalInverseNormCutoffSmearing c ℓ.val ℓ.property)
          (alphaFullNumberMap α hα t)+
        configurationWeightedTranslatedCreation m hm hr hb hp (physicalInverseNormCutoffSmearing c ℓ.val ℓ.property)
          (alphaFullNumberMap α hα t)⟫_ℂ := by
  let g := physicalInverseNormCutoffSmearing c ℓ.val ℓ.property
  let A := weightedFullAlphaCutoffOperator m hm hr hb hp α hα c ℓ
  have hpair :
      ⟪configurationWeightedTranslatedCreation m hm hr hb hp g (alphaFullNumberMap α hα t),alphaFullPhysicalInclusion α s⟫_ℂ =
      ⟪alphaFullPhysicalInclusion α t,configurationWeightedTranslatedAnnihilation m hm hr hb hp g (alphaFullNumberMap α hα s)⟫_ℂ := by
    rw [← alphaFullNumberMap_ambient α hα s,← alphaFullNumberMap_ambient α hα t]
    unfold configurationWeightedTranslatedCreation configurationWeightedTranslatedAnnihilation
    exact configurationWeightedFull_pairing m hm hr hb hp _ _ _ _ _
  have hform : operatorBoundedForm (Q := AlphaFullFormDomain α) A =
      weightedFullAlphaAnnihilationForm m hm hr hb hp α hα g := rfl
  have hvalue : weightedFullAlphaCutoffHermitianForm m hm hr hb hp α hα c ℓ s t =
      weightedFullAlphaAnnihilationForm m hm hr hb hp α hα g s t+
        star (weightedFullAlphaAnnihilationForm m hm hr hb hp α hα g t s) := by
    delta weightedFullAlphaCutoffHermitianForm
    calc
      _ = operatorBoundedForm (Q := AlphaFullFormDomain α) A s t+
          star (operatorBoundedForm (Q := AlphaFullFormDomain α) A t s) := by
        with_reducible exact hermitianOperatorBoundedForm_apply_form (E := AlphaFullFormDomain α) A s t
      _ = _ := by rw [hform]
  rw [hvalue,weightedFullAlphaAnnihilationForm_apply,weightedFullAlphaAnnihilationForm_apply]
  have hcoef : star ((α⁻¹ : ℝ) : ℂ) = ((α⁻¹ : ℝ) : ℂ) := by simp
  have hstar : star ⟪configurationWeightedTranslatedCreation m hm hr hb hp g (alphaFullNumberMap α hα t),
      alphaFullPhysicalInclusion α s⟫_ℂ =
      ⟪alphaFullPhysicalInclusion α s,configurationWeightedTranslatedCreation m hm hr hb hp g (alphaFullNumberMap α hα t)⟫_ℂ :=
    inner_conj_symm (𝕜 := ℂ) (alphaFullPhysicalInclusion α s)
      (configurationWeightedTranslatedCreation m hm hr hb hp g (alphaFullNumberMap α hα t))
  rw [star_mul,hcoef,← hpair,hstar]
  rw [inner_add_right]
  ring

end Spatial.Bosons

end
end
