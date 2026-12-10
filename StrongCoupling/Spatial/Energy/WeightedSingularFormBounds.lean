import StrongCoupling.Spatial.Energy.HermitianCutoffForms
import StrongCoupling.Spatial.Energy.WeightedFiberCutoffForms
import StrongCoupling.Spatial.Energy.WeightedFullSpaceSingularLimit

/-!
# Weighted Singular Form Bounds
-/

section

/-! Actual compressed fiber cutoff operators and the operator representing
the ALREADY VERIFIED fiber form limit. Closedness of an isometric image,
not a new analytic assumption, supplies this representation. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ENNReal Classical
namespace Spatial.Bosons
open Spatial.Analysis Spatial.Operators
variable {J : Type*}
variable (m : ∀ n, Coordinates (n+1) → ℂ) (hm : ∀ n, Measurable (m n))
  {r : ℝ} (hr : 0 ≤ r) (hb : ∀ n, ∀ᵐ K ∂sectorMeasure (n+1), ‖m n K‖ ≤ r)
  (hp : ∀ n (τ : Equiv.Perm (Fin n)) K,
    m n (coordinatePermutation (n+1) (extendSpectator n τ) K) = m n K)

def weightedFiberAlphaAnnihilationOperator (b : HilbertBasis J ℂ OneBoson)
    (α : ℝ) (hα : 1 ≤ α) (g : OneBoson) :
    AlphaMomentumNumberGraph b α →L[ℂ] AlphaMomentumNumberGraph b α :=
  ((α⁻¹ : ℝ) : ℂ) • ((ContinuousLinearMap.adjoint (𝕜 := ℂ)
    (E := AlphaMomentumNumberGraph b α) (F := BosonicFockSpace) (alphaFiberAmbient b α)).comp
      ((configurationWeightedAnnihilationHalfMap m hm hr hb hp g).comp (alphaFiberNumberMap b α hα)))

theorem weightedFiberAlphaAnnihilationOperator_form (b : HilbertBasis J ℂ OneBoson)
    (α : ℝ) (hα : 1 ≤ α) (g : OneBoson) :
    operatorBoundedForm (Q := AlphaMomentumNumberGraph b α)
      (weightedFiberAlphaAnnihilationOperator m hm hr hb hp b α hα g) =
      weightedFiberAnnihilationForm m hm hr hb hp b α hα g := by
  ext s t
  rw [operatorBoundedForm_apply (Q := AlphaMomentumNumberGraph b α),weightedFiberAnnihilationForm_apply]
  simp only [weightedFiberAlphaAnnihilationOperator,smul_apply,ContinuousLinearMap.comp_apply]
  rw [inner_smul_right (𝕜 := ℂ) (E := AlphaMomentumNumberGraph b α) s _ ((α⁻¹ : ℝ) : ℂ)]
  rw [ContinuousLinearMap.adjoint_inner_right (𝕜 := ℂ) (E := AlphaMomentumNumberGraph b α)
    (F := BosonicFockSpace) (alphaFiberAmbient b α) s _]

variable (b : HilbertBasis J ℂ OneBoson)
  (hinv : ∀ n a K, m n (configurationShift (n+1) a K) = m n K)
  (α : ℝ) (hα : 1 ≤ α) (c : ℝ)

theorem exists_weightedFiberSingularAnnihilationOperator :
    ∃ A : AlphaMomentumNumberGraph b α →L[ℂ] AlphaMomentumNumberGraph b α,
      operatorBoundedForm (Q := AlphaMomentumNumberGraph b α) A =
        weightedFiberSingularAnnihilationForm m hm hr hb hp b hinv α hα c := by
  let F := operatorFormIsometry (Q := AlphaMomentumNumberGraph b α)
  have hc : IsClosed (Set.range (F : (AlphaMomentumNumberGraph b α →L[ℂ] AlphaMomentumNumberGraph b α) →
      BoundedForm (AlphaMomentumNumberGraph b α))) := by
    have hF : Isometry (F : (AlphaMomentumNumberGraph b α →L[ℂ] AlphaMomentumNumberGraph b α) →
        BoundedForm (AlphaMomentumNumberGraph b α)) := (operatorFormIsometry (Q := AlphaMomentumNumberGraph b α)).isometry
    have he : Topology.IsClosedEmbedding (F : (AlphaMomentumNumberGraph b α →L[ℂ] AlphaMomentumNumberGraph b α) →
        BoundedForm (AlphaMomentumNumberGraph b α)) := Isometry.isClosedEmbedding
          (f := (F : (AlphaMomentumNumberGraph b α →L[ℂ] AlphaMomentumNumberGraph b α) →
            BoundedForm (AlphaMomentumNumberGraph b α))) hF
    exact he.isClosed_range
  have ht := weightedFiberSingularAnnihilationForm_tendsto m hm hr hb hp b hinv α hα c
  have hmem := hc.mem_of_tendsto ht (Eventually.of_forall (fun ℓ : PositiveCutoff => by
    refine ⟨weightedFiberAlphaAnnihilationOperator m hm hr hb hp b α hα
      (physicalInverseNormCutoffSmearing c ℓ.val ℓ.property),?_⟩
    exact weightedFiberAlphaAnnihilationOperator_form m hm hr hb hp b α hα _))
  exact hmem

/-- This represents the existing fiber singular form; its proof and
norm-limit verification are reused unchanged. -/
def weightedFiberSingularAnnihilationOperator :
    AlphaMomentumNumberGraph b α →L[ℂ] AlphaMomentumNumberGraph b α :=
  (exists_weightedFiberSingularAnnihilationOperator m hm hr hb hp b hinv α hα c).choose

theorem weightedFiberSingularAnnihilationOperator_form :
    operatorBoundedForm (Q := AlphaMomentumNumberGraph b α)
      (weightedFiberSingularAnnihilationOperator m hm hr hb hp b hinv α hα c) =
      weightedFiberSingularAnnihilationForm m hm hr hb hp b hinv α hα c :=
  (exists_weightedFiberSingularAnnihilationOperator m hm hr hb hp b hinv α hα c).choose_spec

/-- Cutoff OPERATOR convergence follows from the existing FORM convergence
by the same verified isometry, without repeating its Cauchy construction. -/
theorem weightedFiberSingularAnnihilationOperator_tendsto :
    Tendsto (fun ℓ : PositiveCutoff => weightedFiberAlphaAnnihilationOperator m hm hr hb hp b α hα
      (physicalInverseNormCutoffSmearing c ℓ.val ℓ.property)) atTop
      (𝓝 (weightedFiberSingularAnnihilationOperator m hm hr hb hp b hinv α hα c)) := by
  have ht := weightedFiberSingularAnnihilationForm_tendsto m hm hr hb hp b hinv α hα c
  apply (Metric.tendsto_atTop
    (u := fun ℓ : PositiveCutoff => weightedFiberAlphaAnnihilationOperator m hm hr hb hp b α hα
      (physicalInverseNormCutoffSmearing c ℓ.val ℓ.property))
    (a := weightedFiberSingularAnnihilationOperator m hm hr hb hp b hinv α hα c)).mpr
  intro ε hε
  obtain ⟨L,hL⟩ := (Metric.tendsto_atTop
    (u := weightedFiberCutoffForm m hm hr hb hp b α hα c)
    (a := weightedFiberSingularAnnihilationForm m hm hr hb hp b hinv α hα c)).mp ht ε hε
  refine ⟨L,fun ℓ hℓ => ?_⟩
  have he := (operatorFormIsometry (Q := AlphaMomentumNumberGraph b α)).isometry.dist_eq
    (weightedFiberAlphaAnnihilationOperator m hm hr hb hp b α hα (physicalInverseNormCutoffSmearing c ℓ.val ℓ.property))
    (weightedFiberSingularAnnihilationOperator m hm hr hb hp b hinv α hα c)
  change dist (operatorBoundedForm (Q := AlphaMomentumNumberGraph b α)
      (weightedFiberAlphaAnnihilationOperator m hm hr hb hp b α hα (physicalInverseNormCutoffSmearing c ℓ.val ℓ.property)))
    (operatorBoundedForm (Q := AlphaMomentumNumberGraph b α)
      (weightedFiberSingularAnnihilationOperator m hm hr hb hp b hinv α hα c)) = _ at he
  rw [weightedFiberAlphaAnnihilationOperator_form,weightedFiberSingularAnnihilationOperator_form] at he
  rw [← he]
  exact hL ℓ hℓ

end Spatial.Bosons

end
end

section

/-! Hermitian singular fiber interactions on the original alpha graph,
with literal finite-cutoff annihilation-plus-creation pairings. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace ENNReal Classical
namespace Spatial.Bosons
open Spatial.Analysis Spatial.Operators
variable {J : Type*}

theorem alphaFiberNumberMap_ambient (b : HilbertBasis J ℂ OneBoson)
    (α : ℝ) (hα : 1 ≤ α) (u : AlphaMomentumNumberGraph b α) :
    numberDomainEmbedding (1/2) (by norm_num) (alphaFiberNumberMap b α hα u) = alphaFiberAmbient b α u :=
  alphaFiberNumberLinear_embedding b α (by linarith) u

variable (m : ∀ n, Coordinates (n+1) → ℂ) (hm : ∀ n, Measurable (m n))
  {r : ℝ} (hr : 0 ≤ r) (hb : ∀ n, ∀ᵐ K ∂sectorMeasure (n+1), ‖m n K‖ ≤ r)
  (hp : ∀ n (τ : Equiv.Perm (Fin n)) K,
    m n (coordinatePermutation (n+1) (extendSpectator n τ) K) = m n K)
  (b : HilbertBasis J ℂ OneBoson)
  (hinv : ∀ n a K, m n (configurationShift (n+1) a K) = m n K)
  (α : ℝ) (hα : 1 ≤ α) (c : ℝ)

def weightedFiberCutoffHermitianForm (ℓ : PositiveCutoff) : BoundedForm (AlphaMomentumNumberGraph b α) :=
  hermitianOperatorBoundedForm (E := AlphaMomentumNumberGraph b α)
    (weightedFiberAlphaAnnihilationOperator m hm hr hb hp b α hα
      (physicalInverseNormCutoffSmearing c ℓ.val ℓ.property))

def weightedFiberSingularHermitianForm : BoundedForm (AlphaMomentumNumberGraph b α) :=
  hermitianOperatorBoundedForm (E := AlphaMomentumNumberGraph b α)
    (weightedFiberSingularAnnihilationOperator m hm hr hb hp b hinv α hα c)

theorem weightedFiberSingularHermitianForm_hermitian (s t : AlphaMomentumNumberGraph b α) :
    weightedFiberSingularHermitianForm m hm hr hb hp b hinv α hα c s t =
      star (weightedFiberSingularHermitianForm m hm hr hb hp b hinv α hα c t s) :=
  hermitianOperatorBoundedForm_hermitian (E := AlphaMomentumNumberGraph b α) _ s t

theorem weightedFiberSingularHermitianForm_tendsto :
    Tendsto (weightedFiberCutoffHermitianForm m hm hr hb hp b α hα c) atTop
      (𝓝 (weightedFiberSingularHermitianForm m hm hr hb hp b hinv α hα c)) :=
  hermitianOperatorBoundedForm_tendsto (E := AlphaMomentumNumberGraph b α)
    (weightedFiberSingularAnnihilationOperator_tendsto m hm hr hb hp b hinv α hα c)

/-- The finite Hermitian approximants use the original Fock inclusion and
actual weighted A+C maps, with the real alpha inverse outside the field. -/
theorem weightedFiberCutoffHermitianForm_apply (ℓ : PositiveCutoff) (s t : AlphaMomentumNumberGraph b α) :
    weightedFiberCutoffHermitianForm m hm hr hb hp b α hα c ℓ s t =
      ((α⁻¹ : ℝ) : ℂ)*⟪alphaFiberAmbient b α s,
        configurationWeightedAnnihilationHalfMap m hm hr hb hp
          (physicalInverseNormCutoffSmearing c ℓ.val ℓ.property) (alphaFiberNumberMap b α hα t)+
        configurationWeightedCreationHalfMap m hm hr hb hp
          (physicalInverseNormCutoffSmearing c ℓ.val ℓ.property) (alphaFiberNumberMap b α hα t)⟫_ℂ := by
  let g := physicalInverseNormCutoffSmearing c ℓ.val ℓ.property
  let A := weightedFiberAlphaAnnihilationOperator m hm hr hb hp b α hα g
  have hpair := configurationWeightedHalfMap_pairing m hm hr hb hp g
    (alphaFiberNumberMap b α hα t) (alphaFiberNumberMap b α hα s)
  rw [alphaFiberNumberMap_ambient,alphaFiberNumberMap_ambient] at hpair
  have hform : operatorBoundedForm (Q := AlphaMomentumNumberGraph b α) A =
      weightedFiberAnnihilationForm m hm hr hb hp b α hα g :=
    weightedFiberAlphaAnnihilationOperator_form m hm hr hb hp b α hα g
  have hvalue : weightedFiberCutoffHermitianForm m hm hr hb hp b α hα c ℓ s t =
      weightedFiberAnnihilationForm m hm hr hb hp b α hα g s t+
        star (weightedFiberAnnihilationForm m hm hr hb hp b α hα g t s) := by
    delta weightedFiberCutoffHermitianForm
    calc
      _ = operatorBoundedForm (Q := AlphaMomentumNumberGraph b α) A s t+
          star (operatorBoundedForm (Q := AlphaMomentumNumberGraph b α) A t s) := by
        with_reducible exact hermitianOperatorBoundedForm_apply_form (E := AlphaMomentumNumberGraph b α) A s t
      _ = _ := by rw [hform]
  rw [hvalue,weightedFiberAnnihilationForm_apply,weightedFiberAnnihilationForm_apply]
  have hcoef : star ((α⁻¹ : ℝ) : ℂ) = ((α⁻¹ : ℝ) : ℂ) := by simp
  have hstar : star ⟪configurationWeightedCreationHalfMap m hm hr hb hp g (alphaFiberNumberMap b α hα t),
      alphaFiberAmbient b α s⟫_ℂ =
      ⟪alphaFiberAmbient b α s,configurationWeightedCreationHalfMap m hm hr hb hp g (alphaFiberNumberMap b α hα t)⟫_ℂ :=
    inner_conj_symm (𝕜 := ℂ) (alphaFiberAmbient b α s)
      (configurationWeightedCreationHalfMap m hm hr hb hp g (alphaFiberNumberMap b α hα t))
  rw [star_mul,hcoef,← hpair,hstar,inner_add_right]
  ring

end Spatial.Bosons

end
end

section

/-! Two-cutoff diagonal estimates on the original full/fiber alpha graphs.
These are the numerical input to the direct closedness proof. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace ENNReal Classical
namespace Spatial.Bosons
open Spatial.Analysis Spatial.Operators

private theorem hermitian_cutoff_diagonal_difference
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (A B : E →L[ℂ] E) (u : E) :
    ‖hermitianOperatorBoundedForm A u u - hermitianOperatorBoundedForm B u u‖ ≤
      2*‖A-B‖*‖u‖^2 := by
  have he : hermitianOperatorBoundedForm A u u - hermitianOperatorBoundedForm B u u =
      ⟪u,(A-B) u⟫_ℂ + star ⟪u,(A-B) u⟫_ℂ := by
    simp only [hermitianOperatorBoundedForm_apply,sub_apply,
      inner_sub_right,star_sub]
    ring
  rw [he]
  have hi := (norm_inner_le_norm (𝕜 := ℂ) u ((A-B) u)).trans
    (mul_le_mul_of_nonneg_left ((A-B).le_opNorm u) (norm_nonneg u))
  have hn := norm_add_le (⟪u,(A-B) u⟫_ℂ) (star ⟪u,(A-B) u⟫_ℂ)
  rw [norm_star] at hn
  nlinarith

private theorem cutoff_young (η B a q : ℝ) (hη : 0 < η) :
    B*a*q ≤ η/2*q^2 + (B^2/(2*η))*a^2 := by
  have he : η/2*q^2 + (B^2/(2*η))*a^2 = ((η*q)^2+(B*a)^2)/(2*η) := by
    field_simp

  rw [he]
  apply (le_div_iff₀ (by positivity : (0:ℝ)<2*η)).mpr
  nlinarith [sq_nonneg (η*q-B*a)]

variable (m : ∀ n, Coordinates (n+1) → ℂ) (hm : ∀ n, Measurable (m n))
  {r : ℝ} (hr : 0 ≤ r) (hb : ∀ n, ∀ᵐ K ∂sectorMeasure (n+1), ‖m n K‖ ≤ r)
  (hp : ∀ n (τ : Equiv.Perm (Fin n)) K,
    m n (coordinatePermutation (n+1) (extendSpectator n τ) K) = m n K)

/-- The low-frequency bound retains the original physical ambient norm. -/
theorem weightedFullAlphaAnnihilationForm_diagonal_bound
    (α : ℝ) (hα : 1 ≤ α) (g : OneBoson) (u : AlphaFullFormDomain α) :
    ‖weightedFullAlphaAnnihilationForm m hm hr hb hp α hα g u u‖ ≤
      (‖g‖*r)*‖alphaFullPhysicalInclusion α u‖*‖u‖ := by
  rw [weightedFullAlphaAnnihilationForm_apply,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr (by linarith : 0 ≤ α))]
  have ha : ‖configurationWeightedTranslatedAnnihilation m hm hr hb hp g (alphaFullNumberMap α hα u)‖ ≤
      (‖g‖*r)*‖alphaFullNumberMap α hα u‖ :=
    ((configurationWeightedTranslatedAnnihilation m hm hr hb hp g).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (configurationWeightedTranslatedAnnihilation_norm m hm hr hb hp g) (norm_nonneg _))
  calc
    _ ≤ α⁻¹*(‖alphaFullPhysicalInclusion α u‖*((‖g‖*r)*‖alphaFullNumberMap α hα u‖)) :=
      mul_le_mul_of_nonneg_left ((norm_inner_le_norm (𝕜 := ℂ) _ _).trans
        (mul_le_mul_of_nonneg_left ha (norm_nonneg _))) (inv_nonneg.mpr (by linarith))
    _ = (‖g‖*r)*‖alphaFullPhysicalInclusion α u‖*(α⁻¹*‖alphaFullNumberMap α hα u‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (alphaFullNumberMap_scaled_bound α hα u) (by positivity)

/-- The norm-limit tail, including the Hermitian factor two. -/
theorem weightedFullAlphaSingularHermitianForm_diagonal_tail
    (α : ℝ) (hα : 1 ≤ α) (c L : ℝ) (hL : 0 < L) (u : AlphaFullFormDomain α) :
    ‖weightedFullAlphaCutoffHermitianForm m hm hr hb hp α hα c ⟨L,hL⟩ u u -
      weightedFullAlphaSingularHermitianForm m hm hr hb hp α hα c u u‖ ≤
      2*weightedFullAlphaCutoffError r c L*‖u‖^2 := by
  have he := weightedFullAlphaSingularAnnihilationOperator_error m hm hr hb hp α hα c L hL ⟨L,hL⟩ le_rfl
  change ‖hermitianOperatorBoundedForm _ u u - hermitianOperatorBoundedForm _ u u‖ ≤ _
  exact (hermitian_cutoff_diagonal_difference _ _ u).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by norm_num)) (sq_nonneg _))

theorem weightedFullAlphaCutoffHermitianForm_diagonal_low
    (α : ℝ) (hα : 1 ≤ α) (c L : ℝ) (hL : 0 < L) (u : AlphaFullFormDomain α) :
    ‖weightedFullAlphaCutoffHermitianForm m hm hr hb hp α hα c ⟨L,hL⟩ u u‖ ≤
      (2*‖physicalInverseNormCutoffSmearing c L hL‖*r)*‖alphaFullPhysicalInclusion α u‖*‖u‖ := by
  let g := physicalInverseNormCutoffSmearing c L hL
  have hv : weightedFullAlphaCutoffHermitianForm m hm hr hb hp α hα c ⟨L,hL⟩ u u =
      weightedFullAlphaAnnihilationForm m hm hr hb hp α hα g u u +
        star (weightedFullAlphaAnnihilationForm m hm hr hb hp α hα g u u) := by
    let A := weightedFullAlphaCutoffOperator m hm hr hb hp α hα c ⟨L,hL⟩
    have hf : operatorBoundedForm (Q := AlphaFullFormDomain α) A =
        weightedFullAlphaAnnihilationForm m hm hr hb hp α hα g := rfl
    delta weightedFullAlphaCutoffHermitianForm
    calc
      _ = operatorBoundedForm (Q := AlphaFullFormDomain α) A u u +
          star (operatorBoundedForm (Q := AlphaFullFormDomain α) A u u) := by
        with_reducible exact hermitianOperatorBoundedForm_apply_form A u u
      _ = _ := by rw [hf]
  rw [hv]
  have hn := norm_add_le (weightedFullAlphaAnnihilationForm m hm hr hb hp α hα g u u)
    (star (weightedFullAlphaAnnihilationForm m hm hr hb hp α hα g u u))
  rw [norm_star] at hn
  have h := weightedFullAlphaAnnihilationForm_diagonal_bound m hm hr hb hp α hα g u
  change ‖_‖ ≤ (2*‖g‖*r)*‖alphaFullPhysicalInclusion α u‖*‖u‖
  nlinarith

/-- Constants are selected before alpha and the state. The graph energy will
subsequently be split into the original kinetic, number, and ambient terms. -/
theorem weightedFullAlphaSingularHermitianForm_infinitesimal_graph_bound
    (c η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (α : ℝ) (hα : 1 ≤ α) (u : AlphaFullFormDomain α),
      ‖weightedFullAlphaSingularHermitianForm m hm hr hb hp α hα c u u‖ ≤
        η*‖u‖^2 + C*‖alphaFullPhysicalInclusion α u‖^2 := by
  have herr : Tendsto (weightedFullAlphaCutoffError r c) atTop (𝓝 0) :=
    Real.tendsto_sqrt_atTop.const_div_atTop _
  obtain ⟨R,hR⟩ := eventually_atTop.mp ((tendsto_order.mp herr).2 (η/4) (by positivity))
  let L := max R 1
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hsmall : 2*weightedFullAlphaCutoffError r c L ≤ η/2 := by
    have h := hR L (le_max_left _ _)
    linarith
  let B := 2*‖physicalInverseNormCutoffSmearing c L hL‖*r
  refine ⟨B^2/(2*η),by positivity,?_⟩
  intro α hα u
  have htail := weightedFullAlphaSingularHermitianForm_diagonal_tail m hm hr hb hp α hα c L hL u
  have hlow := weightedFullAlphaCutoffHermitianForm_diagonal_low m hm hr hb hp α hα c L hL u
  have htri := norm_sub_le
    (weightedFullAlphaCutoffHermitianForm m hm hr hb hp α hα c ⟨L,hL⟩ u u -
      weightedFullAlphaSingularHermitianForm m hm hr hb hp α hα c u u)
    (weightedFullAlphaCutoffHermitianForm m hm hr hb hp α hα c ⟨L,hL⟩ u u)
  have hy := cutoff_young η B ‖alphaFullPhysicalInclusion α u‖ ‖u‖ hη
  have ht := mul_le_mul_of_nonneg_right hsmall (sq_nonneg ‖u‖)
  have he : (weightedFullAlphaCutoffHermitianForm m hm hr hb hp α hα c ⟨L,hL⟩ u u -
      weightedFullAlphaSingularHermitianForm m hm hr hb hp α hα c u u) -
      weightedFullAlphaCutoffHermitianForm m hm hr hb hp α hα c ⟨L,hL⟩ u u =
      -weightedFullAlphaSingularHermitianForm m hm hr hb hp α hα c u u := by ring
  rw [he,norm_neg] at htri
  change ‖_‖ ≤ η*‖u‖^2+(B^2/(2*η))*‖alphaFullPhysicalInclusion α u‖^2
  change ‖_‖ ≤ B*‖alphaFullPhysicalInclusion α u‖*‖u‖ at hlow
  linarith

/-- The low-frequency bound retains the original physical ambient norm. -/
theorem weightedFiberAnnihilationForm_diagonal_bound
    {J : Type*} (b : HilbertBasis J ℂ OneBoson) (α : ℝ) (hα : 1 ≤ α) (g : OneBoson) (u : AlphaMomentumNumberGraph b α) :
    ‖weightedFiberAnnihilationForm m hm hr hb hp b α hα g u u‖ ≤
      (‖g‖*r)*‖alphaFiberAmbient b α u‖*‖u‖ := by
  rw [weightedFiberAnnihilationForm_apply,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr (by linarith : 0 ≤ α))]
  have ha : ‖configurationWeightedAnnihilationHalfMap m hm hr hb hp g (alphaFiberNumberMap b α hα u)‖ ≤
      (‖g‖*r)*‖alphaFiberNumberMap b α hα u‖ :=
    ((configurationWeightedAnnihilationHalfMap m hm hr hb hp g).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (configurationWeightedAnnihilationHalfMap_norm m hm hr hb hp g) (norm_nonneg _))
  calc
    _ ≤ α⁻¹*(‖alphaFiberAmbient b α u‖*((‖g‖*r)*‖alphaFiberNumberMap b α hα u‖)) :=
      mul_le_mul_of_nonneg_left ((norm_inner_le_norm (𝕜 := ℂ) _ _).trans
        (mul_le_mul_of_nonneg_left ha (norm_nonneg _))) (inv_nonneg.mpr (by linarith))
    _ = (‖g‖*r)*‖alphaFiberAmbient b α u‖*(α⁻¹*‖alphaFiberNumberMap b α hα u‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (alphaFiberNumberLinear_scaled_bound b α hα u) (by positivity)

end Spatial.Bosons

end
end
