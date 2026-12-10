import StrongCoupling.Spatial.Energy.WeightedSingularFormBounds

/-!
# Weighted Fiber Singular Form Bounds
-/

section

/-! Direct closedness on the actual alpha full-space graph. The free part
is the existing graph action, and the interaction is the verified limit. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ENNReal Classical
namespace Spatial.Bosons
open Spatial.Analysis Spatial.Operators

theorem alphaFullPhysicalInclusion_injective (α : ℝ) :
    Function.Injective (alphaFullPhysicalInclusion α) := by
  intro u v h
  obtain ⟨s,rfl⟩ := (graphLift_bijective (alphaFullFormOperator α) (alphaFullFormOperator_closed α)).2 u
  obtain ⟨t,rfl⟩ := (graphLift_bijective (alphaFullFormOperator α) (alphaFullFormOperator_closed α)).2 v
  apply congrArg (graphLift (alphaFullFormOperator α) (alphaFullFormOperator_closed α))
  apply Subtype.ext
  exact h

theorem alphaFullPhysicalInclusion_dense (α : ℝ) (hα : 1 ≤ α) :
    DenseRange (alphaFullPhysicalInclusion α) := by
  have hs : range freeFormDomainInclusion ⊆ range (alphaFullPhysicalInclusion α) := by
    rintro y ⟨v,rfl⟩
    refine ⟨alphaFullFormGraphInput α (by linarith) v,?_⟩
    exact alphaFullFormGraphMap_inclusion α (by linarith) v
  intro x
  exact closure_mono hs (freeFormDomainInclusion_dense x)

variable (m : ∀ n, Coordinates (n+1) → ℂ) (hm : ∀ n, Measurable (m n))
  {r : ℝ} (hr : 0 ≤ r) (hb : ∀ n, ∀ᵐ K ∂sectorMeasure (n+1), ‖m n K‖ ≤ r)
  (hp : ∀ n (τ : Equiv.Perm (Fin n)) K,
    m n (coordinatePermutation (n+1) (extendSpectator n τ) K) = m n K)
  (α : ℝ) (hα : 1 ≤ α) (c : ℝ)

def weightedFullAlphaHamiltonianForm : AlgebraicForm (AlphaFullFormDomain α) := by
  with_reducible exact embeddingForm (graphAction (alphaFullFormOperator α) (alphaFullFormOperator_closed α)) +
    boundedFormAlgebraic (Q := AlphaFullFormDomain α) (weightedFullAlphaSingularHermitianForm m hm hr hb hp α hα c)

theorem weightedFullAlphaHamiltonianForm_apply (u v : AlphaFullFormDomain α) :
    weightedFullAlphaHamiltonianForm m hm hr hb hp α hα c u v =
      ⟪graphAction (alphaFullFormOperator α) (alphaFullFormOperator_closed α) u,
        graphAction (alphaFullFormOperator α) (alphaFullFormOperator_closed α) v⟫_ℂ +
      weightedFullAlphaSingularHermitianForm m hm hr hb hp α hα c u v := rfl

theorem weightedFullAlphaHamiltonianForm_hermitian (u v : AlphaFullFormDomain α) :
    weightedFullAlphaHamiltonianForm m hm hr hb hp α hα c u v =
      star (weightedFullAlphaHamiltonianForm m hm hr hb hp α hα c v u) := by
  rw [weightedFullAlphaHamiltonianForm_apply,weightedFullAlphaHamiltonianForm_apply,star_add,
    ← weightedFullAlphaSingularHermitianForm_hermitian m hm hr hb hp α hα c u v]
  exact congrArg (fun z : ℂ => z + weightedFullAlphaSingularHermitianForm m hm hr hb hp α hα c u v)
    (inner_conj_symm (𝕜 := ℂ) _ _).symm

theorem weightedFullAlphaHamiltonianForm_continuous :
    Continuous (fun p : AlphaFullFormDomain α × AlphaFullFormDomain α =>
      weightedFullAlphaHamiltonianForm m hm hr hb hp α hα c p.1 p.2) := by
  let K := graphAction (alphaFullFormOperator α) (alphaFullFormOperator_closed α)
  let V := weightedFullAlphaSingularHermitianForm m hm hr hb hp α hα c
  have hK := (K.continuous.comp continuous_fst).inner (𝕜 := ℂ) (K.continuous.comp continuous_snd)
  have hV := (V.continuous.comp continuous_fst).clm_apply continuous_snd
  exact hK.add hV

/-- The bound is chosen once for all alpha>=1. -/
def weightedFullInteractionRemainder : ℝ :=
  (weightedFullAlphaSingularHermitianForm_infinitesimal_graph_bound m hm hr hb hp c (1/2) (by norm_num)).choose

theorem weightedFullInteractionRemainder_nonneg : 0 ≤ weightedFullInteractionRemainder m hm hr hb hp c :=
  (weightedFullAlphaSingularHermitianForm_infinitesimal_graph_bound m hm hr hb hp c (1/2) (by norm_num)).choose_spec.1

theorem weightedFullInteractionRemainder_bound (u : AlphaFullFormDomain α) :
    ‖weightedFullAlphaSingularHermitianForm m hm hr hb hp α hα c u u‖ ≤
      (1/2)*‖u‖^2+weightedFullInteractionRemainder m hm hr hb hp c*‖alphaFullPhysicalInclusion α u‖^2 :=
  (weightedFullAlphaSingularHermitianForm_infinitesimal_graph_bound m hm hr hb hp c (1/2) (by norm_num)).choose_spec.2 α hα u

theorem weightedFullAlphaHamiltonianForm_shift_bounds (u : AlphaFullFormDomain α) :
    (1/2)*‖u‖^2 ≤ (weightedFullAlphaHamiltonianForm m hm hr hb hp α hα c u u).re +
      (weightedFullInteractionRemainder m hm hr hb hp c+1)*‖alphaFullPhysicalInclusion α u‖^2 ∧
    (weightedFullAlphaHamiltonianForm m hm hr hb hp α hα c u u).re +
      (weightedFullInteractionRemainder m hm hr hb hp c+1)*‖alphaFullPhysicalInclusion α u‖^2 ≤
      (3/2+2*weightedFullInteractionRemainder m hm hr hb hp c)*‖u‖^2 := by
  let C := weightedFullInteractionRemainder m hm hr hb hp c
  let V := weightedFullAlphaSingularHermitianForm m hm hr hb hp α hα c
  have hC : 0 ≤ C := weightedFullInteractionRemainder_nonneg m hm hr hb hp c
  have hV : |(V u u).re| ≤ (1/2)*‖u‖^2+C*‖alphaFullPhysicalInclusion α u‖^2 :=
    (Complex.abs_re_le_norm (V u u)).trans (weightedFullInteractionRemainder_bound m hm hr hb hp α hα c u)
  have hsq := graphDomain_norm_sq (alphaFullFormOperator α) (alphaFullFormOperator_closed α) u
  change ‖u‖^2 = ‖alphaFullPhysicalInclusion α u‖^2+_ at hsq
  have hnon := sq_nonneg ‖graphAction (alphaFullFormOperator α) (alphaFullFormOperator_closed α) u‖
  have hi : (⟪graphAction (alphaFullFormOperator α) (alphaFullFormOperator_closed α) u,
      graphAction (alphaFullFormOperator α) (alphaFullFormOperator_closed α) u⟫_ℂ).re =
      ‖graphAction (alphaFullFormOperator α) (alphaFullFormOperator_closed α) u‖^2 :=
    (norm_sq_eq_re_inner (𝕜 := ℂ)
      (graphAction (alphaFullFormOperator α) (alphaFullFormOperator_closed α) u)).symm
  rw [weightedFullAlphaHamiltonianForm_apply,Complex.add_re,hi]
  change (1/2)*‖u‖^2 ≤ _+(C+1)*‖alphaFullPhysicalInclusion α u‖^2 ∧
    _+(C+1)*‖alphaFullPhysicalInclusion α u‖^2 ≤ (3/2+2*C)*‖u‖^2
  have hlo := neg_le_of_abs_le hV
  have hup := le_of_abs_le hV
  have hc := mul_nonneg hC hnon
  constructor <;> nlinarith

/-- Direct shifted positive form on the original complete graph; no ambient
self-adjoint representation is required for this closed-form construction. -/
def weightedFullAlphaClosedData : CoerciveFormData (AlphaFullFormDomain α) ElectronPhononSpace where
  embedding := alphaFullPhysicalInclusion α
  embedding_injective := alphaFullPhysicalInclusion_injective α
  embedding_dense := alphaFullPhysicalInclusion_dense α hα
  form := weightedFullAlphaHamiltonianForm m hm hr hb hp α hα c
  hermitian := weightedFullAlphaHamiltonianForm_hermitian m hm hr hb hp α hα c
  continuous_form := weightedFullAlphaHamiltonianForm_continuous m hm hr hb hp α hα c
  shift := weightedFullInteractionRemainder m hm hr hb hp c+1
  lower := 1/2
  upper := 3/2+2*weightedFullInteractionRemainder m hm hr hb hp c
  lower_pos := by norm_num
  lower_le_upper := by linarith [weightedFullInteractionRemainder_nonneg m hm hr hb hp c]
  lower_bound := fun u => (weightedFullAlphaHamiltonianForm_shift_bounds m hm hr hb hp α hα c u).1
  upper_bound := fun u => (weightedFullAlphaHamiltonianForm_shift_bounds m hm hr hb hp α hα c u).2

theorem weightedFullAlphaHamiltonianForm_closed :
    CompleteSpace (EnergySpace (weightedFullAlphaClosedData m hm hr hb hp α hα c)) := inferInstance

/-- The same smooth compact full-sector core remains dense in the shifted
form norm, since the proved energy norm is equivalent to the graph norm. -/
theorem weightedFullAlphaHamiltonianForm_core :
    Dense {u : EnergySpace (weightedFullAlphaClosedData m hm hr hb hp α hα c) |
      HasSmoothCompactFullSectors (alphaFullPhysicalInclusion α
        (energyCoordinates (weightedFullAlphaClosedData m hm hr hb hp α hα c) u))} := by
  let d := weightedFullAlphaClosedData m hm hr hb hp α hα c
  let e := energyEquiv d
  intro u
  obtain ⟨v,hv,ht⟩ := mem_closure_iff_seq_limit.mp (dense_smoothCompactFullForm α (by linarith) (e u))
  have hlim := (e.symm.continuous.tendsto (e u)).comp ht
  rw [e.symm_apply_apply] at hlim
  apply mem_closure_of_tendsto hlim
  apply Eventually.of_forall
  intro n
  change HasSmoothCompactFullSectors (alphaFullPhysicalInclusion α (e (e.symm (v n))))
  rw [e.apply_symm_apply]
  exact hv n

theorem weightedFullAlphaHamiltonianForm_bounded_below (u : AlphaFullFormDomain α) :
    -(weightedFullInteractionRemainder m hm hr hb hp c+1)*‖alphaFullPhysicalInclusion α u‖^2 ≤
      (weightedFullAlphaHamiltonianForm m hm hr hb hp α hα c u u).re := by
  have h := (weightedFullAlphaHamiltonianForm_shift_bounds m hm hr hb hp α hα c u).1
  nlinarith [sq_nonneg ‖u‖]

end Spatial.Bosons

end
end

section

/-! Fiber Hermitian low/tail estimates and the uniform two-cutoff bound.
The separate unit isolates measured expensive concrete norm elaboration. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace ENNReal Classical
namespace Spatial.Bosons
open Spatial.Analysis Spatial.Operators
private theorem scalar_hermitian_difference (a b : ℂ) :
    (a+star a)-(b+star b) = (a-b)+star (a-b) := by
  rw [star_sub]
  ring

private theorem scalar_hermitian_norm (z : ℂ) : ‖z+star z‖ ≤ 2*‖z‖ := by
  have h := norm_add_le z (star z)
  rw [norm_star] at h
  linarith

private theorem scalar_hermitian_difference_norm (a b : ℂ) :
    ‖(a+star a)-(b+star b)‖ ≤ 2*‖a-b‖ := by
  rw [scalar_hermitian_difference]
  exact scalar_hermitian_norm _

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

theorem weightedFiberCutoffHermitianForm_diagonal_low
    {J : Type*} (b : HilbertBasis J ℂ OneBoson) (α : ℝ) (hα : 1 ≤ α) (c L : ℝ) (hL : 0 < L) (u : AlphaMomentumNumberGraph b α) :
    ‖weightedFiberCutoffHermitianForm m hm hr hb hp b α hα c ⟨L,hL⟩ u u‖ ≤
      (2*‖physicalInverseNormCutoffSmearing c L hL‖*r)*‖alphaFiberAmbient b α u‖*‖u‖ := by
  let g := physicalInverseNormCutoffSmearing c L hL
  have hv : weightedFiberCutoffHermitianForm m hm hr hb hp b α hα c ⟨L,hL⟩ u u =
      weightedFiberAnnihilationForm m hm hr hb hp b α hα g u u +
        star (weightedFiberAnnihilationForm m hm hr hb hp b α hα g u u) := by
    let A := weightedFiberAlphaAnnihilationOperator m hm hr hb hp b α hα g
    have hf : operatorBoundedForm (Q := AlphaMomentumNumberGraph b α) A =
        weightedFiberAnnihilationForm m hm hr hb hp b α hα g :=
      weightedFiberAlphaAnnihilationOperator_form m hm hr hb hp b α hα g
    delta weightedFiberCutoffHermitianForm
    calc
      _ = operatorBoundedForm (Q := AlphaMomentumNumberGraph b α) A u u +
          star (operatorBoundedForm (Q := AlphaMomentumNumberGraph b α) A u u) := by
        with_reducible exact hermitianOperatorBoundedForm_apply_form A u u
      _ = _ := by rw [hf]
  rw [hv]
  have hn := norm_add_le (weightedFiberAnnihilationForm m hm hr hb hp b α hα g u u)
    (star (weightedFiberAnnihilationForm m hm hr hb hp b α hα g u u))
  rw [norm_star] at hn
  have h := weightedFiberAnnihilationForm_diagonal_bound m hm hr hb hp b α hα g u
  change ‖_‖ ≤ (2*‖g‖*r)*‖alphaFiberAmbient b α u‖*‖u‖
  nlinarith

private theorem fiber_cutoff_diagonal_representation
    {J : Type*} (b : HilbertBasis J ℂ OneBoson)
    (α : ℝ) (hα : 1 ≤ α) (c L : ℝ) (hL : 0 < L) (u : AlphaMomentumNumberGraph b α) : weightedFiberCutoffHermitianForm m hm hr hb hp b α hα c ⟨L,hL⟩ u u =
      weightedFiberCutoffForm m hm hr hb hp b α hα c ⟨L,hL⟩ u u +
        star (weightedFiberCutoffForm m hm hr hb hp b α hα c ⟨L,hL⟩ u u) := by
    let A := weightedFiberAlphaAnnihilationOperator m hm hr hb hp b α hα
      (physicalInverseNormCutoffSmearing c L hL)
    have hf : operatorBoundedForm (Q := AlphaMomentumNumberGraph b α) A =
        weightedFiberCutoffForm m hm hr hb hp b α hα c ⟨L,hL⟩ :=
      weightedFiberAlphaAnnihilationOperator_form m hm hr hb hp b α hα _
    delta weightedFiberCutoffHermitianForm
    calc
      _ = operatorBoundedForm (Q := AlphaMomentumNumberGraph b α) A u u +
          star (operatorBoundedForm (Q := AlphaMomentumNumberGraph b α) A u u) := by
        with_reducible exact hermitianOperatorBoundedForm_apply_form A u u
      _ = _ := by rw [hf]

private theorem fiber_singular_diagonal_representation
    {J : Type*} (b : HilbertBasis J ℂ OneBoson)
    (hinv : ∀ n a K, m n (configurationShift (n+1) a K) = m n K)
    (α : ℝ) (hα : 1 ≤ α) (c : ℝ) (u : AlphaMomentumNumberGraph b α) : weightedFiberSingularHermitianForm m hm hr hb hp b hinv α hα c u u =
      weightedFiberSingularAnnihilationForm m hm hr hb hp b hinv α hα c u u +
        star (weightedFiberSingularAnnihilationForm m hm hr hb hp b hinv α hα c u u) := by
    let B := weightedFiberSingularAnnihilationOperator m hm hr hb hp b hinv α hα c
    have hg : operatorBoundedForm (Q := AlphaMomentumNumberGraph b α) B =
        weightedFiberSingularAnnihilationForm m hm hr hb hp b hinv α hα c :=
      weightedFiberSingularAnnihilationOperator_form m hm hr hb hp b hinv α hα c
    delta weightedFiberSingularHermitianForm
    calc
      _ = operatorBoundedForm (Q := AlphaMomentumNumberGraph b α) B u u +
          star (operatorBoundedForm (Q := AlphaMomentumNumberGraph b α) B u u) := by
        with_reducible exact hermitianOperatorBoundedForm_apply_form B u u
      _ = _ := by
        with_reducible exact (congrArg (fun f : BoundedForm (AlphaMomentumNumberGraph b α) => f u u + star (f u u)) hg)

theorem weightedFiberSingularHermitianForm_diagonal_tail
    {J : Type*} (b : HilbertBasis J ℂ OneBoson)
    (hinv : ∀ n a K, m n (configurationShift (n+1) a K) = m n K)
    (α : ℝ) (hα : 1 ≤ α) (c L : ℝ) (hL : 0 < L) (u : AlphaMomentumNumberGraph b α) :
    ‖weightedFiberCutoffHermitianForm m hm hr hb hp b α hα c ⟨L,hL⟩ u u -
      weightedFiberSingularHermitianForm m hm hr hb hp b hinv α hα c u u‖ ≤
      2*weightedFiberCutoffError r c L*‖u‖^2 := by
  let F : BoundedForm (AlphaMomentumNumberGraph b α) :=
    weightedFiberCutoffForm m hm hr hb hp b α hα c ⟨L,hL⟩-
      weightedFiberSingularAnnihilationForm m hm hr hb hp b hinv α hα c
  have hFu : F u u = weightedFiberCutoffForm m hm hr hb hp b α hα c ⟨L,hL⟩ u u -
      weightedFiberSingularAnnihilationForm m hm hr hb hp b hinv α hα c u u := rfl
  have hca := fiber_cutoff_diagonal_representation m hm hr hb hp b α hα c L hL u
  have hcb := fiber_singular_diagonal_representation m hm hr hb hp b hinv α hα c u
  have hF : ‖F u u‖ ≤ ‖F‖*‖u‖*‖u‖ := by
    with_reducible exact form_bound F u u
  have he : ‖F‖ ≤ weightedFiberCutoffError r c L :=
    weightedFiberSingularAnnihilationForm_error m hm hr hb hp b hinv α hα c L hL ⟨L,hL⟩ le_rfl
  have hbnd := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right he (norm_nonneg u)) (norm_nonneg u)
  calc
    _ = ‖(weightedFiberCutoffForm m hm hr hb hp b α hα c ⟨L,hL⟩ u u +
          star (weightedFiberCutoffForm m hm hr hb hp b α hα c ⟨L,hL⟩ u u)) -
        (weightedFiberSingularAnnihilationForm m hm hr hb hp b hinv α hα c u u +
          star (weightedFiberSingularAnnihilationForm m hm hr hb hp b hinv α hα c u u))‖ :=
      congrArg₂ (fun z w : ℂ => ‖z-w‖) hca hcb
    _ ≤ 2*‖weightedFiberCutoffForm m hm hr hb hp b α hα c ⟨L,hL⟩ u u -
        weightedFiberSingularAnnihilationForm m hm hr hb hp b hinv α hα c u u‖ :=
      scalar_hermitian_difference_norm _ _
    _ = 2*‖F u u‖ := congrArg (fun z : ℂ => 2*‖z‖) hFu.symm
    _ ≤ 2*(weightedFiberCutoffError r c L*‖u‖*‖u‖) :=
      mul_le_mul_of_nonneg_left (hF.trans hbnd) (by norm_num)
    _ = _ := by ring

/-- Constants are selected before alpha and the state. The graph energy will
subsequently be split into the original kinetic, number, and ambient terms. -/
theorem weightedFiberSingularHermitianForm_infinitesimal_graph_bound
    {J : Type*} (b : HilbertBasis J ℂ OneBoson)
    (hinv : ∀ n a K, m n (configurationShift (n+1) a K) = m n K)
    (c η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (α : ℝ) (hα : 1 ≤ α) (u : AlphaMomentumNumberGraph b α),
      ‖weightedFiberSingularHermitianForm m hm hr hb hp b hinv α hα c u u‖ ≤
        η*‖u‖^2 + C*‖alphaFiberAmbient b α u‖^2 := by
  have herr : Tendsto (weightedFiberCutoffError r c) atTop (𝓝 0) :=
    Real.tendsto_sqrt_atTop.const_div_atTop _
  obtain ⟨R,hR⟩ := eventually_atTop.mp ((tendsto_order.mp herr).2 (η/4) (by positivity))
  let L := max R 1
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hsmall : 2*weightedFiberCutoffError r c L ≤ η/2 := by
    have h := hR L (le_max_left _ _)
    linarith
  let B := 2*‖physicalInverseNormCutoffSmearing c L hL‖*r
  refine ⟨B^2/(2*η),by positivity,?_⟩
  intro α hα u
  have htail := weightedFiberSingularHermitianForm_diagonal_tail m hm hr hb hp b hinv α hα c L hL u
  have hlow := weightedFiberCutoffHermitianForm_diagonal_low m hm hr hb hp b α hα c L hL u
  have htri := norm_sub_le
    (weightedFiberCutoffHermitianForm m hm hr hb hp b α hα c ⟨L,hL⟩ u u -
      weightedFiberSingularHermitianForm m hm hr hb hp b hinv α hα c u u)
    (weightedFiberCutoffHermitianForm m hm hr hb hp b α hα c ⟨L,hL⟩ u u)
  have hy := cutoff_young η B ‖alphaFiberAmbient b α u‖ ‖u‖ hη
  have ht := mul_le_mul_of_nonneg_right hsmall (sq_nonneg ‖u‖)
  have he : (weightedFiberCutoffHermitianForm m hm hr hb hp b α hα c ⟨L,hL⟩ u u -
      weightedFiberSingularHermitianForm m hm hr hb hp b hinv α hα c u u) -
      weightedFiberCutoffHermitianForm m hm hr hb hp b α hα c ⟨L,hL⟩ u u =
      -weightedFiberSingularHermitianForm m hm hr hb hp b hinv α hα c u u := by ring
  rw [he,norm_neg] at htri
  change ‖_‖ ≤ η*‖u‖^2+(B^2/(2*η))*‖alphaFiberAmbient b α u‖^2
  change ‖_‖ ≤ B*‖alphaFiberAmbient b α u‖*‖u‖ at hlow
  linarith

end Spatial.Bosons

end
end
