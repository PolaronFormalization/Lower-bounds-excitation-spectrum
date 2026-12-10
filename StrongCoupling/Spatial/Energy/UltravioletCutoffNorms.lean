import StrongCoupling.Analysis.Riesz.RadialIntegration
import StrongCoupling.Spatial.Analysis.PhysicalFourierRepresentation
import StrongCoupling.Spatial.Analysis.SmoothTestDensity
import StrongCoupling.Spatial.Energy.InverseNormCutoffDivergence
import StrongCoupling.Spatial.Energy.WeightedPhysicalFieldBounds

/-!
# Ultraviolet Cutoff Norms
-/

section

/-! Real sign normalization at finite ultraviolet cutoff. This identifies
the coefficient -c_v with the negative interaction, rather than
silently changing its Hamiltonian sign. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace ENNReal Classical
namespace Spatial.Bosons
open Spatial.Analysis Spatial.Operators

theorem physicalInverseNormCutoffSmearing_neg (c L : ℝ) (hL : 0 < L) :
    physicalInverseNormCutoffSmearing (-c) L hL = -physicalInverseNormCutoffSmearing c L hL := by
  have hc : SpatialInteraction.cutoffFormFactorL2 (-c) L hL = -SpatialInteraction.cutoffFormFactorL2 c L hL := by
    apply Lp.ext
    filter_upwards [SpatialInteraction.cutoffFormFactorL2_ae (-c) L hL,
      SpatialInteraction.cutoffFormFactorL2_ae c L hL,Lp.coeFn_neg (SpatialInteraction.cutoffFormFactorL2 c L hL)] with k hn hp hm
    rw [hn,hm]
    simp only [Pi.neg_apply]
    rw [hp]
    by_cases hk : ‖k‖ ≤ L <;> simp [SpatialInteraction.cutoffFormFactor,SpatialInteraction.fiberFormFactor,hk,neg_div]
  simp only [physicalInverseNormCutoffSmearing,hc,map_neg]

private theorem bounded_form_sub_apply
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f g : BoundedForm E) (s t : E) : (f-g) s t = f s t-g s t := rfl

private theorem bounded_form_neg_apply
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : BoundedForm E) (s t : E) : (-f) s t = -f s t := rfl

private theorem bounded_form_zero_apply
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (s t : E) : (0 : BoundedForm E) s t = 0 := rfl

private theorem operator_form_mixed_tendsto
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {I : Type*} {l : Filter I} {F : I → (E →L[ℂ] E)} {f : E →L[ℂ] E}
    (h : Tendsto F l (𝓝 f)) (s t : E) :
    Tendsto (fun i => ⟪s,F i t⟫_ℂ) l (𝓝 ⟪s,f t⟫_ℂ) := by
  have hc : Continuous (fun A : E →L[ℂ] E => ⟪s,A t⟫_ℂ) :=
    continuous_const.inner (𝕜 := ℂ) (ContinuousLinearMap.apply ℂ E t).continuous
  exact (hc.tendsto f).comp h

private theorem form_mixed_tendsto_of_norm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {I : Type*} {l : Filter I} {F : I → BoundedForm E} {f : BoundedForm E}
    (h : Tendsto (fun i => ‖F i-f‖) l (𝓝 0)) (s t : E) :
    Tendsto (fun i => F i s t) l (𝓝 (f s t)) :=
  mixed_form_tendsto h tendsto_const_nhds tendsto_const_nhds

private theorem real_add_negative_hermitian (k z : ℂ) :
    (k+(-z+star (-z))).re = k.re-2*z.re := by
  simp only [Complex.add_re,Complex.neg_re,Complex.star_def,Complex.conj_re]
  ring

variable (m : ∀ n, Coordinates (n+1) → ℂ) (hm : ∀ n, Measurable (m n))
  {r : ℝ} (hr : 0 ≤ r) (hb : ∀ n, ∀ᵐ K ∂sectorMeasure (n+1), ‖m n K‖ ≤ r)
  (hp : ∀ n (τ : Equiv.Perm (Fin n)) K,
    m n (coordinatePermutation (n+1) (extendSpectator n τ) K) = m n K)

theorem weightedFullAlphaAnnihilationForm_zero (α : ℝ) (hα : 1 ≤ α) :
    weightedFullAlphaAnnihilationForm m hm hr hb hp α hα 0 = 0 := by
  ext s t
  change weightedFullAlphaAnnihilationForm m hm hr hb hp α hα 0 s t = 0
  have h := congrArg (fun f : BoundedForm (AlphaFullFormDomain α) => f s t)
    (weightedFullAlphaAnnihilationForm_sub m hm hr hb hp α hα 0 0)
  calc
    _ = weightedFullAlphaAnnihilationForm m hm hr hb hp α hα (0-0) s t :=
      congrArg (fun g : OneBoson => weightedFullAlphaAnnihilationForm m hm hr hb hp α hα g s t) (sub_self 0).symm
    _ = _ := h
    _ = weightedFullAlphaAnnihilationForm m hm hr hb hp α hα 0 s t-
        weightedFullAlphaAnnihilationForm m hm hr hb hp α hα 0 s t := bounded_form_sub_apply _ _ s t
    _ = 0 := sub_self _

theorem weightedFullAlphaAnnihilationForm_neg (α : ℝ) (hα : 1 ≤ α) (g : OneBoson) :
    weightedFullAlphaAnnihilationForm m hm hr hb hp α hα (-g) =
      -weightedFullAlphaAnnihilationForm m hm hr hb hp α hα g := by
  ext s t
  have h := congrArg (fun f : BoundedForm (AlphaFullFormDomain α) => f s t)
    (weightedFullAlphaAnnihilationForm_sub m hm hr hb hp α hα 0 g)
  have hz : weightedFullAlphaAnnihilationForm m hm hr hb hp α hα 0 s t = 0 :=
    (congrArg (fun f : BoundedForm (AlphaFullFormDomain α) => f s t)
      (weightedFullAlphaAnnihilationForm_zero m hm hr hb hp α hα)).trans (bounded_form_zero_apply s t)
  calc
    _ = weightedFullAlphaAnnihilationForm m hm hr hb hp α hα (0-g) s t :=
      congrArg (fun g : OneBoson => weightedFullAlphaAnnihilationForm m hm hr hb hp α hα g s t) (zero_sub g).symm
    _ = _ := h
    _ = weightedFullAlphaAnnihilationForm m hm hr hb hp α hα 0 s t-
        weightedFullAlphaAnnihilationForm m hm hr hb hp α hα g s t := bounded_form_sub_apply _ _ s t
    _ = 0-weightedFullAlphaAnnihilationForm m hm hr hb hp α hα g s t :=
      congrArg (fun z : ℂ => z-weightedFullAlphaAnnihilationForm m hm hr hb hp α hα g s t) hz
    _ = -weightedFullAlphaAnnihilationForm m hm hr hb hp α hα g s t := zero_sub _
    _ = _ := (bounded_form_neg_apply _ s t).symm

variable {J : Type*}
theorem weightedFiberAnnihilationForm_zero (b : HilbertBasis J ℂ OneBoson) (α : ℝ) (hα : 1 ≤ α) :
    weightedFiberAnnihilationForm m hm hr hb hp b α hα 0 = 0 := by
  ext s t
  change weightedFiberAnnihilationForm m hm hr hb hp b α hα 0 s t = 0
  have h := congrArg (fun f : BoundedForm (AlphaMomentumNumberGraph b α) => f s t)
    (weightedFiberAnnihilationForm_sub m hm hr hb hp b α hα 0 0)
  calc
    _ = weightedFiberAnnihilationForm m hm hr hb hp b α hα (0-0) s t :=
      congrArg (fun g : OneBoson => weightedFiberAnnihilationForm m hm hr hb hp b α hα g s t) (sub_self 0).symm
    _ = _ := h
    _ = weightedFiberAnnihilationForm m hm hr hb hp b α hα 0 s t-
        weightedFiberAnnihilationForm m hm hr hb hp b α hα 0 s t := bounded_form_sub_apply _ _ s t
    _ = 0 := sub_self _

theorem weightedFiberAnnihilationForm_neg (b : HilbertBasis J ℂ OneBoson) (α : ℝ) (hα : 1 ≤ α) (g : OneBoson) :
    weightedFiberAnnihilationForm m hm hr hb hp b α hα (-g) =
      -weightedFiberAnnihilationForm m hm hr hb hp b α hα g := by
  ext s t
  have h := congrArg (fun f : BoundedForm (AlphaMomentumNumberGraph b α) => f s t)
    (weightedFiberAnnihilationForm_sub m hm hr hb hp b α hα 0 g)
  have hz : weightedFiberAnnihilationForm m hm hr hb hp b α hα 0 s t = 0 :=
    (congrArg (fun f : BoundedForm (AlphaMomentumNumberGraph b α) => f s t)
      (weightedFiberAnnihilationForm_zero m hm hr hb hp b α hα)).trans (bounded_form_zero_apply s t)
  calc
    _ = weightedFiberAnnihilationForm m hm hr hb hp b α hα (0-g) s t :=
      congrArg (fun g : OneBoson => weightedFiberAnnihilationForm m hm hr hb hp b α hα g s t) (zero_sub g).symm
    _ = _ := h
    _ = weightedFiberAnnihilationForm m hm hr hb hp b α hα 0 s t-
        weightedFiberAnnihilationForm m hm hr hb hp b α hα g s t := bounded_form_sub_apply _ _ s t
    _ = 0-weightedFiberAnnihilationForm m hm hr hb hp b α hα g s t :=
      congrArg (fun z : ℂ => z-weightedFiberAnnihilationForm m hm hr hb hp b α hα g s t) hz
    _ = -weightedFiberAnnihilationForm m hm hr hb hp b α hα g s t := zero_sub _
    _ = _ := (bounded_form_neg_apply _ s t).symm

theorem weightedFullAlphaCutoffForm_neg (α : ℝ) (hα : 1 ≤ α) (c : ℝ) (ℓ : PositiveCutoff) :
    weightedFullAlphaAnnihilationForm m hm hr hb hp α hα (physicalInverseNormCutoffSmearing (-c) ℓ.val ℓ.property) =
      -weightedFullAlphaAnnihilationForm m hm hr hb hp α hα (physicalInverseNormCutoffSmearing c ℓ.val ℓ.property) := by
  have h := congrArg (fun g : OneBoson => weightedFullAlphaAnnihilationForm m hm hr hb hp α hα g)
    (physicalInverseNormCutoffSmearing_neg c ℓ.val ℓ.property)
  exact h.trans (weightedFullAlphaAnnihilationForm_neg m hm hr hb hp α hα _)

theorem weightedFullAlphaSingularAnnihilationForm_apply_tendsto
    (α : ℝ) (hα : 1 ≤ α) (c : ℝ) (s t : AlphaFullFormDomain α) :
    Tendsto (fun ℓ : PositiveCutoff => weightedFullAlphaAnnihilationForm m hm hr hb hp α hα
      (physicalInverseNormCutoffSmearing c ℓ.val ℓ.property) s t) atTop
      (𝓝 (weightedFullAlphaSingularAnnihilationForm m hm hr hb hp α hα c s t)) := by
  change Tendsto (fun ℓ : PositiveCutoff => ⟪s,weightedFullAlphaCutoffOperator m hm hr hb hp α hα c ℓ t⟫_ℂ)
    atTop (𝓝 ⟪s,weightedFullAlphaSingularAnnihilationOperator m hm hr hb hp α hα c t⟫_ℂ)
  with_reducible exact (operator_form_mixed_tendsto (E := AlphaFullFormDomain α)
    (weightedFullAlphaSingularAnnihilationOperator_tendsto m hm hr hb hp α hα c) s t)

theorem weightedFullAlphaSingularAnnihilationForm_neg (α : ℝ) (hα : 1 ≤ α) (c : ℝ) :
    weightedFullAlphaSingularAnnihilationForm m hm hr hb hp α hα (-c) =
      -weightedFullAlphaSingularAnnihilationForm m hm hr hb hp α hα c := by
  ext s t
  change weightedFullAlphaSingularAnnihilationForm m hm hr hb hp α hα (-c) s t =
    -weightedFullAlphaSingularAnnihilationForm m hm hr hb hp α hα c s t
  have hp0 := weightedFullAlphaSingularAnnihilationForm_apply_tendsto m hm hr hb hp α hα c s t
  have hn0 := weightedFullAlphaSingularAnnihilationForm_apply_tendsto m hm hr hb hp α hα (-c) s t
  have he : (fun ℓ : PositiveCutoff => weightedFullAlphaAnnihilationForm m hm hr hb hp α hα
      (physicalInverseNormCutoffSmearing (-c) ℓ.val ℓ.property) s t) =
      (fun ℓ : PositiveCutoff => -weightedFullAlphaAnnihilationForm m hm hr hb hp α hα
        (physicalInverseNormCutoffSmearing c ℓ.val ℓ.property) s t) := by
    funext ℓ
    exact congrArg (fun f : BoundedForm (AlphaFullFormDomain α) => f s t)
      (weightedFullAlphaCutoffForm_neg m hm hr hb hp α hα c ℓ)
  have ht : Tendsto (fun ℓ : PositiveCutoff => weightedFullAlphaAnnihilationForm m hm hr hb hp α hα
      (physicalInverseNormCutoffSmearing (-c) ℓ.val ℓ.property) s t) atTop
      (𝓝 (-weightedFullAlphaSingularAnnihilationForm m hm hr hb hp α hα c s t)) :=
    Eq.mpr (congrArg (fun f : PositiveCutoff → ℂ => Tendsto f atTop
      (𝓝 (-weightedFullAlphaSingularAnnihilationForm m hm hr hb hp α hα c s t))) he) hp0.neg
  exact tendsto_nhds_unique hn0 ht

theorem weightedFiberCutoffForm_neg (b : HilbertBasis J ℂ OneBoson)
    (α : ℝ) (hα : 1 ≤ α) (c : ℝ) (ℓ : PositiveCutoff) :
    weightedFiberCutoffForm m hm hr hb hp b α hα (-c) ℓ =
      -weightedFiberCutoffForm m hm hr hb hp b α hα c ℓ := by
  have h := congrArg (fun g : OneBoson => weightedFiberAnnihilationForm m hm hr hb hp b α hα g)
    (physicalInverseNormCutoffSmearing_neg c ℓ.val ℓ.property)
  exact h.trans (weightedFiberAnnihilationForm_neg m hm hr hb hp b α hα _)

variable (b : HilbertBasis J ℂ OneBoson)
  (hinv : ∀ n a K, m n (configurationShift (n+1) a K) = m n K)

theorem weightedFiberSingularAnnihilationForm_apply_tendsto
    (α : ℝ) (hα : 1 ≤ α) (c : ℝ) (s t : AlphaMomentumNumberGraph b α) :
    Tendsto (fun ℓ : PositiveCutoff => weightedFiberCutoffForm m hm hr hb hp b α hα c ℓ s t) atTop
      (𝓝 (weightedFiberSingularAnnihilationForm m hm hr hb hp b hinv α hα c s t)) := by
  have hco : Tendsto (fun ℓ : PositiveCutoff => ℓ.val) atTop atTop := by
    change Filter.map (fun ℓ : Set.Ioi (0:ℝ) => (ℓ : ℝ)) atTop ≤ atTop
    rw [map_val_Ioi_atTop]
  have herr : Tendsto (weightedFiberCutoffError r c) atTop (𝓝 0) :=
    Real.tendsto_sqrt_atTop.const_div_atTop _
  have hn : Tendsto (fun ℓ : PositiveCutoff => ‖weightedFiberCutoffForm m hm hr hb hp b α hα c ℓ-
      weightedFiberSingularAnnihilationForm m hm hr hb hp b hinv α hα c‖) atTop (𝓝 0) :=
    squeeze_zero (fun ℓ => ContinuousLinearMap.opNorm_nonneg _) (fun ℓ =>
      weightedFiberSingularAnnihilationForm_error m hm hr hb hp b hinv α hα c
        ℓ.val ℓ.property ℓ le_rfl) (herr.comp hco)
  with_reducible exact (form_mixed_tendsto_of_norm (E := AlphaMomentumNumberGraph b α) hn s t)

theorem weightedFiberSingularAnnihilationForm_neg (α : ℝ) (hα : 1 ≤ α) (c : ℝ) :
    weightedFiberSingularAnnihilationForm m hm hr hb hp b hinv α hα (-c) =
      -weightedFiberSingularAnnihilationForm m hm hr hb hp b hinv α hα c := by
  ext s t
  change weightedFiberSingularAnnihilationForm m hm hr hb hp b hinv α hα (-c) s t =
    -weightedFiberSingularAnnihilationForm m hm hr hb hp b hinv α hα c s t
  have hp0 := weightedFiberSingularAnnihilationForm_apply_tendsto m hm hr hb hp b hinv α hα c s t
  have hn0 := weightedFiberSingularAnnihilationForm_apply_tendsto m hm hr hb hp b hinv α hα (-c) s t
  have he : (fun ℓ : PositiveCutoff => weightedFiberCutoffForm m hm hr hb hp b α hα (-c) ℓ s t) =
      (fun ℓ : PositiveCutoff => -weightedFiberCutoffForm m hm hr hb hp b α hα c ℓ s t) := by
    funext ℓ
    exact congrArg (fun f : BoundedForm (AlphaMomentumNumberGraph b α) => f s t)
      (weightedFiberCutoffForm_neg m hm hr hb hp b α hα c ℓ)
  have ht : Tendsto (fun ℓ : PositiveCutoff => weightedFiberCutoffForm m hm hr hb hp b α hα (-c) ℓ s t)
      atTop (𝓝 (-weightedFiberSingularAnnihilationForm m hm hr hb hp b hinv α hα c s t)) :=
    Eq.mpr (congrArg (fun f : PositiveCutoff → ℂ => Tendsto f atTop
      (𝓝 (-weightedFiberSingularAnnihilationForm m hm hr hb hp b hinv α hα c s t))) he) hp0.neg
  exact tendsto_nhds_unique hn0 ht

theorem weightedFullAlphaSingularHermitianForm_apply_annihilation
    (α : ℝ) (hα : 1 ≤ α) (c : ℝ) (s t : AlphaFullFormDomain α) :
    weightedFullAlphaSingularHermitianForm m hm hr hb hp α hα c s t =
      weightedFullAlphaSingularAnnihilationForm m hm hr hb hp α hα c s t +
        star (weightedFullAlphaSingularAnnihilationForm m hm hr hb hp α hα c t s) := by
  let A := weightedFullAlphaSingularAnnihilationOperator m hm hr hb hp α hα c
  have hf : operatorBoundedForm (Q := AlphaFullFormDomain α) A =
      weightedFullAlphaSingularAnnihilationForm m hm hr hb hp α hα c := rfl
  delta weightedFullAlphaSingularHermitianForm
  calc
    _ = operatorBoundedForm (Q := AlphaFullFormDomain α) A s t+
        star (operatorBoundedForm (Q := AlphaFullFormDomain α) A t s) := by
      with_reducible exact hermitianOperatorBoundedForm_apply_form A s t
    _ = _ := by
      with_reducible exact (congrArg (fun f : BoundedForm (AlphaFullFormDomain α) => f s t+star (f t s)) hf)

theorem weightedFullAlphaHamiltonianForm_negative_coupling
    (α : ℝ) (hα : 1 ≤ α) (c : ℝ) (u : AlphaFullFormDomain α) :
    (weightedFullAlphaHamiltonianForm m hm hr hb hp α hα (-c) u u).re =
      ‖graphAction (alphaFullFormOperator α) (alphaFullFormOperator_closed α) u‖^2 -
        2*(weightedFullAlphaSingularAnnihilationForm m hm hr hb hp α hα c u u).re := by
  let K := graphAction (alphaFullFormOperator α) (alphaFullFormOperator_closed α)
  let k : ℂ := ⟪K u,K u⟫_ℂ
  let z := weightedFullAlphaSingularAnnihilationForm m hm hr hb hp α hα c u u
  have ha : weightedFullAlphaSingularAnnihilationForm m hm hr hb hp α hα (-c) u u = -z := by
    with_reducible exact ((congrArg (fun f : BoundedForm (AlphaFullFormDomain α) => f u u)
      (weightedFullAlphaSingularAnnihilationForm_neg m hm hr hb hp α hα c)).trans (bounded_form_neg_apply _ u u))
  have hh : weightedFullAlphaSingularHermitianForm m hm hr hb hp α hα (-c) u u = -z+star (-z) :=
    (weightedFullAlphaSingularHermitianForm_apply_annihilation m hm hr hb hp α hα (-c) u u).trans
      (congrArg (fun w : ℂ => w+star w) ha)
  have hq : weightedFullAlphaHamiltonianForm m hm hr hb hp α hα (-c) u u = k+(-z+star (-z)) :=
    (weightedFullAlphaHamiltonianForm_apply m hm hr hb hp α hα (-c) u u).trans
      (congrArg (fun w : ℂ => k+w) hh)
  have hk : k.re = ‖K u‖^2 := (norm_sq_eq_re_inner (𝕜 := ℂ) (K u)).symm
  calc
    _ = (k+(-z+star (-z))).re := congrArg Complex.re hq
    _ = k.re-2*z.re := real_add_negative_hermitian k z
    _ = _ := congrArg (fun a : ℝ => a-2*z.re) hk

theorem weightedFiberSingularHermitianForm_apply_annihilation
    (α : ℝ) (hα : 1 ≤ α) (c : ℝ) (s t : AlphaMomentumNumberGraph b α) :
    weightedFiberSingularHermitianForm m hm hr hb hp b hinv α hα c s t =
      weightedFiberSingularAnnihilationForm m hm hr hb hp b hinv α hα c s t +
        star (weightedFiberSingularAnnihilationForm m hm hr hb hp b hinv α hα c t s) := by
  let A := weightedFiberSingularAnnihilationOperator m hm hr hb hp b hinv α hα c
  have hf : operatorBoundedForm (Q := AlphaMomentumNumberGraph b α) A =
      weightedFiberSingularAnnihilationForm m hm hr hb hp b hinv α hα c :=
    weightedFiberSingularAnnihilationOperator_form m hm hr hb hp b hinv α hα c
  delta weightedFiberSingularHermitianForm
  calc
    _ = operatorBoundedForm (Q := AlphaMomentumNumberGraph b α) A s t+
        star (operatorBoundedForm (Q := AlphaMomentumNumberGraph b α) A t s) := by
      with_reducible exact hermitianOperatorBoundedForm_apply_form A s t
    _ = _ := by
      with_reducible exact (congrArg (fun f : BoundedForm (AlphaMomentumNumberGraph b α) => f s t+star (f t s)) hf)

theorem weightedFiberHamiltonianForm_negative_coupling
    (α : ℝ) (hα : 1 ≤ α) (c : ℝ) (u : AlphaMomentumNumberGraph b α) :
    (weightedFiberHamiltonianForm m hm hr hb hp b hinv α hα (-c) u u).re =
      ‖graphAction (alphaJointMomentumNumber b α) (alphaJointMomentumNumber_closed b α) u‖^2 -
        2*(weightedFiberSingularAnnihilationForm m hm hr hb hp b hinv α hα c u u).re := by
  let K := graphAction (alphaJointMomentumNumber b α) (alphaJointMomentumNumber_closed b α)
  let k : ℂ := ⟪K u,K u⟫_ℂ
  let z := weightedFiberSingularAnnihilationForm m hm hr hb hp b hinv α hα c u u
  have ha : weightedFiberSingularAnnihilationForm m hm hr hb hp b hinv α hα (-c) u u = -z := by
    with_reducible exact ((congrArg (fun f : BoundedForm (AlphaMomentumNumberGraph b α) => f u u)
      (weightedFiberSingularAnnihilationForm_neg m hm hr hb hp b hinv α hα c)).trans (bounded_form_neg_apply _ u u))
  have hh : weightedFiberSingularHermitianForm m hm hr hb hp b hinv α hα (-c) u u = -z+star (-z) :=
    (weightedFiberSingularHermitianForm_apply_annihilation m hm hr hb hp b hinv α hα (-c) u u).trans
      (congrArg (fun w : ℂ => w+star w) ha)
  have hq : weightedFiberHamiltonianForm m hm hr hb hp b hinv α hα (-c) u u = k+(-z+star (-z)) :=
    (weightedFiberHamiltonianForm_apply m hm hr hb hp b hinv α hα (-c) u u).trans
      (congrArg (fun w : ℂ => k+w) hh)
  have hk : k.re = ‖K u‖^2 := (norm_sq_eq_re_inner (𝕜 := ℂ) (K u)).symm
  calc
    _ = (k+(-z+star (-z))).re := congrArg Complex.re hq
    _ = k.re-2*z.re := real_add_negative_hermitian k z
    _ = _ := congrArg (fun a : ℝ => a-2*z.re) hk

end Spatial.Bosons

end
end

section

/-! Exact radial norms for the normalized sharp ultraviolet
smearings, reusing the existing actual cutoff classes and polar formula. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace ENNReal Classical
namespace Spatial.Analysis

private theorem integral_radial_real (F : ℝ → ℝ)
    (hF : Integrable (fun x : Spatial.EuclideanSpace3 => F ‖x‖) volume) :
    (∫ x : Spatial.EuclideanSpace3, F ‖x‖) =
      4*Real.pi*(∫ r in Ioi (0:ℝ), r^2*F r) := by
  have hc : Integrable (fun x : Spatial.EuclideanSpace3 => (F ‖x‖ : ℂ)) volume :=
    Complex.ofRealCLM.integrable_comp hF
  have h := StrongCoupling.Analysis.Riesz.integral_radial_spatial (fun r => (F r : ℂ)) hc
  have hs (a b : ℝ) : a • (b : ℂ) = ((a*b : ℝ) : ℂ) :=
    (Complex.ofRealCLM.map_smul a b).symm
  simp only [hs,integral_complex_ofReal] at h
  exact_mod_cast h

/-- Exact squared Fourier-cutoff norm for arbitrary real coefficient c. -/
theorem inverseNormCutoffClass_norm_sq (c L : ℝ) (hL : 0 < L) :
    ‖SpatialInteraction.cutoffFormFactorL2 c L hL‖^2 = 4*Real.pi*c^2*L := by
  have hi : Integrable (fun x : Spatial.EuclideanSpace3 => (SpatialInteraction.cutoffFormFactor c L x)^2) volume := by
    have h := (SpatialInteraction.cutoffFormFactor_memLp c L hL).integrable_norm_pow (p := 2) (by norm_num)
    simpa only [Complex.norm_real,Real.norm_eq_abs,sq_abs] using h
  let F : ℝ → ℝ := fun r => if r ≤ L then (c/r)^2 else 0
  have he (x : Spatial.EuclideanSpace3) : F ‖x‖ = (SpatialInteraction.cutoffFormFactor c L x)^2 := by
    by_cases hx : ‖x‖ ≤ L <;> simp [F,SpatialInteraction.cutoffFormFactor,SpatialInteraction.fiberFormFactor,hx]
  have hF : Integrable (fun x : Spatial.EuclideanSpace3 => F ‖x‖) volume :=
    hi.congr (Eventually.of_forall (fun x => (he x).symm))
  have hp : ∀ r ∈ Ioi (0:ℝ), r^2*F r = (Ioc (0:ℝ) L).indicator (fun _ => c^2) r := by
    intro r hr
    by_cases h : r ≤ L
    · rw [Set.indicator_of_mem (show r ∈ Ioc (0:ℝ) L from ⟨hr,h⟩)]
      dsimp [F]
      rw [ite_eq_left h]
      field_simp [ne_of_gt (show 0 < r from hr)]
    · have hn : r ∉ Ioc (0:ℝ) L := fun hx => h hx.2
      simp [F,h,hn]
  have hv : (volume : Measure ℝ).real (Ioc (0:ℝ) L) = L := by
    change ((volume : Measure ℝ) (Ioc (0:ℝ) L)).toReal = L
    rw [Real.volume_Ioc]
    simpa only [sub_zero] using ENNReal.toReal_ofReal hL.le
  have hr : (∫ r in Ioi (0:ℝ), r^2*F r) = L*c^2 := by
    calc
      _ = ∫ r in Ioi (0:ℝ), (Ioc (0:ℝ) L).indicator (fun _ => c^2) r :=
        setIntegral_congr_fun measurableSet_Ioi hp
      _ = ∫ _r in Ioc (0:ℝ) L, c^2 := by
        rw [setIntegral_indicator measurableSet_Ioc]
        rw [inter_eq_right.mpr (show Ioc (0:ℝ) L ⊆ Ioi (0:ℝ) from fun _ hx => hx.1)]
      _ = L*c^2 := by rw [setIntegral_const,hv]; rfl
  calc
    _ = ∫ x : Spatial.EuclideanSpace3, (SpatialInteraction.cutoffFormFactor c L x)^2 := by
      rw [l2_norm_sq (𝕜 := ℂ)]
      apply integral_congr_ae
      filter_upwards [SpatialInteraction.cutoffFormFactorL2_ae c L hL] with x hx
      rw [hx]
      simp only [Complex.norm_real,Real.norm_eq_abs,sq_abs]
    _ = ∫ x : Spatial.EuclideanSpace3, F ‖x‖ := integral_congr_ae (Eventually.of_forall (fun x => (he x).symm))
    _ = 4*Real.pi*(L*c^2) := by rw [integral_radial_real F hF,hr]
    _ = _ := by ring

/-- The source constant c_v is the existing physical Fourier amplitude. -/
theorem normalizedInverseNormCutoffClass_norm_sq (L : ℝ) (hL : 0 < L) :
    ‖SpatialInteraction.cutoffFormFactorL2 (dilationAmplitude (2*Real.pi)) L hL‖^2 = L/(2*Real.pi^2) := by
  rw [inverseNormCutoffClass_norm_sq]
  apply (eq_div_iff (by positivity : (2*Real.pi^2 : ℝ) ≠ 0)).mpr
  have h := congrArg (fun x : ℝ => x*L) (dilationAmplitude_sq (2*Real.pi) physicalFourierScale_pos)
  nlinarith only [h]

end Spatial.Analysis

end
end
