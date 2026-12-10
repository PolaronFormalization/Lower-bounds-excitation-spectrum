import ExcitationLowerBound.Electron.Cutoff.HilbertSquareSums
import ExcitationLowerBound.Electron.Cutoff.PhysicalProjectedEnergy
import ExcitationLowerBound.Projection.ResidualElectronH1ReconstructionNorm
import StrongCoupling.Analysis.Spectral.DiagonalTrace
import StrongCoupling.Classical.Hessian.SquareRoot
import StrongCoupling.Spatial.Analysis.SmoothTestDensity
import StrongCoupling.Spatial.Fock.BochnerGraph

/-!
# Bochner Quadratic Fields
-/

section

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis
variable {R : Type*} [NormedAddCommGroup R] [InnerProductSpace ℂ R] [CompleteSpace R]

/-- Actual electron ground extraction contracts every original residual
Hilbert norm when the electron factor has mass one. -/
theorem electronGroundProductLift_adjoint_norm_le (ψ : Spatial.OnePhonon)
    (hm : ‖ψ‖^2=1) (U : Lp R 2 (volume : Measure Spatial.EuclideanSpace3)) :
    ‖(electronGroundProductLift ψ).adjoint U‖ ≤ ‖U‖ := by
  let v := (electronGroundProductLift ψ).adjoint U
  have hv : ‖electronGroundProductLift ψ v‖=‖v‖ := by
    have h := congrArg norm (electronGroundProductLift_inner ψ hm v v)
    simp only [← inner_self_re_eq_norm, inner_self_eq_norm_sq] at h
    nlinarith [norm_nonneg (electronGroundProductLift ψ v),norm_nonneg v]
  have h := norm_inner_le_norm (𝕜 := ℂ) (electronGroundProductLift ψ v) U
  rw [← ContinuousLinearMap.adjoint_inner_right, ← inner_self_re_eq_norm,inner_self_eq_norm_sq,hv] at h
  change ‖v‖^2 ≤ ‖v‖*‖U‖ at h
  nlinarith [norm_nonneg v,norm_nonneg U]

end Spatial.Analysis

end
end

section

/-! The source's coefficient proof that a diagonal square root acts correctly
on every alternative real eigenbasis, and the resulting field energy invariance. -/
noncomputable section
open scoped InnerProductSpace ENNReal
namespace HilbertBasis
variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Comparison of coefficients transfers the diagonal square root to any
eigenvector of the original operator, exactly as in the manuscript. -/
theorem diagonalSquareRoot_apply_eigenvector (b : HilbertBasis I ℝ H)
    (w r : lp (fun _ : I => ℝ) ∞) (hr : ∀ i, r i = Real.sqrt (w i))
    (f : H) (s : ℝ) (hf : b.weightedDiagonal w f = s • f) :
    b.weightedDiagonal r f = Real.sqrt s • f := by
  apply b.repr.injective
  apply lp.ext
  funext i
  rw [b.weightedDiagonal_repr, map_smul]
  change r i * b.repr f i = Real.sqrt s * b.repr f i
  by_cases hz : b.repr f i = 0
  · simp only [hz, mul_zero]
  · have h := congrArg (fun x : H => b.repr x i) hf
    rw [b.weightedDiagonal_repr, map_smul] at h
    change w i * b.repr f i = s * b.repr f i at h
    rw [hr i, mul_right_cancel₀ hz h]

end HilbertBasis
namespace Spatial.Bosons

/-- Basis independence of the actual ordinary-Fock weighted quadratic energy.
Both complex bases are the inclusions of real eigenbases of the same diagonal
operator; no identification of fields or Fock carriers is assumed silently. -/
theorem weightedFieldEnergy_basis_independent {H I J : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (ι : H →ₗᵢ[ℝ] OneBoson)
    (e : HilbertBasis I ℝ H) (g : HilbertBasis J ℝ H)
    (b : HilbertBasis I ℂ OneBoson) (c : HilbertBasis J ℂ OneBoson)
    (hb : ∀ i, b i = ι (e i)) (hc : ∀ j, c j = ι (g j))
    (t r : lp (fun _ : I => ℝ) ∞) (s : J → ℝ)
    (ht : ∀ i, 0 ≤ t i) (hs : ∀ j, 0 ≤ s j)
    (htsum : Summable (fun i => t i)) (hssum : Summable s)
    (hr : ∀ i, r i = Real.sqrt (t i))
    (hg : ∀ j, e.weightedDiagonal t (g j) = s j • g j)
    (u : PhononNumberFormGraph) :
    weightedFieldEnergy b (fun i => t i) u = weightedFieldEnergy c s u := by
  have heig (i : I) : e.weightedDiagonal r (e i) = Real.sqrt (t i) • e i := by
    rw [e.weightedDiagonal_basis, hr i]
  have hgig (j : J) : e.weightedDiagonal r (g j) = Real.sqrt (s j) • g j :=
    e.diagonalSquareRoot_apply_eigenvector t r hr (g j) (s j) (hg j)
  have h := quadraticField_eigenbasis_hasSum ι (e.weightedDiagonal r) e g
    (fun i => t i) s ht hs htsum heig hgig u
  simp_rw [← hb, ← hc] at h
  rw [(weightedFieldEnergy_hasSum b (fun i => t i) ht htsum u).tsum_eq] at h
  exact h.unique (weightedFieldEnergy_hasSum c s hs hssum u)

private theorem boundedFieldForm_diagonal_ext
    (B C : Spatial.Analysis.BoundedForm PhononNumberFormGraph)
    (hd : ∀ u, B u u = C u u) : B = C := by
  have hp (u v : PhononNumberFormGraph) : B u v + B v u = C u v + C v u := by
    have h := hd (u+v)
    simp only [map_add, add_apply] at h
    linear_combination h - hd u - hd v
  ext u v
  have h1 := hp u v
  have h2 := hp u (Complex.I • v)
  simp only [map_smul, map_smulₛₗ, smul_apply, smul_eq_mul] at h2
  rw [show (starRingEnd ℂ) Complex.I = -Complex.I from Complex.conj_I] at h2
  have h2' : Complex.I * (B u v - B v u) = Complex.I * (C u v - C v u) := by
    linear_combination h2
  have hsub := mul_left_cancel₀ Complex.I_ne_zero h2'
  linear_combination (1/2 : ℂ) * h1 + (1/2 : ℂ) * hsub

/-- Polarization upgrades the real quadratic identity to equality of the
continuous Hermitian forms on the original complete number graph. -/
theorem weightedFieldForm_basis_independent {H I J : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (ι : H →ₗᵢ[ℝ] OneBoson)
    (e : HilbertBasis I ℝ H) (g : HilbertBasis J ℝ H)
    (b : HilbertBasis I ℂ OneBoson) (c : HilbertBasis J ℂ OneBoson)
    (hb : ∀ i, b i = ι (e i)) (hc : ∀ j, c j = ι (g j))
    (t r : lp (fun _ : I => ℝ) ∞) (s : J → ℝ)
    (ht : ∀ i, 0 ≤ t i) (hs : ∀ j, 0 ≤ s j)
    (htsum : Summable (fun i => t i)) (hssum : Summable s)
    (hr : ∀ i, r i = Real.sqrt (t i))
    (hg : ∀ j, e.weightedDiagonal t (g j) = s j • g j) :
    weightedFieldForm b (fun i => t i) = weightedFieldForm c s := by
  apply boundedFieldForm_diagonal_ext
  intro u
  apply Complex.ext
  · exact weightedFieldEnergy_basis_independent ι e g b c hb hc t r s ht hs htsum hssum hr hg u
  · have h1 := congrArg Complex.im (weightedFieldForm_hermitian b (fun i => t i) ht htsum u u)
    have h2 := congrArg Complex.im (weightedFieldForm_hermitian c s hs hssum u u)
    simp only [Complex.star_def, Complex.conj_im] at h1 h2
    linarith

end Spatial.Bosons

end
end

section

/-! Finite quadratic-field truncations and their exact trace-tail bounds. -/
noncomputable section
open scoped InnerProductSpace Classical
namespace Spatial.Bosons
variable {L : Type*}

/-- The unchanged mode weights outside a finite cutoff. -/
def fieldWeightTail (t : L → ℝ) (s : Finset L) : L → ℝ := ((s : Set L)ᶜ).indicator t

def fieldTraceTail (t : L → ℝ) (s : Finset L) : ℝ := ∑' j, fieldWeightTail t s j

lemma fieldWeightTail_nonneg (t : L → ℝ) (ht : ∀ j, 0 ≤ t j) (s : Finset L) (j : L) :
    0 ≤ fieldWeightTail t s j := by
  by_cases hj : j ∈ s <;> simp [fieldWeightTail, Set.indicator, hj, ht j]

lemma fieldWeightTail_le (t : L → ℝ) (ht : ∀ j, 0 ≤ t j) (s : Finset L) (j : L) :
    fieldWeightTail t s j ≤ t j := by
  by_cases hj : j ∈ s <;> simp [fieldWeightTail, Set.indicator, hj, ht j]

lemma fieldWeightTail_summable (t : L → ℝ) (ht : ∀ j, 0 ≤ t j) (hs : Summable t) (s : Finset L) :
    Summable (fieldWeightTail t s) :=
  Summable.of_nonneg_of_le (fieldWeightTail_nonneg t ht s) (fieldWeightTail_le t ht s) hs

lemma fieldTraceTail_nonneg (t : L → ℝ) (ht : ∀ j, 0 ≤ t j) (s : Finset L) :
    0 ≤ fieldTraceTail t s := tsum_nonneg (fieldWeightTail_nonneg t ht s)

/-- Existing finite-complement summation gives the literal trace tail. -/
theorem fieldTraceTail_eq (t : L → ℝ) (hs : Summable t) (s : Finset L) :
    fieldTraceTail t s = (∑' j, t j) - ∑ j ∈ s, t j := by
  have h := hs.sum_add_tsum_compl (s := s)
  rw [tsum_subtype] at h
  change (∑ j ∈ s, t j) + fieldTraceTail t s = ∑' j, t j at h
  linarith

/-- The finite field energy uses the original field maps, with no replacement operator. -/
def truncatedFieldEnergy (b : HilbertBasis L ℂ OneBoson) (t : L → ℝ)
    (s : Finset L) (u : PhononNumberFormGraph) : ℝ :=
  ∑ j ∈ s, t j * ‖ordinaryFieldHalfMap (b j) u‖ ^ 2

/-- Exact finite-plus-tail decomposition on the whole original number graph. -/
theorem weightedFieldEnergy_eq_trunc_add_tail (b : HilbertBasis L ℂ OneBoson)
    (t : L → ℝ) (ht : ∀ j, 0 ≤ t j) (hs : Summable t) (s : Finset L)
    (u : PhononNumberFormGraph) :
    weightedFieldEnergy b t u = truncatedFieldEnergy b t s u +
      weightedFieldEnergy b (fieldWeightTail t s) u := by
  have hE := weightedFieldEnergy_hasSum b t ht hs u
  have h := hE.summable.sum_add_tsum_compl (s := s)
  rw [tsum_subtype ((s : Set L)ᶜ)
    (fun j : L => t j * ‖ordinaryFieldHalfMap (b j) u‖ ^ 2), hE.tsum_eq] at h
  have he : ((s : Set L)ᶜ).indicator (fun j => t j * ‖ordinaryFieldHalfMap (b j) u‖ ^ 2) =
      (fun j => fieldWeightTail t s j * ‖ordinaryFieldHalfMap (b j) u‖ ^ 2) := by
    funext j
    by_cases hj : j ∈ s <;> simp [fieldWeightTail, Set.indicator, hj]
  rw [he, (weightedFieldEnergy_hasSum b (fieldWeightTail t s)
    (fieldWeightTail_nonneg t ht s) (fieldWeightTail_summable t ht hs s) u).tsum_eq] at h
  exact h.symm

/-- Truncating a nonnegative quadratic field leaves a nonnegative trace tail. -/
theorem weightedFieldEnergy_sub_trunc_nonneg (b : HilbertBasis L ℂ OneBoson)
    (t : L → ℝ) (ht : ∀ j, 0 ≤ t j) (hs : Summable t) (s : Finset L)
    (u : PhononNumberFormGraph) : 0 ≤ weightedFieldEnergy b t u - truncatedFieldEnergy b t s u := by
  rw [weightedFieldEnergy_eq_trunc_add_tail b t ht hs s u, add_sub_cancel_left]
  exact weightedFieldEnergy_nonneg b (fieldWeightTail t s)
    (fieldWeightTail_nonneg t ht s) (fieldWeightTail_summable t ht hs s) u

/-- The source number/trace-tail estimate with an explicit tail eigenvalue bound. -/
theorem weightedFieldEnergy_sub_trunc_le (b : HilbertBasis L ℂ OneBoson)
    (t : L → ℝ) (ht : ∀ j, 0 ≤ t j) (hs : Summable t) (s : Finset L)
    (c : ℝ) (hc : 0 ≤ c) (htc : ∀ j ∉ s, t j ≤ c) (u : PhononNumberFormGraph) :
    weightedFieldEnergy b t u - truncatedFieldEnergy b t s u ≤
      4 * c * ‖numberHalfMap u‖ ^ 2 +
        2 * fieldTraceTail t s * ‖numberDomainEmbedding (1/2) (by norm_num) u‖ ^ 2 := by
  have hb (j : L) : fieldWeightTail t s j ≤ c := by
    by_cases hj : j ∈ s
    · simpa [fieldWeightTail, Set.indicator, hj] using hc
    · simpa [fieldWeightTail, Set.indicator, hj] using htc j hj
  rw [weightedFieldEnergy_eq_trunc_add_tail b t ht hs s u, add_sub_cancel_left]
  exact weightedFieldEnergy_le_number_trace b (fieldWeightTail t s)
    (fieldWeightTail_nonneg t ht s) (fieldWeightTail_summable t ht hs s) c hc hb u

theorem truncatedFieldEnergy_continuous (b : HilbertBasis L ℂ OneBoson)
    (t : L → ℝ) (s : Finset L) : Continuous (truncatedFieldEnergy b t s) := by
  unfold truncatedFieldEnergy
  fun_prop

/-- Every remaining mode weight is bounded by the literal nonnegative trace tail. -/
lemma fieldWeightTail_le_traceTail (t : L → ℝ) (ht : ∀ j, 0 ≤ t j) (hs : Summable t)
    (s : Finset L) (j : L) : fieldWeightTail t s j ≤ fieldTraceTail t s :=
  (fieldWeightTail_summable t ht hs s).le_tsum j (fun k _ => fieldWeightTail_nonneg t ht s k)

/-- The tail bound in the form used by the quadratic minmax convergence proof. -/
theorem weightedFieldEnergy_sub_trunc_le_trace (b : HilbertBasis L ℂ OneBoson)
    (t : L → ℝ) (ht : ∀ j, 0 ≤ t j) (hs : Summable t) (s : Finset L)
    (u : PhononNumberFormGraph) :
    weightedFieldEnergy b t u - truncatedFieldEnergy b t s u ≤
      4 * fieldTraceTail t s * ‖numberHalfMap u‖ ^ 2 +
        2 * fieldTraceTail t s * ‖numberDomainEmbedding (1/2) (by norm_num) u‖ ^ 2 := by
  apply weightedFieldEnergy_sub_trunc_le b t ht hs s (fieldTraceTail t s) (fieldTraceTail_nonneg t ht s)
  intro j hj
  simpa only [fieldWeightTail, Set.indicator_of_mem (show j ∈ (s : Set L)ᶜ from hj)] using
    fieldWeightTail_le_traceTail t ht hs s j

/-- Mode weights retained by the finite cutoff. -/
def fieldWeightCutoff (t : L → ℝ) (s : Finset L) : L → ℝ := (s : Set L).indicator t

lemma fieldWeightCutoff_nonneg (t : L → ℝ) (ht : ∀ j, 0 ≤ t j) (s : Finset L) (j : L) :
    0 ≤ fieldWeightCutoff t s j := by
  by_cases hj : j ∈ s <;> simp [fieldWeightCutoff, Set.indicator, hj, ht j]

lemma fieldWeightCutoff_le (t : L → ℝ) (ht : ∀ j, 0 ≤ t j) (s : Finset L) (j : L) :
    fieldWeightCutoff t s j ≤ t j := by
  by_cases hj : j ∈ s <;> simp [fieldWeightCutoff, Set.indicator, hj, ht j]

lemma fieldWeightCutoff_summable (t : L → ℝ) (ht : ∀ j, 0 ≤ t j) (hs : Summable t) (s : Finset L) :
    Summable (fieldWeightCutoff t s) :=
  Summable.of_nonneg_of_le (fieldWeightCutoff_nonneg t ht s) (fieldWeightCutoff_le t ht s) hs

/-- Exact finite field sum, not merely its value on finite-support vectors. -/
theorem weightedFieldEnergy_cutoff (b : HilbertBasis L ℂ OneBoson)
    (t : L → ℝ) (ht : ∀ j, 0 ≤ t j) (hs : Summable t) (s : Finset L)
    (u : PhononNumberFormGraph) :
    weightedFieldEnergy b (fieldWeightCutoff t s) u = truncatedFieldEnergy b t s u := by
  have hE := weightedFieldEnergy_hasSum b (fieldWeightCutoff t s)
    (fieldWeightCutoff_nonneg t ht s) (fieldWeightCutoff_summable t ht hs s) u
  have hf : HasSum (fun j => fieldWeightCutoff t s j * ‖ordinaryFieldHalfMap (b j) u‖ ^ 2)
      (∑ j ∈ s, fieldWeightCutoff t s j * ‖ordinaryFieldHalfMap (b j) u‖ ^ 2) :=
    hasSum_sum_of_ne_finset_zero (fun j hj => by simp [fieldWeightCutoff, Set.indicator, hj])
  have he : (∑ j ∈ s, fieldWeightCutoff t s j * ‖ordinaryFieldHalfMap (b j) u‖ ^ 2) =
      truncatedFieldEnergy b t s u := by
    apply Finset.sum_congr rfl
    intro j hj
    simp [fieldWeightCutoff, Set.indicator, hj]
  rw [he] at hf
  exact hE.unique hf

end Spatial.Bosons

end
end

section

/-! Quadratic fields with a residual L² factor on the existing Bochner number graph. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace ENNReal
namespace Spatial.Bosons
variable {X I : Type*} [MeasurableSpace X] (μ : Measure X)

/-- Lift the existing continuous field form through mathlib Riesz and compLpL.
This uses the original graph and original L² space, without a new completion. -/
def bochnerNumberGraphForm (B : Spatial.Analysis.BoundedForm PhononNumberFormGraph) :
    Spatial.Analysis.BoundedForm (Lp PhononNumberFormGraph 2 μ) :=
  (InnerProductSpace.toDual ℂ (Lp PhononNumberFormGraph 2 μ)).toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((InnerProductSpace.continuousLinearMapOfBilin B).compLpL 2 μ)

theorem bochnerNumberGraphForm_apply (B : Spatial.Analysis.BoundedForm PhononNumberFormGraph)
    (U V : Lp PhononNumberFormGraph 2 μ) :
    bochnerNumberGraphForm μ B U V = ∫ x, B (U x) (V x) ∂μ := by
  change inner ℂ ((InnerProductSpace.continuousLinearMapOfBilin B).compLp U) V = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(InnerProductSpace.continuousLinearMapOfBilin B).coeFn_compLp U] with x hx
  rw [hx, InnerProductSpace.continuousLinearMapOfBilin_apply]

/-- The mixed integrand is integrable, rather than merely assigned a default integral. -/
theorem bochnerNumberGraphForm_integrable (B : Spatial.Analysis.BoundedForm PhononNumberFormGraph)
    (U V : Lp PhononNumberFormGraph 2 μ) : Integrable (fun x => B (U x) (V x)) μ := by
  have h := L2.integrable_inner (𝕜 := ℂ)
    ((InnerProductSpace.continuousLinearMapOfBilin B).compLp U) V
  apply h.congr
  filter_upwards [(InnerProductSpace.continuousLinearMapOfBilin B).coeFn_compLp U] with x hx
  rw [hx, InnerProductSpace.continuousLinearMapOfBilin_apply]

def bochnerWeightedFieldForm (b : HilbertBasis I ℂ OneBoson) (t : I → ℝ) :
    Spatial.Analysis.BoundedForm (Lp PhononNumberFormGraph 2 μ) :=
  bochnerNumberGraphForm μ (weightedFieldForm b t)

def bochnerWeightedFieldEnergy (b : HilbertBasis I ℂ OneBoson) (t : I → ℝ)
    (U : Lp PhononNumberFormGraph 2 μ) : ℝ := (bochnerWeightedFieldForm μ b t U U).re

theorem bochnerWeightedFieldEnergy_integrable (b : HilbertBasis I ℂ OneBoson) (t : I → ℝ)
    (U : Lp PhononNumberFormGraph 2 μ) : Integrable (fun x => weightedFieldEnergy b t (U x)) μ :=
  (bochnerNumberGraphForm_integrable μ (weightedFieldForm b t) U U).re

theorem bochnerWeightedFieldEnergy_apply (b : HilbertBasis I ℂ OneBoson) (t : I → ℝ)
    (U : Lp PhononNumberFormGraph 2 μ) :
    bochnerWeightedFieldEnergy μ b t U = ∫ x, weightedFieldEnergy b t (U x) ∂μ := by
  unfold bochnerWeightedFieldEnergy bochnerWeightedFieldForm
  rw [bochnerNumberGraphForm_apply]
  exact (integral_re (bochnerNumberGraphForm_integrable μ (weightedFieldForm b t) U U)).symm

private theorem graphMap_norm_sq_integrable (T : PhononNumberFormGraph →L[ℂ] BosonicFockSpace)
    (U : Lp PhononNumberFormGraph 2 μ) : Integrable (fun x => ‖T (U x)‖ ^ 2) μ := by
  have h := (Lp.memLp (T.compLp U)).norm_rpow two_ne_zero ENNReal.ofNat_ne_top
  have hi : Integrable (fun x => ‖T.compLp U x‖ ^ 2) μ := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, memLp_one_iff_integrable] using h
  apply hi.congr
  filter_upwards [T.coeFn_compLp U] with x hx
  rw [hx]

private theorem graphMap_norm_sq_integral (T : PhononNumberFormGraph →L[ℂ] BosonicFockSpace)
    (U : Lp PhononNumberFormGraph 2 μ) :
    (∫ x, ‖T (U x)‖ ^ 2 ∂μ) = ‖T.compLp U‖ ^ 2 := by
  rw [Spatial.Analysis.l2_norm_sq (𝕜 := ℂ)]
  apply integral_congr_ae
  filter_upwards [T.coeFn_compLp U] with x hx
  rw [hx]

/-- The original sharp number/trace estimate survives the residual L² factor
with unchanged constants. -/
theorem bochnerWeightedFieldEnergy_le_number_trace (b : HilbertBasis I ℂ OneBoson)
    (t : I → ℝ) (ht : ∀ i, 0 ≤ t i) (hs : Summable t)
    (c : ℝ) (hc : 0 ≤ c) (htc : ∀ i, t i ≤ c) (U : Lp PhononNumberFormGraph 2 μ) :
    0 ≤ bochnerWeightedFieldEnergy μ b t U ∧
    bochnerWeightedFieldEnergy μ b t U ≤
      4 * c * ‖numberHalfMap.compLp U‖ ^ 2 +
      2 * (∑' i, t i) * ‖(numberDomainEmbedding (1/2) (by norm_num)).compLp U‖ ^ 2 := by
  rw [bochnerWeightedFieldEnergy_apply]
  constructor
  · exact integral_nonneg (fun x => weightedFieldEnergy_nonneg b t ht hs (U x))
  · have hN := (graphMap_norm_sq_integrable μ numberHalfMap U).const_mul (4*c)
    have h0 := (graphMap_norm_sq_integrable μ (numberDomainEmbedding (1/2) (by norm_num)) U).const_mul (2 * ∑' i, t i)
    have h := integral_mono_ae (bochnerWeightedFieldEnergy_integrable μ b t U) (hN.add h0)
      (Filter.Eventually.of_forall (fun x => weightedFieldEnergy_le_number_trace b t ht hs c hc htc (U x)))
    change (∫ x, weightedFieldEnergy b t (U x) ∂μ) ≤
      ∫ x, 4*c*‖numberHalfMap (U x)‖ ^ 2 +
        2*(∑' i, t i)*‖numberDomainEmbedding (1/2) (by norm_num) (U x)‖ ^ 2 ∂μ at h
    rw [integral_add hN h0, integral_const_mul, integral_const_mul,
      graphMap_norm_sq_integral, graphMap_norm_sq_integral] at h
    exact h

/-- Finite-mode removal has exactly the same trace-tail constants after the
residual L² extension, on the whole original number graph. -/
theorem bochnerWeightedFieldEnergy_tail (b : HilbertBasis I ℂ OneBoson)
    (t : I → ℝ) (ht : ∀ i, 0 ≤ t i) (hs : Summable t) (s : Finset I)
    (U : Lp PhononNumberFormGraph 2 μ) :
    0 ≤ bochnerWeightedFieldEnergy μ b t U - bochnerWeightedFieldEnergy μ b (fieldWeightCutoff t s) U ∧
    bochnerWeightedFieldEnergy μ b t U - bochnerWeightedFieldEnergy μ b (fieldWeightCutoff t s) U ≤
      4 * fieldTraceTail t s * ‖numberHalfMap.compLp U‖ ^ 2 +
      2 * fieldTraceTail t s * ‖(numberDomainEmbedding (1/2) (by norm_num)).compLp U‖ ^ 2 := by
  have hi := bochnerWeightedFieldEnergy_integrable μ b t U
  have hj := bochnerWeightedFieldEnergy_integrable μ b (fieldWeightCutoff t s) U
  have he : (∫ x, weightedFieldEnergy b t (U x) - weightedFieldEnergy b (fieldWeightCutoff t s) (U x) ∂μ) =
      bochnerWeightedFieldEnergy μ b t U - bochnerWeightedFieldEnergy μ b (fieldWeightCutoff t s) U := by
    rw [integral_sub hi hj, ← bochnerWeightedFieldEnergy_apply, ← bochnerWeightedFieldEnergy_apply]
  constructor
  · rw [← he]
    apply integral_nonneg
    intro x
    change 0 ≤ weightedFieldEnergy b t (U x) - weightedFieldEnergy b (fieldWeightCutoff t s) (U x)
    rw [weightedFieldEnergy_cutoff b t ht hs s]
    exact weightedFieldEnergy_sub_trunc_nonneg b t ht hs s (U x)
  · have hN := (graphMap_norm_sq_integrable μ numberHalfMap U).const_mul (4 * fieldTraceTail t s)
    have h0 := (graphMap_norm_sq_integrable μ (numberDomainEmbedding (1/2) (by norm_num)) U).const_mul
      (2 * fieldTraceTail t s)
    have hpt (x : X) : weightedFieldEnergy b t (U x) - weightedFieldEnergy b (fieldWeightCutoff t s) (U x) ≤
        4 * fieldTraceTail t s * ‖numberHalfMap (U x)‖ ^ 2 +
        2 * fieldTraceTail t s * ‖numberDomainEmbedding (1/2) (by norm_num) (U x)‖ ^ 2 := by
      rw [weightedFieldEnergy_cutoff b t ht hs s]
      exact weightedFieldEnergy_sub_trunc_le_trace b t ht hs s (U x)
    have h := integral_mono_ae (hi.sub hj) (hN.add h0) (Filter.Eventually.of_forall hpt)
    change (∫ x, weightedFieldEnergy b t (U x) - weightedFieldEnergy b (fieldWeightCutoff t s) (U x) ∂μ) ≤
      ∫ x, 4 * fieldTraceTail t s * ‖numberHalfMap (U x)‖ ^ 2 +
        2 * fieldTraceTail t s * ‖numberDomainEmbedding (1/2) (by norm_num) (U x)‖ ^ 2 ∂μ at h
    rw [he, integral_add hN h0, integral_const_mul, integral_const_mul,
      graphMap_norm_sq_integral, graphMap_norm_sq_integral] at h
    exact h

private theorem graphL2_norm_sq_integrable (U : Lp PhononNumberFormGraph 2 μ) :
    Integrable (fun x => ‖U x‖ ^ 2) μ := by
  have h := (Lp.memLp U).norm_rpow two_ne_zero ENNReal.ofNat_ne_top
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, memLp_one_iff_integrable] using h

/-- The residual field energy is the actual sum of squared norms of the
lifted field maps, rather than an unspecified extension of the scalar form. -/
theorem bochnerWeightedFieldEnergy_hasSum [Countable I] (b : HilbertBasis I ℂ OneBoson)
    (t : I → ℝ) (ht : ∀ i, 0 ≤ t i) (hs : Summable t) (U : Lp PhononNumberFormGraph 2 μ) :
    HasSum (fun i => t i * ‖(ordinaryFieldHalfMap (b i)).compLp U‖ ^ 2)
      (bochnerWeightedFieldEnergy μ b t U) := by
  let f : I → X → ℝ := fun i x => t i * ‖ordinaryFieldHalfMap (b i) (U x)‖ ^ 2
  let d : I → X → ℝ := fun i x => (4 * t i) * ‖U x‖ ^ 2
  have hbound (i : I) (x : X) : ‖f i x‖ ≤ d i x := by
    dsimp [f,d]
    rw [abs_of_nonneg (mul_nonneg (ht i) (sq_nonneg _))]
    have h := ordinaryFieldHalfLinear_norm (b i) (U x)
    rw [b.orthonormal.norm_eq_one, mul_one] at h
    change ‖ordinaryFieldHalfMap (b i) (U x)‖ ≤ 2 * ‖U x‖ at h
    have hsq := pow_le_pow_left₀ (norm_nonneg _) h 2
    have hm := mul_le_mul_of_nonneg_left hsq (ht i)
    nlinarith
  have hd (x : X) : HasSum (fun i => d i x) ((4 * ∑' i, t i) * ‖U x‖ ^ 2) := by
    simpa only [d, mul_assoc] using (hs.hasSum.mul_left 4).mul_right (‖U x‖ ^ 2)
  have hdi : Integrable (fun x => ∑' i, d i x) μ := by
    simpa only [(fun x => (hd x).tsum_eq)] using
      (graphL2_norm_sq_integrable μ U).const_mul (4 * ∑' i, t i)
  have h := hasSum_integral_of_dominated_convergence d
    (fun i => (((ordinaryFieldHalfMap (b i)).continuous.comp_stronglyMeasurable
      (Lp.stronglyMeasurable U)).norm.pow 2).aestronglyMeasurable.const_mul (t i))
    (fun i => Filter.Eventually.of_forall (hbound i))
    (Filter.Eventually.of_forall (fun x => (hd x).summable)) hdi
    (Filter.Eventually.of_forall (fun x => weightedFieldEnergy_hasSum b t ht hs (U x)))
  rw [← bochnerWeightedFieldEnergy_apply] at h
  apply h.congr_fun
  intro i
  dsimp [f]
  rw [integral_const_mul, graphMap_norm_sq_integral]

private theorem graphMap_inner_integral (T : PhononNumberFormGraph →L[ℂ] BosonicFockSpace)
    (U V : Lp PhononNumberFormGraph 2 μ) :
    (∫ x, inner ℂ (T (U x)) (T (V x)) ∂μ) = inner ℂ (T.compLp U) (T.compLp V) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [T.coeFn_compLp U, T.coeFn_compLp V] with x hu hv
  rw [hu,hv]

/-- Exact mixed field series after the residual extension. -/
theorem bochnerWeightedFieldForm_hasSum [Countable I] (b : HilbertBasis I ℂ OneBoson)
    (t : I → ℝ) (ht : ∀ i, 0 ≤ t i) (hs : Summable t)
    (U V : Lp PhononNumberFormGraph 2 μ) :
    HasSum (fun i => (t i : ℂ) * inner ℂ ((ordinaryFieldHalfMap (b i)).compLp U)
      ((ordinaryFieldHalfMap (b i)).compLp V)) (bochnerWeightedFieldForm μ b t U V) := by
  let f : I → X → ℂ := fun i x => (t i : ℂ) * inner ℂ
    (ordinaryFieldHalfMap (b i) (U x)) (ordinaryFieldHalfMap (b i) (V x))
  let d : I → X → ℝ := fun i x => (2 * t i) * (‖U x‖ ^ 2 + ‖V x‖ ^ 2)
  have hbound (i : I) (x : X) : ‖f i x‖ ≤ d i x := by
    have hu := ordinaryFieldHalfLinear_norm (b i) (U x)
    have hv := ordinaryFieldHalfLinear_norm (b i) (V x)
    rw [b.orthonormal.norm_eq_one, mul_one] at hu hv
    change ‖ordinaryFieldHalfMap (b i) (U x)‖ ≤ 2 * ‖U x‖ at hu
    change ‖ordinaryFieldHalfMap (b i) (V x)‖ ≤ 2 * ‖V x‖ at hv
    have hfield : ‖inner ℂ (ordinaryFieldHalfMap (b i) (U x))
        (ordinaryFieldHalfMap (b i) (V x))‖ ≤ 4 * ‖U x‖ * ‖V x‖ := by
      have h := (norm_inner_le_norm (𝕜 := ℂ) _ _).trans
        (mul_le_mul hu hv (norm_nonneg _) (by positivity))
      nlinarith
    dsimp [f,d]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (ht i)]
    have hm := mul_le_mul_of_nonneg_left hfield (ht i)
    nlinarith [mul_nonneg (ht i) (sq_nonneg (‖U x‖ - ‖V x‖))]
  have hd (x : X) : HasSum (fun i => d i x)
      ((2 * ∑' i, t i) * (‖U x‖ ^ 2 + ‖V x‖ ^ 2)) := by
    simpa only [d, mul_assoc] using (hs.hasSum.mul_left 2).mul_right (‖U x‖ ^ 2 + ‖V x‖ ^ 2)
  have hdi : Integrable (fun x => ∑' i, d i x) μ := by
    simpa only [(fun x => (hd x).tsum_eq), Pi.add_apply] using
      ((graphL2_norm_sq_integrable μ U).add (graphL2_norm_sq_integrable μ V)).const_mul (2 * ∑' i, t i)
  have hmeas (i : I) : AEStronglyMeasurable (f i) μ := by
    exact ((continuous_inner.comp_stronglyMeasurable
      (((ordinaryFieldHalfMap (b i)).continuous.comp_stronglyMeasurable (Lp.stronglyMeasurable U)).prodMk
        ((ordinaryFieldHalfMap (b i)).continuous.comp_stronglyMeasurable (Lp.stronglyMeasurable V)))).aestronglyMeasurable).const_mul (t i : ℂ)
  have h := hasSum_integral_of_dominated_convergence d hmeas
    (fun i => Filter.Eventually.of_forall (hbound i))
    (Filter.Eventually.of_forall (fun x => (hd x).summable)) hdi
    (Filter.Eventually.of_forall (fun x => weightedFieldForm_hasSum b t ht hs (U x) (V x)))
  change HasSum (fun i => ∫ x, f i x ∂μ) (∫ x, weightedFieldForm b t (U x) (V x) ∂μ) at h
  rw [← bochnerNumberGraphForm_apply] at h
  apply h.congr_fun
  intro i
  dsimp [f]
  rw [integral_const_mul, graphMap_inner_integral]

end Spatial.Bosons

end
end
