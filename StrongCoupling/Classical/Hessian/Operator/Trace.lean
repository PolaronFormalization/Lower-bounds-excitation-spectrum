module

public import StrongCoupling.Classical.Hessian.Operator.Basis
public import StrongCoupling.Classical.Hessian.Operator.Gram

/-!
# The trace of the real Gram operator
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2 StrongCoupling.Analysis.Sobolev StrongCoupling.Analysis.Riesz

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open MeasureTheory
open scoped InnerProductSpace ContDiff
namespace StrongCoupling.Pekar
local notation "E" => ℝ³
local notation "F" => Lp ℝ 2 (volume : Measure ℝ³)

private lemma hessian_real_inner_eq_re (x y : L²₃) :
    ⟪x, y⟫_ℝ = (⟪x, y⟫_ℂ).re := by
  have hr := norm_add_sq_real x y
  have hc := norm_add_sq (𝕜 := ℂ) x y
  change ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + 2 * (⟪x, y⟫_ℂ).re + ‖y‖ ^ 2 at hc
  linarith

variable (u : WeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy u = massEnergy 1)
    (r : E → ℝ) (hr : ContDiff ℝ ∞ r) (hpos : ∀ x, 0 < r x)
    (hu : u.val (MultiIndex.zero 1) =ᵐ[volume] (fun x => (r x : ℂ)))
    (ψ : E → ℂ) (h3 : MemLp ψ 3 (volume : Measure E))

/-- Restrict the complex Gram construction to real fields and take its real part. -/
def realResponseGramOperator : F →L[ℝ] F :=
  hessianRealFieldInclusion.adjoint.comp
    (((responseGramOperator u hmass henergy r hr hpos hu ψ h3).restrictScalars ℝ).comp
      hessianRealFieldInclusion)

lemma realResponseGramOperator_inner (η ζ : F) :
    ⟪η, realResponseGramOperator u hmass henergy r hr hpos hu ψ h3 ζ⟫_ℝ =
      (⟪hessianRealFieldInclusion η,
        responseGramOperator u hmass henergy r hr hpos hu ψ h3
          (hessianRealFieldInclusion ζ)⟫_ℂ).re := by
  change ⟪η, hessianRealFieldInclusion.adjoint
    (responseGramOperator u hmass henergy r hr hpos hu ψ h3 (hessianRealFieldInclusion ζ))⟫_ℝ = _
  rw [hessianRealFieldInclusion.adjoint_inner_right, hessian_real_inner_eq_re]

/-- The real Gram identity expresses the pairing in terms of the electron response. -/
theorem realResponseGramOperator_pairing (η ζ : F) :
    ⟪η, realResponseGramOperator u hmass henergy r hr hpos hu ψ h3 ζ⟫_ℝ =
      (electronSesq u hmass henergy
        (hessianElectronResponse u hmass henergy r hr hpos hu ψ h3 (hessianRealFieldInclusion η))
        (hessianElectronResponse u hmass henergy r hr hpos hu ψ h3 (hessianRealFieldInclusion ζ))).re := by
  rw [realResponseGramOperator_inner, responseGramOperator_pairing]

lemma realResponseGramOperator_diagonal (η : F) :
    ⟪η, realResponseGramOperator u hmass henergy r hr hpos hu ψ h3 η⟫_ℝ =
      electronForm u
        (hessianElectronResponse u hmass henergy r hr hpos hu ψ h3 (hessianRealFieldInclusion η)) := by
  rw [realResponseGramOperator_inner, responseGramOperator_diagonal, Complex.ofReal_re]

lemma realResponseGramOperator_symmetric (η ζ : F) :
    ⟪realResponseGramOperator u hmass henergy r hr hpos hu ψ h3 η, ζ⟫_ℝ =
      ⟪η, realResponseGramOperator u hmass henergy r hr hpos hu ψ h3 ζ⟫_ℝ := by
  calc
    _ = ⟪ζ, realResponseGramOperator u hmass henergy r hr hpos hu ψ h3 η⟫_ℝ := real_inner_comm _ _
    _ = ⟪hessianRealFieldInclusion ζ,
        responseGramOperator u hmass henergy r hr hpos hu ψ h3 (hessianRealFieldInclusion η)⟫_ℝ := by
      rw [realResponseGramOperator_inner, hessian_real_inner_eq_re]
    _ = ⟪responseGramOperator u hmass henergy r hr hpos hu ψ h3 (hessianRealFieldInclusion η),
        hessianRealFieldInclusion ζ⟫_ℝ := real_inner_comm _ _
    _ = _ := by
      rw [hessian_real_inner_eq_re, realResponseGramOperator_inner]
      exact congrArg Complex.re
        (responseGramOperator_hermitian u hmass henergy r hr hpos hu ψ h3
          (hessianRealFieldInclusion η) (hessianRealFieldInclusion ζ))

lemma realResponseGramOperator_positive :
    (realResponseGramOperator u hmass henergy r hr hpos hu ψ h3).IsPositive := by
  refine ⟨realResponseGramOperator_symmetric u hmass henergy r hr hpos hu ψ h3, ?_⟩
  intro η
  change 0 ≤ ⟪realResponseGramOperator u hmass henergy r hr hpos hu ψ h3 η, η⟫_ℝ
  rw [realResponseGramOperator_symmetric, realResponseGramOperator_diagonal]
  exact electronForm_nonneg u hmass henergy _

lemma realResponseGramOperator_selfAdjoint :
    IsSelfAdjoint (realResponseGramOperator u hmass henergy r hr hpos hu ψ h3) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    (realResponseGramOperator_symmetric u hmass henergy r hr hpos hu ψ h3)

/-- The real Gram operator factors through the compact complex response. -/
theorem isCompactOperator_realResponseGramOperator
    (h1 : Integrable ψ (volume : Measure E)) (h2 : MemLp ψ 2 (volume : Measure E)) :
    IsCompactOperator (realResponseGramOperator u hmass henergy r hr hpos hu ψ h3) := by
  have hc : IsCompactOperator
      ((responseGramOperator u hmass henergy r hr hpos hu ψ h3).restrictScalars ℝ) :=
    isCompactOperator_responseGramOperator u hmass henergy r hr hpos hu ψ h3 h1 h2 rationalComplexHilbertBasis
  have hp : IsCompactOperator
      (((responseGramOperator u hmass henergy r hr hpos hu ψ h3).restrictScalars ℝ).comp
        hessianRealFieldInclusion) := hc.comp_clm hessianRealFieldInclusion
  exact hp.clm_comp hessianRealFieldInclusion.adjoint

end StrongCoupling.Pekar

end

section

open MeasureTheory Filter
open scoped InnerProductSpace Topology ContDiff
namespace StrongCoupling.Pekar
local notation "E" => ℝ³
local notation "F" => Lp ℝ 2 (volume : Measure ℝ³)

lemma rationalFieldProjection_basis (N j : ℕ) :
    rationalFieldProjection N (rationalFieldBasis j) = if j < N then rationalFieldBasis j else 0 := by
  classical
  simp [rationalFieldProjection, hessianRealFiniteProjection,
    orthonormal_iff_ite.mp orthonormal_rationalFieldBasis, Finset.sum_ite_eq']

lemma rationalFieldProjection_inner (N : ℕ) (f : F) {j : ℕ} (hj : j < N) :
    ⟪rationalFieldBasis j, rationalFieldProjection N f⟫_ℝ = ⟪rationalFieldBasis j, f⟫_ℝ :=
  orthonormal_rationalFieldBasis.inner_right_sum _ (Finset.mem_range.mpr hj)

variable (u : WeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy u = massEnergy 1)
    (r : E → ℝ) (hr : ContDiff ℝ ∞ r) (hpos : ∀ x, 0 < r x)
    (hu : u.val (MultiIndex.zero 1) =ᵐ[volume] (fun x => (r x : ℂ)))
    (ψ : E → ℂ) (h3 : MemLp ψ 3 (volume : Measure E))

/-- The first-N real diagonal sum in the prescribed field basis. -/
def realResponseTracePartial (N : ℕ) : ℝ :=
  ∑ j ∈ Finset.range N, ⟪rationalFieldBasis j,
    realResponseGramOperator u hmass henergy r hr hpos hu ψ h3 (rationalFieldBasis j)⟫_ℝ

/-- Sum of the diagonal entries in the rational box basis. -/
def realResponseTrace : ℝ :=
  ∑' j, ⟪rationalFieldBasis j,
    realResponseGramOperator u hmass henergy r hr hpos hu ψ h3 (rationalFieldBasis j)⟫_ℝ

lemma realResponseTracePartial_eq_response (N : ℕ) :
    realResponseTracePartial u hmass henergy r hr hpos hu ψ h3 N =
      ∑ j ∈ Finset.range N, electronForm u
        (hessianElectronResponse u hmass henergy r hr hpos hu ψ h3
          (hessianRealFieldInclusion (rationalFieldBasis j))) := by
  simp only [realResponseTracePartial, realResponseGramOperator_diagonal]

/-- The finite compression P_N K P_N has exactly this diagonal sum. -/
theorem realResponseTracePartial_eq_compression (N : ℕ) :
    realResponseTracePartial u hmass henergy r hr hpos hu ψ h3 N =
      ∑ j ∈ Finset.range N, ⟪rationalFieldBasis j,
        rationalFieldProjection N (realResponseGramOperator u hmass henergy r hr hpos hu ψ h3
          (rationalFieldProjection N (rationalFieldBasis j)))⟫_ℝ := by
  unfold realResponseTracePartial
  apply Finset.sum_congr rfl
  intro j hj
  rw [rationalFieldProjection_inner N _ (Finset.mem_range.mp hj),
    rationalFieldProjection_basis, ite_eq_left (Finset.mem_range.mp hj)]

lemma realResponseTrace_diagonal_nonneg (j : ℕ) :
    0 ≤ ⟪rationalFieldBasis j,
      realResponseGramOperator u hmass henergy r hr hpos hu ψ h3 (rationalFieldBasis j)⟫_ℝ := by
  rw [realResponseGramOperator_diagonal]
  exact electronForm_nonneg u hmass henergy _

/-- The prescribed trace series is summable by the proved column estimate. -/
theorem realResponseTrace_summable
    (h1 : Integrable ψ (volume : Measure E)) (h2 : MemLp ψ 2 (volume : Measure E)) :
    Summable (fun j => ⟪rationalFieldBasis j,
      realResponseGramOperator u hmass henergy r hr hpos hu ψ h3 (rationalFieldBasis j)⟫_ℝ) := by
  obtain ⟨c, C, hc, hC, hco⟩ :=
    exists_electronForm_h1_equivalence u hmass henergy r hr hpos hu
  have hs := hessianElectronResponse_energy_column_summable u hmass henergy r hr hpos hu
    ψ h1 h2 h3 c hc
    (fun h hh => (hco h ((mem_electronOrthogonal u h).mp hh)).1)
    (fun j => hessianRealFieldInclusion (rationalFieldBasis j))
    (orthonormal_hessianRealFieldInclusion rationalFieldBasis orthonormal_rationalFieldBasis)
  simpa only [realResponseGramOperator_diagonal] using hs

/-- Finite compression traces converge to the sum of the diagonal entries. -/
theorem realResponseTracePartial_tendsto
    (h1 : Integrable ψ (volume : Measure E)) (h2 : MemLp ψ 2 (volume : Measure E)) :
    Tendsto (realResponseTracePartial u hmass henergy r hr hpos hu ψ h3)
      atTop (𝓝 (realResponseTrace u hmass henergy r hr hpos hu ψ h3)) :=
  (realResponseTrace_summable u hmass henergy r hr hpos hu ψ h3 h1 h2).hasSum.tendsto_sum_nat

lemma realResponseTracePartial_le_trace
    (h1 : Integrable ψ (volume : Measure E)) (h2 : MemLp ψ 2 (volume : Measure E)) (N : ℕ) :
    realResponseTracePartial u hmass henergy r hr hpos hu ψ h3 N ≤
      realResponseTrace u hmass henergy r hr hpos hu ψ h3 :=
  (realResponseTrace_summable u hmass henergy r hr hpos hu ψ h3 h1 h2).sum_le_tsum
    (Finset.range N) (fun j _ => realResponseTrace_diagonal_nonneg u hmass henergy r hr hpos hu ψ h3 j)

/-- The trace has the concrete bound inherited from the normalized momentum kernel. -/
theorem exists_realResponseTrace_bound
    (h1 : Integrable ψ (volume : Measure E)) (h2 : MemLp ψ 2 (volume : Measure E)) :
    ∃ c : ℝ, 0 < c ∧ realResponseTrace u hmass henergy r hr hpos hu ψ h3 ≤
      (4 / c) * ‖hessianMomentumKernelClass (h2.toLp ψ)‖ ^ 2 := by
  obtain ⟨c, C, hc, hC, hco⟩ :=
    exists_electronForm_h1_equivalence u hmass henergy r hr hpos hu
  refine ⟨c, hc, ?_⟩
  simp only [realResponseTrace, realResponseGramOperator_diagonal]
  exact hessianElectronResponse_energy_column_tsum_le u hmass henergy r hr hpos hu
    ψ h1 h2 h3 c hc
    (fun h hh => (hco h ((mem_electronOrthogonal u h).mp hh)).1)
    (fun j => hessianRealFieldInclusion (rationalFieldBasis j))
    (orthonormal_hessianRealFieldInclusion rationalFieldBasis orthonormal_rationalFieldBasis)

/-- The error in the finite compression trace tends to zero. -/
theorem realResponseTrace_tail_tendsto_zero
    (h1 : Integrable ψ (volume : Measure E)) (h2 : MemLp ψ 2 (volume : Measure E)) :
    Tendsto (fun N => realResponseTrace u hmass henergy r hr hpos hu ψ h3 -
      realResponseTracePartial u hmass henergy r hr hpos hu ψ h3 N) atTop (𝓝 0) := by
  have hc : Tendsto (fun _N : ℕ => realResponseTrace u hmass henergy r hr hpos hu ψ h3)
      atTop (𝓝 (realResponseTrace u hmass henergy r hr hpos hu ψ h3)) := tendsto_const_nhds
  simpa only [sub_self] using hc.sub
    (realResponseTracePartial_tendsto u hmass henergy r hr hpos hu ψ h3 h1 h2)

end StrongCoupling.Pekar

end

section

open MeasureTheory Filter
open scoped InnerProductSpace ContDiff ENNReal Topology
namespace StrongCoupling.Pekar
local notation "E" => ℝ³
local notation "F" => Lp ℝ 2 (volume : Measure ℝ³)

/-- Exactly the supremum over finite real-orthonormal families. -/
def hessianPositiveTrace (K : F →L[ℝ] F) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (f : Fin n → F) (_hf : Orthonormal ℝ f),
    ENNReal.ofReal (∑ j, ⟪f j, K (f j)⟫_ℝ)

lemma hessianPositiveTrace_family_le (K : F →L[ℝ] F) {n : ℕ}
    (f : Fin n → F) (hf : Orthonormal ℝ f) :
    ENNReal.ofReal (∑ j, ⟪f j, K (f j)⟫_ℝ) ≤ hessianPositiveTrace K :=
  le_iSup_of_le n (le_iSup_of_le f (le_iSup_of_le hf le_rfl))

variable (u : WeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy u = massEnergy 1)
    (r : E → ℝ) (hr : ContDiff ℝ ∞ r) (hpos : ∀ x, 0 < r x)
    (hu : u.val (MultiIndex.zero 1) =ᵐ[volume] (fun x => (r x : ℂ)))
    (ψ : E → ℂ) (h3 : MemLp ψ 3 (volume : Measure E))

/-- Uniform bounds over finite orthonormal families control the positive trace. -/
theorem exists_hessianPositiveTrace_bound
    (h1 : Integrable ψ (volume : Measure E)) (h2 : MemLp ψ 2 (volume : Measure E)) :
    ∃ c : ℝ, 0 < c ∧
      hessianPositiveTrace (realResponseGramOperator u hmass henergy r hr hpos hu ψ h3) ≤
        ENNReal.ofReal ((4 / c) * ‖hessianMomentumKernelClass (h2.toLp ψ)‖ ^ 2) := by
  obtain ⟨c, C, hc, hC, hco⟩ :=
    exists_electronForm_h1_equivalence u hmass henergy r hr hpos hu
  refine ⟨c, hc, ?_⟩
  apply iSup_le
  intro n
  apply iSup_le
  intro f
  apply iSup_le
  intro hf
  apply ENNReal.ofReal_le_ofReal
  simp only [realResponseGramOperator_diagonal]
  exact hessianElectronResponse_real_finiteFamily_bound u hmass henergy r hr hpos hu
    ψ h1 h2 h3 c hc
    (fun h hh => (hco h ((mem_electronOrthogonal u h).mp hh)).1) f hf

/-- The positive trace of the real Gram operator is finite. -/
theorem hessianPositiveTrace_ne_top
    (h1 : Integrable ψ (volume : Measure E)) (h2 : MemLp ψ 2 (volume : Measure E)) :
    hessianPositiveTrace (realResponseGramOperator u hmass henergy r hr hpos hu ψ h3) ≠ (⊤ : ℝ≥0∞) := by
  obtain ⟨c, hc, hb⟩ := exists_hessianPositiveTrace_bound u hmass henergy r hr hpos hu ψ h3 h1 h2
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hb

/-- The positive trace bounds each finite sum in the prescribed basis. -/
lemma hessianPositiveTrace_prescribed_partial_le (N : ℕ) :
    ENNReal.ofReal (realResponseTracePartial u hmass henergy r hr hpos hu ψ h3 N) ≤
      hessianPositiveTrace (realResponseGramOperator u hmass henergy r hr hpos hu ψ h3) := by
  have hb := hessianPositiveTrace_family_le
    (realResponseGramOperator u hmass henergy r hr hpos hu ψ h3)
    (fun j : Fin N => rationalFieldBasis j)
    (orthonormal_rationalFieldBasis.comp Fin.val Fin.val_injective)
  have he : (∑ j : Fin N, ⟪rationalFieldBasis j,
      realResponseGramOperator u hmass henergy r hr hpos hu ψ h3 (rationalFieldBasis j)⟫_ℝ) =
      realResponseTracePartial u hmass henergy r hr hpos hu ψ h3 N :=
    by
      unfold realResponseTracePartial
      exact Fin.sum_univ_eq_sum_range (fun j : ℕ => ⟪rationalFieldBasis j,
        realResponseGramOperator u hmass henergy r hr hpos hu ψ h3 (rationalFieldBasis j)⟫_ℝ) N
  rwa [he] at hb

/-- Passing the proved PN limit identifies the prescribed sum as a lower
bound for the same finite-family supremum. -/
theorem hessianPositiveTrace_prescribed_sum_le
    (h1 : Integrable ψ (volume : Measure E)) (h2 : MemLp ψ 2 (volume : Measure E)) :
    ENNReal.ofReal (realResponseTrace u hmass henergy r hr hpos hu ψ h3) ≤
      hessianPositiveTrace (realResponseGramOperator u hmass henergy r hr hpos hu ψ h3) := by
  apply le_of_tendsto (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (realResponseTracePartial_tendsto u hmass henergy r hr hpos hu ψ h3 h1 h2))
  exact Eventually.of_forall (fun N => hessianPositiveTrace_prescribed_partial_le u hmass henergy r hr hpos hu ψ h3 N)

/-- Eigenvalues of an orthonormal sequence are nonnegative and summable. -/
theorem realResponseGramOperator_eigenvalues_summable
    (h1 : Integrable ψ (volume : Measure E)) (h2 : MemLp ψ 2 (volume : Measure E))
    (e : ℕ → F) (he : Orthonormal ℝ e) (lam : ℕ → ℝ)
    (hlam : ∀ j, realResponseGramOperator u hmass henergy r hr hpos hu ψ h3 (e j) = lam j • e j) :
    (∀ j, 0 ≤ lam j) ∧ Summable lam ∧ (∑' j, lam j) ≤
      (hessianPositiveTrace (realResponseGramOperator u hmass henergy r hr hpos hu ψ h3)).toReal := by
  have hdiag (j : ℕ) : ⟪e j,
      realResponseGramOperator u hmass henergy r hr hpos hu ψ h3 (e j)⟫_ℝ = lam j := by
    rw [hlam j, real_inner_smul_right, real_inner_self_eq_norm_sq, he.norm_eq_one j]
    norm_num
  have hnon (j : ℕ) : 0 ≤ lam j := by
    rw [← hdiag j, realResponseGramOperator_diagonal]
    exact electronForm_nonneg u hmass henergy _
  have htop := hessianPositiveTrace_ne_top u hmass henergy r hr hpos hu ψ h3 h1 h2
  have hb (N : ℕ) : (∑ j ∈ Finset.range N, lam j) ≤
      (hessianPositiveTrace (realResponseGramOperator u hmass henergy r hr hpos hu ψ h3)).toReal := by
    have hp := hessianPositiveTrace_family_le
      (realResponseGramOperator u hmass henergy r hr hpos hu ψ h3)
      (fun j : Fin N => e j) (he.comp Fin.val Fin.val_injective)
    simp_rw [hdiag] at hp
    rw [Fin.sum_univ_eq_sum_range lam N] at hp
    have hr := ENNReal.toReal_mono htop hp
    rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg (fun j _ => hnon j))] at hr
  exact ⟨hnon, summable_of_sum_range_le hnon hb, Real.tsum_le_of_sum_range_le hnon hb⟩

/-- The real response operator is compact, positive and of finite trace. -/
theorem responseTraceEstimate
    (h1 : Integrable ψ (volume : Measure E)) (h2 : MemLp ψ 2 (volume : Measure E)) :
    IsCompactOperator (realResponseGramOperator u hmass henergy r hr hpos hu ψ h3) ∧
      (realResponseGramOperator u hmass henergy r hr hpos hu ψ h3).IsPositive ∧
      hessianPositiveTrace (realResponseGramOperator u hmass henergy r hr hpos hu ψ h3) ≠ (⊤ : ℝ≥0∞) :=
  ⟨isCompactOperator_realResponseGramOperator u hmass henergy r hr hpos hu ψ h3 h1 h2,
    realResponseGramOperator_positive u hmass henergy r hr hpos hu ψ h3,
    hessianPositiveTrace_ne_top u hmass henergy r hr hpos hu ψ h3 h1 h2⟩

end StrongCoupling.Pekar

end
