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
def hessianRealGramOperator : F →L[ℝ] F :=
  hessianRealFieldInclusion.adjoint.comp
    (((hessianGramOperator u hmass henergy r hr hpos hu ψ h3).restrictScalars ℝ).comp
      hessianRealFieldInclusion)

lemma hessianRealGramOperator_inner (η ζ : F) :
    ⟪η, hessianRealGramOperator u hmass henergy r hr hpos hu ψ h3 ζ⟫_ℝ =
      (⟪hessianRealFieldInclusion η,
        hessianGramOperator u hmass henergy r hr hpos hu ψ h3
          (hessianRealFieldInclusion ζ)⟫_ℂ).re := by
  change ⟪η, hessianRealFieldInclusion.adjoint
    (hessianGramOperator u hmass henergy r hr hpos hu ψ h3 (hessianRealFieldInclusion ζ))⟫_ℝ = _
  rw [hessianRealFieldInclusion.adjoint_inner_right, hessian_real_inner_eq_re]

/-- The real Gram identity expresses the pairing in terms of the electron response. -/
theorem hessianRealGramOperator_pairing (η ζ : F) :
    ⟪η, hessianRealGramOperator u hmass henergy r hr hpos hu ψ h3 ζ⟫_ℝ =
      (electronSesq u hmass henergy
        (hessianElectronResponse u hmass henergy r hr hpos hu ψ h3 (hessianRealFieldInclusion η))
        (hessianElectronResponse u hmass henergy r hr hpos hu ψ h3 (hessianRealFieldInclusion ζ))).re := by
  rw [hessianRealGramOperator_inner, hessianGramOperator_pairing]

lemma hessianRealGramOperator_diagonal (η : F) :
    ⟪η, hessianRealGramOperator u hmass henergy r hr hpos hu ψ h3 η⟫_ℝ =
      electronForm u
        (hessianElectronResponse u hmass henergy r hr hpos hu ψ h3 (hessianRealFieldInclusion η)) := by
  rw [hessianRealGramOperator_inner, hessianGramOperator_diagonal, Complex.ofReal_re]

lemma hessianRealGramOperator_symmetric (η ζ : F) :
    ⟪hessianRealGramOperator u hmass henergy r hr hpos hu ψ h3 η, ζ⟫_ℝ =
      ⟪η, hessianRealGramOperator u hmass henergy r hr hpos hu ψ h3 ζ⟫_ℝ := by
  calc
    _ = ⟪ζ, hessianRealGramOperator u hmass henergy r hr hpos hu ψ h3 η⟫_ℝ := real_inner_comm _ _
    _ = ⟪hessianRealFieldInclusion ζ,
        hessianGramOperator u hmass henergy r hr hpos hu ψ h3 (hessianRealFieldInclusion η)⟫_ℝ := by
      rw [hessianRealGramOperator_inner, hessian_real_inner_eq_re]
    _ = ⟪hessianGramOperator u hmass henergy r hr hpos hu ψ h3 (hessianRealFieldInclusion η),
        hessianRealFieldInclusion ζ⟫_ℝ := real_inner_comm _ _
    _ = _ := by
      rw [hessian_real_inner_eq_re, hessianRealGramOperator_inner]
      exact congrArg Complex.re
        (hessianGramOperator_hermitian u hmass henergy r hr hpos hu ψ h3
          (hessianRealFieldInclusion η) (hessianRealFieldInclusion ζ))

lemma hessianRealGramOperator_positive :
    (hessianRealGramOperator u hmass henergy r hr hpos hu ψ h3).IsPositive := by
  refine ⟨hessianRealGramOperator_symmetric u hmass henergy r hr hpos hu ψ h3, ?_⟩
  intro η
  change 0 ≤ ⟪hessianRealGramOperator u hmass henergy r hr hpos hu ψ h3 η, η⟫_ℝ
  rw [hessianRealGramOperator_symmetric, hessianRealGramOperator_diagonal]
  exact electronForm_nonneg u hmass henergy _

lemma hessianRealGramOperator_selfAdjoint :
    IsSelfAdjoint (hessianRealGramOperator u hmass henergy r hr hpos hu ψ h3) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    (hessianRealGramOperator_symmetric u hmass henergy r hr hpos hu ψ h3)

/-- The real Gram operator factors through the compact complex response. -/
theorem isCompactOperator_hessianRealGramOperator
    (h1 : Integrable ψ (volume : Measure E)) (h2 : MemLp ψ 2 (volume : Measure E)) :
    IsCompactOperator (hessianRealGramOperator u hmass henergy r hr hpos hu ψ h3) := by
  have hc : IsCompactOperator
      ((hessianGramOperator u hmass henergy r hr hpos hu ψ h3).restrictScalars ℝ) :=
    isCompactOperator_hessianGramOperator u hmass henergy r hr hpos hu ψ h3 h1 h2 rationalComplexHilbertBasis
  have hp : IsCompactOperator
      (((hessianGramOperator u hmass henergy r hr hpos hu ψ h3).restrictScalars ℝ).comp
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
def hessianRealTracePartial (N : ℕ) : ℝ :=
  ∑ j ∈ Finset.range N, ⟪rationalFieldBasis j,
    hessianRealGramOperator u hmass henergy r hr hpos hu ψ h3 (rationalFieldBasis j)⟫_ℝ

/-- Sum of the diagonal entries in the rational box basis. -/
def hessianRealTrace : ℝ :=
  ∑' j, ⟪rationalFieldBasis j,
    hessianRealGramOperator u hmass henergy r hr hpos hu ψ h3 (rationalFieldBasis j)⟫_ℝ

lemma hessianRealTracePartial_eq_response (N : ℕ) :
    hessianRealTracePartial u hmass henergy r hr hpos hu ψ h3 N =
      ∑ j ∈ Finset.range N, electronForm u
        (hessianElectronResponse u hmass henergy r hr hpos hu ψ h3
          (hessianRealFieldInclusion (rationalFieldBasis j))) := by
  simp only [hessianRealTracePartial, hessianRealGramOperator_diagonal]

/-- The finite compression P_N K P_N has exactly this diagonal sum. -/
theorem hessianRealTracePartial_eq_compression (N : ℕ) :
    hessianRealTracePartial u hmass henergy r hr hpos hu ψ h3 N =
      ∑ j ∈ Finset.range N, ⟪rationalFieldBasis j,
        rationalFieldProjection N (hessianRealGramOperator u hmass henergy r hr hpos hu ψ h3
          (rationalFieldProjection N (rationalFieldBasis j)))⟫_ℝ := by
  unfold hessianRealTracePartial
  apply Finset.sum_congr rfl
  intro j hj
  rw [rationalFieldProjection_inner N _ (Finset.mem_range.mp hj),
    rationalFieldProjection_basis, ite_eq_left (Finset.mem_range.mp hj)]

lemma hessianRealTrace_diagonal_nonneg (j : ℕ) :
    0 ≤ ⟪rationalFieldBasis j,
      hessianRealGramOperator u hmass henergy r hr hpos hu ψ h3 (rationalFieldBasis j)⟫_ℝ := by
  rw [hessianRealGramOperator_diagonal]
  exact electronForm_nonneg u hmass henergy _

/-- The prescribed trace series is summable by the proved column estimate. -/
theorem hessianRealTrace_summable
    (h1 : Integrable ψ (volume : Measure E)) (h2 : MemLp ψ 2 (volume : Measure E)) :
    Summable (fun j => ⟪rationalFieldBasis j,
      hessianRealGramOperator u hmass henergy r hr hpos hu ψ h3 (rationalFieldBasis j)⟫_ℝ) := by
  obtain ⟨c, C, hc, hC, hco⟩ :=
    exists_electronForm_h1_equivalence u hmass henergy r hr hpos hu
  have hs := hessianElectronResponse_energy_column_summable u hmass henergy r hr hpos hu
    ψ h1 h2 h3 c hc
    (fun h hh => (hco h ((mem_electronOrthogonal u h).mp hh)).1)
    (fun j => hessianRealFieldInclusion (rationalFieldBasis j))
    (orthonormal_hessianRealFieldInclusion rationalFieldBasis orthonormal_rationalFieldBasis)
  simpa only [hessianRealGramOperator_diagonal] using hs

/-- Finite compression traces converge to the sum of the diagonal entries. -/
theorem hessianRealTracePartial_tendsto
    (h1 : Integrable ψ (volume : Measure E)) (h2 : MemLp ψ 2 (volume : Measure E)) :
    Tendsto (hessianRealTracePartial u hmass henergy r hr hpos hu ψ h3)
      atTop (𝓝 (hessianRealTrace u hmass henergy r hr hpos hu ψ h3)) :=
  (hessianRealTrace_summable u hmass henergy r hr hpos hu ψ h3 h1 h2).hasSum.tendsto_sum_nat

lemma hessianRealTracePartial_le_trace
    (h1 : Integrable ψ (volume : Measure E)) (h2 : MemLp ψ 2 (volume : Measure E)) (N : ℕ) :
    hessianRealTracePartial u hmass henergy r hr hpos hu ψ h3 N ≤
      hessianRealTrace u hmass henergy r hr hpos hu ψ h3 :=
  (hessianRealTrace_summable u hmass henergy r hr hpos hu ψ h3 h1 h2).sum_le_tsum
    (Finset.range N) (fun j _ => hessianRealTrace_diagonal_nonneg u hmass henergy r hr hpos hu ψ h3 j)

/-- The trace has the concrete bound inherited from the normalized momentum kernel. -/
theorem exists_hessianRealTrace_bound
    (h1 : Integrable ψ (volume : Measure E)) (h2 : MemLp ψ 2 (volume : Measure E)) :
    ∃ c : ℝ, 0 < c ∧ hessianRealTrace u hmass henergy r hr hpos hu ψ h3 ≤
      (4 / c) * ‖hessianMomentumKernelClass (h2.toLp ψ)‖ ^ 2 := by
  obtain ⟨c, C, hc, hC, hco⟩ :=
    exists_electronForm_h1_equivalence u hmass henergy r hr hpos hu
  refine ⟨c, hc, ?_⟩
  simp only [hessianRealTrace, hessianRealGramOperator_diagonal]
  exact hessianElectronResponse_energy_column_tsum_le u hmass henergy r hr hpos hu
    ψ h1 h2 h3 c hc
    (fun h hh => (hco h ((mem_electronOrthogonal u h).mp hh)).1)
    (fun j => hessianRealFieldInclusion (rationalFieldBasis j))
    (orthonormal_hessianRealFieldInclusion rationalFieldBasis orthonormal_rationalFieldBasis)

/-- The error in the finite compression trace tends to zero. -/
theorem hessianRealTrace_tail_tendsto_zero
    (h1 : Integrable ψ (volume : Measure E)) (h2 : MemLp ψ 2 (volume : Measure E)) :
    Tendsto (fun N => hessianRealTrace u hmass henergy r hr hpos hu ψ h3 -
      hessianRealTracePartial u hmass henergy r hr hpos hu ψ h3 N) atTop (𝓝 0) := by
  have hc : Tendsto (fun _N : ℕ => hessianRealTrace u hmass henergy r hr hpos hu ψ h3)
      atTop (𝓝 (hessianRealTrace u hmass henergy r hr hpos hu ψ h3)) := tendsto_const_nhds
  simpa only [sub_self] using hc.sub
    (hessianRealTracePartial_tendsto u hmass henergy r hr hpos hu ψ h3 h1 h2)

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
      hessianPositiveTrace (hessianRealGramOperator u hmass henergy r hr hpos hu ψ h3) ≤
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
  simp only [hessianRealGramOperator_diagonal]
  exact hessianElectronResponse_real_finiteFamily_bound u hmass henergy r hr hpos hu
    ψ h1 h2 h3 c hc
    (fun h hh => (hco h ((mem_electronOrthogonal u h).mp hh)).1) f hf

/-- The positive trace of the real Gram operator is finite. -/
theorem hessianPositiveTrace_ne_top
    (h1 : Integrable ψ (volume : Measure E)) (h2 : MemLp ψ 2 (volume : Measure E)) :
    hessianPositiveTrace (hessianRealGramOperator u hmass henergy r hr hpos hu ψ h3) ≠ (⊤ : ℝ≥0∞) := by
  obtain ⟨c, hc, hb⟩ := exists_hessianPositiveTrace_bound u hmass henergy r hr hpos hu ψ h3 h1 h2
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hb

/-- The positive trace bounds each finite sum in the prescribed basis. -/
lemma hessianPositiveTrace_prescribed_partial_le (N : ℕ) :
    ENNReal.ofReal (hessianRealTracePartial u hmass henergy r hr hpos hu ψ h3 N) ≤
      hessianPositiveTrace (hessianRealGramOperator u hmass henergy r hr hpos hu ψ h3) := by
  have hb := hessianPositiveTrace_family_le
    (hessianRealGramOperator u hmass henergy r hr hpos hu ψ h3)
    (fun j : Fin N => rationalFieldBasis j)
    (orthonormal_rationalFieldBasis.comp Fin.val Fin.val_injective)
  have he : (∑ j : Fin N, ⟪rationalFieldBasis j,
      hessianRealGramOperator u hmass henergy r hr hpos hu ψ h3 (rationalFieldBasis j)⟫_ℝ) =
      hessianRealTracePartial u hmass henergy r hr hpos hu ψ h3 N :=
    by
      unfold hessianRealTracePartial
      exact Fin.sum_univ_eq_sum_range (fun j : ℕ => ⟪rationalFieldBasis j,
        hessianRealGramOperator u hmass henergy r hr hpos hu ψ h3 (rationalFieldBasis j)⟫_ℝ) N
  rwa [he] at hb

/-- Passing the proved PN limit identifies the prescribed sum as a lower
bound for the same finite-family supremum. -/
theorem hessianPositiveTrace_prescribed_sum_le
    (h1 : Integrable ψ (volume : Measure E)) (h2 : MemLp ψ 2 (volume : Measure E)) :
    ENNReal.ofReal (hessianRealTrace u hmass henergy r hr hpos hu ψ h3) ≤
      hessianPositiveTrace (hessianRealGramOperator u hmass henergy r hr hpos hu ψ h3) := by
  apply le_of_tendsto (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (hessianRealTracePartial_tendsto u hmass henergy r hr hpos hu ψ h3 h1 h2))
  exact Eventually.of_forall (fun N => hessianPositiveTrace_prescribed_partial_le u hmass henergy r hr hpos hu ψ h3 N)

/-- Eigenvalues of an orthonormal sequence are nonnegative and summable. -/
theorem hessianRealGramOperator_eigenvalues_summable
    (h1 : Integrable ψ (volume : Measure E)) (h2 : MemLp ψ 2 (volume : Measure E))
    (e : ℕ → F) (he : Orthonormal ℝ e) (lam : ℕ → ℝ)
    (hlam : ∀ j, hessianRealGramOperator u hmass henergy r hr hpos hu ψ h3 (e j) = lam j • e j) :
    (∀ j, 0 ≤ lam j) ∧ Summable lam ∧ (∑' j, lam j) ≤
      (hessianPositiveTrace (hessianRealGramOperator u hmass henergy r hr hpos hu ψ h3)).toReal := by
  have hdiag (j : ℕ) : ⟪e j,
      hessianRealGramOperator u hmass henergy r hr hpos hu ψ h3 (e j)⟫_ℝ = lam j := by
    rw [hlam j, real_inner_smul_right, real_inner_self_eq_norm_sq, he.norm_eq_one j]
    norm_num
  have hnon (j : ℕ) : 0 ≤ lam j := by
    rw [← hdiag j, hessianRealGramOperator_diagonal]
    exact electronForm_nonneg u hmass henergy _
  have htop := hessianPositiveTrace_ne_top u hmass henergy r hr hpos hu ψ h3 h1 h2
  have hb (N : ℕ) : (∑ j ∈ Finset.range N, lam j) ≤
      (hessianPositiveTrace (hessianRealGramOperator u hmass henergy r hr hpos hu ψ h3)).toReal := by
    have hp := hessianPositiveTrace_family_le
      (hessianRealGramOperator u hmass henergy r hr hpos hu ψ h3)
      (fun j : Fin N => e j) (he.comp Fin.val Fin.val_injective)
    simp_rw [hdiag] at hp
    rw [Fin.sum_univ_eq_sum_range lam N] at hp
    have hr := ENNReal.toReal_mono htop hp
    rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg (fun j _ => hnon j))] at hr
  exact ⟨hnon, summable_of_sum_range_le hnon hb, Real.tsum_le_of_sum_range_le hnon hb⟩

/-- The exact positive compact finite-trace assertion for the real
Hessian. The later internal κ-basis identity is a distinct spectral result. -/
theorem hessianTraceEstimate
    (h1 : Integrable ψ (volume : Measure E)) (h2 : MemLp ψ 2 (volume : Measure E)) :
    IsCompactOperator (hessianRealGramOperator u hmass henergy r hr hpos hu ψ h3) ∧
      (hessianRealGramOperator u hmass henergy r hr hpos hu ψ h3).IsPositive ∧
      hessianPositiveTrace (hessianRealGramOperator u hmass henergy r hr hpos hu ψ h3) ≠ (⊤ : ℝ≥0∞) :=
  ⟨isCompactOperator_hessianRealGramOperator u hmass henergy r hr hpos hu ψ h3 h1 h2,
    hessianRealGramOperator_positive u hmass henergy r hr hpos hu ψ h3,
    hessianPositiveTrace_ne_top u hmass henergy r hr hpos hu ψ h3 h1 h2⟩

end StrongCoupling.Pekar

end
