import StrongCoupling.Analysis.Sobolev.Limits
import StrongCoupling.Spatial.Analysis.RealMultiplier
import StrongCoupling.Spatial.Analysis.SmoothTestDensity
import StrongCoupling.Spatial.Fourier.ConfigurationTranslations
import StrongCoupling.Spatial.Fourier.TensorUnitaries
import StrongCoupling.Spatial.Operators.GraphIntegration

/-!
# Real Multiplier Phase
-/

section

/-! Exact simultaneous-translation/Fourier phase identity on the original Fock carrier. -/
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace ENNReal Classical
namespace Spatial.Analysis

/-- The physical phase of a finite momentum sum is the product of its phases. -/
theorem physicalPhase_sum {I : Type*} [Fintype I] (a : Spatial.EuclideanSpace3)
    (k : I → Spatial.EuclideanSpace3) : physicalPhase a (∑ i, k i) = ∏ i, physicalPhase a (k i) := by
  have h (s : Finset I) : physicalPhase a (∑ i ∈ s, k i) = ∏ i ∈ s, physicalPhase a (k i) := by
    induction s using Finset.induction with
    | empty => simp [physicalPhase]
    | @insert i s hi ih => rw [Finset.sum_insert hi, physicalPhase_add_space, Finset.prod_insert hi, ih]
  exact h Finset.univ

end Spatial.Analysis
namespace Spatial.Bosons
variable {J : Type*}

/-- Unitary modulation obtained from the original physical Fourier transform
and translation. Its literal phase action is the already proved Fourier theorem. -/
def oneBosonModulation (a : Spatial.EuclideanSpace3) : OneBoson ≃ₗᵢ[ℂ] OneBoson :=
  (((Spatial.Analysis.physicalFourierUnitary (H := ℂ)).symm).trans (oneBosonTranslation a)).trans
    (Spatial.Analysis.physicalFourierUnitary (H := ℂ))

theorem oneBosonModulation_apply (a : Spatial.EuclideanSpace3) (f : OneBoson) :
    oneBosonModulation a f = Spatial.Analysis.modulation a f := by
  change Spatial.Analysis.physicalFourierUnitary
    (Spatial.Analysis.translation a ((Spatial.Analysis.physicalFourierUnitary (H := ℂ)).symm f)) = _
  rw [Spatial.Analysis.physicalFourier_translation, LinearIsometryEquiv.apply_symm_apply]

theorem oneBosonModulation_ae (a : Spatial.EuclideanSpace3) (f : OneBoson) :
    oneBosonModulation a f =ᵐ[volume] fun k => Spatial.Analysis.physicalPhase a k • f k := by
  rw [oneBosonModulation_apply]
  exact Spatial.Analysis.modulation_ae a f

theorem oneBoson_fourier_translation (a : Spatial.EuclideanSpace3) (f : OneBoson) :
    Spatial.Analysis.physicalFourierUnitary (oneBosonTranslation a f) =
      oneBosonModulation a (Spatial.Analysis.physicalFourierUnitary f) := by
  rw [oneBosonModulation_apply]
  exact Spatial.Analysis.physicalFourier_translation a f

/-- The existing bounded multiplier on the original configuration L² class. -/
def configurationModulation (n : ℕ) (a : Spatial.EuclideanSpace3) : AmbientSector n →L[ℂ] AmbientSector n :=
  Spatial.Analysis.boundedMultiplier (fun K : Coordinates n => Spatial.Analysis.physicalPhase a (∑ i, K i))
    ((Spatial.Analysis.continuous_physicalPhase a).measurable.comp (by fun_prop))
    (Eventually.of_forall (fun K => (Spatial.Analysis.physicalPhase_norm a (∑ i, K i)).le))

theorem configurationModulation_ae (n : ℕ) (a : Spatial.EuclideanSpace3) (u : AmbientSector n) :
    configurationModulation n a u =ᵐ[sectorMeasure n]
      fun K => Spatial.Analysis.physicalPhase a (∑ i, K i) • u K :=
  (Spatial.Analysis.boundedMultiplier_ae _ _ _ u).symm

private theorem configurationModulation_rawTensor (n : ℕ) (a : Spatial.EuclideanSpace3)
    (f : Fin n → OneBoson) :
    configurationModulation n a (rawTensor n f) = rawTensor n (fun i => oneBosonModulation a (f i)) := by
  apply Lp.ext
  have hrep := rawTensorRep_change n (fun i => oneBosonModulation a (f i))
    (fun i k => Spatial.Analysis.physicalPhase a k • f i k) (fun i => oneBosonModulation_ae a (f i))
  filter_upwards [configurationModulation_ae n a (rawTensor n f), rawTensor_ae n f,
    rawTensor_ae n (fun i => oneBosonModulation a (f i)), hrep] with K hM hf hU hR
  rw [hM,hf,hU,hR]
  change Spatial.Analysis.physicalPhase a (∑ i, K i) * ∏ i, f i (K i) =
    ∏ i, Spatial.Analysis.physicalPhase a (K i) * f i (K i)
  rw [Finset.prod_mul_distrib, ← Spatial.Analysis.physicalPhase_sum]

/-- Tensor modulation is precisely multiplication by the phase of total momentum. -/
theorem configurationUnitary_modulation (b : HilbertBasis J ℂ OneBoson)
    (n : ℕ) (a : Spatial.EuclideanSpace3) (u : AmbientSector n) :
    configurationUnitary b (oneBosonModulation a) n u = configurationModulation n a u := by
  have hd : Dense (Submodule.span ℂ (Set.range (rawTensorHilbertBasis b n)) : Set (AmbientSector n)) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top]
    exact (rawTensorHilbertBasis b n).dense_span
  have heq : (configurationUnitary b (oneBosonModulation a) n).toContinuousLinearEquiv.toContinuousLinearMap =
      configurationModulation n a := by
    apply ContinuousLinearMap.ext_on hd
    rintro v ⟨s,rfl⟩
    rw [rawTensorHilbertBasis_apply]
    change configurationUnitary b (oneBosonModulation a) n (rawTensor n (fun i => b (s i))) = _
    rw [configurationUnitary_rawTensor]
    exact (configurationModulation_rawTensor n a (fun i => b (s i))).symm
  exact congrArg (fun T : AmbientSector n →L[ℂ] AmbientSector n => T u) heq

/-- Full Fock Fourier/translation covariance, lifted from the existing
one-particle theorem by the verified functor laws. -/
theorem fockPhysicalFourier_translation (b : HilbertBasis J ℂ OneBoson)
    (a : Spatial.EuclideanSpace3) (u : BosonicFockSpace) :
    fockPhysicalFourier b (fockTranslation b a u) =
      secondQuantization b (oneBosonModulation a) (fockPhysicalFourier b u) := by
  have h : (oneBosonTranslation a).trans (Spatial.Analysis.physicalFourierUnitary (H := ℂ)) =
      (Spatial.Analysis.physicalFourierUnitary (H := ℂ)).trans (oneBosonModulation a) := by
    apply LinearIsometryEquiv.ext
    intro f
    exact oneBoson_fourier_translation a f
  have hq := congrArg (secondQuantization b) h
  rw [secondQuantization_trans, secondQuantization_trans] at hq
  exact congrArg (fun T : BosonicFockSpace ≃ₗᵢ[ℂ] BosonicFockSpace => T u) hq

theorem secondQuantization_modulation_kernel_ae (b : HilbertBasis J ℂ OneBoson)
    (a : Spatial.EuclideanSpace3) (u : BosonicFockSpace) (n : ℕ) :
    (ordinarySectorKernel n (secondQuantization b (oneBosonModulation a) u n) : AmbientSector n) =ᵐ[sectorMeasure n]
      fun K => Spatial.Analysis.physicalPhase a (∑ i, K i) • (ordinarySectorKernel n (u n) : AmbientSector n) K := by
  rw [secondQuantization_configuration, configurationUnitary_modulation]
  exact configurationModulation_ae n a _

/-- The literal source formula: the Fourier transform of U_a is multiplication
by exp(-i a·K_n), with K_n the sum of the original particle momenta. -/
theorem fockPhysicalFourier_translation_kernel_ae (b : HilbertBasis J ℂ OneBoson)
    (a : Spatial.EuclideanSpace3) (u : BosonicFockSpace) (n : ℕ) :
    (ordinarySectorKernel n (fockPhysicalFourier b (fockTranslation b a u) n) : AmbientSector n) =ᵐ[sectorMeasure n]
      fun K => Spatial.Analysis.physicalPhase a (∑ i, K i) •
        (ordinarySectorKernel n (fockPhysicalFourier b u n) : AmbientSector n) K := by
  rw [fockPhysicalFourier_translation]
  exact secondQuantization_modulation_kernel_ae b a _ n

end Spatial.Bosons

end
end

section

/-! Completeness of the maximal multiplier graph.
The graph carrier is the existing Hilbert graph, with its physical inclusion
and action; the ambient-norm subtype is never given a false graph norm.
-/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The maximal measurable real multiplier has a complete Hilbert graph. -/
theorem realMultiplier_graph_complete {r : X → ℝ} (hr : Measurable r) :
    CompleteSpace (Spatial.Operators.GraphDomain
      (realMultiplier (H := ℂ) r μ) (realMultiplier_closed (H := ℂ) (μ := μ) hr)) := inferInstance

/-- Its graph norm is the sum of the two physical squared L² norms. -/
theorem realMultiplier_graph_norm_sq {r : X → ℝ} (hr : Measurable r)
    (v : Spatial.Operators.GraphDomain
      (realMultiplier (H := ℂ) r μ) (realMultiplier_closed (H := ℂ) (μ := μ) hr)) :
    ‖v‖ ^ 2 =
      ‖Spatial.Operators.graphInclusion (realMultiplier (H := ℂ) r μ) (realMultiplier_closed (H := ℂ) (μ := μ) hr) v‖ ^ 2 +
      ‖Spatial.Operators.graphAction (realMultiplier (H := ℂ) r μ) (realMultiplier_closed (H := ℂ) (μ := μ) hr) v‖ ^ 2 :=
  Spatial.Operators.graphDomain_norm_sq _ _ v

/-- In graph coordinates, the action agrees almost everywhere with the
pointwise product by the specified real multiplier. -/
theorem realMultiplier_graph_action_ae {r : X → ℝ} (hr : Measurable r)
    (v : Spatial.Operators.GraphDomain
      (realMultiplier (H := ℂ) r μ) (realMultiplier_closed (H := ℂ) (μ := μ) hr)) :
    (fun x => (r x : ℂ) *
      (Spatial.Operators.graphInclusion (realMultiplier (H := ℂ) r μ) (realMultiplier_closed (H := ℂ) (μ := μ) hr) v : Lp ℂ 2 μ) x) =ᵐ[μ]
      (Spatial.Operators.graphAction (realMultiplier (H := ℂ) r μ) (realMultiplier_closed (H := ℂ) (μ := μ) hr) v : Lp ℂ 2 μ) := by
  obtain ⟨u, hu, hv⟩ := Spatial.Operators.graphDomain_mem (realMultiplier (H := ℂ) r μ) (realMultiplier_closed (H := ℂ) (μ := μ) hr) v
  have h := realMultiplier_ae (H := ℂ) (μ := μ) r u
  change (fun x => (r x : ℂ) * ((v : WithLp 2 (Lp ℂ 2 μ × Lp ℂ 2 μ)).fst x)) =ᵐ[μ]
    ((v : WithLp 2 (Lp ℂ 2 μ × Lp ℂ 2 μ)).snd : X → ℂ)
  rw [← hu, ← hv]
  simpa only [smul_eq_mul] using h

end Spatial.Analysis

end
end

section

/-! The elementary phase group for a maximal real L² multiplier. These are
exactly the scalar estimates and domain limits used by the total-momentum graph. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace ENNReal
namespace Spatial.Analysis

def realMultiplierPhaseCoefficient (t s : ℝ) : ℂ := Complex.exp (Complex.I * ((-t*s : ℝ) : ℂ))

@[simp] theorem realMultiplierPhaseCoefficient_norm (t s : ℝ) : ‖realMultiplierPhaseCoefficient t s‖ = 1 := by
  simp [realMultiplierPhaseCoefficient, Complex.norm_exp]

@[simp] theorem realMultiplierPhaseCoefficient_zero (s : ℝ) : realMultiplierPhaseCoefficient 0 s = 1 := by
  simp [realMultiplierPhaseCoefficient]

theorem realMultiplierPhaseCoefficient_add (t v s : ℝ) :
    realMultiplierPhaseCoefficient (t+v) s = realMultiplierPhaseCoefficient t s * realMultiplierPhaseCoefficient v s := by
  unfold realMultiplierPhaseCoefficient
  rw [← Complex.exp_add]
  congr 1
  push_cast; ring

/-- The scalar difference quotient, with its harmless zero value at t=0. -/
def realPhaseDifferenceQuotient (t s : ℝ) : ℂ := (t : ℂ)⁻¹ * (realMultiplierPhaseCoefficient t s - 1)

/-- The uniform bound |(exp(-its)-1)/t| ≤ |s|, including t=0. -/
theorem realPhaseDifferenceQuotient_norm (t s : ℝ) : ‖realPhaseDifferenceQuotient t s‖ ≤ |s| := by
  by_cases ht : t = 0
  · subst t
    simp [realPhaseDifferenceQuotient]
  have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := -t*s)
  calc
    ‖realPhaseDifferenceQuotient t s‖ = |t|⁻¹ * ‖Complex.exp (Complex.I * ((-t*s : ℝ) : ℂ)) - 1‖ := by
      simp only [realPhaseDifferenceQuotient, realMultiplierPhaseCoefficient, norm_mul, norm_inv,
        Complex.norm_real, Real.norm_eq_abs]
    _ ≤ |t|⁻¹ * ‖-t*s‖ := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (abs_nonneg _))
    _ = |s| := by
      rw [Real.norm_eq_abs, abs_mul, abs_neg, ← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr ht), one_mul]

/-- The exact scalar generator is -i times the original real symbol. -/
theorem realPhaseDifferenceQuotient_tendsto (s : ℝ) :
    Tendsto (fun t : ℝ => realPhaseDifferenceQuotient t s) (𝓝[≠] 0) (𝓝 (-Complex.I * (s : ℂ))) := by
  have hr : HasDerivAt (fun t : ℝ => -t*s) (-s) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).neg.mul_const s
  have hc := hr.ofReal_comp.const_mul Complex.I
  have hf : HasDerivAt (fun t : ℝ => realMultiplierPhaseCoefficient t s) (-Complex.I * (s : ℂ)) 0 := by
    simpa [realMultiplierPhaseCoefficient, Complex.ofReal_neg, mul_neg, neg_mul] using hc.cexp
  have heq (t : ℝ) : t⁻¹ • (realMultiplierPhaseCoefficient t s - 1) = realPhaseDifferenceQuotient t s := by
    rw [RCLike.real_smul_eq_coe_mul]
    change ((t⁻¹ : ℝ) : ℂ) * (realMultiplierPhaseCoefficient t s - 1) =
      (t : ℂ)⁻¹ * (realMultiplierPhaseCoefficient t s - 1)
    rw [Complex.ofReal_inv]
  simpa only [zero_add, realMultiplierPhaseCoefficient_zero, heq] using hf.tendsto_slope_zero

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Existing bounded multiplication on actual L² classes; no new phase carrier. -/
def realMultiplierPhase {m : X → ℝ} (hm : Measurable m) (t : ℝ) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  boundedMultiplier (fun x => realMultiplierPhaseCoefficient t (m x)) (by
    unfold realMultiplierPhaseCoefficient
    fun_prop) (Eventually.of_forall (fun x => (realMultiplierPhaseCoefficient_norm t (m x)).le))

theorem realMultiplierPhase_ae {m : X → ℝ} (hm : Measurable m) (t : ℝ) (u : Lp ℂ 2 μ) :
    realMultiplierPhase hm t u =ᵐ[μ] fun x => realMultiplierPhaseCoefficient t (m x) • u x :=
  (boundedMultiplier_ae _ _ _ u).symm

@[simp] theorem realMultiplierPhase_zero {m : X → ℝ} (hm : Measurable m) (u : Lp ℂ 2 μ) :
    realMultiplierPhase hm 0 u = u := by
  apply Lp.ext
  filter_upwards [realMultiplierPhase_ae hm 0 u] with x hx
  simpa only [realMultiplierPhaseCoefficient_zero, one_smul] using hx

theorem realMultiplierPhase_add {m : X → ℝ} (hm : Measurable m) (t v : ℝ) (u : Lp ℂ 2 μ) :
    realMultiplierPhase hm t (realMultiplierPhase hm v u) = realMultiplierPhase hm (t+v) u := by
  apply Lp.ext
  filter_upwards [realMultiplierPhase_ae hm t (realMultiplierPhase hm v u),
    realMultiplierPhase_ae hm v u, realMultiplierPhase_ae hm (t+v) u] with x h₁ h₂ h₃
  rw [h₁,h₂,h₃, realMultiplierPhaseCoefficient_add, mul_smul]

/-- The original L² difference quotient, with complex scalar notation for 1/t. -/
def realMultiplierPhaseSlope {m : X → ℝ} (hm : Measurable m) (t : ℝ) (u : Lp ℂ 2 μ) : Lp ℂ 2 μ :=
  (t : ℂ)⁻¹ • (realMultiplierPhase hm t u - u)

theorem realMultiplierPhaseSlope_ae {m : X → ℝ} (hm : Measurable m) (t : ℝ) (u : Lp ℂ 2 μ) :
    realMultiplierPhaseSlope hm t u =ᵐ[μ] fun x => realPhaseDifferenceQuotient t (m x) • u x := by
  filter_upwards [Lp.coeFn_smul (t : ℂ)⁻¹ (realMultiplierPhase hm t u - u),
    Lp.coeFn_sub (realMultiplierPhase hm t u) u, realMultiplierPhase_ae hm t u] with x hs hd hp
  change ((t : ℂ)⁻¹ • (realMultiplierPhase hm t u - u) : Lp ℂ 2 μ) x = _
  simp only [Pi.smul_apply] at hs
  simp only [Pi.sub_apply] at hd
  rw [hs,hd,hp]
  change (t : ℂ)⁻¹ * (realMultiplierPhaseCoefficient t (m x) * u x - u x) =
    ((t : ℂ)⁻¹ * (realMultiplierPhaseCoefficient t (m x) - 1)) * u x
  ring

/-- Uniform graph-to-L² quotient bound with the exact original multiplier. -/
theorem realMultiplierPhaseSlope_norm {m : X → ℝ} (hm : Measurable m)
    (u : (realMultiplier (H := ℂ) m μ).domain) (t : ℝ) :
    ‖realMultiplierPhaseSlope hm t u.val‖ ≤ ‖realMultiplier (H := ℂ) m μ u‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [realMultiplierPhaseSlope_ae hm t u.val, realMultiplier_ae m u] with x hq hp
  rw [hq, ← hp]
  have h := mul_le_mul_of_nonneg_right (realPhaseDifferenceQuotient_norm t (m x)) (norm_nonneg (u.val x))
  simpa only [norm_smul, Complex.norm_real, Real.norm_eq_abs] using h

private theorem phase_l2_norm_sq_integrable (v : Lp ℂ 2 μ) : Integrable (fun x => ‖v x‖ ^ 2) μ := by
  have h := (Lp.memLp v).norm_rpow two_ne_zero ENNReal.ofNat_ne_top
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, memLp_one_iff_integrable] using h

/-- The phase difference quotient converges on exactly the original product
domain in the forward direction. No smoothness of the measurable symbol is used. -/
theorem realMultiplierPhaseSlope_tendsto {m : X → ℝ} (hm : Measurable m)
    (u : (realMultiplier (H := ℂ) m μ).domain) :
    Tendsto (fun t : ℝ => realMultiplierPhaseSlope hm t u.val) (𝓝[≠] 0)
      (𝓝 ((-Complex.I) • realMultiplier (H := ℂ) m μ u)) := by
  let P := realMultiplier (H := ℂ) m μ u
  let F : ℝ → X → ℝ := fun t x =>
    ‖(realPhaseDifferenceQuotient t (m x) + Complex.I * (m x : ℂ)) * u.val x‖ ^ 2
  have hmeas (t : ℝ) : AEStronglyMeasurable (F t) μ := by
    have hc : Continuous (fun s : ℝ => realPhaseDifferenceQuotient t s + Complex.I * (s : ℂ)) := by
      unfold realPhaseDifferenceQuotient realMultiplierPhaseCoefficient
      fun_prop
    exact (((hc.comp_stronglyMeasurable hm.stronglyMeasurable).mul
      (Lp.stronglyMeasurable u.val)).norm.pow 2).aestronglyMeasurable
  have hbound (t : ℝ) : ∀ᵐ x ∂μ, ‖F t x‖ ≤ 4 * ‖P x‖ ^ 2 := by
    filter_upwards [realMultiplier_ae m u] with x hx
    change (m x : ℂ) * u.val x = P x at hx
    have hcoef : ‖realPhaseDifferenceQuotient t (m x) + Complex.I * (m x : ℂ)‖ ≤ 2 * |m x| := by
      have h := (norm_add_le (realPhaseDifferenceQuotient t (m x)) (Complex.I * (m x : ℂ))).trans
        (add_le_add (realPhaseDifferenceQuotient_norm t (m x)) (le_refl _))
      simpa only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, two_mul] using h
    have hdif : ‖(realPhaseDifferenceQuotient t (m x) + Complex.I * (m x : ℂ)) * u.val x‖ ≤ 2 * ‖P x‖ := by
      calc
        _ = ‖realPhaseDifferenceQuotient t (m x) + Complex.I * (m x : ℂ)‖ * ‖u.val x‖ := norm_mul _ _
        _ ≤ (2 * |m x|) * ‖u.val x‖ := mul_le_mul_of_nonneg_right hcoef (norm_nonneg _)
        _ = 2 * ‖(m x : ℂ) * u.val x‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          ring
        _ = 2 * ‖P x‖ := by rw [hx]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hdif 2
    change ‖‖(realPhaseDifferenceQuotient t (m x) + Complex.I * (m x : ℂ)) * u.val x‖ ^ 2‖ ≤ 4 * ‖P x‖ ^ 2
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith
  have hpoint (x : X) : Tendsto (fun t : ℝ => F t x) (𝓝[≠] 0) (𝓝 0) := by
    have hc : Tendsto (fun t : ℝ => realPhaseDifferenceQuotient t (m x) + Complex.I * (m x : ℂ))
        (𝓝[≠] 0) (𝓝 0) := by
      simpa only [neg_mul, neg_add_cancel] using
        (realPhaseDifferenceQuotient_tendsto (m x)).add_const (Complex.I * (m x : ℂ))
    simpa only [F, zero_mul, norm_zero, zero_pow, OfNat.ofNat_ne_zero, ne_eq, not_false_eq_true] using
      ((hc.mul_const (u.val x)).norm.pow 2)
  have hi := (phase_l2_norm_sq_integrable P).const_mul 4
  have hlim := tendsto_integral_filter_of_dominated_convergence (fun x => 4 * ‖P x‖ ^ 2)
    (Eventually.of_forall hmeas) (Eventually.of_forall hbound) hi (Eventually.of_forall hpoint)
  have hnorm (t : ℝ) : ‖realMultiplierPhaseSlope hm t u.val - (-Complex.I) • P‖ ^ 2 = ∫ x, F t x ∂μ := by
    rw [l2_norm_sq (𝕜 := ℂ)]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (realMultiplierPhaseSlope hm t u.val) ((-Complex.I) • P),
      realMultiplierPhaseSlope_ae hm t u.val, Lp.coeFn_smul (-Complex.I) P,
      realMultiplier_ae m u] with x hs hq hp hP
    change (m x : ℂ) * u.val x = P x at hP
    simp only [Pi.sub_apply] at hs
    simp only [Pi.smul_apply] at hp
    rw [hs,hq,hp]
    change ‖realPhaseDifferenceQuotient t (m x) * u.val x - (-Complex.I) * P x‖ ^ 2 =
      ‖(realPhaseDifferenceQuotient t (m x) + Complex.I * (m x : ℂ)) * u.val x‖ ^ 2
    rw [← hP]
    congr 2; ring
  have hsq : Tendsto (fun t : ℝ => ‖realMultiplierPhaseSlope hm t u.val - (-Complex.I) • P‖ ^ 2)
      (𝓝[≠] 0) (𝓝 0) := by
    simpa only [hnorm, integral_zero] using hlim
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hroot := (Real.continuous_sqrt.tendsto 0).comp hsq
  simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using hroot

/-- A convergent quotient has an actual maximal-multiplier graph witness.
An AE subsequence of the strong L² limit identifies that witness pointwise. -/
theorem realMultiplierPhaseSlope_limit_eq {m : X → ℝ} (hm : Measurable m)
    (u v : Lp ℂ 2 μ)
    (hv : Tendsto (fun t : ℝ => realMultiplierPhaseSlope hm t u) (𝓝[≠] 0) (𝓝 v)) :
    ∃ hu : u ∈ (realMultiplier (H := ℂ) m μ).domain,
      v = (-Complex.I) • realMultiplier (H := ℂ) m μ ⟨u,hu⟩ := by
  let τ : ℕ → ℝ := fun n => 1 / (n+1 : ℝ)
  have hτ₀ : Tendsto τ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hτ : Tendsto τ atTop (𝓝[≠] 0) := by
    change Tendsto τ atTop (𝓝 (0 : ℝ) ⊓ principal ({0}ᶜ : Set ℝ))
    apply tendsto_inf.mpr
    refine ⟨hτ₀, tendsto_principal.mpr (Eventually.of_forall ?_)⟩
    intro n
    change τ n ≠ 0
    exact ne_of_gt (by dsimp [τ]; positivity)
  obtain ⟨σ,hσ,hlim⟩ := StrongCoupling.Analysis.Sobolev.exists_strictMono_tendsto_ae_of_tendsto_L2 (hv.comp hτ)
  have hall : ∀ᵐ x ∂μ, ∀ n : ℕ, (realMultiplierPhaseSlope hm (τ n) u) x =
      realPhaseDifferenceQuotient (τ n) (m x) • u x :=
    ae_all_iff.mpr (fun n => realMultiplierPhaseSlope_ae hm (τ n) u)
  have hvalue : ∀ᵐ x ∂μ, v x = (-Complex.I * (m x : ℂ)) • u x := by
    filter_upwards [hlim,hall] with x hx hax
    have hraw := hx.congr' (Eventually.of_forall (fun n => hax (σ n)))
    have hscalar := ((realPhaseDifferenceQuotient_tendsto (m x)).comp
      (hτ.comp hσ.tendsto_atTop)).smul_const (u x)
    exact tendsto_nhds_unique hraw hscalar
  have hprod : (fun x => (m x : ℂ) • u x) =ᵐ[μ] (Complex.I • v : Lp ℂ 2 μ) := by
    filter_upwards [hvalue,Lp.coeFn_smul Complex.I v] with x hx hIx
    simp only [Pi.smul_apply] at hIx
    rw [hIx,hx,smul_smul]
    simp [← mul_assoc]
  have hu : u ∈ (realMultiplier (H := ℂ) m μ).domain :=
    (realMultiplier_domain m u).mpr ((Lp.memLp (Complex.I • v)).ae_eq hprod.symm)
  refine ⟨hu,?_⟩
  exact tendsto_nhds_unique hv (realMultiplierPhaseSlope_tendsto hm ⟨u,hu⟩)

/-- Exact phase-generator characterization of the original maximal real
multiplier domain, with convergence in the ambient L² norm. -/
theorem realMultiplierPhaseSlope_converges_iff {m : X → ℝ} (hm : Measurable m) (u : Lp ℂ 2 μ) :
    (∃ v : Lp ℂ 2 μ, Tendsto (fun t : ℝ => realMultiplierPhaseSlope hm t u) (𝓝[≠] 0) (𝓝 v)) ↔
      u ∈ (realMultiplier (H := ℂ) m μ).domain := by
  constructor
  · rintro ⟨v,hv⟩
    obtain ⟨hu,_⟩ := realMultiplierPhaseSlope_limit_eq hm u v hv
    exact hu
  · intro hu
    exact ⟨(-Complex.I) • realMultiplier (H := ℂ) m μ ⟨u,hu⟩,
      realMultiplierPhaseSlope_tendsto hm ⟨u,hu⟩⟩

end Spatial.Analysis

end
end
