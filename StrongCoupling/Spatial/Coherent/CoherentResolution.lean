import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import StrongCoupling.Spatial.Coherent.GaussianOccupationOrthogonality

/-!
# Coherent Resolution
-/

section

/-! Finite residual-Hilbert coherent expansions, with exact weighted moments. -/
noncomputable section
open MeasureTheory
open scoped BigOperators ComplexConjugate InnerProductSpace
namespace Spatial.Analysis

theorem continuous_finiteGaussianOccupationAmplitude {d : ℕ} (h : Fin d → ℕ) :
    Continuous (finiteGaussianOccupationAmplitude h) := by
  unfold finiteGaussianOccupationAmplitude gaussianOccupationAmplitude
  fun_prop

def coherentRadialPair {d : ℕ} (m : ℕ) (r s : Fin d → ℕ) (w : Fin d → ℂ) : ℂ :=
  (Complex.ofReal (∑ j, ‖w j‖^2))^m *
    (starRingEnd ℂ (finiteGaussianOccupationAmplitude r w) * finiteGaussianOccupationAmplitude s w)

theorem coherentRadialPair_integrable (m : ℕ) {d : ℕ} (r s : Fin d → ℕ) :
    Integrable (coherentRadialPair m r s) := by
  have hc : Continuous (coherentRadialPair m r s) := by
    unfold coherentRadialPair
    exact (Complex.continuous_ofReal.comp (by fun_prop)).pow m |>.mul
      ((Complex.continuous_conj.comp (continuous_finiteGaussianOccupationAmplitude r)).mul
        (continuous_finiteGaussianOccupationAmplitude s))
  apply ((finiteGaussianOccupationAmplitude_radial_norm_sq_integrable m r).add
    (finiteGaussianOccupationAmplitude_radial_norm_sq_integrable m s)).mono' hc.aestronglyMeasurable
  filter_upwards [] with w
  have hS : 0 ≤ ∑ j : Fin d, ‖w j‖^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hab : ‖finiteGaussianOccupationAmplitude r w‖ * ‖finiteGaussianOccupationAmplitude s w‖ ≤
      ‖finiteGaussianOccupationAmplitude r w‖^2 + ‖finiteGaussianOccupationAmplitude s w‖^2 := by
    nlinarith [sq_nonneg (‖finiteGaussianOccupationAmplitude r w‖ -
      ‖finiteGaussianOccupationAmplitude s w‖)]
  have hn : ‖coherentRadialPair m r s w‖ =
      (∑ j, ‖w j‖^2)^m *
        (‖finiteGaussianOccupationAmplitude r w‖ * ‖finiteGaussianOccupationAmplitude s w‖) := by
    simp only [coherentRadialPair,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg hS,RCLike.norm_conj]
  simp only [Pi.add_apply]
  rw [hn,← mul_add]
  exact mul_le_mul_of_nonneg_left hab (pow_nonneg hS m)

theorem integral_coherentRadialPair (m : ℕ) {d : ℕ} (r s : Fin d → ℕ) :
    (∫ w : Fin d → ℂ, coherentRadialPair m r s w) =
      if r=s then Complex.ofReal (Real.pi^d *
        ∏ l ∈ Finset.range m, (gaussianOccupationMass r+l)) else 0 := by
  classical
  by_cases hrs : r=s
  · subst s
    rw [ite_eq_left rfl]
    have he : coherentRadialPair m r r = fun w : Fin d → ℂ =>
        Complex.ofReal ((∑ j, ‖w j‖^2)^m * ‖finiteGaussianOccupationAmplitude r w‖^2) := by
      funext w
      unfold coherentRadialPair
      rw [mul_comm (starRingEnd ℂ _),Complex.mul_conj']
      simp only [Complex.ofReal_mul,Complex.ofReal_pow]
    rw [he]
    calc
      _ = Complex.ofReal (∫ w : Fin d → ℂ,
          (∑ j, ‖w j‖^2)^m * ‖finiteGaussianOccupationAmplitude r w‖^2) := integral_ofReal
      _ = _ := congrArg Complex.ofReal (integral_finiteGaussianOccupationAmplitude_radial_norm_sq m r)
  · rw [ite_eq_right hrs]
    simpa only [coherentRadialPair,Complex.ofReal_sum,Complex.ofReal_pow] using
      integral_finiteGaussianOccupationAmplitude_pair_of_ne m r s hrs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def finiteCoherentExpansion {d : ℕ} (F : Finset (Fin d → ℕ))
    (v : (Fin d → ℕ) → E) (w : Fin d → ℂ) : E :=
  ∑ h ∈ F, finiteGaussianOccupationAmplitude h w • v h

private theorem finiteCoherentExpansion_inner {d : ℕ} (m : ℕ)
    (F : Finset (Fin d → ℕ)) (v : (Fin d → ℕ) → E) (w : Fin d → ℂ) :
    (Complex.ofReal (∑ j, ‖w j‖^2))^m *
      ⟪finiteCoherentExpansion F v w,finiteCoherentExpansion F v w⟫_ℂ =
      ∑ r ∈ F, ∑ s ∈ F, coherentRadialPair m r s w * ⟪v r,v s⟫_ℂ := by
  unfold finiteCoherentExpansion coherentRadialPair
  simp_rw [sum_inner,inner_sum,inner_smul_left,inner_smul_right,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro s _
  ring

/-- Exact radial identity for a finite expansion with arbitrary residual
Hilbert vectors; no orthogonality of those residual vectors is assumed. -/
theorem finiteCoherentExpansion_radial_moments {d : ℕ} (m : ℕ)
    (F : Finset (Fin d → ℕ)) (v : (Fin d → ℕ) → E) :
    Integrable (fun w : Fin d → ℂ => (∑ j, ‖w j‖^2)^m *
      ‖finiteCoherentExpansion F v w‖^2) ∧
    (∫ w : Fin d → ℂ, (∑ j, ‖w j‖^2)^m *
      ‖finiteCoherentExpansion F v w‖^2) =
      Real.pi^d * ∑ h ∈ F, (∏ l ∈ Finset.range m,
        (gaussianOccupationMass h+l)) * ‖v h‖^2 := by
  classical
  let g : (Fin d → ℂ) → ℂ := fun w => ∑ r ∈ F, ∑ s ∈ F,
    coherentRadialPair m r s w * ⟪v r,v s⟫_ℂ
  have hi : Integrable g := integrable_finsetSum _ (fun r _ =>
    integrable_finsetSum _ (fun s _ => (coherentRadialPair_integrable m r s).mul_const _))
  have he : (fun w : Fin d → ℂ => (∑ j, ‖w j‖^2)^m *
      ‖finiteCoherentExpansion F v w‖^2) = fun w => (g w).re := by
    funext w
    dsimp [g]
    rw [← finiteCoherentExpansion_inner,← Complex.ofReal_pow]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    rw [norm_sq_eq_re_inner (𝕜 := ℂ),RCLike.re_eq_complex_re]
  rw [he]
  refine ⟨hi.re, ?_⟩
  rw [show (∫ w : Fin d → ℂ, (g w).re) = (∫ w : Fin d → ℂ, g w).re from
    integral_re (𝕜 := ℂ) hi]
  have hg : (∫ w : Fin d → ℂ, g w) =
      ∑ r ∈ F, Complex.ofReal (Real.pi^d *
        ∏ l ∈ Finset.range m, (gaussianOccupationMass r+l)) * ⟪v r,v r⟫_ℂ := by
    dsimp [g]
    rw [integral_finsetSum _ (fun r _ =>
      integrable_finsetSum _ (fun s _ => (coherentRadialPair_integrable m r s).mul_const _))]
    apply Finset.sum_congr rfl
    intro r hr
    rw [integral_finsetSum _ (fun s _ => (coherentRadialPair_integrable m r s).mul_const _)]
    simp_rw [integral_mul_const,integral_coherentRadialPair]
    simp [hr]
  rw [hg]
  simp only [Complex.re_sum,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [norm_sq_eq_re_inner (𝕜 := ℂ),RCLike.re_eq_complex_re]
  ring

end Spatial.Analysis

end
end

section

/-! The actual coherent coefficient sequence is a unit vector in occupation
coordinates. This supplies bounded evaluation on the existing Hilbert sum. -/
noncomputable section
open MeasureTheory
open scoped BigOperators Topology ENNReal
namespace Spatial.Analysis

theorem gaussianOccupationWeight_hasSum (z : ℂ) :
    HasSum (fun n : ℕ => gaussianOccupationWeight n z) 1 := by
  have h := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (‖z‖^2)
  have he : HasSum (fun n : ℕ => ‖z‖^(2*n)/(n.factorial:ℝ)) (Real.exp (‖z‖^2)) := by
    convert h using 1
    · funext n
      simp only [smul_eq_mul,div_eq_mul_inv,← pow_mul]
      ring
    · exact congrFun Real.exp_eq_exp_ℝ _
  have hm := he.mul_left (Real.exp (-‖z‖^2))
  convert hm using 1
  · funext n
    unfold gaussianOccupationWeight
    ring
  · rw [← Real.exp_add,neg_add_cancel,Real.exp_zero]

private theorem occupation_product_hasSum_one {d : ℕ} (a : Fin d → ℕ → ℝ)
    (ha : ∀ j, HasSum (a j) 1) (hna : ∀ j n, 0 ≤ a j n) :
    HasSum (fun h : Fin d → ℕ => ∏ j, a j (h j)) 1 := by
  classical
  induction d with
  | zero => simpa using (hasSum_fintype (fun _ : Fin 0 → ℕ => (1:ℝ)))
  | succ d ih =>
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d+1) => ℕ) 0).toEquiv
    have hf : HasSum (a 0) 1 := ha 0
    have hg : HasSum (fun h : Fin d → ℕ => ∏ j, a j.succ (h j)) 1 :=
      ih (fun j => a j.succ) (fun j => ha j.succ) (fun j => hna j.succ)
    have hp0 : Summable (fun p : ℕ × (Fin d → ℕ) =>
        a 0 p.1 * ∏ j, a j.succ (p.2 j)) := by
      apply Summable.mul_of_nonneg hf.summable hg.summable
      · exact hna 0
      · intro h
        exact Finset.prod_nonneg (fun j _ => hna j.succ (h j))
    have hp : HasSum (fun p : ℕ × (Fin d → ℕ) =>
        a 0 p.1 * ∏ j, a j.succ (p.2 j)) 1 := by
      simpa only [one_mul] using HasSum.mul hf hg hp0
    apply e.symm.hasSum_iff.mp
    convert hp using 1
    funext p
    simp only [Function.comp_def,Fin.prod_univ_succ]
    simp [e,MeasurableEquiv.piFinSuccAbove,Fin.insertNthEquiv]

theorem finiteGaussianOccupationWeight_hasSum {d : ℕ} (w : Fin d → ℂ) :
    HasSum (fun h : Fin d → ℕ => finiteGaussianOccupationWeight h w) 1 := by
  apply occupation_product_hasSum_one (fun j n => gaussianOccupationWeight n (w j))
  · intro j
    exact gaussianOccupationWeight_hasSum (w j)
  · intro j n
    unfold gaussianOccupationWeight
    positivity

/-- The normalized coefficients in the original finite-mode occupation index. -/
def coherentOccupationCoefficients {d : ℕ} (w : Fin d → ℂ) :
    lp (fun _ : Fin d → ℕ => ℂ) 2 := by
  refine ⟨fun h => finiteGaussianOccupationAmplitude h w, ?_⟩
  apply (memℓp_gen_iff (by norm_num : 0 < (2:ℝ≥0∞).toReal)).mpr
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two,
    finiteGaussianOccupationAmplitude_norm_sq] using
      (finiteGaussianOccupationWeight_hasSum w).summable

@[simp] theorem coherentOccupationCoefficients_apply {d : ℕ} (w : Fin d → ℂ)
    (h : Fin d → ℕ) :
    coherentOccupationCoefficients w h = finiteGaussianOccupationAmplitude h w := rfl

theorem coherentOccupationCoefficients_norm {d : ℕ} (w : Fin d → ℂ) :
    ‖coherentOccupationCoefficients w‖ = 1 := by
  have hs : HasSum (fun h => ‖coherentOccupationCoefficients w h‖^2)
      (‖coherentOccupationCoefficients w‖^2) := by
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using
      lp.hasSum_norm (by norm_num : 0 < (2:ℝ≥0∞).toReal) (coherentOccupationCoefficients w)
  simp only [coherentOccupationCoefficients_apply,finiteGaussianOccupationAmplitude_norm_sq] at hs
  have he := hs.unique (finiteGaussianOccupationWeight_hasSum w)
  nlinarith [norm_nonneg (coherentOccupationCoefficients w)]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

omit [InnerProductSpace ℂ E] [CompleteSpace E] in
private theorem coherent_norm_products {d : ℕ} (w : Fin d → ℂ)
    (u : lp (fun _ : Fin d → ℕ => E) 2) :
    Summable (fun h => ‖finiteGaussianOccupationAmplitude h w‖ * ‖u h‖) ∧
      (∑' h, ‖finiteGaussianOccupationAmplitude h w‖ * ‖u h‖) ≤ ‖u‖ := by
  have hh : (2:ℝ≥0∞).toReal.HolderConjugate (2:ℝ≥0∞).toReal := by
    rw [Real.holderConjugate_iff]
    norm_num
  have ht := lp.tsum_mul_le_mul_norm hh (lp.toNorm (coherentOccupationCoefficients w)) (lp.toNorm u)
  simp only [lp.norm_toNorm,coherentOccupationCoefficients_norm,one_mul] at ht
  change (Summable (fun h => ‖‖coherentOccupationCoefficients w h‖‖ * ‖‖u h‖‖)) ∧
    (∑' h, ‖‖coherentOccupationCoefficients w h‖‖ * ‖‖u h‖‖) ≤ ‖u‖ at ht
  simpa only [Real.norm_eq_abs,abs_norm,coherentOccupationCoefficients_apply] using ht

theorem coherentOccupationEvaluation_summable {d : ℕ} (w : Fin d → ℂ)
    (u : lp (fun _ : Fin d → ℕ => E) 2) :
    Summable (fun h => finiteGaussianOccupationAmplitude h w • u h) := by
  apply Summable.of_norm
  simpa only [norm_smul] using (coherent_norm_products w u).1

/-- Coherent evaluation on the full residual Hilbert sum, not just finite supports. -/
def coherentOccupationEvaluation {d : ℕ} (w : Fin d → ℂ)
    (u : lp (fun _ : Fin d → ℕ => E) 2) : E :=
  ∑' h, finiteGaussianOccupationAmplitude h w • u h

theorem coherentOccupationEvaluation_norm_le {d : ℕ} (w : Fin d → ℂ)
    (u : lp (fun _ : Fin d → ℕ => E) 2) :
    ‖coherentOccupationEvaluation w u‖ ≤ ‖u‖ := by
  unfold coherentOccupationEvaluation
  calc
    _ ≤ ∑' h, ‖finiteGaussianOccupationAmplitude h w • u h‖ :=
      norm_tsum_le_tsum_norm (by simpa only [norm_smul] using (coherent_norm_products w u).1)
    _ = ∑' h, ‖finiteGaussianOccupationAmplitude h w‖ * ‖u h‖ := by
      simp only [norm_smul]
    _ ≤ _ := (coherent_norm_products w u).2

theorem finiteCoherentExpansion_norm_le {d : ℕ} (F : Finset (Fin d → ℕ))
    (w : Fin d → ℂ) (u : lp (fun _ : Fin d → ℕ => E) 2) :
    ‖finiteCoherentExpansion F (fun h => u h) w‖ ≤ ‖u‖ := by
  unfold finiteCoherentExpansion
  calc
    _ ≤ ∑ h ∈ F, ‖finiteGaussianOccupationAmplitude h w • u h‖ := norm_sum_le _ _
    _ = ∑ h ∈ F, ‖finiteGaussianOccupationAmplitude h w‖ * ‖u h‖ := by simp only [norm_smul]
    _ ≤ ∑' h, ‖finiteGaussianOccupationAmplitude h w‖ * ‖u h‖ :=
      (coherent_norm_products w u).1.sum_le_tsum F (fun h _ =>
        mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ ≤ _ := (coherent_norm_products w u).2

theorem finiteCoherentExpansion_tendsto {d : ℕ} (w : Fin d → ℂ)
    (u : lp (fun _ : Fin d → ℕ => E) 2) :
    Filter.Tendsto (fun F : Finset (Fin d → ℕ) => finiteCoherentExpansion F (fun h => u h) w)
      Filter.atTop (𝓝 (coherentOccupationEvaluation w u)) :=
  (coherentOccupationEvaluation_summable w u).hasSum

end Spatial.Analysis

end
end

section

/-! L² realization of the coherent resolution on the full residual Hilbert sum. -/
noncomputable section
open MeasureTheory
open scoped BigOperators ComplexConjugate InnerProductSpace ENNReal Topology
namespace Spatial.Analysis

private def coherentResolutionScale (d : ℕ) : ℝ := (Real.sqrt (Real.pi^d))⁻¹

private theorem coherentResolutionScale_nonneg (d : ℕ) : 0 ≤ coherentResolutionScale d := by
  unfold coherentResolutionScale
  positivity

private theorem coherentResolutionScale_sq (d : ℕ) :
    coherentResolutionScale d ^ 2 * Real.pi^d = 1 := by
  unfold coherentResolutionScale
  rw [inv_pow,Real.sq_sqrt (by positivity)]
  exact inv_mul_cancel₀ (pow_ne_zero d Real.pi_ne_zero)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private def coherentSliceFunction {d : ℕ} (h : Fin d → ℕ) (v : E) (w : Fin d → ℂ) : E :=
  (coherentResolutionScale d:ℂ) • (finiteGaussianOccupationAmplitude h w • v)

omit [CompleteSpace E] in
private theorem coherentSliceFunction_memLp {d : ℕ} (h : Fin d → ℕ) (v : E) :
    MemLp (coherentSliceFunction h v) 2 volume := by
  have hc : Continuous (coherentSliceFunction h v) := by
    unfold coherentSliceFunction
    exact continuous_const.smul ((continuous_finiteGaussianOccupationAmplitude h).smul continuous_const)
  apply (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
  have he : (fun w : Fin d → ℂ => ‖coherentSliceFunction h v w‖^2) =
      fun w => coherentResolutionScale d ^ 2 *
        ‖finiteGaussianOccupationAmplitude h w‖^2 * ‖v‖^2 := by
    funext w
    simp only [coherentSliceFunction,norm_smul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (coherentResolutionScale_nonneg d),mul_pow]
    ring
  rw [he]
  have hi : Integrable (fun w : Fin d → ℂ => ‖finiteGaussianOccupationAmplitude h w‖^2) := by
    simpa using finiteGaussianOccupationAmplitude_radial_norm_sq_integrable 0 h
  exact (hi.const_mul _).mul_const _

private def coherentSliceLp {d : ℕ} (h : Fin d → ℕ) (v : E) :
    Lp E 2 (volume : Measure (Fin d → ℂ)) :=
  (coherentSliceFunction_memLp h v).toLp (coherentSliceFunction h v)

private theorem coherentSliceLp_inner {d : ℕ} (r s : Fin d → ℕ) (v t : E) :
    ⟪coherentSliceLp r v,coherentSliceLp s t⟫_ℂ = if r=s then ⟪v,t⟫_ℂ else 0 := by
  classical
  rw [L2.inner_def]
  have he : (fun w : Fin d → ℂ => ⟪coherentSliceFunction r v w,coherentSliceFunction s t w⟫_ℂ) =
      fun w => ((coherentResolutionScale d:ℂ)^2 * coherentRadialPair 0 r s w) * ⟪v,t⟫_ℂ := by
    funext w
    unfold coherentSliceFunction coherentRadialPair
    simp only [inner_smul_left,inner_smul_right,Complex.conj_ofReal,pow_zero,one_mul]
    ring
  calc
    _ = ∫ w : Fin d → ℂ, ⟪coherentSliceFunction r v w,coherentSliceFunction s t w⟫_ℂ := by
      apply integral_congr_ae
      filter_upwards [(coherentSliceFunction_memLp r v).coeFn_toLp,
        (coherentSliceFunction_memLp s t).coeFn_toLp] with w hr hs
      rw [show coherentSliceLp r v w = coherentSliceFunction r v w from hr,
        show coherentSliceLp s t w = coherentSliceFunction s t w from hs]
    _ = _ := by
      rw [he,integral_mul_const,integral_const_mul,integral_coherentRadialPair]
      by_cases hrs : r=s
      · rw [ite_eq_left hrs,ite_eq_left hrs]
        simp only [Finset.range_zero,Finset.prod_empty,mul_one]
        have hscale : (coherentResolutionScale d:ℂ)^2 * Complex.ofReal (Real.pi^d) = 1 := by
          exact_mod_cast coherentResolutionScale_sq d
        rw [hscale,one_mul]
      · rw [ite_eq_right hrs,ite_eq_right hrs,mul_zero,zero_mul]

private def coherentSliceIsometry {d : ℕ} (h : Fin d → ℕ) :
    E →ₗᵢ[ℂ] Lp E 2 (volume : Measure (Fin d → ℂ)) where
  toFun := coherentSliceLp h
  map_add' v t := by
    apply Lp.ext
    filter_upwards [(coherentSliceFunction_memLp h (v+t)).coeFn_toLp,
      (coherentSliceFunction_memLp h v).coeFn_toLp,
      (coherentSliceFunction_memLp h t).coeFn_toLp,
      Lp.coeFn_add (coherentSliceLp h v) (coherentSliceLp h t)] with w hvt hv ht hadd
    change coherentSliceLp h (v+t) w = (coherentSliceLp h v+coherentSliceLp h t) w
    rw [hadd,Pi.add_apply,show coherentSliceLp h (v+t) w = coherentSliceFunction h (v+t) w from hvt,
      show coherentSliceLp h v w = coherentSliceFunction h v w from hv,
      show coherentSliceLp h t w = coherentSliceFunction h t w from ht]
    simp only [coherentSliceFunction,smul_add]
  map_smul' c v := by
    apply Lp.ext
    filter_upwards [(coherentSliceFunction_memLp h (c • v)).coeFn_toLp,
      (coherentSliceFunction_memLp h v).coeFn_toLp,
      Lp.coeFn_smul c (coherentSliceLp h v)] with w hcv hv hsmul
    change coherentSliceLp h (c • v) w = (c • coherentSliceLp h v) w
    rw [hsmul,Pi.smul_apply,show coherentSliceLp h (c • v) w = coherentSliceFunction h (c • v) w from hcv,
      show coherentSliceLp h v w = coherentSliceFunction h v w from hv]
    simp only [coherentSliceFunction,smul_smul]
    congr 1
    ring
  norm_map' v := by
    have hi := coherentSliceLp_inner h h v v
    rw [ite_eq_left rfl] at hi
    have hn : ‖coherentSliceLp h v‖^2 = ‖v‖^2 := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ),hi,← norm_sq_eq_re_inner (𝕜 := ℂ)]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hn

private theorem coherentSliceIsometry_orthogonal {d : ℕ} :
    OrthogonalFamily ℂ (fun _ : Fin d → ℕ => E) (coherentSliceIsometry (E := E)) := by
  intro r s hrs v t
  exact (coherentSliceLp_inner r s v t).trans (ite_eq_right hrs)

/-- The coherent transform is an isometry into the existing Bochner L² space.
Its values are identified with pointwise coherent evaluation below. -/
def coherentResolutionIsometry {d : ℕ} :
    lp (fun _ : Fin d → ℕ => E) 2 →ₗᵢ[ℂ] Lp E 2 (volume : Measure (Fin d → ℂ)) :=
  coherentSliceIsometry_orthogonal.linearIsometry

private theorem coherentResolutionIsometry_hasSum {d : ℕ}
    (u : lp (fun _ : Fin d → ℕ => E) 2) :
    HasSum (fun h => coherentSliceLp h (u h)) (coherentResolutionIsometry u) :=
  coherentSliceIsometry_orthogonal.hasSum_linearIsometry u

private theorem coherentSliceLp_finset_ae {d : ℕ} (F : Finset (Fin d → ℕ))
    (u : lp (fun _ : Fin d → ℕ => E) 2) :
    (fun w : Fin d → ℂ => (∑ h ∈ F, coherentSliceLp h (u h)) w) =ᵐ[volume]
      fun w => (coherentResolutionScale d:ℂ) • finiteCoherentExpansion F (fun h => u h) w := by
  have hall : ∀ᵐ w ∂volume, ∀ h : Fin d → ℕ,
      coherentSliceLp h (u h) w = coherentSliceFunction h (u h) w :=
    ae_all_iff.mpr (fun h => (coherentSliceFunction_memLp h (u h)).coeFn_toLp)
  filter_upwards [Lp.coeFn_finsetSum F (fun h => coherentSliceLp h (u h)),hall] with w hsum hw
  rw [hsum]
  simp only [Finset.sum_apply]
  simp_rw [hw]
  simp only [coherentSliceFunction,finiteCoherentExpansion,Finset.smul_sum]

/-- The abstract L² sum agrees almost everywhere with the actual full coherent
series; no pointwise evaluation of an L² equivalence class is assumed. -/
theorem coherentResolutionIsometry_ae {d : ℕ}
    (u : lp (fun _ : Fin d → ℕ => E) 2) :
    (coherentResolutionIsometry u : (Fin d → ℂ) → E) =ᵐ[volume]
      fun w => (coherentResolutionScale d:ℂ) • coherentOccupationEvaluation w u := by
  have hlp := (coherentResolutionIsometry_hasSum u)
  have hm := tendstoInMeasure_of_tendsto_Lp hlp
  obtain ⟨ns,hns,hns_ae⟩ := hm.exists_seq_tendsto_ae'
  have hall : ∀ᵐ w ∂volume, ∀ n : ℕ,
      (∑ h ∈ ns n, coherentSliceLp h (u h)) w =
        (coherentResolutionScale d:ℂ) • finiteCoherentExpansion (ns n) (fun h => u h) w :=
    ae_all_iff.mpr (fun n => coherentSliceLp_finset_ae (ns n) u)
  filter_upwards [hns_ae,hall] with w hw he
  have hp := ((finiteCoherentExpansion_tendsto w u).const_smul
    (coherentResolutionScale d:ℂ)).comp hns
  have hp' : Filter.Tendsto (fun n => (∑ h ∈ ns n, coherentSliceLp h (u h)) w)
      Filter.atTop (𝓝 ((coherentResolutionScale d:ℂ) • coherentOccupationEvaluation w u)) :=
    hp.congr' (Filter.Eventually.of_forall (fun n => (he n).symm))
  exact tendsto_nhds_unique hw hp'

private theorem coherentResolutionScale_ne_zero (d : ℕ) : coherentResolutionScale d ≠ 0 := by
  unfold coherentResolutionScale
  exact inv_ne_zero (Real.sqrt_ne_zero'.mpr (by positivity))

/-- Coherent evaluation is square-integrable on the entire residual Hilbert sum. -/
theorem coherentOccupationEvaluation_memLp {d : ℕ}
    (u : lp (fun _ : Fin d → ℕ => E) 2) :
    MemLp (fun w : Fin d → ℂ => coherentOccupationEvaluation w u) 2 volume := by
  have hm := MemLp.ae_eq (coherentResolutionIsometry_ae u) (Lp.memLp (coherentResolutionIsometry u))
  have hz : (coherentResolutionScale d:ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (coherentResolutionScale_ne_zero d)
  have hi := hm.const_smul (coherentResolutionScale d:ℂ)⁻¹
  convert hi using 1
  funext w
  simp only [Pi.smul_apply,smul_smul,inv_mul_cancel₀ hz,one_smul]

private theorem coherentResolutionIsometry_integral_norm_sq {d : ℕ}
    (u : lp (fun _ : Fin d → ℕ => E) 2) :
    (∫ w : Fin d → ℂ, ‖coherentResolutionIsometry u w‖^2) = ‖u‖^2 := by
  calc
    _ = ∫ w : Fin d → ℂ,
        (⟪coherentResolutionIsometry u w,coherentResolutionIsometry u w⟫_ℂ).re := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun w => by
        change ‖coherentResolutionIsometry u w‖^2 =
          (⟪coherentResolutionIsometry u w,coherentResolutionIsometry u w⟫_ℂ).re
        rw [norm_sq_eq_re_inner (𝕜 := ℂ),RCLike.re_eq_complex_re])
    _ = (∫ w : Fin d → ℂ,
        ⟪coherentResolutionIsometry u w,coherentResolutionIsometry u w⟫_ℂ).re :=
      integral_re (𝕜 := ℂ) (L2.integrable_inner _ _)
    _ = (⟪coherentResolutionIsometry u,coherentResolutionIsometry u⟫_ℂ).re :=
      congrArg Complex.re (L2.inner_def _ _).symm
    _ = ‖coherentResolutionIsometry u‖^2 := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ),RCLike.re_eq_complex_re]
    _ = _ := by rw [LinearIsometry.norm_map]

/-- Resolution of the identity for every residual-valued Hilbert vector,
with complex product volume and the exact pi normalization. -/
theorem coherentOccupationEvaluation_resolution {d : ℕ}
    (u : lp (fun _ : Fin d → ℕ => E) 2) :
    (Real.pi^d)⁻¹ * (∫ w : Fin d → ℂ, ‖coherentOccupationEvaluation w u‖^2) = ‖u‖^2 := by
  have he : (∫ w : Fin d → ℂ, ‖coherentResolutionIsometry u w‖^2) =
      ∫ w : Fin d → ℂ, coherentResolutionScale d ^ 2 * ‖coherentOccupationEvaluation w u‖^2 := by
    apply integral_congr_ae
    filter_upwards [coherentResolutionIsometry_ae u] with w hw
    rw [hw,norm_smul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (coherentResolutionScale_nonneg d),mul_pow]
  rw [coherentResolutionIsometry_integral_norm_sq,integral_const_mul] at he
  have hs : coherentResolutionScale d ^ 2 = (Real.pi^d)⁻¹ := by
    unfold coherentResolutionScale
    rw [inv_pow,Real.sq_sqrt (by positivity)]
  rw [hs] at he
  exact he.symm

private theorem complexProduct_resolution_dilation {d : ℕ} (α : ℝ) (hα : 0 < α)
    (f : (Fin d → ℂ) → ℝ) (M : ℝ) (hi : Integrable f volume)
    (hres : (Real.pi^d)⁻¹ * (∫ z, f z ∂volume) = M) :
    Integrable (fun z : Fin d → ℂ => f (α • z)) volume ∧
      (α^2/Real.pi)^d * (∫ z : Fin d → ℂ, f (α • z) ∂volume) = M := by
  refine ⟨(integrable_comp_smul_iff volume f hα.ne').mpr hi, ?_⟩
  have hd : Module.finrank ℝ (Fin d → ℂ) = 2*d := by
    simp [Module.finrank_pi_fintype,Complex.finrank_real_complex,Nat.mul_comm]
  have hdil := Measure.integral_comp_smul_of_nonneg
    (volume : Measure (Fin d → ℂ)) f α (hR := hα.le)
  rw [hd,smul_eq_mul] at hdil
  rw [hdil]
  have hπ : Real.pi^d ≠ 0 := pow_ne_zero d Real.pi_ne_zero
  have hu : (∫ z : Fin d → ℂ, f z ∂volume) = Real.pi^d * M :=
    (inv_mul_eq_iff_eq_mul₀ hπ).mp hres
  rw [hu,div_pow,pow_mul]
  have ha : (α^2)^d ≠ 0 := pow_ne_zero d (pow_ne_zero 2 hα.ne')
  field_simp

/-- The alpha-normalized resolution, including dimension zero.
The finite complex product volume has real dimension exactly 2d. -/
theorem coherentOccupationEvaluation_resolution_scaled {d : ℕ} (α : ℝ) (hα : 0 < α)
    (u : lp (fun _ : Fin d → ℕ => E) 2) :
    Integrable (fun z : Fin d → ℂ => ‖coherentOccupationEvaluation (α • z) u‖^2) ∧
      (α^2/Real.pi)^d * (∫ z : Fin d → ℂ, ‖coherentOccupationEvaluation (α • z) u‖^2) = ‖u‖^2 := by
  apply complexProduct_resolution_dilation α hα
    (fun z : Fin d → ℂ => ‖coherentOccupationEvaluation z u‖^2) (‖u‖^2)
  · exact (coherentOccupationEvaluation_memLp u).integrable_norm_pow (by norm_num)
  · exact coherentOccupationEvaluation_resolution u

end Spatial.Analysis

end
end
