module

public import MathPhys.Analysis.Measure.L2
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Bounded operators from square-integrable kernels

On an s-finite measure space, integrate each row of an L² kernel against
an L² input. Applying Fubini to the squared norm of the kernel gives
absolute convergence for almost every row. The result descends to
equivalence classes and its operator norm is bounded by the kernel norm.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter

namespace StrongCoupling.Analysis.Spectral

variable {E : Type*} [MeasureSpace E]

/-- The integral of one kernel row against the input function. -/
def kernelSection (L : E × E → ℂ) (f : E → ℂ) (p : E) : ℂ :=
  ∫ q, L (p, q) * f q

variable [SFinite (volume : Measure E)]

lemma kernelSection_congr_ae {L M : E × E → ℂ} {f g : E → ℂ}
    (hL : L =ᵐ[(volume : Measure E).prod (volume : Measure E)] M) (hf : f =ᵐ[(volume : Measure E)] g) :
    kernelSection L f =ᵐ[(volume : Measure E)] kernelSection M g := by
  filter_upwards [Measure.ae_ae_of_ae_prod hL] with p hp
  apply integral_congr_ae
  filter_upwards [hp, hf] with q hq hfg
  rw [hq, hfg]

lemma stronglyMeasurable_kernelSection {L : E × E → ℂ} {f : E → ℂ}
    (hL : StronglyMeasurable L) (hf : StronglyMeasurable f) :
    StronglyMeasurable (kernelSection L f) := by
  exact (hL.mul (hf.comp_measurable measurable_snd)).integral_prod_right'

/-- For almost every first coordinate, the kernel row is square integrable. -/
lemma memLp_kernelRow_ae (L : MathPhys.L2 (E × E) ℂ (volume.prod volume)) :
    ∀ᵐ p ∂(volume : Measure E), MemLp (fun q => L (p, q)) 2 (volume : Measure E) := by
  have hi := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable L)).mp
    (Lp.memLp L)
  filter_upwards [hi.prod_right_ae] with p hp
  exact (memLp_two_iff_integrable_sq_norm
    ((Lp.stronglyMeasurable L).comp_measurable measurable_prodMk_left).aestronglyMeasurable).mpr hp

lemma integrable_kernelRow_mul_ae (L : MathPhys.L2 (E × E) ℂ (volume.prod volume))
    (f : MathPhys.L2 E ℂ volume) :
    ∀ᵐ p ∂(volume : Measure E), Integrable (fun q => L (p, q) * f q) (volume : Measure E) := by
  filter_upwards [memLp_kernelRow_ae L] with p hp
  exact hp.integrable_mul (Lp.memLp f)

omit [SFinite (volume : Measure E)] in
private lemma norm_kernelSection_sq_le {l : E → ℂ} (hl : MemLp l 2 (volume : Measure E))
    (f : MathPhys.L2 E ℂ volume) :
    ‖∫ q, l q * f q‖ ^ 2 ≤ (∫ q, ‖l q‖ ^ 2) * ‖f‖ ^ 2 := by
  have hln : MemLp (fun q => ‖l q‖) (ENNReal.ofReal 2) (volume : Measure E) := by simpa using hl.norm
  have hfn : MemLp (fun q => ‖f q‖) (ENNReal.ofReal 2) (volume : Measure E) := by
    simpa using (Lp.memLp f).norm
  have hc := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := (volume : Measure E)) Real.HolderConjugate.two_two
    (Eventually.of_forall fun q => norm_nonneg (l q))
    (Eventually.of_forall fun q => norm_nonneg (f q)) hln hfn
  have hc' : (∫ q, ‖l q‖ * ‖f q‖) ≤
      Real.sqrt (∫ q, ‖l q‖ ^ 2) * Real.sqrt (∫ q, ‖f q‖ ^ 2) := by
    simpa only [Real.rpow_two, ← Real.sqrt_eq_rpow] using hc
  have hn : ‖∫ q, l q * f q‖ ≤
      Real.sqrt (∫ q, ‖l q‖ ^ 2) * Real.sqrt (∫ q, ‖f q‖ ^ 2) := by
    calc
      _ ≤ ∫ q, ‖l q * f q‖ := norm_integral_le_integral_norm _
      _ = ∫ q, ‖l q‖ * ‖f q‖ := by simp only [norm_mul]
      _ ≤ _ := hc'
  have hs := pow_le_pow_left₀ (norm_nonneg _) hn 2
  rw [mul_pow, Real.sq_sqrt (integral_nonneg fun q => sq_nonneg ‖l q‖),
    Real.sq_sqrt (integral_nonneg fun q => sq_nonneg ‖f q‖), ← MathPhys.L2.norm_sq (𝕜 := ℂ) f] at hs
  exact hs

lemma memLp_kernelSection (L : MathPhys.L2 (E × E) ℂ (volume.prod volume))
    (f : MathPhys.L2 E ℂ volume) :
    MemLp (kernelSection L f) 2 (volume : Measure E) := by
  have hm := stronglyMeasurable_kernelSection (Lp.stronglyMeasurable L)
    (Lp.stronglyMeasurable f)
  apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
  have hi := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable L)).mp
    (Lp.memLp L)
  apply (hi.integral_prod_left.mul_const (‖f‖ ^ 2)).mono'
    (hm.norm.pow 2).aestronglyMeasurable
  filter_upwards [memLp_kernelRow_ae L] with p hp
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact norm_kernelSection_sq_le hp f

/-- The L² class of the integral against the kernel. -/
def kernelImage (L : MathPhys.L2 (E × E) ℂ (volume.prod volume))
    (f : MathPhys.L2 E ℂ volume) :
    MathPhys.L2 E ℂ volume :=
  (memLp_kernelSection L f).toLp (kernelSection L f)

lemma kernelImage_ae (L : MathPhys.L2 (E × E) ℂ (volume.prod volume))
    (f : MathPhys.L2 E ℂ volume) :
    kernelImage L f =ᵐ[(volume : Measure E)] kernelSection L f :=
  (memLp_kernelSection L f).coeFn_toLp

lemma norm_kernelImage_le (L : MathPhys.L2 (E × E) ℂ (volume.prod volume))
    (f : MathPhys.L2 E ℂ volume) :
    ‖kernelImage L f‖ ≤ ‖L‖ * ‖f‖ := by
  have hi := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable L)).mp
    (Lp.memLp L)
  have hout := (memLp_two_iff_integrable_sq_norm
    (memLp_kernelSection L f).aestronglyMeasurable).mp (memLp_kernelSection L f)
  have he : ‖kernelImage L f‖ ^ 2 = ∫ p, ‖kernelSection L f p‖ ^ 2 := by
    rw [MathPhys.L2.norm_sq (𝕜 := ℂ)]
    apply integral_congr_ae
    filter_upwards [kernelImage_ae L f] with p hp
    rw [hp]
  have hb : (∫ p, ‖kernelSection L f p‖ ^ 2) ≤
      ∫ p, (∫ q, ‖L (p, q)‖ ^ 2) * ‖f‖ ^ 2 := by
    apply integral_mono_ae hout (hi.integral_prod_left.mul_const _)
    filter_upwards [memLp_kernelRow_ae L] with p hp
    exact norm_kernelSection_sq_le hp f
  rw [integral_mul_const, ← integral_prod _ hi, ← MathPhys.L2.norm_sq (𝕜 := ℂ) L] at hb
  rw [← he] at hb
  have hn : 0 ≤ ‖L‖ * ‖f‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  nlinarith [sq_nonneg (‖kernelImage L f‖ - ‖L‖ * ‖f‖)]

/-- The bounded complex-linear operator supplied by a square-integrable kernel. -/
def kernelOperator (L : MathPhys.L2 (E × E) ℂ (volume.prod volume)) :
    MathPhys.L2 E ℂ volume →L[ℂ] MathPhys.L2 E ℂ volume :=
  LinearMap.mkContinuous
    { toFun := kernelImage L
      map_add' := by
        intro f g
        apply Lp.ext
        have hr := kernelSection_congr_ae (Filter.EventuallyEq.rfl :
          (L : E × E → ℂ) =ᵐ[(volume : Measure E).prod (volume : Measure E)] L) (Lp.coeFn_add f g)
        filter_upwards [kernelImage_ae L (f + g), kernelImage_ae L f,
          kernelImage_ae L g, Lp.coeFn_add (kernelImage L f)
            (kernelImage L g), hr, integrable_kernelRow_mul_ae L f,
          integrable_kernelRow_mul_ae L g] with p hs hf hg ha hr hi hj
        simp only [Pi.add_apply] at ha
        rw [hs, hr, ha, hf, hg]
        unfold kernelSection
        simp only [Pi.add_apply, mul_add]
        exact integral_add hi hj
      map_smul' := by
        intro c f
        apply Lp.ext
        have hr := kernelSection_congr_ae (Filter.EventuallyEq.rfl :
          (L : E × E → ℂ) =ᵐ[(volume : Measure E).prod (volume : Measure E)] L) (Lp.coeFn_smul c f)
        filter_upwards [kernelImage_ae L (c • f), kernelImage_ae L f,
          Lp.coeFn_smul c (kernelImage L f), hr] with p hs hf ha hr
        simp only [Pi.smul_apply] at ha
        change kernelImage L (c • f) p = (c • kernelImage L f) p
        rw [hs, hr, ha, hf]
        unfold kernelSection
        simp only [Pi.smul_apply, smul_eq_mul]
        calc
          (∫ q, L (p, q) * (c * f q)) = ∫ q, c * (L (p, q) * f q) := by
            apply integral_congr_ae
            filter_upwards [] with q
            ring
          _ = c * ∫ q, L (p, q) * f q := integral_const_mul c _ }
    ‖L‖ (norm_kernelImage_le L)

lemma kernelOperator_ae (L : MathPhys.L2 (E × E) ℂ (volume.prod volume))
    (f : MathPhys.L2 E ℂ volume) :
    kernelOperator L f =ᵐ[(volume : Measure E)] kernelSection L f := kernelImage_ae L f

lemma norm_kernelOperator_apply_le (L : MathPhys.L2 (E × E) ℂ (volume.prod volume))
    (f : MathPhys.L2 E ℂ volume) :
    ‖kernelOperator L f‖ ≤ ‖L‖ * ‖f‖ := norm_kernelImage_le L f

lemma norm_kernelOperator_le (L : MathPhys.L2 (E × E) ℂ (volume.prod volume)) :
    ‖kernelOperator L‖ ≤ ‖L‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg L) (norm_kernelOperator_apply_le L)

/-- The section formula holds for any choice of representatives, with absolute
convergence almost everywhere. -/
theorem kernelOperator_representatives (L : MathPhys.L2 (E × E) ℂ (volume.prod volume))
    (f : MathPhys.L2 E ℂ volume) {L₀ : E × E → ℂ} {f₀ : E → ℂ}
    (hL : L₀ =ᵐ[(volume : Measure E).prod (volume : Measure E)] L) (hf : f₀ =ᵐ[(volume : Measure E)] f) :
    (kernelOperator L f =ᵐ[(volume : Measure E)] kernelSection L₀ f₀) ∧
      ∀ᵐ p ∂(volume : Measure E), Integrable (fun q => L₀ (p, q) * f₀ q) (volume : Measure E) := by
  refine ⟨(kernelOperator_ae L f).trans
    (kernelSection_congr_ae hL hf).symm, ?_⟩
  filter_upwards [Measure.ae_ae_of_ae_prod hL, integrable_kernelRow_mul_ae L f] with p hp hi
  apply hi.congr
  filter_upwards [hp, hf] with q hq hfg
  rw [hq, hfg]

end StrongCoupling.Analysis.Spectral
