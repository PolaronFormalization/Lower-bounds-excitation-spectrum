module

public import MathPhys.Analysis.Measure.Multiplier
public import MathPhys.Analysis.Operators.Resolvent
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Real multiplication operators and their resolvents

A real coefficient acts symmetrically on its maximal L² product domain.
For every nonreal parameter, multiplication by the reciprocal coefficient
is a bounded two-sided inverse of the shifted operator. The resolvent
bound is the reciprocal of the absolute imaginary part of the parameter.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped Topology InnerProductSpace ENNReal

namespace MathPhys.L2

variable {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] {μ : Measure X}

/-- The maximal real product on exactly the L² product domain. -/
def realMultiplier (m : X → ℝ) (μ : Measure X) : Lp H 2 μ →ₗ.[ℂ] Lp H 2 μ :=
  multiplier (fun x => (m x : ℂ)) μ

lemma realMultiplier_domain (m : X → ℝ) (u : Lp H 2 μ) :
    u ∈ (realMultiplier (H := H) m μ).domain ↔ MemLp (fun x => (m x : ℂ) • u x) 2 μ :=
  mem_multiplierDomain_iff _ u

lemma realMultiplier_ae (m : X → ℝ) (u : (realMultiplier (H := H) m μ).domain) :
    (fun x => (m x : ℂ) • (u : Lp H 2 μ) x) =ᵐ[μ] realMultiplier (H := H) m μ u :=
  multiplierValue_ae _ u

lemma realMultiplier_symmetric (m : X → ℝ) :
    (realMultiplier (H := H) m μ).IsFormalAdjoint (realMultiplier (H := H) m μ) := by
  intro u v
  rw [MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [realMultiplier_ae m u,realMultiplier_ae m v] with x hu hv
  rw [← hu,← hv,inner_smul_left,inner_smul_right]
  simp only [Complex.conj_ofReal]

lemma resolvent_coeff_ne_zero (m : ℝ) (z : ℂ) (hz : z.im ≠ 0) : (m : ℂ)-z ≠ 0 := by
  intro h
  have hi := congrArg Complex.im h
  simp only [Complex.sub_im,Complex.ofReal_im,Complex.zero_im,zero_sub,neg_eq_zero] at hi
  exact hz hi

lemma resolvent_coeff_bound (m : ℝ) (z : ℂ) (hz : z.im ≠ 0) :
    ‖((m : ℂ)-z)⁻¹‖ ≤ |z.im|⁻¹ := by
  rw [norm_inv]
  apply inv_anti₀ (abs_pos.mpr hz)
  simpa only [Complex.sub_im,Complex.ofReal_im,zero_sub,abs_neg] using Complex.abs_im_le_norm ((m : ℂ)-z)

lemma resolvent_coeff_measurable {m : X → ℝ} (hm : Measurable m) (z : ℂ) :
    Measurable (fun x => ((m x : ℂ)-z)⁻¹) :=
  ((Complex.continuous_ofReal.measurable.comp hm).sub measurable_const).inv

def realResolvent {m : X → ℝ} (hm : Measurable m) (z : ℂ) (hz : z.im ≠ 0) :
    Lp H 2 μ →L[ℂ] Lp H 2 μ :=
  boundedMultiplier (fun x => ((m x : ℂ)-z)⁻¹) (resolvent_coeff_measurable hm z)
    (Filter.Eventually.of_forall (fun x => resolvent_coeff_bound (m x) z hz))

lemma realResolvent_ae {m : X → ℝ} (hm : Measurable m) (z : ℂ) (hz : z.im ≠ 0) (u : Lp H 2 μ) :
    (fun x => ((m x : ℂ)-z)⁻¹ • u x) =ᵐ[μ] realResolvent hm z hz u :=
  boundedMultiplier_ae _ _ _ u

lemma realResolvent_norm {m : X → ℝ} (hm : Measurable m) (z : ℂ) (hz : z.im ≠ 0) :
    ‖realResolvent (H := H) (μ := μ) hm z hz‖ ≤ |z.im|⁻¹ :=
  boundedMultiplier_opNorm_le _ _ (inv_nonneg.mpr (abs_nonneg _)) _

lemma realResolvent_product_ae {m : X → ℝ} (hm : Measurable m) (z : ℂ) (hz : z.im ≠ 0) (f : Lp H 2 μ) :
    (fun x => (m x : ℂ) • realResolvent hm z hz f x) =ᵐ[μ]
      ((f+z • realResolvent hm z hz f : Lp H 2 μ) : X → H) := by
  filter_upwards [realResolvent_ae hm z hz f,
    Lp.coeFn_add f (z • realResolvent hm z hz f),Lp.coeFn_smul z (realResolvent hm z hz f)] with x hx ha hs
  simp only [Pi.add_apply,Pi.smul_apply] at ha hs
  have hn := resolvent_coeff_ne_zero (m x) z hz
  have he : (m x : ℂ) * ((m x : ℂ)-z)⁻¹ = 1+z*((m x : ℂ)-z)⁻¹ := by
    field_simp [hn]
    ring
  rw [ha,hs,← hx]
  simp only [smul_smul,he,add_smul,one_smul]

lemma realResolvent_mem_domain {m : X → ℝ} (hm : Measurable m) (z : ℂ) (hz : z.im ≠ 0) (f : Lp H 2 μ) :
    realResolvent hm z hz f ∈ (realMultiplier (H := H) m μ).domain :=
  ⟨f+z • realResolvent hm z hz f,realResolvent_product_ae hm z hz f⟩

def realResolventInput {m : X → ℝ} (hm : Measurable m) (z : ℂ) (hz : z.im ≠ 0) (f : Lp H 2 μ) :
    (realMultiplier (H := H) m μ).domain := ⟨realResolvent hm z hz f,realResolvent_mem_domain hm z hz f⟩

lemma realResolvent_action {m : X → ℝ} (hm : Measurable m) (z : ℂ) (hz : z.im ≠ 0) (f : Lp H 2 μ) :
    realMultiplier (H := H) m μ (realResolventInput hm z hz f) = f+z • realResolvent hm z hz f := by
  apply Lp.ext
  exact (realMultiplier_ae m (realResolventInput hm z hz f)).symm.trans
    (realResolvent_product_ae hm z hz f)

lemma realResolvent_shift_right {m : X → ℝ} (hm : Measurable m) (z : ℂ) (hz : z.im ≠ 0) (f : Lp H 2 μ) :
    LinearPMap.shift (realMultiplier (H := H) m μ) z (realResolventInput hm z hz f) = f := by
  rw [LinearPMap.shift_apply,realResolvent_action]
  exact add_sub_cancel_right _ _

lemma realResolvent_shift_left {m : X → ℝ} (hm : Measurable m) (z : ℂ) (hz : z.im ≠ 0)
    (u : (realMultiplier (H := H) m μ).domain) :
    realResolvent hm z hz (LinearPMap.shift (realMultiplier (H := H) m μ) z u) = (u : Lp H 2 μ) := by
  apply Lp.ext
  filter_upwards [realResolvent_ae hm z hz (LinearPMap.shift (realMultiplier (H := H) m μ) z u),
    realMultiplier_ae m u,Lp.coeFn_sub (realMultiplier (H := H) m μ u) (z • (u : Lp H 2 μ)),
    Lp.coeFn_smul z (u : Lp H 2 μ)] with x hr hm hs hc
  change _ = _ at hr
  change (LinearPMap.shift (realMultiplier (H := H) m μ) z u : X → H) x = _ at hs
  simp only [Pi.sub_apply,Pi.smul_apply] at hs hc
  rw [← hr,hs,hc,← hm,← sub_smul,smul_smul,
    inv_mul_cancel₀ (resolvent_coeff_ne_zero (m x) z hz),one_smul]

lemma realMultiplier_shift_surjective {m : X → ℝ} (hm : Measurable m) (z : ℂ) (hz : z.im ≠ 0) :
    Function.Surjective (LinearPMap.shift (realMultiplier (H := H) m μ) z) :=
  fun f => ⟨realResolventInput hm z hz f,realResolvent_shift_right hm z hz f⟩

/-- The reciprocal coefficient is the resolvent of the maximal operator. -/
theorem realResolvent_isResolvent {m : X → ℝ} (hm : Measurable m)
    (z : ℂ) (hz : z.im ≠ 0) :
    (realMultiplier (H := H) m μ).IsResolvent z (realResolvent hm z hz) where
  mem_domain := realResolvent_mem_domain hm z hz
  left_inv := realResolvent_shift_right hm z hz
  right_inv := realResolvent_shift_left hm z hz

end MathPhys.L2
