module

public import MathPhys.Analysis.Measure.L2
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Simple functions on product L² spaces

Finite-valued functions with L² values admit a canonical product-space
representative. Its norm is the iterated L² norm. This supplies the dense
initial domain for the Fubini unitary without evaluating arbitrary L² classes.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped Topology InnerProductSpace ENNReal

namespace MathPhys.L2

variable {Y Z E : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (μ : Measure Y) (ν : Measure Z) [SigmaFinite μ] [SigmaFinite ν]

/-- Evaluation is used only on a fixed finite-valued simple function of L² classes. -/
def simpleProductRep (s : SimpleFunc Y (Lp E 2 ν)) : Y × Z → E := fun p => s p.1 p.2

omit [InnerProductSpace ℂ E] [SigmaFinite ν] in
lemma simpleProductRep_strong (s : SimpleFunc Y (Lp E 2 ν)) : StronglyMeasurable (simpleProductRep ν s) := by
  classical
  induction s using SimpleFunc.induction' with
  | const c => exact (Lp.stronglyMeasurable c).comp_measurable measurable_snd
  | @pcw f g A hA hf hg =>
    have he : simpleProductRep ν (f.piecewise A hA g) =
        Set.piecewise (Prod.fst ⁻¹' A) (simpleProductRep ν f) (simpleProductRep ν g) := by
      funext p
      by_cases hp : p.1 ∈ A <;> simp [simpleProductRep,SimpleFunc.piecewise_apply,Set.piecewise,hp]
    rw [he]
    exact hf.piecewise (hA.preimage measurable_fst) hg

omit [SigmaFinite μ] in
lemma simpleProductRep_lintegral (s : SimpleFunc Y (Lp E 2 ν)) :
    (∫⁻ p, ENNReal.ofReal (‖simpleProductRep ν s p‖^2) ∂μ.prod ν) =
      ∫⁻ y, ENNReal.ofReal (‖s y‖^2) ∂μ := by
  have hm : AEMeasurable (fun p => ENNReal.ofReal (‖simpleProductRep ν s p‖^2)) (μ.prod ν) :=
    ((simpleProductRep_strong ν s).norm.pow 2).aemeasurable.ennreal_ofReal
  rw [lintegral_prod _ hm]
  apply lintegral_congr_ae
  exact Eventually.of_forall (fun y => by
    change (∫⁻ z, ENNReal.ofReal (‖s y z‖^2) ∂ν) = ENNReal.ofReal (‖s y‖^2)
    exact (ofReal_integral_eq_lintegral_ofReal ((Lp.memLp (s y)).integrable_norm_pow (p := 2) (by norm_num))
      (Eventually.of_forall (fun _ => sq_nonneg _))).symm.trans
      (congrArg ENNReal.ofReal (MathPhys.L2.norm_sq (𝕜 := ℂ) (s y)).symm))

omit [SigmaFinite μ] in
lemma simpleProductRep_memLp (s : SimpleFunc Y (Lp E 2 ν)) (hs : MemLp s 2 μ) :
    MemLp (simpleProductRep ν s) 2 (μ.prod ν) := by
  apply (memLp_two_iff_integrable_sq_norm (simpleProductRep_strong ν s).aestronglyMeasurable).mpr
  refine ⟨(simpleProductRep_strong ν s).norm.pow 2 |>.aestronglyMeasurable,?_⟩
  apply (hasFiniteIntegral_iff_ofReal (Eventually.of_forall (fun _ => sq_nonneg _))).mpr
  rw [simpleProductRep_lintegral]
  exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall (fun _ => sq_nonneg _))).mp
    (hs.integrable_norm_pow (p := 2) (by norm_num)).2

def simpleProductClass (s : SimpleFunc Y (Lp E 2 ν)) (hs : MemLp s 2 μ) : Lp E 2 (μ.prod ν) :=
  (simpleProductRep_memLp μ ν s hs).toLp (simpleProductRep ν s)

omit [SigmaFinite μ] in
lemma simpleProductClass_ae (s : SimpleFunc Y (Lp E 2 ν)) (hs : MemLp s 2 μ) :
    simpleProductClass μ ν s hs =ᵐ[μ.prod ν] simpleProductRep ν s := MemLp.coeFn_toLp _

lemma simpleProductRep_integral (s : SimpleFunc Y (Lp E 2 ν)) (hs : MemLp s 2 μ) :
    (∫ p, ‖simpleProductRep ν s p‖^2 ∂μ.prod ν) = ∫ y, ‖s y‖^2 ∂μ := by
  rw [integral_prod _ ((simpleProductRep_memLp μ ν s hs).integrable_norm_pow (p := 2) (by norm_num))]
  apply integral_congr_ae
  exact Eventually.of_forall (fun y => (MathPhys.L2.norm_sq (𝕜 := ℂ) (s y)).symm)

lemma simpleProductClass_norm_sq (s : SimpleFunc Y (Lp E 2 ν)) (hs : MemLp s 2 μ) :
    ‖simpleProductClass μ ν s hs‖^2 = ∫ y, ‖s y‖^2 ∂μ := by
  rw [MathPhys.L2.norm_sq (𝕜 := ℂ)]
  exact (integral_congr_ae ((simpleProductClass_ae μ ν s hs).mono
    (fun _ hx => congrArg (fun e : E => ‖e‖^2) hx))).trans (simpleProductRep_integral μ ν s hs)

omit [InnerProductSpace ℂ E] [SigmaFinite μ] [SigmaFinite ν] in
lemma simpleProductRep_congr_ae (s t : SimpleFunc Y (Lp E 2 ν)) (h : s =ᵐ[μ] t) :
    simpleProductRep ν s =ᵐ[μ.prod ν] simpleProductRep ν t := by
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := μ) (ν := ν)).ae h] with p hp
  exact congrArg (fun v : Lp E 2 ν => v p.2) hp

omit [InnerProductSpace ℂ E] [SigmaFinite μ] in
lemma simpleProductRep_add_ae (s t : SimpleFunc Y (Lp E 2 ν)) :
    simpleProductRep ν (s + t) =ᵐ[μ.prod ν]
      (fun p => simpleProductRep ν s p + simpleProductRep ν t p) := by
  apply (Measure.ae_prod_iff_ae_ae ((simpleProductRep_strong ν (s+t)).measurableSet_eq_fun
    ((simpleProductRep_strong ν s).add (simpleProductRep_strong ν t)))).mpr
  exact Eventually.of_forall (fun y => Lp.coeFn_add (s y) (t y))

omit [SigmaFinite μ] in
lemma simpleProductRep_smul_ae (c : ℂ) (s : SimpleFunc Y (Lp E 2 ν)) :
    simpleProductRep ν (c • s) =ᵐ[μ.prod ν]
      (fun p => c • simpleProductRep ν s p) := by
  apply (Measure.ae_prod_iff_ae_ae ((simpleProductRep_strong ν (c • s)).measurableSet_eq_fun
    ((simpleProductRep_strong ν s).const_smul c))).mpr
  exact Eventually.of_forall (fun y => Lp.coeFn_smul c (s y))

omit [SigmaFinite μ] in
lemma simpleProductClass_congr (s t : SimpleFunc Y (Lp E 2 ν))
    (hs : MemLp s 2 μ) (ht : MemLp t 2 μ) (h : s =ᵐ[μ] t) :
    simpleProductClass μ ν s hs = simpleProductClass μ ν t ht := by
  apply Lp.ext
  exact (simpleProductClass_ae μ ν s hs).trans
    ((simpleProductRep_congr_ae μ ν s t h).trans (simpleProductClass_ae μ ν t ht).symm)

omit [SigmaFinite μ] in
lemma simpleProductClass_add (s t : SimpleFunc Y (Lp E 2 ν))
    (hs : MemLp s 2 μ) (ht : MemLp t 2 μ) :
    simpleProductClass μ ν (s+t) (hs.add ht) =
      simpleProductClass μ ν s hs + simpleProductClass μ ν t ht := by
  apply Lp.ext
  filter_upwards [simpleProductClass_ae μ ν (s+t) (hs.add ht),
    simpleProductRep_add_ae μ ν s t, simpleProductClass_ae μ ν s hs,
    simpleProductClass_ae μ ν t ht,
    Lp.coeFn_add (simpleProductClass μ ν s hs) (simpleProductClass μ ν t ht)] with p h₁ h₂ h₃ h₄ h₅
  rw [h₁,h₂,h₅]
  simp only [Pi.add_apply]
  rw [h₃,h₄]

omit [SigmaFinite μ] in
lemma simpleProductClass_smul (c : ℂ) (s : SimpleFunc Y (Lp E 2 ν)) (hs : MemLp s 2 μ) :
    simpleProductClass μ ν (c • s) (hs.const_smul c) = c • simpleProductClass μ ν s hs := by
  apply Lp.ext
  filter_upwards [simpleProductClass_ae μ ν (c • s) (hs.const_smul c),
    simpleProductRep_smul_ae μ ν c s, simpleProductClass_ae μ ν s hs,
    Lp.coeFn_smul c (simpleProductClass μ ν s hs)] with p h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₄]
  simp only [Pi.smul_apply]
  rw [h₃]

attribute [local instance] Lp.simpleFunc.smul Lp.simpleFunc.module Lp.simpleFunc.normedSpace

/-- The initial map uses only a finite simple representative of an iterated class. -/
def simpleProductLinear : Lp.simpleFunc (Lp E 2 ν) 2 μ →ₗ[ℂ] Lp E 2 (μ.prod ν) where
  toFun s := simpleProductClass μ ν (Lp.simpleFunc.toSimpleFunc s) (Lp.simpleFunc.memLp s)
  map_add' s t := by
    exact (simpleProductClass_congr μ ν _ _ _ _ (Lp.simpleFunc.add_toSimpleFunc s t)).trans
      (simpleProductClass_add μ ν _ _ _ _)
  map_smul' c s := by
    exact (simpleProductClass_congr μ ν _ _ _ _ (Lp.simpleFunc.smul_toSimpleFunc c s)).trans
      (simpleProductClass_smul μ ν c _ _)

def simpleInclusion : Lp.simpleFunc (Lp E 2 ν) 2 μ →ₗ[ℂ] Lp (Lp E 2 ν) 2 μ where
  toFun s := s.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma simpleProductLinear_norm (s : Lp.simpleFunc (Lp E 2 ν) 2 μ) :
    ‖simpleProductLinear μ ν s‖ = ‖simpleInclusion μ ν s‖ := by
  have h : ‖simpleProductLinear μ ν s‖^2 = ‖simpleInclusion μ ν s‖^2 := by
    change ‖simpleProductClass μ ν (Lp.simpleFunc.toSimpleFunc s) (Lp.simpleFunc.memLp s)‖^2 = _
    rw [simpleProductClass_norm_sq,MathPhys.L2.norm_sq (𝕜 := ℂ)]
    apply integral_congr_ae
    exact (Lp.simpleFunc.toSimpleFunc_eq_toFun s).mono
      (fun y hy => congrArg (fun v : Lp E 2 ν => ‖v‖^2) hy)
  nlinarith [norm_nonneg (simpleProductLinear μ ν s),norm_nonneg (simpleInclusion μ ν s)]

omit [SigmaFinite μ] [SigmaFinite ν] in
lemma simpleInclusion_dense : DenseRange (simpleInclusion (E := E) μ ν) :=
  Lp.simpleFunc.denseRange (by norm_num)


end MathPhys.L2
