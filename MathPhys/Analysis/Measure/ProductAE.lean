module

public import MathPhys.Analysis.Measure.Product
public import MathPhys.Analysis.Measure.Tensor
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Topology.Sequences

/-!
# Almost-everywhere slices of the product unitary

The Fubini unitary agrees with evaluation of an iterated L² class on
almost every slice. The proof passes from finite simple functions to
arbitrary classes by subsequences converging almost everywhere in the
outer space, the product space, and each inner L² space. It therefore
does not assume joint measurability of arbitrary chosen representatives.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped Topology InnerProductSpace ENNReal

namespace MathPhys.L2

variable {Y Z E : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (μ : Measure Y) (ν : Measure Z) [SigmaFinite μ] [SigmaFinite ν]

omit [InnerProductSpace ℂ E] [CompleteSpace E] [SigmaFinite μ] in
/-- Slice agreement is preserved by convergence in both L² spaces. -/
theorem slice_eq_of_tendsto
    {u : ℕ → Lp (Lp E 2 ν) 2 μ} {v : ℕ → Lp E 2 (μ.prod ν)}
    {a : Lp (Lp E 2 ν) 2 μ} {b : Lp E 2 (μ.prod ν)}
    (hu : Tendsto u atTop (𝓝 a)) (hv : Tendsto v atTop (𝓝 b))
    (h : ∀ n, ∀ᵐ y ∂μ, (fun z => v n (y, z)) =ᵐ[ν] (u n y : Z → E)) :
    ∀ᵐ y ∂μ, (fun z => b (y, z)) =ᵐ[ν] (a y : Z → E) := by
  obtain ⟨φ, hφ, hφu⟩ := (tendstoInMeasure_of_tendsto_Lp hu).exists_seq_tendsto_ae
  obtain ⟨ψ, hψ, hψv⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (hv.comp hφ.tendsto_atTop)).exists_seq_tendsto_ae
  have hyv := Measure.ae_ae_of_ae_prod hψv
  filter_upwards [hφu, hyv, ae_all_iff.mpr h] with y hyu hyv hy
  obtain ⟨χ, hχ, hχu⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (hyu.comp hψ.tendsto_atTop)).exists_seq_tendsto_ae
  filter_upwards [hχu, hyv, ae_all_iff.mpr hy] with z hzu hzv hz
  have hlim := (hzv.comp hχ.tendsto_atTop).congr'
    (Eventually.of_forall (fun n => hz (φ (ψ (χ n)))))
  exact tendsto_nhds_unique hlim hzu

/-- The product unitary has the literal slice action on its dense simple domain. -/
theorem product_simple_ae (s : Lp.simpleFunc (Lp E 2 ν) 2 μ) :
    ∀ᵐ y ∂μ, (fun z => product μ ν (s : Lp (Lp E 2 ν) 2 μ) (y, z)) =ᵐ[ν]
      ((s : Lp (Lp E 2 ν) 2 μ) y : Z → E) := by
  change ∀ᵐ y ∂μ, (fun z => productIsometry μ ν (s : Lp (Lp E 2 ν) 2 μ) (y, z)) =ᵐ[ν] _
  rw [productIsometry_simple]
  have hp := Measure.ae_ae_of_ae_prod (simpleProductClass_ae μ ν
    (Lp.simpleFunc.toSimpleFunc s) (Lp.simpleFunc.memLp s))
  filter_upwards [hp, Lp.simpleFunc.toSimpleFunc_eq_toFun s] with y hy hs
  filter_upwards [hy] with z hz
  change simpleProductClass μ ν (Lp.simpleFunc.toSimpleFunc s) (Lp.simpleFunc.memLp s)
    (y, z) = ((s : Lp (Lp E 2 ν) 2 μ) y) z
  rw [hz]
  change (Lp.simpleFunc.toSimpleFunc s y) z = _
  rw [hs]

/-- Almost every product slice represents the corresponding iterated L² value. -/
theorem product_ae (u : Lp (Lp E 2 ν) 2 μ) :
    ∀ᵐ y ∂μ, (fun z => product μ ν u (y, z)) =ᵐ[ν] (u y : Z → E) := by
  obtain ⟨s, hs, ht⟩ := mem_closure_iff_seq_limit.mp (simpleInclusion_dense μ ν u)
  choose t hts using hs
  have hu : Tendsto (fun n => (t n : Lp (Lp E 2 ν) 2 μ)) atTop (𝓝 u) := by
    exact ht.congr' (Eventually.of_forall (fun n => (hts n).symm))
  exact slice_eq_of_tendsto μ ν hu ((product μ ν).continuous.tendsto u |>.comp hu)
    (fun n => product_simple_ae μ ν (t n))

/-- The inverse unitary recovers the L² class of almost every product slice. -/
theorem product_symm_ae (u : Lp E 2 (μ.prod ν)) :
    ∀ᵐ y ∂μ, (fun z => u (y, z)) =ᵐ[ν] ((product μ ν).symm u y : Z → E) := by
  simpa only [LinearIsometryEquiv.apply_symm_apply] using
    product_ae μ ν ((product μ ν).symm u)

/-- The product unitary sends an elementary Bochner tensor to its product function. -/
theorem product_tensor (f : Lp ℂ 2 μ) (v : Lp E 2 ν) :
    product μ ν ((ContinuousLinearMap.toSpanSingleton ℂ v).compLp f) = tensor f v := by
  apply Lp.ext
  apply (Measure.ae_prod_iff_ae_ae
    ((Lp.stronglyMeasurable _).measurableSet_eq_fun (Lp.stronglyMeasurable _))).mpr
  filter_upwards [product_ae μ ν ((ContinuousLinearMap.toSpanSingleton ℂ v).compLp f),
    (ContinuousLinearMap.toSpanSingleton ℂ v).coeFn_compLp f,
    Measure.ae_ae_of_ae_prod (tensor_ae f v)] with y hy hf ht
  filter_upwards [hy, ht, Lp.coeFn_smul (f y) v] with z h₁ h₂ h₃
  rw [h₁, hf]
  change (f y • v) z = _
  rw [h₃, Pi.smul_apply, h₂]

end MathPhys.L2
