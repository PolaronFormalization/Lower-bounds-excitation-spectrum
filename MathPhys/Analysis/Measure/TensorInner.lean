module

public import MathPhys.Analysis.Measure.Tensor

/-!
# Inner products of L² tensors

The inner product of simple Bochner L² tensors is the product of the
inner products of their two factors, with conjugate linearity in the
first entry. This identity respects the underlying almost-everywhere classes.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace MathPhys.L2

variable {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {μ : Measure X} {ν : Measure Y} [SigmaFinite μ] [SigmaFinite ν]

/-- Inner products factor on simple L² tensors. -/
theorem tensor_inner (f g : Lp ℂ 2 μ) (u v : Lp E 2 ν) :
    ⟪tensor f u,tensor g v⟫_ℂ = ⟪f,g⟫_ℂ * ⟪u,v⟫_ℂ := by
  rw [MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def]
  calc
    _ = ∫ p : X × Y, ⟪f p.1,g p.1⟫_ℂ * ⟪u p.2,v p.2⟫_ℂ ∂μ.prod ν := by
      apply integral_congr_ae
      filter_upwards [tensor_ae f u,tensor_ae g v] with p hf hg
      rw [hf,hg,inner_smul_left,inner_smul_right,RCLike.inner_apply]
      ring
    _ = _ := integral_prod_mul (μ := μ) (ν := ν)
      (fun x => ⟪f x,g x⟫_ℂ) (fun y => ⟪u y,v y⟫_ℂ)

end MathPhys.L2
