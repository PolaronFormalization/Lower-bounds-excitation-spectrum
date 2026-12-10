module

public import MathPhys.Analysis.Measure.L2
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Simple tensors in L²

For `f ∈ L²(μ; ℂ)` and `u ∈ L²(ν; E)`, the product
`(x,y) ↦ f(x) • u(y)` defines an actual L² equivalence class on `μ × ν`.
Its norm is the product of the two norms. Fixing either factor gives a
bounded linear map; no choice of pointwise representatives affects it.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter

namespace MathPhys.L2

variable {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {μ : Measure X} {ν : Measure Y} [SigmaFinite μ] [SigmaFinite ν]

omit [SigmaFinite μ] [SigmaFinite ν] in
theorem tensor_memLp (f : Lp ℂ 2 μ) (u : Lp E 2 ν) :
    MemLp (fun p : X × Y => f p.1 • u p.2) 2 (μ.prod ν) := by
  apply (memLp_two_iff_integrable_sq_norm
    (((Lp.stronglyMeasurable f).comp_measurable measurable_fst).smul
      ((Lp.stronglyMeasurable u).comp_measurable measurable_snd)).aestronglyMeasurable).mpr
  exact ((Lp.memLp f).integrable_norm_pow (p := 2) (by norm_num) |>.mul_prod
    ((Lp.memLp u).integrable_norm_pow (p := 2) (by norm_num))).congr
    (Eventually.of_forall fun p => by
      change ‖f p.1‖ ^ 2 * ‖u p.2‖ ^ 2 = ‖f p.1 • u p.2‖ ^ 2
      rw [norm_smul, mul_pow])

/-- The L² class of the simple tensor `(x,y) ↦ f(x) • u(y)`. -/
def tensor (f : Lp ℂ 2 μ) (u : Lp E 2 ν) : Lp E 2 (μ.prod ν) :=
  (tensor_memLp f u).toLp _

omit [SigmaFinite μ] [SigmaFinite ν] in
theorem tensor_ae (f : Lp ℂ 2 μ) (u : Lp E 2 ν) :
    tensor f u =ᵐ[μ.prod ν] fun p => f p.1 • u p.2 := MemLp.coeFn_toLp _

/-- The norm of a simple tensor is the product of the factor norms. -/
theorem norm_tensor (f : Lp ℂ 2 μ) (u : Lp E 2 ν) :
    ‖tensor f u‖ = ‖f‖ * ‖u‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [MathPhys.L2.norm_sq (𝕜 := ℂ)]
  calc
    _ = ∫ p : X × Y, ‖f p.1‖ ^ 2 * ‖u p.2‖ ^ 2 ∂μ.prod ν := by
      apply integral_congr_ae
      filter_upwards [tensor_ae f u] with p hp
      rw [hp, norm_smul, mul_pow]
    _ = (∫ x, ‖f x‖ ^ 2 ∂μ) * (∫ y, ‖u y‖ ^ 2 ∂ν) :=
      integral_prod_mul (μ := μ) (ν := ν) (fun x => ‖f x‖ ^ 2) (fun y => ‖u y‖ ^ 2)
    _ = (‖f‖ * ‖u‖) ^ 2 := by
      rw [← MathPhys.L2.norm_sq (𝕜 := ℂ), ← MathPhys.L2.norm_sq (𝕜 := ℂ), mul_pow]

omit [SigmaFinite μ] [SigmaFinite ν] in
theorem tensor_add_left (f g : Lp ℂ 2 μ) (u : Lp E 2 ν) :
    tensor (f + g) u = tensor f u + tensor g u := by
  apply Lp.ext
  filter_upwards [tensor_ae (f + g) u, tensor_ae f u, tensor_ae g u,
    (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := ν)).ae (Lp.coeFn_add f g),
    Lp.coeFn_add (tensor f u) (tensor g u)] with p h₁ h₂ h₃ h₄ h₅
  simp only [Pi.add_apply] at h₄ h₅
  rw [h₁, h₄, h₅, h₂, h₃, add_smul]

omit [SigmaFinite μ] [SigmaFinite ν] in
theorem tensor_smul_left (c : ℂ) (f : Lp ℂ 2 μ) (u : Lp E 2 ν) :
    tensor (c • f) u = c • tensor f u := by
  apply Lp.ext
  filter_upwards [tensor_ae (c • f) u, tensor_ae f u,
    (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := ν)).ae (Lp.coeFn_smul c f),
    Lp.coeFn_smul c (tensor f u)] with p h₁ h₂ h₃ h₄
  simp only [Pi.smul_apply] at h₃ h₄
  rw [h₁, h₃, h₄, h₂, smul_smul, smul_eq_mul]

omit [SigmaFinite μ] [SigmaFinite ν] in
theorem tensor_add_right (f : Lp ℂ 2 μ) (u v : Lp E 2 ν) :
    tensor f (u + v) = tensor f u + tensor f v := by
  apply Lp.ext
  filter_upwards [tensor_ae f (u + v), tensor_ae f u, tensor_ae f v,
    (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := ν)).ae (Lp.coeFn_add u v),
    Lp.coeFn_add (tensor f u) (tensor f v)] with p h₁ h₂ h₃ h₄ h₅
  simp only [Pi.add_apply] at h₄ h₅
  rw [h₁, h₄, h₅, h₂, h₃, smul_add]

omit [SigmaFinite μ] [SigmaFinite ν] in
theorem tensor_smul_right (c : ℂ) (f : Lp ℂ 2 μ) (u : Lp E 2 ν) :
    tensor f (c • u) = c • tensor f u := by
  apply Lp.ext
  filter_upwards [tensor_ae f (c • u), tensor_ae f u,
    (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := ν)).ae (Lp.coeFn_smul c u),
    Lp.coeFn_smul c (tensor f u)] with p h₁ h₂ h₃ h₄
  simp only [Pi.smul_apply] at h₃ h₄
  rw [h₁, h₃, h₄, h₂, smul_comm]

/-- Tensoring with a fixed left factor is bounded. -/
def tensorLeft (f : Lp ℂ 2 μ) : Lp E 2 ν →L[ℂ] Lp E 2 (μ.prod ν) :=
  LinearMap.mkContinuous
    { toFun := tensor f
      map_add' := tensor_add_right f
      map_smul' := fun c u => tensor_smul_right c f u }
    ‖f‖ (fun u => (norm_tensor f u).le)

@[simp] theorem tensorLeft_apply (f : Lp ℂ 2 μ) (u : Lp E 2 ν) :
    tensorLeft f u = tensor f u := rfl

theorem tensorLeft_norm_le (f : Lp ℂ 2 μ) :
    ‖tensorLeft (ν := ν) (E := E) f‖ ≤ ‖f‖ :=
  (tensorLeft (ν := ν) (E := E) f).opNorm_le_bound (norm_nonneg f)
    fun u => (norm_tensor f u).le

end MathPhys.L2
