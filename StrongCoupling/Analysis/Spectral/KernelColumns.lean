module

public import StrongCoupling.Analysis.Spectral.KernelOperator
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Hilbert–Schmidt estimates for kernel operators

Bessel’s inequality applied to the conjugate of each row controls the
sum of the squared norms of the images of an arbitrary orthonormal family.
Conjugation accounts for the inner product being linear in its second argument.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter

namespace StrongCoupling.Analysis.Spectral

variable {E : Type*} [MeasureSpace E] [SFinite (volume : Measure E)]

omit [SFinite (volume : Measure E)] in
private lemma sum_norm_integral_mul_sq_le {ι : Type*} [Fintype ι] (f : ι → MathPhys.L2 E ℂ volume)
    (hf : Orthonormal ℂ f) {l : E → ℂ} (hl : MemLp l 2 volume) :
    (∑ j, ‖∫ q, l q * f j q‖ ^ 2) ≤ ∫ q, ‖l q‖ ^ 2 := by
  let r : MathPhys.L2 E ℂ volume := hl.star.toLp (fun q => star (l q))
  have hr : r =ᵐ[volume] (fun q => star (l q)) := hl.star.coeFn_toLp
  have he (j : ι) : inner ℂ r (f j) = ∫ q, l q * f j q := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hr] with q hq
    rw [hq, RCLike.inner_apply']
    change star (star (l q)) * f j q = l q * f j q
    rw [star_star]
  have hn : ‖r‖ ^ 2 = ∫ q, ‖l q‖ ^ 2 := by
    rw [MathPhys.L2.norm_sq (𝕜 := ℂ)]
    apply integral_congr_ae
    filter_upwards [hr] with q hq
    rw [hq, norm_star]
  have hb := hf.sum_inner_products_le r (s := Finset.univ)
  have hsymm (j : ι) : ‖inner ℂ (f j) r‖ = ‖inner ℂ r (f j)‖ :=
    norm_inner_symm (f j) r
  simp_rw [hsymm, he] at hb
  rw [hn] at hb
  exact hb

/-- Bessel’s inequality holds for almost every row of the kernel. -/
lemma sum_norm_kernelSection_sq_le_ae {ι : Type*} [Fintype ι]
    (L : MathPhys.L2 (E × E) ℂ (volume.prod volume))
    (f : ι → MathPhys.L2 E ℂ volume) (hf : Orthonormal ℂ f) :
    ∀ᵐ p ∂(volume : Measure E),
      (∑ j, ‖kernelSection L (f j) p‖ ^ 2) ≤ ∫ q, ‖L (p, q)‖ ^ 2 := by
  filter_upwards [memLp_kernelRow_ae L] with p hp
  exact sum_norm_integral_mul_sq_le f hf hp

/-- The squared images of an orthonormal family sum to at most the squared L² norm of the kernel. -/
theorem sum_norm_kernelOperator_sq_le {ι : Type*} [Fintype ι]
    (L : MathPhys.L2 (E × E) ℂ (volume.prod volume))
    (f : ι → MathPhys.L2 E ℂ volume) (hf : Orthonormal ℂ f) :
    (∑ j, ‖kernelOperator L (f j)‖ ^ 2) ≤ ‖L‖ ^ 2 := by
  have hi := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable L)).mp
    (Lp.memLp L)
  have hout (j : ι) : Integrable
      (fun p => ‖kernelOperator L (f j) p‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm
      (Lp.aestronglyMeasurable (kernelOperator L (f j)))).mp (Lp.memLp _)
  have he : (∑ j, ‖kernelOperator L (f j)‖ ^ 2) =
      ∫ p, ∑ j, ‖kernelOperator L (f j) p‖ ^ 2 := by
    simp_rw [MathPhys.L2.norm_sq (𝕜 := ℂ)]
    exact (integral_finsetSum Finset.univ (fun j _ => hout j)).symm
  rw [he]
  calc
    _ ≤ ∫ p, ∫ q, ‖L (p, q)‖ ^ 2 := by
      apply integral_mono_ae (integrable_finsetSum Finset.univ (fun j _ => hout j))
        hi.integral_prod_left
      have ha : ∀ᵐ p ∂(volume : Measure E), ∀ j : ι,
          kernelOperator L (f j) p = kernelSection L (f j) p :=
        ae_all_iff.mpr fun j => kernelOperator_ae L (f j)
      filter_upwards [ha, sum_norm_kernelSection_sq_le_ae L f hf] with p hp hb
      simpa only [hp] using hb
    _ = ∫ z, ‖L z‖ ^ 2 ∂((volume : Measure E).prod (volume : Measure E)) :=
      (integral_prod _ hi).symm
    _ = ‖L‖ ^ 2 := (MathPhys.L2.norm_sq (𝕜 := ℂ) L).symm

theorem sum_norm_kernelOperator_sq_le_integral {ι : Type*} [Fintype ι]
    (L : MathPhys.L2 (E × E) ℂ (volume.prod volume))
    (f : ι → MathPhys.L2 E ℂ volume) (hf : Orthonormal ℂ f) :
    (∑ j, ‖kernelOperator L (f j)‖ ^ 2) ≤ ∫ p, ∫ q, ‖L (p, q)‖ ^ 2 := by
  have hi := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable L)).mp
    (Lp.memLp L)
  rw [← integral_prod _ hi, ← MathPhys.L2.norm_sq (𝕜 := ℂ) L]
  exact sum_norm_kernelOperator_sq_le L f hf

/-- Uniform bound for finite subsets of an arbitrary orthonormal family. -/
theorem sum_norm_kernelOperator_sq_le_of_finset {ι : Type*}
    (L : MathPhys.L2 (E × E) ℂ (volume.prod volume))
    (f : ι → MathPhys.L2 E ℂ volume) (hf : Orthonormal ℂ f) (s : Finset ι) :
    (∑ j ∈ s, ‖kernelOperator L (f j)‖ ^ 2) ≤ ‖L‖ ^ 2 := by
  classical
  rw [← Finset.sum_attach]
  exact sum_norm_kernelOperator_sq_le L (fun j : s => f j) (hf.comp _ Subtype.val_injective)

/-- The squared column norms of an L² kernel are summable for any orthonormal family. -/
theorem summable_norm_kernelOperator_sq {ι : Type*}
    (L : MathPhys.L2 (E × E) ℂ (volume.prod volume))
    (f : ι → MathPhys.L2 E ℂ volume) (hf : Orthonormal ℂ f) :
    Summable (fun j => ‖kernelOperator L (f j)‖ ^ 2) :=
  summable_of_sum_le (fun _ => sq_nonneg _) (sum_norm_kernelOperator_sq_le_of_finset L f hf)

/-- The kernel norm controls the entire column sum. -/
theorem tsum_norm_kernelOperator_sq_le {ι : Type*}
    (L : MathPhys.L2 (E × E) ℂ (volume.prod volume))
    (f : ι → MathPhys.L2 E ℂ volume) (hf : Orthonormal ℂ f) :
    (∑' j, ‖kernelOperator L (f j)‖ ^ 2) ≤ ‖L‖ ^ 2 :=
  Real.tsum_le_of_sum_le (fun _ => sq_nonneg _) (sum_norm_kernelOperator_sq_le_of_finset L f hf)

end StrongCoupling.Analysis.Spectral
