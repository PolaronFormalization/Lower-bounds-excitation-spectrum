module

public import Mathlib.Analysis.InnerProductSpace.Subspace

/-!
# Series in an orthonormal family

Square summability of the coefficients gives convergence in a complete
inner product space and an exact norm identity. For a total family this
also gives reconstruction and Parseval's identity.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Finset Filter
open scoped Topology InnerProductSpace

namespace StrongCoupling.Analysis.Spectral

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  {e : ι → H}

/-- Pythagoras for a finite orthogonal projection. -/
theorem norm_sub_projection_sq (he : Orthonormal 𝕜 e) (s : Finset ι) (x : H) :
    ‖x - ∑ i ∈ s, ⟪e i, x⟫_𝕜 • e i‖ ^ 2 =
      ‖x‖ ^ 2 - ∑ i ∈ s, ‖⟪e i, x⟫_𝕜‖ ^ 2 := by
  have h₂ : (∑ i ∈ s, ∑ j ∈ s,
      ⟪e i, x⟫_𝕜 * ⟪x, e j⟫_𝕜 * ⟪e j, e i⟫_𝕜) =
      ∑ k ∈ s, ⟪e k, x⟫_𝕜 * ⟪x, e k⟫_𝕜 := he.inner_left_right_finset
  have h₃ (z : 𝕜) : RCLike.re (z * (starRingEnd 𝕜) z) = ‖z‖ ^ 2 := by
    simp only [RCLike.mul_conj]
    norm_cast
  rw [@norm_sub_sq 𝕜, sub_add]
  simp only [@InnerProductSpace.norm_sq_eq_re_inner 𝕜 H, inner_sum, sum_inner]
  simp only [inner_smul_right, two_mul, inner_smul_left, inner_conj_symm, ← mul_assoc, h₂,
    add_sub_cancel_right, sub_right_inj]
  simp only [map_sum, ← inner_conj_symm x, ← h₃]

variable [CompleteSpace H]

/-- Square-summable coefficients give a convergent Hilbert-space series. -/
theorem summable_orthonormalSeries (he : Orthonormal 𝕜 e) (b : ι → 𝕜)
    (hb : Summable (fun i => ‖b i‖ ^ 2)) : Summable (fun i => b i • e i) := by
  exact (he.orthogonalFamily.summable_iff_norm_sq_summable b).mpr hb

/-- The exact squared norm of that series, without a totality assumption. -/
theorem norm_orthonormalSeries_sq (he : Orthonormal 𝕜 e) (b : ι → 𝕜)
    (hb : Summable (fun i => ‖b i‖ ^ 2)) :
    ‖∑' i, b i • e i‖ ^ 2 = ∑' i, ‖b i‖ ^ 2 := by
  have hs := summable_orthonormalSeries he b hb
  have ht := (continuous_norm.tendsto (∑' i, b i • e i)).pow 2 |>.comp hs.hasSum
  have hf : (fun s : Finset ι => ‖∑ i ∈ s, b i • e i‖ ^ 2) =
      (fun s : Finset ι => ∑ i ∈ s, ‖b i‖ ^ 2) := by
    funext s
    exact he.orthogonalFamily.norm_sum b s
  change Tendsto (fun s : Finset ι => ‖∑ i ∈ s, b i • e i‖ ^ 2) _ _ at ht
  rw [hf] at ht
  exact tendsto_nhds_unique ht hb.hasSum

/-- A total orthonormal family reconstructs every vector by its Fourier series. -/
theorem orthonormalSeries_eq_of_total (he : Orthonormal 𝕜 e)
    (htotal : ∀ y : H, (∀ i, ⟪e i, y⟫_𝕜 = 0) → y = 0) (x : H) :
    (∑' i, ⟪e i, x⟫_𝕜 • e i) = x := by
  classical
  have hs := summable_orthonormalSeries he (fun i => ⟪e i, x⟫_𝕜)
    (he.inner_products_summable x)
  have hcoord (i : ι) : ⟪e i, ∑' j, ⟪e j, x⟫_𝕜 • e j⟫_𝕜 = ⟪e i, x⟫_𝕜 := by
    have ht := ((innerSL 𝕜 (e i)).continuous.tendsto _).comp hs.hasSum
    have hi : ∀ᶠ s : Finset ι in atTop,
        ⟪e i, ∑ j ∈ s, ⟪e j, x⟫_𝕜 • e j⟫_𝕜 = ⟪e i, x⟫_𝕜 := by
      filter_upwards [eventually_ge_atTop ({i} : Finset ι)] with s hs
      exact he.inner_right_sum _ (hs (by simp))
    exact tendsto_nhds_unique ht (tendsto_const_nhds.congr' (Filter.EventuallyEq.symm hi))
  have hz := htotal (x - ∑' i, ⟪e i, x⟫_𝕜 • e i) (fun i => by rw [inner_sub_right, hcoord]; simp)
  exact (sub_eq_zero.mp hz).symm

/-- Parseval's norm identity under precisely the same totality condition. -/
theorem parseval_of_total (he : Orthonormal 𝕜 e)
    (htotal : ∀ y : H, (∀ i, ⟪e i, y⟫_𝕜 = 0) → y = 0) (x : H) :
    ‖x‖ ^ 2 = ∑' i, ‖⟪e i, x⟫_𝕜‖ ^ 2 := by
  calc
    ‖x‖ ^ 2 = ‖∑' i, ⟪e i, x⟫_𝕜 • e i‖ ^ 2 :=
      congrArg (fun y : H => ‖y‖ ^ 2) (orthonormalSeries_eq_of_total he htotal x).symm
    _ = _ := norm_orthonormalSeries_sq he _ (he.inner_products_summable x)

end StrongCoupling.Analysis.Spectral
