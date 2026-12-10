module

public import MathPhys.Analysis.Fourier.Map
public import MathPhys.Analysis.Measure.ProductSwap

/-!
# Fourier transform with a spectator variable

The Fourier transform on Hilbert-valued L² agrees, after Fubini
interchange, with the scalar Fourier transform on almost every slice.
Consequently the partial Fourier transform on a product space is a
genuine unitary with an exact slice description.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace MathPhys.L2

variable {V Z : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [MeasurableSpace Z] (ν : Measure Z) [SigmaFinite ν]

/-- Fourier transform in the first variable is scalar Fourier transform on each reversed slice. -/
theorem reverseProduct_fourier (u : Lp (Lp ℂ 2 ν) 2 (volume : Measure V)) :
    reverseProduct volume ν (physicalFourier V (Lp ℂ 2 ν) u) =
      (physicalFourier V ℂ).toContinuousLinearEquiv.toContinuousLinearMap.compLp
        (reverseProduct volume ν u) := by
  let F := (physicalFourier V ℂ).toContinuousLinearEquiv.toContinuousLinearMap
  apply Lp.induction (p := 2) (μ := (volume : Measure V)) (by norm_num)
    (fun u => reverseProduct volume ν (physicalFourier V (Lp ℂ 2 ν) u) =
      F.compLp (reverseProduct volume ν u)) ?_ ?_
    (isClosed_eq ((reverseProduct volume ν).continuous.comp (physicalFourier V (Lp ℂ 2 ν)).continuous)
      ((F.compLpL 2 ν).continuous.comp (reverseProduct volume ν).continuous)) u
  · intro v A hA hAf
    let f : Lp ℂ 2 (volume : Measure V) := indicatorConstLp 2 hA hAf.ne 1
    have he : indicatorConstLp 2 hA hAf.ne v =
        (ContinuousLinearMap.toSpanSingleton ℂ v).compLp f := by
      apply Lp.ext
      filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hA) (hμs := hAf.ne) (c := v),
        (ContinuousLinearMap.toSpanSingleton ℂ v).coeFn_compLp f,
        indicatorConstLp_coeFn (p := 2) (hs := hA) (hμs := hAf.ne) (c := (1 : ℂ))]
        with x hv ht hf
      rw [hv, ht]
      change A.indicator (fun _ => v) x = f x • v
      change (indicatorConstLp 2 hA hAf.ne (1 : ℂ)) x = _ at hf
      rw [hf]
      by_cases hx : x ∈ A <;> simp [hx]
    change reverseProduct volume ν (physicalFourier V (Lp ℂ 2 ν) (indicatorConstLp 2 hA hAf.ne v)) =
      F.compLp (reverseProduct volume ν (indicatorConstLp 2 hA hAf.ne v))
    rw [he, physicalFourier_map, reverseProduct_tensor, reverseProduct_tensor]
    apply Lp.ext
    filter_upwards [(ContinuousLinearMap.toSpanSingleton ℂ (physicalFourier V ℂ f)).coeFn_compLp v,
      F.coeFn_compLp ((ContinuousLinearMap.toSpanSingleton ℂ f).compLp v),
      (ContinuousLinearMap.toSpanSingleton ℂ f).coeFn_compLp v] with z h₁ h₂ h₃
    rw [h₁, h₂, h₃]
    change (v z) • physicalFourier V ℂ f = F ((v z) • f)
    rw [map_smul]
    rfl
  · intro f g _ _ _ hf hg
    rw [map_add, map_add, map_add]
    change _ = (F.compLpL 2 ν) (_ + _)
    rw [map_add, hf, hg]
    rfl

/-- The unitary Fourier transform in the first product variable only. -/
def partialFourier : Lp ℂ 2 ((volume : Measure V).prod ν) ≃ₗᵢ[ℂ]
    Lp ℂ 2 ((volume : Measure V).prod ν) :=
  (((product volume ν).symm).trans (physicalFourier V (Lp ℂ 2 ν))).trans (product volume ν)

theorem partialFourier_product (u : Lp (Lp ℂ 2 ν) 2 (volume : Measure V)) :
    partialFourier ν (product volume ν u) = product volume ν (physicalFourier V (Lp ℂ 2 ν) u) := by
  change product volume ν (physicalFourier V (Lp ℂ 2 ν) ((product volume ν).symm (product volume ν u))) = _
  rw [LinearIsometryEquiv.symm_apply_apply]

/-- The partial transform is scalar Fourier transform on almost every first-variable slice. -/
theorem partialFourier_slices (u : Lp ℂ 2 ((volume : Measure V).prod ν)) :
    productSlices volume ν (partialFourier ν u) =
      (physicalFourier V ℂ).toContinuousLinearEquiv.toContinuousLinearMap.compLp
        (productSlices volume ν u) := by
  have h := reverseProduct_fourier ν ((product volume ν).symm u)
  change productSlices volume ν
    (product volume ν (physicalFourier V (Lp ℂ 2 ν) ((product volume ν).symm u))) = _
  rw [productSlices_product, h]
  have he := productSlices_product (volume : Measure V) ν ((product volume ν).symm u)
  rw [LinearIsometryEquiv.apply_symm_apply] at he
  rw [← he]

end MathPhys.L2
