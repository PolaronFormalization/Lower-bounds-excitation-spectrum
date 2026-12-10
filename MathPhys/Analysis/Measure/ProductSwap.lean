module

public import MathPhys.Analysis.Measure.ProductAE

/-!
# Interchanging L² variables

Swapping the two factors of a product measure gives a unitary. Composing
with the Fubini unitaries interchanges the order of two Bochner L² spaces.
On elementary scalar tensors this simply interchanges the two factors.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace MathPhys.L2

variable {Y Z H : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (μ : Measure Y) (ν : Measure Z) [SigmaFinite μ] [SigmaFinite ν]

/-- Pullback by swapping the two product variables. -/
def swapProductMap : Lp H 2 (μ.prod ν) →ₗᵢ[ℂ] Lp H 2 (ν.prod μ) :=
  Lp.compMeasurePreservingₗᵢ ℂ Prod.swap Measure.measurePreserving_swap

omit [CompleteSpace H] in
theorem swapProductMap_ae (u : Lp H 2 (μ.prod ν)) :
    swapProductMap μ ν u =ᵐ[ν.prod μ] fun p => u (p.2, p.1) :=
  Lp.coeFn_compMeasurePreserving u Measure.measurePreserving_swap

omit [CompleteSpace H] in
theorem swapProductMap_inverse (u : Lp H 2 (ν.prod μ)) :
    swapProductMap μ ν (swapProductMap ν μ u) = u := by
  apply Lp.ext
  filter_upwards [swapProductMap_ae μ ν (swapProductMap ν μ u),
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae (swapProductMap_ae ν μ u)]
    with p hout hin
  exact hout.trans hin

/-- The unitary interchanging product-measure variables. -/
def swapProduct : Lp H 2 (μ.prod ν) ≃ₗᵢ[ℂ] Lp H 2 (ν.prod μ) :=
  LinearIsometryEquiv.ofSurjective (swapProductMap μ ν)
    (fun u => ⟨swapProductMap ν μ u, swapProductMap_inverse μ ν u⟩)

omit [CompleteSpace H] in
theorem swapProduct_ae (u : Lp H 2 (μ.prod ν)) :
    swapProduct μ ν u =ᵐ[ν.prod μ] fun p => u (p.2, p.1) := swapProductMap_ae μ ν u

/-- Product functions viewed as L² slices in their first variable. -/
def productSlices : Lp H 2 (μ.prod ν) ≃ₗᵢ[ℂ] Lp (Lp H 2 μ) 2 ν :=
  (swapProduct μ ν).trans (product ν μ).symm

theorem productSlices_ae (u : Lp H 2 (μ.prod ν)) :
    ∀ᵐ z ∂ν, (fun y => u (y, z)) =ᵐ[μ] (productSlices μ ν u z : Y → H) := by
  have hs := Measure.ae_ae_of_ae_prod (swapProduct_ae μ ν u)
  filter_upwards [hs, product_symm_ae ν μ (swapProduct μ ν u)] with z hz hp
  filter_upwards [hz, hp] with y hy hyp
  exact hy.symm.trans hyp

/-- Interchanging the order of two Bochner L² spaces. -/
def reverseProduct : Lp (Lp H 2 ν) 2 μ ≃ₗᵢ[ℂ] Lp (Lp H 2 μ) 2 ν :=
  ((product μ ν).trans (swapProduct μ ν)).trans (product ν μ).symm

theorem product_reverse (u : Lp (Lp H 2 ν) 2 μ) :
    product ν μ (reverseProduct μ ν u) = swapProduct μ ν (product μ ν u) :=
  (product ν μ).apply_symm_apply _

theorem productSlices_product (u : Lp (Lp H 2 ν) 2 μ) :
    productSlices μ ν (product μ ν u) = reverseProduct μ ν u := rfl

theorem reverseProduct_tensor (f : Lp ℂ 2 μ) (v : Lp ℂ 2 ν) :
    reverseProduct μ ν ((ContinuousLinearMap.toSpanSingleton ℂ v).compLp f) =
      (ContinuousLinearMap.toSpanSingleton ℂ f).compLp v := by
  apply (product ν μ).injective
  rw [product_reverse, product_tensor, product_tensor]
  apply Lp.ext
  filter_upwards [swapProduct_ae μ ν (tensor f v), tensor_ae v f,
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae (tensor_ae f v)]
    with p hs ht hu
  simp only [Prod.swap] at hu
  rw [hs, hu, ht]
  exact mul_comm _ _

end MathPhys.L2
