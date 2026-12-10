module

public import MathPhys.Analysis.Fourier.Product
public import MathPhys.Analysis.Fourier.Modulation
public import MathPhys.Analysis.Measure.Shear

/-!
# Fourier transform of a spectator-dependent phase

Multiplication by `exp(i x · b(z))` becomes the shear
`u(p,z) ↦ u(p-b(z),z)` under the partial physical Fourier transform.
The proof uses the scalar modulation theorem on almost every Fubini
slice. All maps act on the complete L² spaces; the symbol `b` is merely
measurable and need not be bounded.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter

namespace MathPhys.L2

variable {V Z : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [MeasurableSpace Z] (ν : Measure Z) [SigmaFinite ν]

theorem productPhase_measurable (b : Z → V) (hb : Measurable b) :
    Measurable (fun p : V × Z => fourierPhase (-b p.2) p.1) := by
  have hc : Continuous (fun p : V × V => fourierPhase p.1 p.2) := by
    unfold fourierPhase
    fun_prop
  exact hc.measurable.comp ((hb.comp measurable_snd).neg.prodMk measurable_fst)

/-- The positive plane wave with a measurable spectator-dependent momentum. -/
def modulationProduct (b : Z → V) (hb : Measurable b) :
    Lp ℂ 2 ((volume : Measure V).prod ν) →L[ℂ] Lp ℂ 2 ((volume : Measure V).prod ν) :=
  boundedMultiplier (fun p => fourierPhase (-b p.2) p.1) (productPhase_measurable b hb)
    (Eventually.of_forall (fun p => (fourierPhase_norm (-b p.2) p.1).le))

omit [SigmaFinite ν] in
theorem modulationProduct_ae (b : Z → V) (hb : Measurable b)
    (u : Lp ℂ 2 ((volume : Measure V).prod ν)) :
    modulationProduct ν b hb u =ᵐ[volume.prod ν]
      fun p => fourierPhase (-b p.2) p.1 * u p :=
  (boundedMultiplier_ae _ _ _ u).symm

/-- The product phase acts as ordinary modulation on almost every first-variable slice. -/
theorem modulationProduct_slices (b : Z → V) (hb : Measurable b)
    (u : Lp ℂ 2 ((volume : Measure V).prod ν)) :
    ∀ᵐ z ∂ν, productSlices volume ν (modulationProduct ν b hb u) z =
      modulation (-b z) (productSlices volume ν u z) := by
  have hm := Measure.ae_ae_of_ae_prod
    (Measure.measurePreserving_swap.quasiMeasurePreserving.ae (modulationProduct_ae ν b hb u))
  filter_upwards [productSlices_ae volume ν (modulationProduct ν b hb u),
    productSlices_ae volume ν u, hm] with z hM hU hm
  apply Lp.ext
  filter_upwards [hM, hU, hm, modulation_ae (-b z) (productSlices volume ν u z)]
    with p hM hU hm ht
  change modulationProduct ν b hb u (p, z) = fourierPhase (-b z) p * u (p, z) at hm
  rw [← hM, hm, hU, ht]
  rfl

/-- The product shear is ordinary translation on almost every first-variable slice. -/
theorem shear_slices (b : Z → V) (hb : Measurable b)
    (u : Lp ℂ 2 ((volume : Measure V).prod ν)) :
    ∀ᵐ z ∂ν, productSlices volume ν (shear ν b hb u) z =
      translation (b z) (productSlices volume ν u z) := by
  have hs := Measure.ae_ae_of_ae_prod
    (Measure.measurePreserving_swap.quasiMeasurePreserving.ae (shear_ae ν b hb u))
  filter_upwards [productSlices_ae volume ν (shear ν b hb u),
    productSlices_ae volume ν u, hs] with z hS hU hs
  apply Lp.ext
  filter_upwards [hS, hs,
    (measurePreserving_sub_right (volume : Measure V) (b z)).quasiMeasurePreserving.ae hU,
    translation_ae (b z) (productSlices volume ν u z)] with p hS hs hU ht
  change shear ν b hb u (p, z) = u (p - b z, z) at hs
  exact hS.symm.trans (hs.trans (hU.trans ht.symm))

/-- The exact Fourier–shear identity on the complete product L² space. -/
theorem partialFourier_modulationProduct (b : Z → V) (hb : Measurable b)
    (u : Lp ℂ 2 ((volume : Measure V).prod ν)) :
    partialFourier ν (modulationProduct ν b hb u) = shear ν b hb (partialFourier ν u) := by
  apply (productSlices volume ν).injective
  rw [partialFourier_slices]
  have hs := shear_slices ν b hb (partialFourier ν u)
  rw [partialFourier_slices] at hs
  let F := (physicalFourier V ℂ).toContinuousLinearEquiv.toContinuousLinearMap
  apply Lp.ext
  filter_upwards [F.coeFn_compLp (productSlices volume ν (modulationProduct ν b hb u)),
    modulationProduct_slices ν b hb u, hs, F.coeFn_compLp (productSlices volume ν u)]
    with z hf hm hs hu
  rw [hf, hm, hs, hu]
  change physicalFourier V ℂ (modulation (-b z) (productSlices volume ν u z)) =
    translation (b z) (physicalFourier V ℂ (productSlices volume ν u z))
  simpa only [neg_neg] using physicalFourier_modulation (-b z) (productSlices volume ν u z)

end MathPhys.L2
