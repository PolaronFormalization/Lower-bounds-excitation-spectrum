module

public import MathPhys.Analysis.Measure.L2
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Translation by a measurable spectator variable

For a measurable momentum-valued function `b(z)`, the shear
`(p,z) ↦ (p-b(z),z)` preserves the product of Lebesgue measure and the
spectator measure. Pullback by this shear is therefore a unitary on L².
Its inverse adds `b(z)`. No boundedness of the momentum shift is required.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter

namespace MathPhys.L2

variable {V Z H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [MeasurableSpace Z] (ν : Measure Z) [SigmaFinite ν]
  [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- Translation of the first variable by a spectator-dependent momentum. -/
def shearCoordinates (b : Z → V) (hb : Measurable b) : V × Z ≃ᵐ V × Z where
  toFun := fun p => (p.1 - b p.2, p.2)
  invFun := fun p => (p.1 + b p.2, p.2)
  left_inv := fun p => by simp
  right_inv := fun p => by simp
  measurable_toFun := (measurable_fst.sub (hb.comp measurable_snd)).prodMk measurable_snd
  measurable_invFun := (measurable_fst.add (hb.comp measurable_snd)).prodMk measurable_snd

@[simp] theorem shearCoordinates_apply (b : Z → V) (hb : Measurable b) (p : V × Z) :
    shearCoordinates b hb p = (p.1 - b p.2, p.2) := rfl

/-- The shear preserves product measure even when the shift is unbounded. -/
theorem shear_preserving (b : Z → V) (hb : Measurable b) :
    MeasurePreserving (shearCoordinates b hb) ((volume : Measure V).prod ν)
      ((volume : Measure V).prod ν) := by
  have hs : MeasurePreserving (fun p : Z × V => (p.1, p.2 - b p.1))
      (ν.prod (volume : Measure V)) (ν.prod volume) :=
    (MeasurePreserving.id ν).skew_product
      (measurable_snd.sub (hb.comp measurable_fst))
      (Eventually.of_forall (fun z => (measurePreserving_sub_right volume (b z)).map_eq))
  exact Measure.measurePreserving_swap.comp (hs.comp Measure.measurePreserving_swap)

/-- The isometric shear pullback. -/
def shearMap (b : Z → V) (hb : Measurable b) :
    Lp H 2 ((volume : Measure V).prod ν) →ₗᵢ[ℂ] Lp H 2 ((volume : Measure V).prod ν) :=
  Lp.compMeasurePreservingₗᵢ ℂ (shearCoordinates b hb) (shear_preserving ν b hb)

theorem shearMap_ae (b : Z → V) (hb : Measurable b)
    (u : Lp H 2 ((volume : Measure V).prod ν)) :
    shearMap ν b hb u =ᵐ[volume.prod ν] fun p => u (p.1 - b p.2, p.2) :=
  Lp.coeFn_compMeasurePreserving u (shear_preserving ν b hb)

theorem shearMap_inverse (b : Z → V) (hb : Measurable b)
    (u : Lp H 2 ((volume : Measure V).prod ν)) :
    shearMap ν b hb (shearMap ν (fun z => -b z) hb.neg u) = u := by
  apply Lp.ext
  filter_upwards [shearMap_ae ν b hb (shearMap ν (fun z => -b z) hb.neg u),
    (shear_preserving ν b hb).quasiMeasurePreserving.ae
      (shearMap_ae ν (fun z => -b z) hb.neg u)] with p hout hin
  simp only [shearCoordinates_apply] at hin
  rw [hout, hin]
  simp

/-- The actual L² unitary implementing the spectator-dependent momentum shift. -/
def shear (b : Z → V) (hb : Measurable b) :
    Lp H 2 ((volume : Measure V).prod ν) ≃ₗᵢ[ℂ] Lp H 2 ((volume : Measure V).prod ν) :=
  LinearIsometryEquiv.ofSurjective (shearMap ν b hb)
    (fun u => ⟨shearMap ν (fun z => -b z) hb.neg u, shearMap_inverse ν b hb u⟩)

theorem shear_ae (b : Z → V) (hb : Measurable b)
    (u : Lp H 2 ((volume : Measure V).prod ν)) :
    shear ν b hb u =ᵐ[volume.prod ν] fun p => u (p.1 - b p.2, p.2) :=
  shearMap_ae ν b hb u

end MathPhys.L2
