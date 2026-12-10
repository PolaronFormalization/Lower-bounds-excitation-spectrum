module

public import StrongCoupling.Classical.Minimizers.Cubes
public import StrongCoupling.Classical.Functional.Basic
public import StrongCoupling.Analysis.Sobolev.Translation

/-!
# Translating a Pekar state

The Coulomb pairing and the gradient norm are translation invariant. A
translation by the negative lower corner carries the mass of a chosen
lattice cube to the unit cube at the origin.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Set
open StrongCoupling.Analysis.Sobolev StrongCoupling.Analysis.Riesz

namespace StrongCoupling.Pekar

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

lemma electronDensity_translate_ae (a : ℝ³) (u : WeakSpace 1) :
    electronDensity (translate 1 a u) =ᵐ[volume] fun x => electronDensity u (x - a) := by
  filter_upwards [lpTranslation_ae 2 a (u.val (MultiIndex.zero 1))] with x hx
  change ‖lpTranslation 2 a (u.val (MultiIndex.zero 1)) x‖ ^ 2 =
    ‖u.val (MultiIndex.zero 1) (x - a)‖ ^ 2
  rw [hx]

/-- Translation covariance follows directly by changing variables in the Riesz integral. -/
theorem optimalField_translate (a : ℝ³) (u : WeakSpace 1) :
    optimalField (translate 1 a u) = lpTranslation 2 a (optimalField u) := by
  apply Lp.ext
  have hp := measurePreserving_sub_right (volume : Measure ℝ³) a
  have he : MeasurableEmbedding (fun x : ℝ³ => x - a) := by
    simpa only [Homeomorph.coe_addRight, sub_eq_add_neg] using
      (Homeomorph.addRight (-a)).measurableEmbedding
  filter_upwards [optimalField_ae (translate 1 a u), lpTranslation_ae 2 a (optimalField u),
    hp.quasiMeasurePreserving.ae (optimalField_ae u)] with x h₁ h₂ h₃
  change optimalField u (x - a) = _ at h₃
  rw [h₁, h₂, h₃]
  apply congrArg Complex.ofReal
  refine Eq.trans ?_ (hp.integral_comp he (fun y => rieszKernel (x - a - y) * electronDensity u y))
  apply integral_congr_ae
  filter_upwards [electronDensity_translate_ae a u] with y hy
  rw [hy, sub_sub_sub_cancel_right]

lemma norm_optimalField_translate_sq (a : ℝ³) (u : WeakSpace 1) :
    ‖optimalField (translate 1 a u)‖ ^ 2 = ‖optimalField u‖ ^ 2 := by
  rw [optimalField_translate, LinearIsometry.norm_map]

lemma electronEnergy_translate (a : ℝ³)
    (u : WeakSpace 1) :
    electronEnergy (translate 1 a u) = electronEnergy u := by
  have hg : gradientNorm (translate 1 a u) = gradientNorm u := by
    unfold gradientNorm
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [translate_coordinate, (lpTranslation 2 a).norm_map]
  unfold electronEnergy
  rw [hg, norm_optimalField_translate_sq]

lemma mem_latticeCube_add_corner (a : Fin 3 → ℤ) (x : ℝ³) :
    x ∈ latticeCube 0 ↔ x + latticeCorner a ∈ latticeCube a := by
  change (∀ j : Fin 3, ((0 : ℤ) : ℝ) ≤ x j ∧ x j < ((0 : ℤ) : ℝ) + 1) ↔ _
  simp only [Int.cast_zero, zero_add, latticeCube, mem_ofPred_eq,
    PiLp.add_apply, latticeCorner_apply]
  constructor
  · intro hx j
    constructor <;> linarith [(hx j).1, (hx j).2]
  · intro hx j
    constructor <;> linarith [(hx j).1, (hx j).2]

/-- Translation by the negative corner moves the concentrated cube to the
unit cube at the origin, preserving its mass. -/
theorem integral_mass_translate_corner (a : Fin 3 → ℤ) (u : WeakSpace 1) :
    (∫ x in latticeCube 0,
      ‖(translate 1 (-latticeCorner a) u).val (MultiIndex.zero 1) x‖ ^ 2) =
    ∫ x in latticeCube a, ‖u.val (MultiIndex.zero 1) x‖ ^ 2 := by
  let c := latticeCorner a
  have hae := lpTranslation_ae 2 (-c) (u.val (MultiIndex.zero 1))
  have he : (∫ x in latticeCube 0,
      ‖(translate 1 (-c) u).val (MultiIndex.zero 1) x‖ ^ 2) =
      ∫ x in latticeCube 0, ‖u.val (MultiIndex.zero 1) (x + c)‖ ^ 2 := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae hae] with x hx
    change ‖lpTranslation 2 (-c) (u.val (MultiIndex.zero 1)) x‖ ^ 2 = _
    rw [hx, sub_neg_eq_add]
  rw [he, ← integral_indicator (measurableSet_latticeCube 0),
    ← integral_indicator (measurableSet_latticeCube a)]
  have hid (x : ℝ³) :
      (latticeCube 0).indicator (fun y => ‖u.val (MultiIndex.zero 1) (y + c)‖ ^ 2) x =
      (latticeCube a).indicator (fun y => ‖u.val (MultiIndex.zero 1) y‖ ^ 2) (x + c) := by
    by_cases hx : x ∈ latticeCube 0
    · rw [indicator_of_mem hx, indicator_of_mem ((mem_latticeCube_add_corner a x).mp hx)]
    · rw [indicator_of_notMem hx,
        indicator_of_notMem (fun h => hx ((mem_latticeCube_add_corner a x).mpr h))]
  simp_rw [hid]
  apply (measurePreserving_add_right (volume : Measure ℝ³) c).integral_comp
  exact (Homeomorph.addRight c).measurableEmbedding

end StrongCoupling.Pekar
