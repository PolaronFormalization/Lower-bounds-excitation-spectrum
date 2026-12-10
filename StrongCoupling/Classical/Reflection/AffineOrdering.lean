module

public import StrongCoupling.Analysis.Sobolev.RealIsometries
public import StrongCoupling.Classical.Functional.Basic
public import StrongCoupling.Classical.Minimizers.Translation
public import StrongCoupling.Classical.Reflection.NormalOrdering
public import StrongCoupling.Classical.Reflection.StrictPositivity

/-!
# Reflection ordering across affine planes

Translate the plane to the origin and use continuity to upgrade the almost-
everywhere reflection order to a pointwise statement.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2
open StrongCoupling.Analysis.Sobolev StrongCoupling.Analysis.Riesz

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open MeasureTheory Filter Set
open scoped InnerProductSpace
namespace StrongCoupling.Pekar

theorem affine_ordering_of_real_minimizer
    (n : ℝ³) (hn : ‖n‖ = 1) (b : ℝ)
    (u : RealWeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy (RealWeakSpace.toComplex u) = massEnergy 1)
    (ψ : ℝ³ → ℝ) (hψ : Continuous ψ) (hψpos : ∀ x, 0 ≤ ψ x)
    (hrep : u.val (MultiIndex.zero 1) =ᵐ[volume] fun x => (ψ x : ℂ)) :
    (∀ x ∈ affinePositiveHalfSpace n b, ψ (halfSpaceReflection n b x) ≤ ψ x) ∨
      (∀ x ∈ affinePositiveHalfSpace n b, ψ x ≤ ψ (halfSpaceReflection n b x)) := by
  let c : ℝ³ := b • n
  let v := realTranslation 1 (-c) u
  let φ : ℝ³ → ℝ := fun x => ψ (x + c)
  have hm : ‖v.val (MultiIndex.zero 1)‖ ^ 2 = 1 := by
    change ‖(realTranslation 1 (-c) u).val (MultiIndex.zero 1)‖ ^ 2 = 1
    rw [realTranslation_coordinate, (lpTranslation 2 (-c)).norm_map]
    exact hmass
  have he : electronEnergy (RealWeakSpace.toComplex v) = massEnergy 1 := by
    have ht := electronEnergy_translate (-c) (RealWeakSpace.toComplex u)
    change electronEnergy (RealWeakSpace.toComplex v) =
      electronEnergy (RealWeakSpace.toComplex u) at ht
    exact ht.trans henergy
  have hφ : Continuous φ := hψ.comp (continuous_id.add continuous_const)
  have hφpos (x : ℝ³) : 0 ≤ φ x := hψpos _
  have hφrep : v.val (MultiIndex.zero 1) =ᵐ[volume] fun x => (φ x : ℂ) := by
    have hr := (measurePreserving_sub_right (volume : Measure ℝ³)
      (-c)).quasiMeasurePreserving.ae hrep
    filter_upwards [realTranslation_coordinate_ae 1 (-c) u
      (MultiIndex.zero 1), hr] with x ht hr
    change v.val (MultiIndex.zero 1) x = _
    rw [ht]
    simpa only [sub_neg_eq_add] using hr
  have hsign := normal_ordering_of_real_minimizer n hn v hm he φ hφ hφpos hφrep
  have hside (x : ℝ³) (hx : x ∈ affinePositiveHalfSpace n b) :
      x - c ∈ affinePositiveHalfSpace n 0 := by
    change 0 < inner ℝ n (x - b • n)
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hn]
    change b < inner ℝ n x at hx
    simpa only [one_pow, mul_one, sub_pos] using hx
  rcases hsign with hleft | hright
  · left
    intro x hx
    have ht := hleft (x - c) (hside x hx)
    simpa only [φ, c, sub_add_cancel, halfSpaceReflection_apply] using ht
  · right
    intro x hx
    have ht := hright (x - c) (hside x hx)
    simpa only [φ, c, sub_add_cancel, halfSpaceReflection_apply] using ht

/-- The continuous positive representative of a minimizer is ordered with its reflection
on each half-space. -/
theorem minimizerRepresentative_halfSpace_ordering
    (n : ℝ³) (hn : ‖n‖ = 1) (b : ℝ)
    (u : RealWeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy (RealWeakSpace.toComplex u) = massEnergy 1)
    (hpos : ∀ᵐ x ∂volume, 0 ≤ (u.val (MultiIndex.zero 1) x).re) :
    (∀ x ∈ affinePositiveHalfSpace n b,
      (minimizerRepresentative (RealWeakSpace.toComplex u) (halfSpaceReflection n b x)).re ≤
        (minimizerRepresentative (RealWeakSpace.toComplex u) x).re) ∨
      (∀ x ∈ affinePositiveHalfSpace n b,
        (minimizerRepresentative (RealWeakSpace.toComplex u) x).re ≤
          (minimizerRepresentative (RealWeakSpace.toComplex u) (halfSpaceReflection n b x)).re) := by
  let f := RealWeakSpace.toComplex u
  have hreal := RealWeakSpace.coordinate_ae_real u (MultiIndex.zero 1)
  apply affine_ordering_of_real_minimizer n hn b u hmass henergy
    (fun x => (minimizerRepresentative f x).re)
    (Complex.continuous_re.comp (continuous_minimizerRepresentative f))
    (fun x => (minimizerRepresentative_re_pos f hmass hreal hpos x).le)
  filter_upwards [minimizerRepresentative_ae f hmass henergy] with x hx
  change u.val (MultiIndex.zero 1) x = _
  change u.val (MultiIndex.zero 1) x = minimizerRepresentative f x at hx
  rw [hx]
  have hi := minimizerRepresentative_im f hmass hreal hpos x
  apply Complex.ext <;> simp [hi]

end StrongCoupling.Pekar

end
