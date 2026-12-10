module

public import MathPhys.Analysis.Measure.Multiplier
public import StrongCoupling.Analysis.Riesz
public import StrongCoupling.Analysis.Sobolev
public import StrongCoupling.Analysis.Sobolev.Modulus
public import StrongCoupling.Analysis.Sobolev.Reflection
public import StrongCoupling.Analysis.Sobolev.ReflectionIntegral
public import StrongCoupling.Analysis.Sobolev.WeakGraph
public import StrongCoupling.Classical.Decay.Comparison
public import StrongCoupling.Classical.Functional.Basic
public import StrongCoupling.Classical.Functional.Polarization
public import StrongCoupling.Classical.Reflection.AffineOrdering
public import StrongCoupling.Classical.Reflection.StrictPositivity

/-!
# Radial symmetry from reflection inequalities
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

def minimizerDensityRepresentative (u : RealWeakSpace 1)
    (x : ℝ³) : ℝ :=
  ‖minimizerRepresentative (RealWeakSpace.toComplex u) x‖ ^ 2

def minimizerBarycenter (u : RealWeakSpace 1) : ℝ³ :=
  ∫ x, minimizerDensityRepresentative u x • x

lemma minimizerDensityRepresentative_continuous (u : RealWeakSpace 1) :
    Continuous (minimizerDensityRepresentative u) :=
  (continuous_minimizerRepresentative (RealWeakSpace.toComplex u)).norm.pow 2

lemma minimizerDensityRepresentative_integrable (u : RealWeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy (RealWeakSpace.toComplex u) = massEnergy 1)
    (hpos : ∀ᵐ x ∂volume, 0 ≤ (u.val (MultiIndex.zero 1) x).re) :
    Integrable (minimizerDensityRepresentative u) volume := by
  change Integrable (fun x : ℝ³ =>
    ‖minimizerRepresentative (RealWeakSpace.toComplex u) x‖ ^ 2) volume
  simpa only [pow_zero, one_mul] using
    integrable_real_minimizer_polynomial_moment u hmass henergy hpos 0

lemma minimizerDensityRepresentative_mass (u : RealWeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy (RealWeakSpace.toComplex u) = massEnergy 1) :
    (∫ x, minimizerDensityRepresentative u x) = 1 := by
  have hnorm := hmass
  rw [MathPhys.L2.norm_sq (𝕜 := ℂ)] at hnorm
  calc
    (∫ x, minimizerDensityRepresentative u x) =
        ∫ x, ‖u.val (MultiIndex.zero 1) x‖ ^ 2 := by
      apply integral_congr_ae
      filter_upwards [minimizerRepresentative_ae
        (RealWeakSpace.toComplex u) hmass henergy] with x hx
      change u.val (MultiIndex.zero 1) x = _ at hx
      exact congrArg (fun z : ℂ => ‖z‖ ^ 2) hx.symm
    _ = 1 := hnorm

theorem integrable_minimizer_first_moment (u : RealWeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy (RealWeakSpace.toComplex u) = massEnergy 1)
    (hpos : ∀ᵐ x ∂volume, 0 ≤ (u.val (MultiIndex.zero 1) x).re) :
    Integrable (fun x : ℝ³ =>
      minimizerDensityRepresentative u x • x) volume := by
  have hm := integrable_real_minimizer_polynomial_moment u hmass henergy hpos 1
  have hc := (minimizerDensityRepresentative_continuous u).smul continuous_id
  apply (integrable_norm_iff hc.aestronglyMeasurable).mp
  change Integrable (fun x : ℝ³ =>
    ‖minimizerDensityRepresentative u x • x‖) volume
  have he : (fun x : ℝ³ =>
      ‖minimizerDensityRepresentative u x • x‖) =
      fun x => ‖x‖ * minimizerDensityRepresentative u x := by
    funext x
    rw [norm_smul, Real.norm_of_nonneg
      (show 0 ≤ minimizerDensityRepresentative u x from sq_nonneg _)]
    exact mul_comm _ _
  rw [he]
  simpa only [pow_one, minimizerDensityRepresentative] using hm

theorem integrable_centered_normal_moment (u : RealWeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy (RealWeakSpace.toComplex u) = massEnergy 1)
    (hpos : ∀ᵐ x ∂volume, 0 ≤ (u.val (MultiIndex.zero 1) x).re)
    (n : ℝ³) :
    Integrable (fun x => ⟪n, x - minimizerBarycenter u⟫_ℝ *
      minimizerDensityRepresentative u x) volume := by
  have hv := integrable_minimizer_first_moment u hmass henergy hpos
  have hρ := minimizerDensityRepresentative_integrable u hmass henergy hpos
  have ht := ((innerSL ℝ n).integrable_comp hv).sub
    (hρ.const_mul ⟪n, minimizerBarycenter u⟫_ℝ)
  refine ht.congr (Eventually.of_forall ?_)
  intro x
  change ⟪n, minimizerDensityRepresentative u x • x⟫_ℝ -
    ⟪n, minimizerBarycenter u⟫_ℝ * minimizerDensityRepresentative u x =
      ⟪n, x - minimizerBarycenter u⟫_ℝ * minimizerDensityRepresentative u x
  simp only [real_inner_smul_right, inner_sub_right]
  ring

set_option maxHeartbeats 800000 in
theorem centered_normal_moment_eq_zero (u : RealWeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy (RealWeakSpace.toComplex u) = massEnergy 1)
    (hpos : ∀ᵐ x ∂volume, 0 ≤ (u.val (MultiIndex.zero 1) x).re)
    (n : ℝ³) :
    (∫ x, ⟪n, x - minimizerBarycenter u⟫_ℝ *
      minimizerDensityRepresentative u x) = 0 := by
  have hv := integrable_minimizer_first_moment u hmass henergy hpos
  have hρ := minimizerDensityRepresentative_integrable u hmass henergy hpos
  have ht := (innerSL ℝ n).integral_comp_comm hv
  change (∫ x, ⟪n, minimizerDensityRepresentative u x • x⟫_ℝ) =
    ⟪n, minimizerBarycenter u⟫_ℝ at ht
  have he : (fun x : ℝ³ =>
      ⟪n, x - minimizerBarycenter u⟫_ℝ * minimizerDensityRepresentative u x) =
      fun x => ⟪n, minimizerDensityRepresentative u x • x⟫_ℝ -
        ⟪n, minimizerBarycenter u⟫_ℝ * minimizerDensityRepresentative u x := by
    funext x
    simp only [inner_sub_right, real_inner_smul_right]
    ring
  have hnvi : Integrable (fun x => ⟪n, minimizerDensityRepresentative u x • x⟫_ℝ) volume :=
    (innerSL ℝ n).integrable_comp hv
  rw [he, integral_sub hnvi
    (hρ.const_mul ⟪n, minimizerBarycenter u⟫_ℝ), integral_const_mul, ht,
    minimizerDensityRepresentative_mass u hmass henergy, mul_one, sub_self]

theorem centered_reflection_moment_eq_zero (u : RealWeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy (RealWeakSpace.toComplex u) = massEnergy 1)
    (hpos : ∀ᵐ x ∂volume, 0 ≤ (u.val (MultiIndex.zero 1) x).re)
    (n : ℝ³) (hn : ‖n‖ = 1) :
    (∫ x in affinePositiveHalfSpace n ⟪n, minimizerBarycenter u⟫_ℝ,
      ⟪n, x - minimizerBarycenter u⟫_ℝ *
        (minimizerDensityRepresentative u x - minimizerDensityRepresentative u
          (halfSpaceReflection n ⟪n, minimizerBarycenter u⟫_ℝ x))) = 0 := by
  have hi := integrable_centered_normal_moment u hmass henergy hpos n
  have hz := centered_normal_moment_eq_zero u hmass henergy hpos n
  rw [integral_halfSpaceReflection_pair n hn ⟪n, minimizerBarycenter u⟫_ℝ hi] at hz
  calc
    _ = ∫ x in affinePositiveHalfSpace n ⟪n, minimizerBarycenter u⟫_ℝ,
        ⟪n, x - minimizerBarycenter u⟫_ℝ * minimizerDensityRepresentative u x +
          ⟪n, halfSpaceReflection n ⟪n, minimizerBarycenter u⟫_ℝ x -
            minimizerBarycenter u⟫_ℝ * minimizerDensityRepresentative u
              (halfSpaceReflection n ⟪n, minimizerBarycenter u⟫_ℝ x) := by
      apply setIntegral_congr_fun (isOpen_affinePositiveHalfSpace n _).measurableSet
      intro x _
      simp only [inner_sub_right, halfSpaceReflection_normalCoordinate n hn]
      ring
    _ = 0 := hz

private lemma rep_norm_eq_re (u : RealWeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (hpos : ∀ᵐ x ∂volume, 0 ≤ (u.val (MultiIndex.zero 1) x).re)
    (x : ℝ³) :
    ‖minimizerRepresentative (RealWeakSpace.toComplex u) x‖ =
      (minimizerRepresentative (RealWeakSpace.toComplex u) x).re := by
  let f := RealWeakSpace.toComplex u
  have hreal := RealWeakSpace.coordinate_ae_real u (MultiIndex.zero 1)
  have hi := minimizerRepresentative_im f hmass hreal hpos x
  have hp := minimizerRepresentative_re_pos f hmass hreal hpos x
  have he : minimizerRepresentative f x = ((minimizerRepresentative f x).re : ℂ) := by
    apply Complex.ext <;> simp [hi]
  change ‖minimizerRepresentative f x‖ = _
  conv_lhs => rw [he]
  rw [Complex.norm_real, Real.norm_of_nonneg hp.le]

theorem minimizerRepresentative_barycenter_reflection (u : RealWeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy (RealWeakSpace.toComplex u) = massEnergy 1)
    (hpos : ∀ᵐ x ∂volume, 0 ≤ (u.val (MultiIndex.zero 1) x).re)
    (n : ℝ³) (hn : ‖n‖ = 1) (x : ℝ³) :
    minimizerRepresentative (RealWeakSpace.toComplex u)
      (halfSpaceReflection n ⟪n, minimizerBarycenter u⟫_ℝ x) =
      minimizerRepresentative (RealWeakSpace.toComplex u) x := by
  let m := minimizerBarycenter u
  let b := ⟪n, m⟫_ℝ
  let H := affinePositiveHalfSpace n b
  let s := halfSpaceReflection n b
  let ρ := minimizerDensityRepresentative u
  let F := fun y => ⟪n, y - m⟫_ℝ * ρ y
  let G := fun y => ⟪n, y - m⟫_ℝ * (ρ y - ρ (s y))
  have hF : Integrable F volume := integrable_centered_normal_moment u hmass henergy hpos n
  have hGfun : G = fun y => F y + F (s y) := by
    funext y
    dsimp only [G, F, s]
    simp only [inner_sub_right, halfSpaceReflection_normalCoordinate n hn]
    dsimp only [b]
    ring
  have hG : Integrable G volume := by
    rw [hGfun]
    exact integrable_halfSpaceReflection_pair n b hF
  have hGzero : (∫ y in H, G y) = 0 :=
    centered_reflection_moment_eq_zero u hmass henergy hpos n hn
  have hρcont : Continuous ρ := minimizerDensityRepresentative_continuous u
  have hwcont : Continuous (fun y : ℝ³ => ⟪n, y - m⟫_ℝ) :=
    (innerSL ℝ n).continuous.comp (continuous_id.sub continuous_const)
  have hGcont : Continuous G := hwcont.mul (hρcont.sub (hρcont.comp s.continuous))
  have hw (y : ℝ³) (hy : y ∈ H) : 0 < ⟪n, y - m⟫_ℝ := by
    rw [inner_sub_right]
    change ⟪n, m⟫_ℝ < ⟪n, y⟫_ℝ at hy
    exact sub_pos.mpr hy
  have horder := minimizerRepresentative_halfSpace_ordering n hn b u hmass henergy hpos
  have hρsign : (∀ y ∈ H, 0 ≤ ρ y - ρ (s y)) ∨ (∀ y ∈ H, ρ y - ρ (s y) ≤ 0) := by
    rcases horder with hleft | hright
    · left
      intro y hy
      have ht := hleft y hy
      rw [← rep_norm_eq_re u hmass hpos (s y), ← rep_norm_eq_re u hmass hpos y] at ht
      exact sub_nonneg.mpr ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr ht)
    · right
      intro y hy
      have ht := hright y hy
      rw [← rep_norm_eq_re u hmass hpos y, ← rep_norm_eq_re u hmass hpos (s y)] at ht
      exact sub_nonpos.mpr ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr ht)
  have hGae : G =ᵐ[volume.restrict H] (fun _ => (0 : ℝ)) := by
    rcases hρsign with hplus | hminus
    · have hnG : 0 ≤ᵐ[volume.restrict H] G := by
        filter_upwards [ae_restrict_mem (isOpen_affinePositiveHalfSpace n b).measurableSet] with y hy
        exact mul_nonneg (hw y hy).le (hplus y hy)
      exact (integral_eq_zero_iff_of_nonneg_ae hnG hG.integrableOn).mp hGzero
    · have hnG : 0 ≤ᵐ[volume.restrict H] (fun y => -G y) := by
        filter_upwards [ae_restrict_mem (isOpen_affinePositiveHalfSpace n b).measurableSet] with y hy
        exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hw y hy).le (hminus y hy))
      have hzG : (∫ y in H, -G y) = 0 := by rw [integral_neg, hGzero, neg_zero]
      have hae := (integral_eq_zero_iff_of_nonneg_ae hnG hG.integrableOn.neg).mp hzG
      filter_upwards [hae] with y hy
      exact neg_eq_zero.mp hy
  have hGeq : EqOn G (fun _ => (0 : ℝ)) H :=
    Measure.eqOn_open_of_ae_eq hGae (isOpen_affinePositiveHalfSpace n b)
      hGcont.continuousOn continuous_const.continuousOn
  have hρH (y : ℝ³) (hy : y ∈ H) : ρ (s y) = ρ y := by
    have he : G y = 0 := hGeq hy
    exact (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (hw y hy).ne')).symm
  have hρeq : ρ (s x) = ρ x := by
    by_cases hx : x ∈ H
    · exact hρH x hx
    by_cases hs : s x ∈ H
    · have he := hρH (s x) hs
      change ρ (halfSpaceReflection n b (halfSpaceReflection n b x)) = ρ (s x) at he
      rw [halfSpaceReflection_involutive n b x] at he
      exact he.symm
    · have hplane : x ∈ affineReflectionPlane n b := by
        have hneg : x ∉ affineNegativeHalfSpace n b :=
          fun h => hs ((halfSpaceReflection_mem_positive_iff n hn b x).mpr h)
        change ¬ b < ⟪n, x⟫_ℝ at hx
        change ¬ ⟪n, x⟫_ℝ < b at hneg
        change ⟪n, x⟫_ℝ = b
        linarith
      exact congrArg ρ ((halfSpaceReflection_fixed_iff n hn b x).mpr hplane)
  have hnorm := (sq_eq_sq₀ (norm_nonneg
      (minimizerRepresentative (RealWeakSpace.toComplex u) (s x)))
    (norm_nonneg (minimizerRepresentative (RealWeakSpace.toComplex u) x))).mp hρeq
  rw [rep_norm_eq_re u hmass hpos, rep_norm_eq_re u hmass hpos] at hnorm
  have hreal := RealWeakSpace.coordinate_ae_real u (MultiIndex.zero 1)
  apply Complex.ext
  · exact hnorm
  · rw [minimizerRepresentative_im (RealWeakSpace.toComplex u) hmass hreal hpos (s x),
      minimizerRepresentative_im (RealWeakSpace.toComplex u) hmass hreal hpos x]

end StrongCoupling.Pekar

end

section

open MeasureTheory Filter Set
open scoped InnerProductSpace
namespace StrongCoupling.Pekar

private lemma exists_centered_reflection_of_equal_radius
    (m x y : ℝ³) (hxy : x ≠ y) (hr : ‖x - m‖ = ‖y - m‖) :
    ∃ n : ℝ³, ‖n‖ = 1 ∧
      halfSpaceReflection n ⟪n, m⟫_ℝ x = y := by
  let v := x - y
  have hv : v ≠ 0 := sub_ne_zero.mpr hxy
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hvne : ‖v‖ ≠ 0 := hvpos.ne'
  let n : ℝ³ := ‖v‖⁻¹ • v
  have hn : ‖n‖ = 1 := by
    change ‖‖v‖⁻¹ • v‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hvpos]
    exact inv_mul_cancel₀ hvne
  have hvect : v = (x - m) - (y - m) := by dsimp only [v]; abel
  have hi : 2 * ⟪x - m, v⟫_ℝ = ‖v‖ ^ 2 := by
    rw [hvect, inner_sub_right, real_inner_self_eq_norm_sq,
      norm_sub_sq_real (x - m) (y - m), hr]
    ring
  have hcoef : 2 * (⟪n, x⟫_ℝ - ⟪n, m⟫_ℝ) * ‖v‖⁻¹ = 1 := by
    rw [← inner_sub_right]
    change 2 * ⟪‖v‖⁻¹ • v, x - m⟫_ℝ * ‖v‖⁻¹ = 1
    have hcomm : ⟪v, x - m⟫_ℝ = ⟪x - m, v⟫_ℝ := real_inner_comm (x - m) v
    rw [real_inner_smul_left, hcomm]
    calc
      2 * (‖v‖⁻¹ * ⟪x - m, v⟫_ℝ) * ‖v‖⁻¹ =
          (2 * ⟪x - m, v⟫_ℝ) / ‖v‖ ^ 2 := by
        field_simp [hvne]

      _ = 1 := by rw [hi, div_self (pow_ne_zero 2 hvne)]
  refine ⟨n, hn, ?_⟩
  rw [halfSpaceReflection_apply_of_unit n hn]
  change x - (2 * (⟪n, x⟫_ℝ - ⟪n, m⟫_ℝ)) • (‖v‖⁻¹ • v) = y
  rw [smul_smul, hcoef, one_smul]
  dsimp only [v]
  abel

/-- The same ordinary minimizer representative is radial about its literal
finite Bochner barycenter. -/
theorem minimizerRepresentative_radial (u : RealWeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy (RealWeakSpace.toComplex u) = massEnergy 1)
    (hpos : ∀ᵐ x ∂volume, 0 ≤ (u.val (MultiIndex.zero 1) x).re)
    (x y : ℝ³)
    (hr : ‖x - minimizerBarycenter u‖ = ‖y - minimizerBarycenter u‖) :
    minimizerRepresentative (RealWeakSpace.toComplex u) x =
      minimizerRepresentative (RealWeakSpace.toComplex u) y := by
  by_cases hxy : x = y
  · rw [hxy]
  obtain ⟨n, hn, he⟩ := exists_centered_reflection_of_equal_radius
    (minimizerBarycenter u) x y hxy hr
  have hs := minimizerRepresentative_barycenter_reflection u hmass henergy hpos n hn x
  rw [he] at hs
  exact hs.symm

theorem minimizerRepresentative_centered_orthogonal
    (u : RealWeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy (RealWeakSpace.toComplex u) = massEnergy 1)
    (hpos : ∀ᵐ x ∂volume, 0 ≤ (u.val (MultiIndex.zero 1) x).re)
    (U : ℝ³ ≃ₗᵢ[ℝ] ℝ³)
    (x : ℝ³) :
    minimizerRepresentative (RealWeakSpace.toComplex u)
      (U x + minimizerBarycenter u) =
      minimizerRepresentative (RealWeakSpace.toComplex u)
        (x + minimizerBarycenter u) := by
  apply minimizerRepresentative_radial u hmass henergy hpos
  simp only [add_sub_cancel_right, U.norm_map]

/-- Every radial center of this normalized density equals its barycenter.
Inversion about that center preserves volume and forces the vector mean. -/
theorem minimizerRepresentative_radial_center_unique
    (u : RealWeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy (RealWeakSpace.toComplex u) = massEnergy 1)
    (hpos : ∀ᵐ x ∂volume, 0 ≤ (u.val (MultiIndex.zero 1) x).re)
    (c : ℝ³)
    (hrad : ∀ x y : ℝ³, ‖x - c‖ = ‖y - c‖ →
      minimizerRepresentative (RealWeakSpace.toComplex u) x =
        minimizerRepresentative (RealWeakSpace.toComplex u) y) :
    c = minimizerBarycenter u := by
  let ρ := minimizerDensityRepresentative u
  let m := minimizerBarycenter u
  let v : ℝ³ := (2 : ℝ) • c
  have hρinv (x : ℝ³) : ρ (v - x) = ρ x := by
    have hvec : v - x - c = -(x - c) := by dsimp only [v]; module
    have hn : ‖v - x - c‖ = ‖x - c‖ := by rw [hvec, norm_neg]
    exact congrArg (fun z : ℂ => ‖z‖ ^ 2) (hrad (v - x) x hn)
  have hv := integrable_minimizer_first_moment u hmass henergy hpos
  have hρ := minimizerDensityRepresentative_integrable u hmass henergy hpos
  have he := ((volume : Measure ℝ³).measurePreserving_sub_left v).integral_comp
    (Homeomorph.subLeft v).measurableEmbedding (fun x => ρ x • x)
  change (∫ x, ρ (v - x) • (v - x)) = m at he
  have hfun : (fun x : ℝ³ => ρ (v - x) • (v - x)) =
      fun x => ρ x • v - ρ x • x := by
    funext x
    rw [hρinv, smul_sub]
  have hconst : Integrable (fun x => ρ x • v) volume := hρ.smul_const v
  rw [hfun, integral_sub hconst hv, integral_smul_const,
    minimizerDensityRepresentative_mass u hmass henergy, one_smul] at he
  change v - m = m at he
  ext j
  have hj := congrArg (fun z : ℝ³ => z j) he
  change (2 : ℝ) * c j - m j = m j at hj
  change c j = m j
  linarith

end StrongCoupling.Pekar

end
