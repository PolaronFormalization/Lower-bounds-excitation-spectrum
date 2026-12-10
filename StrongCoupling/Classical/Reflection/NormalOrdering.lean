module

public import StrongCoupling.Classical.Functional.Basic
public import StrongCoupling.Classical.Functional.Infimum
public import StrongCoupling.Classical.Reflection.Interaction
public import StrongCoupling.Classical.Reflection.KernelGap

/-!
# Reflection order for a nonnegative real minimizer

The polarization defect vanishes by minimality. Strict positivity in the presence
of both signs forces the minimizer and its reflection to be ordered on the
positive half-space.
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
open scoped ENNReal
namespace StrongCoupling.Pekar

private lemma max_sq_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (max a b) ^ 2 = max (a ^ 2) (b ^ 2) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right ((sq_le_sq₀ ha hb).mpr h)]
  · rw [max_eq_left h, max_eq_left ((sq_le_sq₀ hb ha).mpr h)]

private lemma min_sq_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (min a b) ^ 2 = min (a ^ 2) (b ^ 2) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left ((sq_le_sq₀ ha hb).mpr h)]
  · rw [min_eq_right h, min_eq_right ((sq_le_sq₀ hb ha).mpr h)]

lemma coulombPairing_congr_ae {ρ σ : ℝ³ → ℝ}
    (he : ρ =ᵐ[volume] σ) :
    (∫ x, ρ x * ∫ y, ‖x - y‖⁻¹ * ρ y) =
      ∫ x, σ x * ∫ y, ‖x - y‖⁻¹ * σ y := by
  apply integral_congr_ae
  filter_upwards [he] with x hx
  rw [hx]
  congr 1
  apply integral_congr_ae
  filter_upwards [he] with y hy
  rw [hy]

theorem normalPolarization_density_ae
    (n : ℝ³) (hn : ‖n‖ = 1) (u : RealWeakSpace 1)
    (hpos : ∀ᵐ x ∂volume, 0 ≤ (u.val (MultiIndex.zero 1) x).re) :
    electronDensity (RealWeakSpace.toComplex (normalPolarization n hn u))
      =ᵐ[volume] halfSpacePolarization n 0 (electronDensity (RealWeakSpace.toComplex u)) := by
  let U := normalReflection n
  have hreal := RealWeakSpace.coordinate_ae_real u (MultiIndex.zero 1)
  have hrealR := (U.measurePreserving).quasiMeasurePreserving.ae hreal
  have hposR := (U.measurePreserving).quasiMeasurePreserving.ae hpos
  filter_upwards [normalPolarization_zeroth_ae n hn u,
    hreal, hrealR, hpos, hposR] with x hp hi hj ha hb
  have he : halfSpaceReflection n 0 x = U x := by
    simp only [halfSpaceReflection_apply, zero_smul, sub_zero, add_zero]
    rfl
  have hx : u.val (MultiIndex.zero 1) x =
      ((u.val (MultiIndex.zero 1) x).re : ℂ) := by
    apply Complex.ext <;> simp [hi]
  have hy : u.val (MultiIndex.zero 1) (U x) =
      ((u.val (MultiIndex.zero 1) (U x)).re : ℂ) := by
    apply Complex.ext <;> simp [hj]
  change ‖(normalPolarization n hn u).val (MultiIndex.zero 1) x‖ ^ 2 = _
  rw [hp, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  unfold halfSpacePolarization electronDensity density
  simp only [RealWeakSpace.toComplex_coordinate, he]
  split_ifs
  · rw [hx, hy, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, sq_abs]
    simp only [Complex.ofReal_re]
    exact max_sq_of_nonneg ha hb
  · rw [hx, hy, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, sq_abs]
    simp only [Complex.ofReal_re]
    exact min_sq_of_nonneg ha hb

theorem interactionDefect_integral_eq_zero_of_minimizer
    (n : ℝ³) (hn : ‖n‖ = 1) (u : RealWeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy (RealWeakSpace.toComplex u) = massEnergy 1)
    (hpos : ∀ᵐ x ∂volume, 0 ≤ (u.val (MultiIndex.zero 1) x).re) :
    (∫ x in affinePositiveHalfSpace n 0, ∫ y in affinePositiveHalfSpace n 0,
      interactionDefect n 0
        (electronDensity (RealWeakSpace.toComplex u)) (x, y)) = 0 := by
  let f := RealWeakSpace.toComplex u
  let P := normalPolarization n hn u
  let p := RealWeakSpace.toComplex P
  let ρ := electronDensity f
  let σ := halfSpacePolarization n 0 ρ
  have hρ : Measurable ρ :=
    (Lp.stronglyMeasurable (f.val (MultiIndex.zero 1))).measurable.norm.pow_const 2
  have h₁ : MemLp ρ 1 volume := memLp_electronDensity_one f
  have h₃ : MemLp ρ 3 volume := memLp_electronDensity_three f
  have hmassP : ‖p.val (MultiIndex.zero 1)‖ ^ 2 = 1 :=
    (normalPolarization_mass n hn u).trans hmass
  have hmin : massEnergy 1 ≤ electronEnergy p := massEnergy_le hmassP
  have hkin : gradientNorm p = gradientNorm f :=
    normalPolarization_gradientNorm n hn u
  have hρP : electronDensity p =ᵐ[volume] σ :=
    normalPolarization_density_ae n hn u hpos
  have hpair := coulombPairing_congr_ae hρP
  have hpE := electronEnergy_eq_coulomb p
  have hfE := electronEnergy_eq_coulomb f
  rw [hkin, hpair] at hpE
  have hmono := coulombPairing_le_polarization n hn 0 hρ h₁ h₃
  have hdiff := coulombPairing_polarization_difference n hn 0 hρ h₁ h₃
  have hcoef : 0 < (1 / (4 * Real.pi) : ℝ) := by positivity
  have hsame : (∫ x, σ x * ∫ y, ‖x - y‖⁻¹ * σ y) =
      ∫ x, ρ x * ∫ y, ‖x - y‖⁻¹ * ρ y := by
    change electronEnergy f = massEnergy 1 at henergy
    dsimp only [σ] at *
    apply le_antisymm
    · by_contra hnot
      have hlt : (∫ x, ρ x * ∫ y, ‖x - y‖⁻¹ * ρ y) <
          ∫ x, halfSpacePolarization n 0 ρ x *
            ∫ y, ‖x - y‖⁻¹ * halfSpacePolarization n 0 ρ y := lt_of_not_ge hnot
      have hp := mul_pos hcoef (sub_pos.mpr hlt)
      nlinarith [hmin, hpE, hfE, henergy, hp]
    · exact hmono
  change (∫ x in affinePositiveHalfSpace n 0, ∫ y in affinePositiveHalfSpace n 0,
    interactionDefect n 0 ρ (x, y)) = 0
  change (∫ x, σ x * ∫ y, ‖x - y‖⁻¹ * σ y) -
    (∫ x, ρ x * ∫ y, ‖x - y‖⁻¹ * ρ y) = _ at hdiff
  rw [hsame, sub_self] at hdiff
  linarith

end StrongCoupling.Pekar

end

section

open Classical
open MeasureTheory Filter Set
namespace StrongCoupling.Pekar

lemma interactionDefect_integral_congr_ae
    (n : ℝ³) (b : ℝ)
    {ρ σ : ℝ³ → ℝ} (he : ρ =ᵐ[volume] σ) :
    (∫ x in affinePositiveHalfSpace n b, ∫ y in affinePositiveHalfSpace n b,
      interactionDefect n b ρ (x, y)) =
      ∫ x in affinePositiveHalfSpace n b, ∫ y in affinePositiveHalfSpace n b,
        interactionDefect n b σ (x, y) := by
  have hr := (measurePreserving_halfSpaceReflection n b).quasiMeasurePreserving.ae he
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (s := affinePositiveHalfSpace n b) he,
    ae_restrict_of_ae (s := affinePositiveHalfSpace n b) hr] with x hx hxR
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (s := affinePositiveHalfSpace n b) he,
    ae_restrict_of_ae (s := affinePositiveHalfSpace n b) hr] with y hy hyR
  simp only [interactionDefect, hx, hxR, hy, hyR]

theorem normal_ordering_of_real_minimizer
    (n : ℝ³) (hn : ‖n‖ = 1) (u : RealWeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy (RealWeakSpace.toComplex u) = massEnergy 1)
    (ψ : ℝ³ → ℝ) (hψ : Continuous ψ) (hψpos : ∀ x, 0 ≤ ψ x)
    (hrep : u.val (MultiIndex.zero 1) =ᵐ[volume] fun x => (ψ x : ℂ)) :
    (∀ x ∈ affinePositiveHalfSpace n 0, ψ (normalReflection n x) ≤ ψ x) ∨
      (∀ x ∈ affinePositiveHalfSpace n 0, ψ x ≤ ψ (normalReflection n x)) := by
  let H := affinePositiveHalfSpace n 0
  let ρ : ℝ³ → ℝ := fun x => ψ x ^ 2
  let s := halfSpaceReflection n 0
  let d : ℝ³ → ℝ := fun x => ρ x - ρ (s x)
  let F := interactionDefect n 0 ρ
  have hs (x : ℝ³) : s x = normalReflection n x := by
    simp only [s, halfSpaceReflection_apply, zero_smul, sub_zero, add_zero]
  have hρeq : electronDensity (RealWeakSpace.toComplex u) =ᵐ[volume] ρ := by
    filter_upwards [hrep] with x hx
    change ‖u.val (MultiIndex.zero 1) x‖ ^ 2 = ψ x ^ 2
    rw [hx, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hpos : ∀ᵐ x ∂volume, 0 ≤ (u.val (MultiIndex.zero 1) x).re := by
    filter_upwards [hrep] with x hx
    rw [hx, Complex.ofReal_re]
    exact hψpos x
  have hzero : (∫ x in H, ∫ y in H, F (x, y)) = 0 := by
    have hz := interactionDefect_integral_eq_zero_of_minimizer n hn u hmass henergy hpos
    rw [interactionDefect_integral_congr_ae n 0 hρeq] at hz
    exact hz
  have h₁ : MemLp ρ 1 volume :=
    (memLp_electronDensity_one (RealWeakSpace.toComplex u)).ae_eq hρeq
  have h₃ : MemLp ρ 3 volume :=
    (memLp_electronDensity_three (RealWeakSpace.toComplex u)).ae_eq hρeq
  have hρcont : Continuous ρ := hψ.pow 2
  have hF : IntegrableOn F (H ×ˢ H)
      ((volume : Measure ℝ³).prod volume) :=
    integrableOn_interactionDefect n hn 0 hρcont.measurable h₁ h₃
  have hproductzero : (∫ q in H ×ˢ H, F q
      ∂((volume : Measure ℝ³).prod volume)) = 0 := by
    rw [← Measure.prod_restrict]
    have hi : Integrable F ((volume.restrict H).prod (volume.restrict H)) := by
      rw [Measure.prod_restrict]
      exact hF
    rw [integral_prod _ hi]
    exact hzero
  have hd : Continuous d := hρcont.sub (hρcont.comp (halfSpaceReflection n 0).continuous)
  by_cases hplus : ∀ x ∈ H, 0 ≤ d x
  · left
    intro x hx
    have hsq : ψ (normalReflection n x) ^ 2 ≤ ψ x ^ 2 := by
      have he := sub_nonneg.mp (hplus x hx)
      simpa only [ρ, hs] using he
    exact (sq_le_sq₀ (hψpos _) (hψpos _)).mp hsq
  by_cases hminus : ∀ x ∈ H, d x ≤ 0
  · right
    intro x hx
    have hsq : ψ x ^ 2 ≤ ψ (normalReflection n x) ^ 2 := by
      have he := sub_nonpos.mp (hminus x hx)
      simpa only [ρ, hs] using he
    exact (sq_le_sq₀ (hψpos _) (hψpos _)).mp hsq
  push Not at hplus hminus
  let P : Set ℝ³ := {x | x ∈ H ∧ 0 < d x}
  let N : Set ℝ³ := {x | x ∈ H ∧ d x < 0}
  have hPopen : IsOpen P := by
    change IsOpen (affinePositiveHalfSpace n 0 ∩ {x | (0 : ℝ) < d x})
    exact (isOpen_affinePositiveHalfSpace n 0).inter
      (isOpen_lt (continuous_const : Continuous (fun _ : ℝ³ => (0 : ℝ))) hd)
  have hNopen : IsOpen N := by
    change IsOpen (affinePositiveHalfSpace n 0 ∩ {x | d x < (0 : ℝ)})
    exact (isOpen_affinePositiveHalfSpace n 0).inter
      (isOpen_lt hd (continuous_const : Continuous (fun _ : ℝ³ => (0 : ℝ))))
  have hP : 0 < (volume : Measure ℝ³) P :=
    hPopen.measure_pos volume hminus
  have hN : 0 < (volume : Measure ℝ³) N :=
    hNopen.measure_pos volume hplus
  have hstrict : ∀ x ∈ P, ∀ y ∈ N, 0 < F (x, y) := by
    intro x hx y hy
    have hxy : x ≠ y := by
      intro he
      have ha := hx.2
      have hb := hy.2
      rw [he] at ha
      linarith
    exact mul_pos (halfSpaceReflection_coulomb_kernel_gap_pos n hn 0 hx.1 hy.1 hxy)
      (polarization_sign_defect_pos hx.2 hy.2)
  have hpositive := setIntegral_defect_pos_of_cross_sign F H P N
    (isOpen_affinePositiveHalfSpace n 0).measurableSet hF
    (fun x hx y hy => interactionDefect_nonneg n hn 0 ρ x y hx hy)
    (fun _ hx => hx.1) (fun _ hx => hx.1) hP hN hstrict
  rw [hproductzero] at hpositive
  exact False.elim (lt_irrefl 0 hpositive)

end StrongCoupling.Pekar

end
