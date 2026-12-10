module

public import MathPhys.Analysis.Measure.Multiplier
public import StrongCoupling.Analysis.Riesz
public import StrongCoupling.Analysis.Riesz.Coulomb
public import StrongCoupling.Analysis.Riesz.Homogeneous
public import StrongCoupling.Analysis.Riesz.Polarization
public import StrongCoupling.Analysis.Riesz.RealDensities
public import StrongCoupling.Analysis.Sobolev
public import StrongCoupling.Analysis.Sobolev.Dilation
public import StrongCoupling.Analysis.Sobolev.Embedding
public import StrongCoupling.Analysis.Sobolev.Modulus
public import StrongCoupling.Analysis.Sobolev.Test
public import StrongCoupling.Analysis.Sobolev.WeakGraph
public import StrongCoupling.Classical.Electron.EnergySpace
public import StrongCoupling.Classical.Functional.Basic
public import StrongCoupling.Classical.Functional.CrossDensity
public import StrongCoupling.Classical.Functional.Polarization
public import StrongCoupling.Classical.Hessian.Modes.FormContinuity
public import StrongCoupling.Classical.Hessian.Modes.OddKernel
public import StrongCoupling.Classical.Hessian.Modes.Reconstruction
public import StrongCoupling.Classical.Hessian.Radial.Linearization
public import StrongCoupling.Classical.Hessian.Radial.Profile
public import StrongCoupling.Classical.Hessian.Radial.RealForm
public import StrongCoupling.Classical.Hessian.Radial.WeakEquation
public import StrongCoupling.Classical.Hessian.RealForms
public import StrongCoupling.Classical.Minimizers.Centered
public import StrongCoupling.Classical.Reflection.EulerEquation

/-!
# The translation kernel of the unit Choquard equation
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2
open StrongCoupling.Analysis.Sobolev StrongCoupling.Analysis.Riesz

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open MeasureTheory
open scoped InnerProductSpace
namespace StrongCoupling.Pekar

private lemma real_mixed_source_algebra (a b c d e : ℝ) :
    (⟪(a : ℂ) * (b : ℂ) + (2 : ℂ) * ((c : ℂ) * (d : ℂ)),
      (e : ℂ)⟫_ℂ).re =
    (⟪(a : ℂ) * (b : ℂ), (e : ℂ)⟫_ℂ).re + 2 * ((d * e) * c) := by
  have hs : (a : ℂ) * (b : ℂ) + (2 : ℂ) * ((c : ℂ) * (d : ℂ)) =
      ((a * b + 2 * c * d : ℝ) : ℂ) := by push_cast; ring
  rw [hs, RCLike.inner_apply', Complex.conj_ofReal, ← Complex.ofReal_mul,
    Complex.ofReal_re, ← Complex.ofReal_mul, RCLike.inner_apply',
    Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
  ring

/-- The mixed real source pairing has its literal Coulomb normalization. -/
theorem choquardReal_source_pairing (h k : RealWeakSpace 1) :
    let g := RealWeakSpace.toComplex h
    let l := RealWeakSpace.toComplex k
    (⟪unitLinearizedSource g, l.val (MultiIndex.zero 1)⟫_ℂ).re =
      (⟪groundPotentialMap (g.val (MultiIndex.zero 1)),
        l.val (MultiIndex.zero 1)⟫_ℂ).re +
      2 * coulombPairing (crossDensity unitChoquard l)
        (crossDensity unitChoquard g) := by
  dsimp only
  let g := RealWeakSpace.toComplex h
  let l := RealWeakSpace.toComplex k
  let u := g.val (MultiIndex.zero 1)
  let v := l.val (MultiIndex.zero 1)
  let ρ := crossDensity unitChoquard g
  let σ := crossDensity unitChoquard l
  have hCi : Integrable (fun x => σ x * ∫ y, ‖x-y‖⁻¹ * ρ y) volume :=
    integrable_coulombPairing_outer
      (crossDensity_memLp_one unitChoquard l)
      (crossDensity_memLp_one unitChoquard g)
      (crossDensity_memLp_three unitChoquard g)
  have hVi : Integrable (fun x => (⟪groundPotentialMap u x, v x⟫_ℂ).re)
      volume := Complex.reCLM.integrable_comp
        (L2.integrable_inner (𝕜 := ℂ) (groundPotentialMap u) v)
  have hsrc : (⟪unitLinearizedSource g, v⟫_ℂ).re =
      ∫ x, (⟪unitLinearizedSource g x, v x⟫_ℂ).re := by
    rw [L2.inner_def]
    exact (integral_re (L2.integrable_inner (𝕜 := ℂ) (unitLinearizedSource g) v)).symm
  have hpot : (⟪groundPotentialMap u, v⟫_ℂ).re =
      ∫ x, (⟪groundPotentialMap u x, v x⟫_ℂ).re := by
    rw [L2.inner_def]
    exact (integral_re (L2.integrable_inner (𝕜 := ℂ) (groundPotentialMap u) v)).symm
  have hpoint : (fun x => (⟪unitLinearizedSource g x, v x⟫_ℂ).re) =ᵐ[volume]
      (fun x => (⟪groundPotentialMap u x, v x⟫_ℂ).re +
        2 * (σ x * ∫ y, ‖x-y‖⁻¹ * ρ y)) := by
    filter_upwards [unitLinearizedSource_ae g,
      groundPotentialMap_ae u,
      RealWeakSpace.coordinate_ae_real h (MultiIndex.zero 1),
      RealWeakSpace.coordinate_ae_real k (MultiIndex.zero 1),
      unitChoquard_zeroth_ae] with x hs hV hu hv hQ
    change (u x).im = 0 at hu
    change (v x).im = 0 at hv
    have hu' : u x = ((u x).re : ℂ) := Complex.ext rfl (by simpa using hu)
    have hv' : v x = ((v x).re : ℂ) := Complex.ext rfl (by simpa using hv)
    have hQ' : unitChoquardRepresentative x =
        ((unitChoquardRepresentative x).re : ℂ) :=
      Complex.ext rfl (by simpa using unitChoquardRepresentative_im x)
    have hV' : unitChoquardPotential x =
        ((unitChoquardPotential x).re : ℂ) :=
      Complex.ext rfl (by simpa using unitChoquardPotential_im x)
    have hσ : σ x = (unitChoquardRepresentative x).re * (v x).re := by
      dsimp only [σ, crossDensity, v, l]
      rw [hQ, hv', hQ']
      simp only [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hC : unitLinearizedCoulomb g x =
        ((∫ y, ‖x-y‖⁻¹ * ρ y : ℝ) : ℂ) := by
      unfold unitLinearizedCoulomb
      exact coulombPotential_ofReal (ρ := ρ) x
    rw [hs, ← hV, hC, hu', hv', hQ', hV', hσ]
    exact real_mixed_source_algebra _ _ _ _ _
  rw [hsrc, hpot, integral_congr_ae hpoint,
    integral_add hVi (hCi.const_mul 2), integral_const_mul]
  rfl

private lemma choquardReal_potential_pairing_symm (h k : RealWeakSpace 1) :
    (⟪groundPotentialMap (h.val (MultiIndex.zero 1)),
      k.val (MultiIndex.zero 1)⟫_ℂ).re =
    (⟪groundPotentialMap (k.val (MultiIndex.zero 1)),
      h.val (MultiIndex.zero 1)⟫_ℂ).re := by
  let u := h.val (MultiIndex.zero 1)
  let v := k.val (MultiIndex.zero 1)
  have hiu := L2.integrable_inner (𝕜 := ℂ) (groundPotentialMap u) v
  have hiv := L2.integrable_inner (𝕜 := ℂ) (groundPotentialMap v) u
  change (⟪groundPotentialMap u, v⟫_ℂ).re =
    (⟪groundPotentialMap v, u⟫_ℂ).re
  have hri : (∫ x, ⟪groundPotentialMap u x, v x⟫_ℂ).re =
      ∫ x, (⟪groundPotentialMap u x, v x⟫_ℂ).re :=
    (integral_re hiu).symm
  have hrj : (∫ x, ⟪groundPotentialMap v x, u x⟫_ℂ).re =
      ∫ x, (⟪groundPotentialMap v x, u x⟫_ℂ).re :=
    (integral_re hiv).symm
  rw [L2.inner_def, L2.inner_def, hri, hrj]
  apply integral_congr_ae
  filter_upwards [groundPotentialMap_ae u,
    groundPotentialMap_ae v,
    RealWeakSpace.coordinate_ae_real h (MultiIndex.zero 1),
    RealWeakSpace.coordinate_ae_real k (MultiIndex.zero 1)] with x hU hV hu hv
  change (u x).im = 0 at hu
  change (v x).im = 0 at hv
  have hu' : u x = ((u x).re : ℂ) := Complex.ext rfl (by simpa using hu)
  have hv' : v x = ((v x).re : ℂ) := Complex.ext rfl (by simpa using hv)
  have hp : unitChoquardPotential x = ((unitChoquardPotential x).re : ℂ) :=
    Complex.ext rfl (by simpa using unitChoquardPotential_im x)
  rw [← hU, ← hV, hu', hv', hp]
  simp only [← Complex.ofReal_mul, RCLike.inner_apply', Complex.conj_ofReal,
    Complex.ofReal_re]
  ring

/-- Original form symmetry discharges the test-first versus source-first
kernel convention without assuming an operator self-adjointness theorem. -/
theorem unitLinearizedRealForm_symm (h k : RealWeakSpace 1) :
    unitLinearizedRealForm h k = unitLinearizedRealForm k h := by
  have hs := choquardReal_source_pairing h k
  have ht := choquardReal_source_pairing k h
  dsimp only at hs ht
  have hc := coulombPairing_symm
    (crossDensity_memLp_one unitChoquard (RealWeakSpace.toComplex k))
    (crossDensity_memLp_three unitChoquard (RealWeakSpace.toComplex k))
    (crossDensity_memLp_one unitChoquard (RealWeakSpace.toComplex h))
    (crossDensity_memLp_three unitChoquard (RealWeakSpace.toComplex h))
  unfold unitLinearizedRealForm unitLinearizedTestPairing
  simp only [Complex.sub_re, Complex.add_re]
  have hp := choquardReal_potential_pairing_symm h k
  change (⟪groundPotentialMap
    ((RealWeakSpace.toComplex h).val (MultiIndex.zero 1)),
    (RealWeakSpace.toComplex k).val (MultiIndex.zero 1)⟫_ℂ).re =
    (⟪groundPotentialMap
    ((RealWeakSpace.toComplex k).val (MultiIndex.zero 1)),
    (RealWeakSpace.toComplex h).val (MultiIndex.zero 1)⟫_ℂ).re at hp
  rw [hs, ht, hc, hp]
  have hg : (⟪gradientMap (RealWeakSpace.toComplex h),
      gradientMap (RealWeakSpace.toComplex k)⟫_ℂ).re =
      (⟪gradientMap (RealWeakSpace.toComplex k),
      gradientMap (RealWeakSpace.toComplex h)⟫_ℂ).re := inner_re_symm (𝕜 := ℂ)
        (gradientMap (RealWeakSpace.toComplex h))
        (gradientMap (RealWeakSpace.toComplex k))
  have hm : (⟪(RealWeakSpace.toComplex h).val (MultiIndex.zero 1),
      (RealWeakSpace.toComplex k).val (MultiIndex.zero 1)⟫_ℂ).re =
      (⟪(RealWeakSpace.toComplex k).val (MultiIndex.zero 1),
      (RealWeakSpace.toComplex h).val (MultiIndex.zero 1)⟫_ℂ).re :=
    inner_re_symm (𝕜 := ℂ)
      ((RealWeakSpace.toComplex h).val (MultiIndex.zero 1))
      ((RealWeakSpace.toComplex k).val (MultiIndex.zero 1))
  rw [hg, hm]

/-- The kernel of the linearized unit Choquard form on real H¹ consists
precisely of the span of the three translation derivatives. -/
theorem unitLinearizedForm_kernel_iff (h : RealWeakSpace 1) :
    (∀ g : RealWeakSpace 1, unitLinearizedRealForm g h = 0) ↔
      ∃ c : Fin 3 → ℝ, h = ∑ j : Fin 3, c j •
        translationMode (axis j) (axis_norm j) := by
  constructor
  · intro hnull
    exact exists_translation_sum_of_real_null h
      (fun k => (unitLinearizedRealForm_symm h k).trans (hnull k))
  · rintro ⟨c, rfl⟩ g
    rw [unitLinearizedRealForm_symm]
    exact real_null_translation_sum c g

end StrongCoupling.Pekar

end

section

open MeasureTheory Filter
open scoped InnerProductSpace
namespace StrongCoupling.Pekar

/-- The normalized bounded potential is precisely μ⁻¹ times the physical
potential conjugated by the unitary dilation. -/
theorem unitPotential_dilation (u : L²₃) :
    groundPotentialMap
      (dilation unitChoquardScale unitChoquardScale_pos u) =
    (-3 * massEnergy 1)⁻¹ •
      dilation unitChoquardScale unitChoquardScale_pos
        (potentialCLM centeredMinimizer centeredMinimizer_mass
          centeredMinimizer_energy u) := by
  rw [potentialCLM_apply]
  let a := unitChoquardScale
  let μ := -3 * massEnergy 1
  let v := potentialMul centeredMinimizer u
  have hp := (Measure.quasiMeasurePreserving_smul
    (volume : Measure ℝ³) (inv_ne_zero unitChoquardScale_pos.ne')).ae
      (potentialMul_ae centeredMinimizer u)
  apply Lp.ext
  filter_upwards [groundPotentialMap_ae
    (dilation a unitChoquardScale_pos u),
    dilation_ae a unitChoquardScale_pos u,
    dilation_ae a unitChoquardScale_pos v,
    Lp.coeFn_smul μ⁻¹ (dilation a unitChoquardScale_pos v), hp]
      with x hV hu hv hm hp
  rw [← hV, hm]
  change unitChoquardPotential x * dilation a unitChoquardScale_pos u x =
    μ⁻¹ • dilation a unitChoquardScale_pos v x
  rw [hu, hv]
  simp only [Complex.real_smul, smul_eq_mul]
  change v (a⁻¹ • x) = eulerPotential centeredMinimizer (a⁻¹ • x) *
    u (a⁻¹ • x) at hp
  rw [hp, unitChoquardPotential_eq]
  have hμcast : ((μ⁻¹ : ℝ) : ℂ) = (-3 * (massEnergy 1 : ℂ))⁻¹ := by
    dsimp only [μ]
    push_cast
    rfl
  rw [← hμcast]
  change ((μ⁻¹ : ℝ) : ℂ) * eulerPotential centeredMinimizer (a⁻¹ • x) *
      ((dilationAmplitude ℝ³ a : ℂ) * u (a⁻¹ • x)) = _
  ring

/-- Exact gradient pairing under the complex H¹ dilation. -/
theorem linearized_gradient_dilation (h k : WeakSpace 1) :
    ⟪gradientMap (dilate unitChoquardScale unitChoquardScale_pos h),
      gradientMap (dilate unitChoquardScale unitChoquardScale_pos k)⟫_ℂ =
      ((unitChoquardScale⁻¹ ^ 2 : ℝ) : ℂ) *
        ⟪gradientMap h, gradientMap k⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [gradientMap_apply, dilate_first]
  simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_real_left,
    inner_smul_real_right, smul_eq_mul]
  rw [(dilation unitChoquardScale unitChoquardScale_pos).inner_map_map
    (𝕜 := ℂ) (h.val (firstIndex j)) (k.val (firstIndex j))]
  push_cast
  simp only [pow_two, mul_assoc]
  with_unfolding_all rfl

end StrongCoupling.Pekar

end
