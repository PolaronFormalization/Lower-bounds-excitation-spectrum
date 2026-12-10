module

public import MathPhys.Analysis.Measure.Multiplier
public import StrongCoupling.Analysis.Riesz.Polarization
public import StrongCoupling.Analysis.Sobolev.Modulus
public import StrongCoupling.Classical.Functional.Basic
public import StrongCoupling.Classical.Functional.Polarization
public import StrongCoupling.Classical.Hessian.Radial.RealForm
public import StrongCoupling.Classical.Reflection.FirstVariation

/-!
# Continuity of the full quadratic form

The potential multiplier and the cross field are bounded maps. These bounds
control the diagonal of the full real form.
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
open scoped ENNReal
namespace StrongCoupling.Pekar
private local instance : Fact (1 ≤ (3 : ENNReal)) := ⟨by norm_num⟩
private local instance : Fact (1 ≤ (6 / 5 : ENNReal)) := ⟨by
  have he : ENNReal.ofReal (6 / 5 : ℝ) = (6 / 5 : ENNReal) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  rw [← he]
  simpa using ENNReal.ofReal_le_ofReal (show (1 : ℝ) ≤ 6 / 5 by norm_num)⟩

private lemma groundCrossDensity_add_ae (h k : WeakSpace 1) :
    crossDensity unitChoquard (h + k) =ᵐ[volume]
      (fun x => crossDensity unitChoquard h x +
        crossDensity unitChoquard k x) := by
  filter_upwards [Lp.coeFn_add (h.val (MultiIndex.zero 1))
    (k.val (MultiIndex.zero 1))] with x hx
  change (h + k).val (MultiIndex.zero 1) x =
    h.val (MultiIndex.zero 1) x +
      k.val (MultiIndex.zero 1) x at hx
  simp only [crossDensity, hx, mul_add, Complex.add_re]

lemma groundCrossField_add (h k : WeakSpace 1) :
    crossDensityField unitChoquard (h + k) =
      crossDensityField unitChoquard h +
        crossDensityField unitChoquard k := by
  let hA := (crossDensity_memLp_sixFifths unitChoquard (h + k)).ofReal
    (K := ℂ)
  let hB := (crossDensity_memLp_sixFifths unitChoquard h).ofReal
    (K := ℂ)
  let hC := (crossDensity_memLp_sixFifths unitChoquard k).ofReal
    (K := ℂ)
  have he : hA.toLp (fun x =>
      (crossDensity unitChoquard (h + k) x : ℂ)) =
      hB.toLp (fun x => (crossDensity unitChoquard h x : ℂ)) +
      hC.toLp (fun x => (crossDensity unitChoquard k x : ℂ)) := by
    apply Lp.ext
    filter_upwards [hA.coeFn_toLp, hB.coeFn_toLp, hC.coeFn_toLp,
      groundCrossDensity_add_ae h k,
      Lp.coeFn_add (hB.toLp (fun x =>
        (crossDensity unitChoquard h x : ℂ)))
        (hC.toLp (fun x =>
          (crossDensity unitChoquard k x : ℂ)))]
      with x ha hb hc hr hs
    simp only [Pi.add_apply] at hs
    calc
      _ = (crossDensity unitChoquard (h + k) x : ℂ) := ha
      _ = (crossDensity unitChoquard h x : ℂ) +
          (crossDensity unitChoquard k x : ℂ) := by rw [hr]; push_cast; ring
      _ = _ := (hs.trans (congrArg₂ (· + ·) hb hc)).symm
  change dualSobolevOperator
      (hA.toLp (fun x => (crossDensity unitChoquard (h + k) x : ℂ))) = _
  rw [he]
  exact dualSobolevOperator.map_add _ _

def groundCrossFieldLinear : WeakSpace 1 →ₗ[ℝ] L²₃ where
  toFun := crossDensityField unitChoquard
  map_add' := groundCrossField_add
  map_smul' := fun t h =>
    crossDensityField_real_smul_right t unitChoquard h

def groundCrossFieldMap :
    WeakSpace 1 →L[ℝ] L²₃ :=
  groundCrossFieldLinear.mkContinuous
    ((4 / Real.sqrt 3) * ‖toLpThree unitChoquard‖ *
      ‖coordinate 1 (MultiIndex.zero 1)‖)
    (fun h => by
      have hb := crossDensityField_norm_le_three_two unitChoquard h
      have hc := (coordinate 1 (MultiIndex.zero 1)).le_opNorm h
      change ‖h.val (MultiIndex.zero 1)‖ ≤
        ‖coordinate 1 (MultiIndex.zero 1)‖ * ‖h‖ at hc
      have hcoef : 0 ≤ (4 / Real.sqrt 3) *
          ‖toLpThree unitChoquard‖ :=
        mul_nonneg (div_nonneg (by norm_num) (Real.sqrt_nonneg _)) (norm_nonneg _)
      calc
        ‖crossDensityField unitChoquard h‖ ≤
            (4 / Real.sqrt 3) * ‖toLpThree unitChoquard‖ *
              ‖h.val (MultiIndex.zero 1)‖ := hb
        _ ≤ (4 / Real.sqrt 3) * ‖toLpThree unitChoquard‖ *
              (‖coordinate 1 (MultiIndex.zero 1)‖ * ‖h‖) :=
          mul_le_mul_of_nonneg_left hc hcoef
        _ = _ := by ring)

@[simp] theorem groundCrossFieldMap_apply (h : WeakSpace 1) :
    groundCrossFieldMap h =
      crossDensityField unitChoquard h := rfl

end StrongCoupling.Pekar

end

section

open MeasureTheory
namespace StrongCoupling.Pekar

def groundPotentialBound : ℝ :=
  Classical.choose exists_unitChoquardPotential_bound

lemma groundPotentialBound_nonneg : 0 ≤ groundPotentialBound :=
  (Classical.choose_spec exists_unitChoquardPotential_bound).1

lemma groundPotentialBound_pointwise (x : ℝ³) :
    ‖unitChoquardPotential x‖ ≤ groundPotentialBound :=
  (Classical.choose_spec exists_unitChoquardPotential_bound).2 x

def groundPotentialMap : L²₃ →L[ℂ] L²₃ :=
  boundedMultiplier (E := ℂ) unitChoquardPotential
    unitChoquardPotential_continuous.measurable
    (Filter.Eventually.of_forall groundPotentialBound_pointwise)

theorem groundPotentialMap_ae (u : L²₃) :
    (fun x => unitChoquardPotential x * u x) =ᵐ[volume]
      groundPotentialMap u := by
  simpa only [groundPotentialMap, smul_eq_mul] using
    (boundedMultiplier_ae (E := ℂ) unitChoquardPotential
      unitChoquardPotential_continuous.measurable
      (Filter.Eventually.of_forall groundPotentialBound_pointwise) u)

end StrongCoupling.Pekar

end

section

open MeasureTheory
open scoped InnerProductSpace
namespace StrongCoupling.Pekar

private lemma real_source_pair_algebra (a b c d : ℝ) :
    (⟪(a : ℂ) * (b : ℂ) + (2 : ℂ) * ((c : ℂ) * (d : ℂ)),
      (b : ℂ)⟫_ℂ).re =
      (⟪(a : ℂ) * (b : ℂ), (b : ℂ)⟫_ℂ).re + 2 * ((d * b) * c) := by
  have he : (a : ℂ) * (b : ℂ) + (2 : ℂ) * ((c : ℂ) * (d : ℂ)) =
      ((a * b + 2 * c * d : ℝ) : ℂ) := by
    push_cast
    ring
  have hleft : (⟪(a : ℂ) * (b : ℂ) + (2 : ℂ) * ((c : ℂ) * (d : ℂ)),
      (b : ℂ)⟫_ℂ).re = a * b ^ 2 + 2 * ((d * b) * c) := by
    rw [he, RCLike.inner_apply', Complex.conj_ofReal,
      ← Complex.ofReal_mul, Complex.ofReal_re]
    ring
  have hright : (⟪(a : ℂ) * (b : ℂ), (b : ℂ)⟫_ℂ).re = a * b ^ 2 := by
    rw [← Complex.ofReal_mul, RCLike.inner_apply', Complex.conj_ofReal,
      ← Complex.ofReal_mul, Complex.ofReal_re]
    ring
  rw [hleft, hright]

theorem halfSpaceGround_full_source_pairing
    (h : RealWeakSpace 1) :
    let g := RealWeakSpace.toComplex h
    (⟪unitLinearizedSource g,
      g.val (MultiIndex.zero 1)⟫_ℂ).re =
      (⟪groundPotentialMap
          (g.val (MultiIndex.zero 1)),
        g.val (MultiIndex.zero 1)⟫_ℂ).re +
      8 * Real.pi * ‖groundCrossFieldMap g‖ ^ 2 := by
  dsimp only
  let g := RealWeakSpace.toComplex h
  let u := g.val (MultiIndex.zero 1)
  let ρ := crossDensity unitChoquard g
  have hρ₁ : MemLp ρ 1 volume := crossDensity_memLp_one unitChoquard g
  have hρ₃ : MemLp ρ 3 volume := crossDensity_memLp_three unitChoquard g
  have hCi : Integrable (fun x => ρ x * ∫ y, ‖x - y‖⁻¹ * ρ y) volume :=
    integrable_coulombPairing_outer hρ₁ hρ₁ hρ₃
  have hVi : Integrable (fun x =>
      (⟪groundPotentialMap u x, u x⟫_ℂ).re) volume :=
    Complex.reCLM.integrable_comp
      (L2.integrable_inner (𝕜 := ℂ) (groundPotentialMap u) u)
  have hs : (⟪unitLinearizedSource g, u⟫_ℂ).re =
      ∫ x, (⟪unitLinearizedSource g x, u x⟫_ℂ).re := by
    rw [L2.inner_def]
    exact (integral_re (L2.integrable_inner (𝕜 := ℂ)
      (unitLinearizedSource g) u)).symm
  have hv : (⟪groundPotentialMap u, u⟫_ℂ).re =
      ∫ x, (⟪groundPotentialMap u x, u x⟫_ℂ).re := by
    rw [L2.inner_def]
    exact (integral_re (L2.integrable_inner (𝕜 := ℂ)
      (groundPotentialMap u) u)).symm
  have hpoint : (fun x => (⟪unitLinearizedSource g x, u x⟫_ℂ).re) =ᵐ[volume]
      (fun x => (⟪groundPotentialMap u x, u x⟫_ℂ).re +
        2 * (ρ x * ∫ y, ‖x - y‖⁻¹ * ρ y)) := by
    filter_upwards [unitLinearizedSource_ae g,
      groundPotentialMap_ae u,
      RealWeakSpace.coordinate_ae_real h (MultiIndex.zero 1),
      unitChoquard_zeroth_ae] with x hsrc hV hu hQ
    change (u x).im = 0 at hu
    have hu' : u x = ((u x).re : ℂ) := by
      apply Complex.ext
      · rfl
      · simpa only [Complex.ofReal_im] using hu
    have hpot : unitChoquardPotential x =
        (((unitChoquardPotential x).re : ℝ) : ℂ) := by
      apply Complex.ext
      · rfl
      · simpa only [Complex.ofReal_im] using unitChoquardPotential_im x
    have hQ' : unitChoquardRepresentative x =
        (((unitChoquardRepresentative x).re : ℝ) : ℂ) := by
      apply Complex.ext
      · rfl
      · simpa only [Complex.ofReal_im] using unitChoquardRepresentative_im x
    have hρx : ρ x = (unitChoquardRepresentative x).re * (u x).re := by
      dsimp only [ρ, crossDensity, u, g]
      rw [hQ, hu', hQ']
      simp only [Complex.star_def, Complex.conj_ofReal,
        ← Complex.ofReal_mul, Complex.ofReal_re]
    have hC : unitLinearizedCoulomb g x =
        ((∫ y, ‖x - y‖⁻¹ * ρ y : ℝ) : ℂ) := by
      unfold unitLinearizedCoulomb
      exact coulombPotential_ofReal (ρ := ρ) x
    rw [hsrc, ← hV, hC, hu', hpot, hQ', hρx]
    change (⟪((unitChoquardPotential x).re : ℂ) * ((u x).re : ℂ) +
      (2 : ℂ) * (((∫ y, ‖x - y‖⁻¹ * ρ y : ℝ) : ℂ) *
        ((unitChoquardRepresentative x).re : ℂ)),
      ((u x).re : ℂ)⟫_ℂ).re = _
    exact real_source_pair_algebra _ _ _ _
  rw [hs, hv, integral_congr_ae hpoint,
    integral_add hVi (hCi.const_mul 2), integral_const_mul]
  have hfield := densityValue_norm_sq ρ hρ₁ hρ₃
  change ‖groundCrossFieldMap g‖ ^ 2 =
    (1 / (4 * Real.pi)) * coulombPairing ρ ρ at hfield
  unfold coulombPairing at hfield
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi] at hfield ⊢
  linarith

end StrongCoupling.Pekar

end

section

open MeasureTheory
open scoped InnerProductSpace
namespace StrongCoupling.Pekar

private def realSobolevInclusion :
    RealWeakSpace 1 →L[ℝ] WeakSpace 1 :=
  LinearMap.mkContinuous
    { toFun := RealWeakSpace.toComplex
      map_add' := fun h k => Subtype.ext rfl
      map_smul' := fun t h => Subtype.ext rfl }
    1
    (fun h => by
      change ‖RealWeakSpace.toComplex h‖ ≤ 1 * ‖h‖
      rw [RealWeakSpace.norm_toComplex, one_mul])

private theorem full_realForm_eq_continuous_terms (h : RealWeakSpace 1) :
    let g := RealWeakSpace.toComplex h
    unitLinearizedRealForm h h =
      ‖gradientMap g‖ ^ 2 +
      ‖g.val (MultiIndex.zero 1)‖ ^ 2 -
      (⟪groundPotentialMap
          (g.val (MultiIndex.zero 1)),
        g.val (MultiIndex.zero 1)⟫_ℂ).re -
      8 * Real.pi * ‖groundCrossFieldMap g‖ ^ 2 := by
  dsimp only
  have hs := halfSpaceGround_full_source_pairing h
  dsimp only at hs
  unfold unitLinearizedRealForm unitLinearizedTestPairing
  rw [Complex.sub_re, Complex.add_re,
    inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hs]
  change ((‖gradientMap (RealWeakSpace.toComplex h)‖ : ℂ) ^ 2).re +
    ((‖(RealWeakSpace.toComplex h).val (MultiIndex.zero 1)‖ : ℂ) ^ 2).re -
    ((⟪groundPotentialMap
      ((RealWeakSpace.toComplex h).val (MultiIndex.zero 1)),
      (RealWeakSpace.toComplex h).val (MultiIndex.zero 1)⟫_ℂ).re +
      8 * Real.pi * ‖groundCrossFieldMap
        (RealWeakSpace.toComplex h)‖ ^ 2) = _
  simp only [← Complex.ofReal_pow, Complex.ofReal_re]
  ring

theorem continuous_halfSpaceGround_full_realForm_diagonal :
    Continuous (fun h : RealWeakSpace 1 => unitLinearizedRealForm h h) := by
  let I := realSobolevInclusion
  let G : RealWeakSpace 1 →L[ℝ]
      PiLp 2 (fun _ : Fin 3 => L²₃) :=
    (gradientMap.restrictScalars ℝ).comp I
  let Z : RealWeakSpace 1 →L[ℝ] L²₃ :=
    ((coordinate 1 (MultiIndex.zero 1)).restrictScalars ℝ).comp I
  let C : RealWeakSpace 1 →L[ℝ] L²₃ :=
    groundCrossFieldMap.comp I
  have hrep : (fun h : RealWeakSpace 1 => unitLinearizedRealForm h h) =
      fun h => ‖G h‖ ^ 2 + ‖Z h‖ ^ 2 -
        (⟪groundPotentialMap (Z h), Z h⟫_ℂ).re -
        8 * Real.pi * ‖C h‖ ^ 2 := by
    funext h
    exact full_realForm_eq_continuous_terms h
  rw [hrep]
  have hpot : Continuous (fun h : RealWeakSpace 1 =>
      (⟪groundPotentialMap (Z h), Z h⟫_ℂ).re) :=
    Complex.continuous_re.comp
      (((groundPotentialMap.continuous.comp Z.continuous).inner
        Z.continuous))
  exact (((G.continuous.norm.pow 2).add (Z.continuous.norm.pow 2)).sub hpot).sub
    (continuous_const.mul (C.continuous.norm.pow 2))

end StrongCoupling.Pekar

end
