module

public import MathPhys.Analysis.Measure.Multiplier
public import StrongCoupling.Analysis.Riesz
public import StrongCoupling.Analysis.Riesz.Coulomb
public import StrongCoupling.Analysis.Riesz.Homogeneous
public import StrongCoupling.Analysis.Riesz.Polarization
public import StrongCoupling.Analysis.Sobolev
public import StrongCoupling.Analysis.Sobolev.Dilation
public import StrongCoupling.Analysis.Sobolev.Modulus
public import StrongCoupling.Analysis.Sobolev.Mollification
public import StrongCoupling.Analysis.Sobolev.Test
public import StrongCoupling.Analysis.Sobolev.WeakGraph
public import StrongCoupling.Classical.Electron.EnergySpace
public import StrongCoupling.Classical.Functional.Basic
public import StrongCoupling.Classical.Functional.CrossDensity
public import StrongCoupling.Classical.Functional.Infimum
public import StrongCoupling.Classical.Functional.Polarization
public import StrongCoupling.Classical.Hessian.Modes.FormContinuity
public import StrongCoupling.Classical.Hessian.Modes.OddKernel
public import StrongCoupling.Classical.Hessian.Radial.Linearization
public import StrongCoupling.Classical.Hessian.Radial.Profile
public import StrongCoupling.Classical.Hessian.Radial.RealForm
public import StrongCoupling.Classical.Hessian.RealForms
public import StrongCoupling.Classical.Hessian.UnitKernel
public import StrongCoupling.Classical.Minimizers.Centered

/-!
# Returning to the physical Pekar scale
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2
open StrongCoupling.Analysis.Sobolev StrongCoupling.Analysis.Riesz

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open scoped InnerProductSpace
namespace StrongCoupling.Pekar

lemma unitChoquardScale_sq :
    unitChoquardScale ^ 2 = -3 * massEnergy 1 := by
  exact Real.sq_sqrt (by linarith [massEnergy_one_neg])

lemma unitLinearizedTransportFactor_sq :
    unitLinearizedTransportFactor ^ 2 =
      unitChoquardAmplitude ^ 2 * unitChoquardScale ^ 3 := by
  unfold unitLinearizedTransportFactor
  rw [div_pow]
  have hA := dilationAmplitude_sq (V := ℝ³) unitChoquardScale unitChoquardScale_pos
  simp only [finrank_euclideanSpace_fin] at hA
  have hne : dilationAmplitude ℝ³ unitChoquardScale ≠ 0 :=
    (Real.rpow_pos_of_pos unitChoquardScale_pos _).ne'
  apply (div_eq_iff (pow_ne_zero 2 hne)).mpr
  calc
    _ = unitChoquardAmplitude ^ 2 * 1 := by ring
    _ = unitChoquardAmplitude ^ 2 *
        (dilationAmplitude ℝ³ unitChoquardScale ^ 2 * unitChoquardScale ^ 3) := by rw [hA]
    _ = _ := by ring

lemma unitChoquard_amplitude_scale_fourth :
    unitChoquardAmplitude ^ 2 * unitChoquardScale ^ 4 = 1 / (2 * Real.pi) := by
  have hμ : -3 * massEnergy 1 ≠ 0 := by linarith [massEnergy_one_neg]
  calc
    _ = (unitChoquardAmplitude ^ 2 * unitChoquardScale ^ 2) *
      unitChoquardScale ^ 2 := by ring
    _ = ((1 / (2 * Real.pi)) / (-3 * massEnergy 1)) *
      (-3 * massEnergy 1) := by
        rw [unitChoquard_amplitude_scale_identity, unitChoquardScale_sq]
    _ = _ := div_mul_cancel₀ _ hμ

/-- The positive factor introduced by using the profile amplitude on tests,
in addition to the unitary spatial dilation. -/
def unitLinearizedFormScale : ℝ :=
  unitLinearizedTransportFactor ^ 2 * unitChoquardScale⁻¹ ^ 2

lemma unitLinearizedFormScale_pos : 0 < unitLinearizedFormScale := by
  unfold unitLinearizedFormScale
  exact mul_pos (sq_pos_of_pos unitLinearizedTransportFactor_pos)
    (sq_pos_of_pos (inv_pos.mpr unitChoquardScale_pos))

lemma unitLinearizedFormScale_eq :
    unitLinearizedFormScale = unitChoquardAmplitude ^ 2 * unitChoquardScale := by
  unfold unitLinearizedFormScale
  rw [unitLinearizedTransportFactor_sq]
  field_simp [unitChoquardScale_pos.ne']

lemma unitLinearizedFormScale_coulomb :
    2 * (unitChoquardAmplitude ^ 4 * unitChoquardScale ^ 5) =
      unitLinearizedFormScale * (1 / Real.pi) := by
  rw [unitLinearizedFormScale_eq]
  calc
    _ = (unitChoquardAmplitude ^ 2 * unitChoquardScale) *
      (2 * (unitChoquardAmplitude ^ 2 * unitChoquardScale ^ 4)) := by ring
    _ = _ := by rw [unitChoquard_amplitude_scale_fourth]; field_simp

private lemma scaled_real_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (c d : ℝ) (x y : E) :
    (⟪c • x, d • y⟫_ℂ).re = c * d * (⟪x, y⟫_ℂ).re := by
  simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_real_left,
    inner_smul_real_right, smul_eq_mul]
  change ((d : ℂ) * ((c : ℂ) * ⟪x, y⟫_ℂ)).re = _
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

private lemma transport_toComplex (h : RealWeakSpace 1) :
    RealWeakSpace.toComplex (unitLinearizedTransport h) =
      unitLinearizedTransportFactor • dilate unitChoquardScale
        unitChoquardScale_pos (RealWeakSpace.toComplex h) := by
  apply Subtype.ext
  rfl

private lemma transport_zeroth (h : RealWeakSpace 1) :
    (RealWeakSpace.toComplex (unitLinearizedTransport h)).val
      (MultiIndex.zero 1) =
      unitLinearizedTransportFactor •
        dilation unitChoquardScale unitChoquardScale_pos
          ((RealWeakSpace.toComplex h).val (MultiIndex.zero 1)) := by
  rw [transport_toComplex]
  have hs := (coordinate 1 (MultiIndex.zero 1)).map_smul_of_tower
    unitLinearizedTransportFactor
    (dilate unitChoquardScale unitChoquardScale_pos
      (RealWeakSpace.toComplex h))
  exact hs.trans (congrArg (fun v : L²₃ => unitLinearizedTransportFactor • v)
    (dilate_zeroth _ _ _))

private lemma transport_gradient_pairing (h k : RealWeakSpace 1) :
    (⟪gradientMap (RealWeakSpace.toComplex (unitLinearizedTransport h)),
      gradientMap (RealWeakSpace.toComplex (unitLinearizedTransport k))⟫_ℂ).re =
      unitLinearizedFormScale *
        (⟪gradientMap (RealWeakSpace.toComplex h),
          gradientMap (RealWeakSpace.toComplex k)⟫_ℂ).re := by
  rw [transport_toComplex, transport_toComplex,
    gradientMap.map_smul_of_tower, gradientMap.map_smul_of_tower]
  calc
    _ = unitLinearizedTransportFactor * unitLinearizedTransportFactor *
      (⟪gradientMap (dilate unitChoquardScale unitChoquardScale_pos
          (RealWeakSpace.toComplex h)),
        gradientMap (dilate unitChoquardScale unitChoquardScale_pos
          (RealWeakSpace.toComplex k))⟫_ℂ).re := by
      with_unfolding_all exact (scaled_real_inner unitLinearizedTransportFactor
        unitLinearizedTransportFactor _ _)
    _ = _ := by
      rw [linearized_gradient_dilation]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      unfold unitLinearizedFormScale
      ring

private lemma transport_mass_pairing (h k : RealWeakSpace 1) :
    (⟪(RealWeakSpace.toComplex (unitLinearizedTransport h)).val (MultiIndex.zero 1),
      (RealWeakSpace.toComplex (unitLinearizedTransport k)).val (MultiIndex.zero 1)⟫_ℂ).re =
      unitLinearizedTransportFactor ^ 2 *
        (⟪(RealWeakSpace.toComplex h).val (MultiIndex.zero 1),
          (RealWeakSpace.toComplex k).val (MultiIndex.zero 1)⟫_ℂ).re := by
  rw [transport_zeroth, transport_zeroth]
  calc
    _ = unitLinearizedTransportFactor * unitLinearizedTransportFactor *
      (⟪dilation unitChoquardScale unitChoquardScale_pos
          ((RealWeakSpace.toComplex h).val (MultiIndex.zero 1)),
        dilation unitChoquardScale unitChoquardScale_pos
          ((RealWeakSpace.toComplex k).val (MultiIndex.zero 1))⟫_ℂ).re := by
      with_unfolding_all exact (scaled_real_inner unitLinearizedTransportFactor
        unitLinearizedTransportFactor _ _)
    _ = _ := by
      rw [(dilation unitChoquardScale unitChoquardScale_pos).inner_map_map
        (𝕜 := ℂ) ((RealWeakSpace.toComplex h).val (MultiIndex.zero 1))
        ((RealWeakSpace.toComplex k).val (MultiIndex.zero 1))]
      ring

private lemma transport_potential_pairing (h k : RealWeakSpace 1) :
    (⟪groundPotentialMap
      ((RealWeakSpace.toComplex (unitLinearizedTransport h)).val (MultiIndex.zero 1)),
      (RealWeakSpace.toComplex (unitLinearizedTransport k)).val (MultiIndex.zero 1)⟫_ℂ).re =
      unitLinearizedFormScale *
        (⟪potentialCLM centeredMinimizer centeredMinimizer_mass
          centeredMinimizer_energy
            ((RealWeakSpace.toComplex h).val (MultiIndex.zero 1)),
          (RealWeakSpace.toComplex k).val (MultiIndex.zero 1)⟫_ℂ).re := by
  rw [transport_zeroth, transport_zeroth,
    groundPotentialMap.map_smul_of_tower, unitPotential_dilation, smul_smul]
  calc
    _ = (unitLinearizedTransportFactor * (-3 * massEnergy 1)⁻¹) *
      unitLinearizedTransportFactor *
      (⟪dilation unitChoquardScale unitChoquardScale_pos
          (potentialCLM centeredMinimizer centeredMinimizer_mass
            centeredMinimizer_energy
              ((RealWeakSpace.toComplex h).val (MultiIndex.zero 1))),
        dilation unitChoquardScale unitChoquardScale_pos
          ((RealWeakSpace.toComplex k).val (MultiIndex.zero 1))⟫_ℂ).re := by
      with_unfolding_all exact (scaled_real_inner
        (unitLinearizedTransportFactor * (-3 * massEnergy 1)⁻¹)
        unitLinearizedTransportFactor _ _)
    _ = _ := by
      rw [(dilation unitChoquardScale unitChoquardScale_pos).inner_map_map
        (𝕜 := ℂ)
        (potentialCLM centeredMinimizer centeredMinimizer_mass
          centeredMinimizer_energy
            ((RealWeakSpace.toComplex h).val (MultiIndex.zero 1)))
        ((RealWeakSpace.toComplex k).val (MultiIndex.zero 1))]
      have hscale : unitChoquardScale⁻¹ ^ 2 = (-3 * massEnergy 1)⁻¹ := by
        rw [inv_pow, unitChoquardScale_sq]
      unfold unitLinearizedFormScale
      rw [hscale]
      ring

/-- The physical and unit real H¹ forms intertwine with exactly the positive
factor coming from the manuscript's length and amplitude normalization. -/
theorem unitLinearizedRealForm_scaling (h k : RealWeakSpace 1) :
    unitLinearizedRealForm (unitLinearizedTransport h) (unitLinearizedTransport k) =
      unitLinearizedFormScale * physicalLinearizedRealForm h k := by
  have hs := choquardReal_source_pairing (unitLinearizedTransport h)
    (unitLinearizedTransport k)
  dsimp only at hs
  unfold unitLinearizedRealForm unitLinearizedTestPairing
  simp only [Complex.sub_re, Complex.add_re]
  rw [hs, transport_gradient_pairing, transport_mass_pairing, transport_potential_pairing,
    unitLinearizedTransport_coulomb_pairing]
  have hc := coulombPairing_symm
    (crossDensity_memLp_one centeredMinimizer (RealWeakSpace.toComplex k))
    (crossDensity_memLp_three centeredMinimizer (RealWeakSpace.toComplex k))
    (crossDensity_memLp_one centeredMinimizer (RealWeakSpace.toComplex h))
    (crossDensity_memLp_three centeredMinimizer (RealWeakSpace.toComplex h))
  rw [hc, physicalLinearizedRealForm_coulomb]
  have hnonlocal := unitLinearizedFormScale_coulomb
  have hmass : unitLinearizedFormScale * (-3 * massEnergy 1) =
      unitLinearizedTransportFactor ^ 2 := by
    unfold unitLinearizedFormScale
    rw [← unitChoquardScale_sq]
    field_simp [unitChoquardScale_pos.ne']
  unfold electronSesq
  simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  nlinarith [congrArg (fun t : ℝ => t * coulombPairing
    (crossDensity centeredMinimizer (RealWeakSpace.toComplex h))
    (crossDensity centeredMinimizer (RealWeakSpace.toComplex k))) hnonlocal,
    congrArg (fun t : ℝ => t *
      (⟪(RealWeakSpace.toComplex h).val (MultiIndex.zero 1),
        (RealWeakSpace.toComplex k).val (MultiIndex.zero 1)⟫_ℂ).re) hmass]

/-- Exact L² mass-pairing transport, shared by the constrained kernel and
its scaling response. This exposes the already proved normalization identity. -/
theorem unitLinearizedTransport_mass_pairing (h k : RealWeakSpace 1) :
    (⟪(RealWeakSpace.toComplex (unitLinearizedTransport h)).val (MultiIndex.zero 1),
      (RealWeakSpace.toComplex (unitLinearizedTransport k)).val (MultiIndex.zero 1)⟫_ℂ).re =
      unitLinearizedTransportFactor ^ 2 *
        (⟪(RealWeakSpace.toComplex h).val (MultiIndex.zero 1),
          (RealWeakSpace.toComplex k).val (MultiIndex.zero 1)⟫_ℂ).re :=
  transport_mass_pairing h k

end StrongCoupling.Pekar

end

section

open MeasureTheory Filter
open scoped InnerProductSpace BigOperators
namespace StrongCoupling.Pekar

private lemma normalization_dilation_add (h k : WeakSpace 1) :
    dilate unitChoquardScale unitChoquardScale_pos (h+k) =
      dilate unitChoquardScale unitChoquardScale_pos h +
      dilate unitChoquardScale unitChoquardScale_pos k := by
  apply weakSpace_zeroth_injective 1
  simp only [dilate_zeroth]
  have hc (u v : WeakSpace 1) : (u+v).val (MultiIndex.zero 1) =
      u.val (MultiIndex.zero 1) + v.val (MultiIndex.zero 1) :=
    (coordinate 1 (MultiIndex.zero 1)).map_add u v
  rw [hc, hc, dilate_zeroth, dilate_zeroth, map_add]

private lemma normalization_real_dilation_add (h k : RealWeakSpace 1) :
    realDilation unitChoquardScale unitChoquardScale_pos (h+k) =
      realDilation unitChoquardScale unitChoquardScale_pos h +
      realDilation unitChoquardScale unitChoquardScale_pos k := by
  apply Subtype.ext
  change (dilate unitChoquardScale unitChoquardScale_pos
    (RealWeakSpace.toComplex h + RealWeakSpace.toComplex k)).val =
    (dilate unitChoquardScale unitChoquardScale_pos
      (RealWeakSpace.toComplex h) +
      dilate unitChoquardScale unitChoquardScale_pos
      (RealWeakSpace.toComplex k)).val
  exact congrArg (fun u : WeakSpace 1 => u.val) (normalization_dilation_add _ _)

/-- The normalization on tests is real linear on the graphs. -/
def unitLinearizedTransportLinear : RealWeakSpace 1 →ₗ[ℝ] RealWeakSpace 1 where
  toFun := unitLinearizedTransport
  map_add' h k := by
    unfold unitLinearizedTransport
    rw [normalization_real_dilation_add, smul_add]
  map_smul' c h := by
    change unitLinearizedTransport (c • h) = c • unitLinearizedTransport h
    unfold unitLinearizedTransport
    rw [realDilation_smul]
    exact smul_comm _ _ _

/-- A physical derivative mode, obtained from an normalized H¹
mode by the verified inverse scaling. Its literal derivative is proved below. -/
def centeredRealDerivativeMode (j : Fin 3) : RealWeakSpace 1 :=
  unitChoquardScale • unitLinearizedTransportInverse
    (translationMode (axis j) (axis_norm j))

lemma centeredRealDerivativeMode_transport (j : Fin 3) :
    unitLinearizedTransportLinear (centeredRealDerivativeMode j) =
      unitChoquardScale •
        translationMode (axis j) (axis_norm j) := by
  unfold centeredRealDerivativeMode
  rw [map_smul]
  exact congrArg (fun v : RealWeakSpace 1 => unitChoquardScale • v)
    (unitLinearizedTransport_right_inverse _)

private lemma normalized_profile_direction (x n : ℝ³) :
    fderiv ℝ unitChoquardRepresentative x n =
      (unitChoquardAmplitude : ℂ) * (unitChoquardScale⁻¹ : ℝ) *
        fderiv ℝ centeredRepresentative (unitChoquardScale⁻¹ • x) n := by
  let L : ℝ³ →L[ℝ] ℝ³ :=
    unitChoquardScale⁻¹ • ContinuousLinearMap.id ℝ ℝ³
  have hd := (((centeredRepresentative_contDiff.differentiable (by simp) _).hasFDerivAt).comp
    x L.hasFDerivAt).const_smul (unitChoquardAmplitude : ℂ)
  have he := congrArg (fun F : ℝ³ →L[ℝ] ℂ => F n) hd.fderiv
  change fderiv ℝ unitChoquardRepresentative x n =
    (unitChoquardAmplitude : ℂ) •
      (fderiv ℝ centeredRepresentative (unitChoquardScale⁻¹ • x)
        (unitChoquardScale⁻¹ • n)) at he
  rw [map_smul] at he
  simpa only [Complex.real_smul, smul_eq_mul, mul_assoc] using he

/-- The physical modes' L² representatives are ∂ⱼψ, with no
unidentified scalar or assumed derivative vector. -/
theorem centeredRealDerivativeMode_zeroth_ae (j : Fin 3) :
    (RealWeakSpace.toComplex (centeredRealDerivativeMode j)).val
      (MultiIndex.zero 1) =ᵐ[volume]
      (fun x => fderiv ℝ centeredRepresentative x (axis j)) := by
  let a := unitChoquardScale
  let b := unitChoquardAmplitude
  let m := translationMode (axis j) (axis_norm j)
  let v := unitLinearizedTransportInverse m
  have ht := unitLinearizedTransport_zeroth_ae v
  rw [unitLinearizedTransport_right_inverse m] at ht
  have hm := translationMode_zeroth_ae
    (axis j) (axis_norm j)
  have hv : (fun x => (b : ℂ) * v.val (MultiIndex.zero 1) (a⁻¹ • x)) =ᵐ[volume]
      (fun x => fderiv ℝ unitChoquardRepresentative x (axis j)) :=
    ht.symm.trans hm
  have hp := (Measure.quasiMeasurePreserving_smul
    (volume : Measure ℝ³) unitChoquardScale_pos.ne').ae hv
  have hs := Lp.coeFn_smul a (v.val (MultiIndex.zero 1))
  filter_upwards [hp, hs] with x hx hs
  change (a • v.val (MultiIndex.zero 1) : L²₃) x = _
  rw [hs]
  change (a : ℂ) * v.val (MultiIndex.zero 1) x = _
  rw [normalized_profile_direction, smul_smul, inv_mul_cancel₀ unitChoquardScale_pos.ne',
    one_smul] at hx
  have hb : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr unitChoquardAmplitude_pos.ne'
  have hvx : v.val (MultiIndex.zero 1) x =
      ((a⁻¹ : ℝ) : ℂ) * fderiv ℝ centeredRepresentative x (axis j) := by
    apply (mul_left_cancel₀ hb)
    simpa only [mul_assoc] using hx
  rw [hvx, ← mul_assoc, ← Complex.ofReal_mul,
    mul_inv_cancel₀ unitChoquardScale_pos.ne', Complex.ofReal_one, one_mul]

lemma physical_unit_kernel_iff (h : RealWeakSpace 1) :
    (∀ g : RealWeakSpace 1, physicalLinearizedRealForm g h = 0) ↔
      (∀ g : RealWeakSpace 1,
        unitLinearizedRealForm g (unitLinearizedTransport h) = 0) := by
  constructor
  · intro hh g
    obtain ⟨k, rfl⟩ := unitLinearizedTransport_bijective.surjective g
    rw [unitLinearizedRealForm_scaling, hh k, mul_zero]
  · intro hh g
    have hz := hh (unitLinearizedTransport g)
    rw [unitLinearizedRealForm_scaling] at hz
    exact (mul_eq_zero.mp hz).resolve_left unitLinearizedFormScale_pos.ne'

/-- Physical PN in the exact real H¹ test-first convention. The three
vectors have the literal derivative representatives proved above. -/
theorem physicalTranslationKernel_characterization (h : RealWeakSpace 1) :
    (∀ g : RealWeakSpace 1, physicalLinearizedRealForm g h = 0) ↔
      ∃ c : Fin 3 → ℝ, h = ∑ j : Fin 3, c j • centeredRealDerivativeMode j := by
  rw [physical_unit_kernel_iff, unitLinearizedForm_kernel_iff]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨fun j => c j / unitChoquardScale, ?_⟩
    apply unitLinearizedTransport_bijective.injective
    change unitLinearizedTransportLinear h = unitLinearizedTransportLinear _
    rw [map_sum]
    change unitLinearizedTransport h = _
    rw [hc]
    apply Finset.sum_congr rfl
    intro j hj
    rw [map_smul, centeredRealDerivativeMode_transport, smul_smul,
      div_mul_cancel₀ _ unitChoquardScale_pos.ne']
  · rintro ⟨c, rfl⟩
    refine ⟨fun j => c j * unitChoquardScale, ?_⟩
    change unitLinearizedTransportLinear _ = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [map_smul, centeredRealDerivativeMode_transport, smul_smul]

end StrongCoupling.Pekar

end
