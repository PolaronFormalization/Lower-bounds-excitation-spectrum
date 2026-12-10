module

public import Mathlib.LinearAlgebra.Dimension.Constructions
public import StrongCoupling.Classical.Hessian.Operator.Definition
public import StrongCoupling.Classical.Hessian.Operator.Orthogonality
public import StrongCoupling.Classical.Hessian.Operator.Variations

/-!
# The translation zero modes of the second variation
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2 StrongCoupling.Analysis.Sobolev StrongCoupling.Analysis.Riesz

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace
namespace StrongCoupling.Pekar

private lemma orbit_real_inner_eq_re {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [InnerProductSpace ℂ H] (x y : H) :
    ⟪x, y⟫_ℝ = (⟪x, y⟫_ℂ).re := by
  have hr := norm_add_sq_real x y
  have hc := norm_add_sq (𝕜 := ℂ) x y
  change ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + 2 * (⟪x, y⟫_ℂ).re + ‖y‖ ^ 2 at hc
  linarith

lemma continuous_crossDensityField_right (u : WeakSpace 1) :
    Continuous (crossDensityField u) := by
  have he (h : WeakSpace 1) : crossDensityField u h =
      (1 / 2 : ℝ) • (optimalField (u + h) - optimalField u - optimalField h) := by
    have htwo : (2 : ℝ) • crossDensityField u h =
        optimalField (u + h) - optimalField u - optimalField h := by
      rw [optimalField_add_expanded]
      abel
    rw [← htwo, smul_smul]
    norm_num
  have hfun : crossDensityField u = (fun h =>
      (1 / 2 : ℝ) • (optimalField (u + h) - optimalField u - optimalField h)) :=
    funext he
  rw [hfun]
  have hscalar : Continuous (fun _ : WeakSpace 1 => (1 / 2 : ℝ)) := continuous_const
  exact hscalar.smul
    (((continuous_optimalField.comp
    (continuous_const.add continuous_id)).sub continuous_const).sub continuous_optimalField)

private lemma continuous_orbit_quadratic (u : WeakSpace 1) :
    Continuous (fun h => electronVariationQuadratic u h -
      3 * massEnergy 1 * ‖h.val (MultiIndex.zero 1)‖ ^ 2) := by
  have hc := continuous_crossDensityField_right u
  have hq : Continuous (electronVariationQuadratic u) := by
    exact ((continuous_gradientNorm.pow 2).sub
      ((continuous_const.inner continuous_optimalField).const_mul 2)).sub
        ((hc.norm.pow 2).const_mul 4)
  exact hq.sub ((((coordinate 1 (MultiIndex.zero 1)).continuous).norm.pow 2).const_mul
    (3 * massEnergy 1))

private lemma orbit_linear_euler (u z : WeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy u = massEnergy 1) :
    electronVariationLinear u z = 6 * massEnergy 1 *
      ⟪u.val (MultiIndex.zero 1), z.val (MultiIndex.zero 1)⟫_ℝ := by
  have hs := stationarity_of_minimizer u hmass henergy z
  unfold electronVariationLinear
  rw [orbit_real_inner_eq_re, orbit_real_inner_eq_re, orbit_real_inner_eq_re]
  linarith

private lemma orbit_mass_affine (u z : WeakSpace 1) (t : ℝ) :
    ‖(u + t • z).val (MultiIndex.zero 1)‖ ^ 2 =
      ‖u.val (MultiIndex.zero 1)‖ ^ 2 +
        2 * t * ⟪u.val (MultiIndex.zero 1), z.val (MultiIndex.zero 1)⟫_ℝ +
        t ^ 2 * ‖z.val (MultiIndex.zero 1)‖ ^ 2 := by
  change ‖u.val (MultiIndex.zero 1) + t • z.val (MultiIndex.zero 1)‖ ^ 2 = _
  rw [norm_add_sq_real, norm_smul, real_inner_smul_right]
  simp only [mul_pow, Real.norm_eq_abs, sq_abs]
  ring

/-- An differentiable minimizer curve has zero constrained quadratic
coefficient in its H¹ tangent direction. -/
theorem constant_energy_curve_quadratic_zero
    (u h : WeakSpace 1) (γ : ℝ → WeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy u = massEnergy 1)
    (h0 : γ 0 = u) (hγ : HasDerivAt γ h 0)
    (hγmass : ∀ t, ‖(γ t).val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (hγenergy : ∀ t, electronEnergy (γ t) = massEnergy 1) :
    electronVariationQuadratic u h -
      3 * massEnergy 1 * ‖h.val (MultiIndex.zero 1)‖ ^ 2 = 0 := by
  let q : ℝ → WeakSpace 1 := fun t => t⁻¹ • (γ t - u)
  have hq : Tendsto q (𝓝[≠] 0) (𝓝 h) := by
    simpa only [zero_add, h0] using hγ.tendsto_slope_zero
  have heq : ∀ᶠ t : ℝ in 𝓝[≠] 0,
      electronVariationQuadratic u (q t) -
          3 * massEnergy 1 * ‖(q t).val (MultiIndex.zero 1)‖ ^ 2 =
        4 * t * ⟪crossDensityField u (q t), optimalField (q t)⟫_ℝ +
          t ^ 2 * ‖optimalField (q t)‖ ^ 2 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : t ≠ 0 := by simpa only [mem_compl_iff, mem_singleton_iff] using ht
    have hpath : u + t • q t = γ t := by
      dsimp [q]
      rw [smul_smul, mul_inv_cancel₀ ht0, one_smul]
      abel
    have he := electronEnergy_real_quartic u (q t) t
    rw [hpath, hγenergy t, henergy, orbit_linear_euler u (q t) hmass henergy] at he
    have hm := orbit_mass_affine u (q t) t
    rw [hpath, hγmass t, hmass] at hm
    have hm' := congrArg (fun a : ℝ => (3 * massEnergy 1) * a) hm
    have hz : t ^ 2 * (electronVariationQuadratic u (q t) -
        3 * massEnergy 1 * ‖(q t).val (MultiIndex.zero 1)‖ ^ 2 -
        4 * t * ⟪crossDensityField u (q t), optimalField (q t)⟫_ℝ -
        t ^ 2 * ‖optimalField (q t)‖ ^ 2) = 0 := by
      nlinarith [he, hm']
    have hf := (mul_eq_zero.mp hz).resolve_left (pow_ne_zero 2 ht0)
    linarith
  have ht : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hR : Tendsto (fun t : ℝ => ⟪crossDensityField u (q t), optimalField (q t)⟫_ℝ)
      (𝓝[≠] 0) (𝓝 ⟪crossDensityField u h, optimalField h⟫_ℝ) := by
    have hc : Continuous (fun z : WeakSpace 1 =>
        ⟪crossDensityField u z, optimalField z⟫_ℝ) :=
      (continuous_crossDensityField_right u).inner (𝕜 := ℝ) continuous_optimalField
    simpa only [Function.comp_def] using (hc.tendsto h).comp hq
  have hD : Tendsto (fun t : ℝ => ‖optimalField (q t)‖ ^ 2)
      (𝓝[≠] 0) (𝓝 (‖optimalField h‖ ^ 2)) := by
    simpa only [Function.comp_def, Pi.pow_apply] using
      ((continuous_optimalField.norm.pow 2).tendsto h).comp hq
  have hr := ((ht.const_mul 4).mul hR).add ((ht.pow 2).mul hD)
  have hr0 : Tendsto (fun t : ℝ =>
      4 * t * ⟪crossDensityField u (q t), optimalField (q t)⟫_ℝ +
        t ^ 2 * ‖optimalField (q t)‖ ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    simpa only [Function.comp_def, zero_mul, mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero] using hr
  have hl : Tendsto (fun t : ℝ => electronVariationQuadratic u (q t) -
      3 * massEnergy 1 * ‖(q t).val (MultiIndex.zero 1)‖ ^ 2)
      (𝓝[≠] 0) (𝓝 (electronVariationQuadratic u h -
        3 * massEnergy 1 * ‖h.val (MultiIndex.zero 1)‖ ^ 2)) := by
    simpa only [Function.comp_def] using ((continuous_orbit_quadratic u).tendsto h |>.comp hq)
  have heq' : (fun t : ℝ =>
      4 * t * ⟪crossDensityField u (q t), optimalField (q t)⟫_ℝ +
        t ^ 2 * ‖optimalField (q t)‖ ^ 2) =ᶠ[𝓝[≠] 0]
      (fun t : ℝ => electronVariationQuadratic u (q t) -
        3 * massEnergy 1 * ‖(q t).val (MultiIndex.zero 1)‖ ^ 2) := by
    filter_upwards [heq] with t ht
    exact ht.symm
  exact tendsto_nhds_unique hl (hr0.congr' heq')

/-- The chosen spatial electron generators have vanishing constrained
quadratic variation, derived from the translation orbit's mass and energy. -/
theorem orbitSpatialGenerator_quadratic_zero (j : Fin 3) :
    electronVariationQuadratic centeredMinimizer (orbitSpatialGenerator j) -
      3 * massEnergy 1 * ‖(orbitSpatialGenerator j).val (MultiIndex.zero 1)‖ ^ 2 = 0 := by
  have hγ : HasDerivAt (fun t : ℝ => translate 1 (t • axis j) centeredMinimizer)
      (orbitSpatialGenerator j) 0 := by
    have hg := (Classical.choose_spec exists_centeredMinimizer_spatial_generators).2
      j (0 : ℝ³)
    change HasDerivAt (fun t : ℝ => translate 1 (0 + t • axis j) centeredMinimizer)
      (translate 1 0 (orbitSpatialGenerator j)) 0 at hg
    simpa only [zero_add, translate_zero] using hg
  apply constant_energy_curve_quadratic_zero _ _ _
    centeredMinimizer_mass centeredMinimizer_energy
    (by simp only [zero_smul, translate_zero]) hγ
  · intro t
    rw [translate_coordinate, (lpTranslation 2 _).norm_map]
    exact centeredMinimizer_mass
  · intro t
    rw [electronEnergy_translate]
    exact centeredMinimizer_energy

end StrongCoupling.Pekar

end

section

open MeasureTheory
open scoped InnerProductSpace
namespace StrongCoupling.Pekar
local notation "F" => Lp ℝ 2 (volume : Measure ℝ³)

private lemma mode_real_inner_eq_re (x y : L²₃) :
    ⟪x, y⟫_ℝ = (⟪x, y⟫_ℂ).re := by
  have hr := norm_add_sq_real x y
  have hc := norm_add_sq (𝕜 := ℂ) x y
  change ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + 2 * (⟪x, y⟫_ℂ).re + ‖y‖ ^ 2 at hc
  linarith

lemma orbitSpatialGenerator_mem_orthogonal (j : Fin 3) :
    orbitSpatialGenerator j ∈ electronOrthogonal centeredMinimizer := by
  apply (mem_electronOrthogonal centeredMinimizer _).mpr
  have hc : ⟪centeredMinimizer.val (MultiIndex.zero 1),
      (orbitSpatialGenerator j).val (MultiIndex.zero 1)⟫_ℂ = 0 := by
    rw [orbitSpatialGenerator_zeroth, inner_neg_right,
      centeredMinimizer_value_gradient_inner_eq_zero, neg_zero]
  exact inner_eq_zero_symm.mp hc

/-- The electron response to a translation of the field is fixed by the vanishing orbit
quadratic form. -/
theorem electronResponse_spatialGenerator (j : Fin 3) :
    electronResponse (centeredFieldRealTranslationDerivative j) =
      -orbitSpatialGenerator j := by
  let h := orbitSpatialGenerator j
  let η := centeredFieldRealTranslationDerivative j
  have hm : h ∈ electronOrthogonal centeredMinimizer :=
    orbitSpatialGenerator_mem_orthogonal j
  have hs := hessian_electron_square h hm η
  have hη : hessianRealFieldInclusion η =
      (2 : ℝ) • crossDensityField centeredMinimizer h := by
    rw [centeredFieldRealTranslationDerivative_inclusion]
    rfl
  rw [hη, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero] at hs
  have hq : electronVariationQuadratic centeredMinimizer h -
      3 * massEnergy 1 * ‖h.val (MultiIndex.zero 1)‖ ^ 2 = 0 :=
    orbitSpatialGenerator_quadratic_zero j
  rw [hq] at hs
  have ha := electronForm_nonneg centeredMinimizer centeredMinimizer_mass
    centeredMinimizer_energy (h + electronResponse η)
  have hk := hessian_quadratic_le_norm η
  have hz : electronForm centeredMinimizer (h + electronResponse η) = 0 := by
    linarith
  obtain ⟨c, C, hc, hC, hco⟩ := exists_electronForm_h1_equivalence
    centeredMinimizer centeredMinimizer_mass centeredMinimizer_energy
    hessianRealProfile hessianRealProfile_contDiff hessianRealProfile_pos hessianRealProfile_ae
  have hsum : h + electronResponse η ∈ electronOrthogonal centeredMinimizer :=
    (electronOrthogonal centeredMinimizer).add_mem hm (electronResponse_mem η)
  have hb := (hco (h + electronResponse η)
    ((mem_electronOrthogonal centeredMinimizer _).mp hsum)).1
  rw [hz] at hb
  have hp : c * ‖h + electronResponse η‖ ^ 2 = 0 :=
    le_antisymm hb (mul_nonneg hc.le (sq_nonneg _))
  have hnorm : ‖h + electronResponse η‖ ^ 2 = 0 :=
    (mul_eq_zero.mp hp).resolve_left hc.ne'
  have he : h + electronResponse η = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
  apply eq_neg_iff_add_eq_zero.mpr
  rwa [add_comm] at he

private lemma chosen_mode_sesq_re_symm (x y : WeakSpace 1) :
    (electronSesq centeredMinimizer centeredMinimizer_mass centeredMinimizer_energy x y).re =
      (electronSesq centeredMinimizer centeredMinimizer_mass centeredMinimizer_energy y x).re := by
  have hs := congrArg Complex.re (electronSesq_conj_symm centeredMinimizer
    centeredMinimizer_mass centeredMinimizer_energy y x)
  exact hs

private lemma chosen_mode_sesq_neg_left (x y : WeakSpace 1) :
    electronSesq centeredMinimizer centeredMinimizer_mass centeredMinimizer_energy (-x) y =
      -electronSesq centeredMinimizer centeredMinimizer_mass centeredMinimizer_energy x y := by
  simpa only [neg_one_smul, star_neg, star_one, neg_mul, one_mul] using
    electronSesq_smul_left centeredMinimizer centeredMinimizer_mass
      centeredMinimizer_energy x y (-1 : ℂ)

private lemma chosen_mode_response_spec (h : WeakSpace 1)
    (hh : h ∈ electronOrthogonal centeredMinimizer) (ζ : F) :
    electronSesq centeredMinimizer centeredMinimizer_mass centeredMinimizer_energy
      h (electronResponse ζ) =
      ⟪h.val (MultiIndex.zero 1), hessianForcing ζ⟫_ℂ :=
  reducedInverseH1_spec centeredMinimizer centeredMinimizer_mass
    centeredMinimizer_energy hessianRealProfile hessianRealProfile_contDiff
    hessianRealProfile_pos hessianRealProfile_ae (hessianForcing ζ) h hh

/-- The three real L² translation generators satisfy Kη=η. -/
theorem hessian_spatial_zero_mode (j : Fin 3) :
    hessian (centeredFieldRealTranslationDerivative j) = centeredFieldRealTranslationDerivative j := by
  apply ext_inner_left ℝ
  intro ζ
  let h := orbitSpatialGenerator j
  let η := centeredFieldRealTranslationDerivative j
  have hη : hessianRealFieldInclusion η =
      (2 : ℝ) • crossDensityField centeredMinimizer h := by
    rw [centeredFieldRealTranslationDerivative_inclusion]
    rfl
  change ⟪ζ, hessian η⟫_ℝ = ⟪ζ, η⟫_ℝ
  calc
    _ = (electronSesq centeredMinimizer centeredMinimizer_mass centeredMinimizer_energy
        (electronResponse ζ) (electronResponse η)).re := hessian_gram ζ η
    _ = (electronSesq centeredMinimizer centeredMinimizer_mass centeredMinimizer_energy
        (electronResponse η) (electronResponse ζ)).re := chosen_mode_sesq_re_symm _ _
    _ = -(electronSesq centeredMinimizer centeredMinimizer_mass centeredMinimizer_energy
        h (electronResponse ζ)).re := by
      rw [electronResponse_spatialGenerator, chosen_mode_sesq_neg_left, Complex.neg_re]
    _ = -(⟪h.val (MultiIndex.zero 1), hessianForcing ζ⟫_ℂ).re := by
      rw [chosen_mode_response_spec h (orbitSpatialGenerator_mem_orthogonal j) ζ]
    _ = -⟪hessianForcing ζ, h.val (MultiIndex.zero 1)⟫_ℝ := by
      rw [mode_real_inner_eq_re]
      exact congrArg (fun a : ℝ => -a) (inner_re_symm (𝕜 := ℂ) _ _)
    _ = 2 * ⟪hessianRealFieldInclusion ζ, crossDensityField centeredMinimizer h⟫_ℝ := by
      rw [hessianForcing_pairing]
      ring
    _ = ⟪hessianRealFieldInclusion ζ, hessianRealFieldInclusion η⟫_ℝ := by
      rw [hη, real_inner_smul_right]
    _ = ⟪ζ, η⟫_ℝ := hessianRealFieldIsometry.inner_map_map ζ η

/-- Equivalently the complement I−K annihilates each translation mode. -/
lemma hessian_complement_spatial_zero_mode (j : Fin 3) :
    (ContinuousLinearMap.id ℝ F - hessian) (centeredFieldRealTranslationDerivative j) = 0 := by
  change centeredFieldRealTranslationDerivative j - hessian (centeredFieldRealTranslationDerivative j) = 0
  rw [hessian_spatial_zero_mode, sub_self]

end StrongCoupling.Pekar

end

section

open MeasureTheory Set
open scoped InnerProductSpace
namespace StrongCoupling.Pekar
local notation "F" => Lp ℝ 2 (volume : Measure ℝ³)

private lemma kernel_mode_real_inner_eq_re (x y : L²₃) :
    ⟪x, y⟫_ℝ = (⟪x, y⟫_ℂ).re := by
  have hr := norm_add_sq_real x y
  have hc := norm_add_sq (𝕜 := ℂ) x y
  change ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + 2 * (⟪x, y⟫_ℂ).re + ‖y‖ ^ 2 at hc
  linarith

/-- Independence is witnessed by the response images, whose electron
L² Gram matrix has the strictly positive kinetic diagonal. -/
theorem centeredFieldTranslationDerivatives_linearIndependent :
    LinearIndependent ℝ centeredFieldRealTranslationDerivative := by
  let v : Fin 3 → L²₃ := fun j =>
    -(orbitSpatialGenerator j).val (MultiIndex.zero 1)
  have hT : 0 < gradientNorm centeredMinimizer ^ 2 / 3 := by
    rw [minimizer_kinetic_energy centeredMinimizer
      centeredMinimizer_mass centeredMinimizer_energy]
    linarith [massEnergy_one_neg]
  have hv : LinearIndependent ℝ v := by
    apply linearIndependent_of_ne_zero_of_inner_eq_zero (𝕜 := ℝ)
    · intro j hz
      have hn : ‖v j‖ ^ 2 = gradientNorm centeredMinimizer ^ 2 / 3 := by
        dsimp [v]
        rw [norm_neg]
        exact orbitSpatialGenerator_norm_sq j
      rw [hz, norm_zero, zero_pow (by decide : 2 ≠ 0)] at hn
      linarith
    · intro i j hij
      change ⟪-(orbitSpatialGenerator i).val (MultiIndex.zero 1),
        -(orbitSpatialGenerator j).val (MultiIndex.zero 1)⟫_ℝ = 0
      rw [inner_neg_neg, kernel_mode_real_inner_eq_re]
      have hc := orbitGenerator_spatial_inner_eq_zero hij
      change ⟪(orbitSpatialGenerator i).val (MultiIndex.zero 1),
        (orbitSpatialGenerator j).val (MultiIndex.zero 1)⟫_ℂ = 0 at hc
      rw [hc, Complex.zero_re]
  let L : F →L[ℝ] L²₃ :=
    ((coordinate 1 (MultiIndex.zero 1)).restrictScalars ℝ).comp electronResponse
  have hL (j : Fin 3) : L (centeredFieldRealTranslationDerivative j) = v j := by
    change (electronResponse (centeredFieldRealTranslationDerivative j)).val
      (MultiIndex.zero 1) = _
    rw [electronResponse_spatialGenerator]
    rfl
  apply LinearIndependent.of_comp L.toLinearMap
  change LinearIndependent ℝ (fun j => L (centeredFieldRealTranslationDerivative j))
  simpa only [hL] using hv

/-- The three-dimensional translation subspace of the real field. -/
def hessianTranslationSpace : Submodule ℝ F :=
  Submodule.span ℝ (Set.range centeredFieldRealTranslationDerivative)

lemma finrank_hessianTranslationSpace :
    Module.finrank ℝ hessianTranslationSpace = 3 := by
  change Module.finrank ℝ
    (Submodule.span ℝ (Set.range centeredFieldRealTranslationDerivative)) = 3
  exact finrank_span_eq_card centeredFieldTranslationDerivatives_linearIndependent

/-- The three translation derivatives lie in the kernel of I − K. -/
theorem hessianTranslationSpace_le_kernel :
    hessianTranslationSpace ≤
      (ContinuousLinearMap.id ℝ F - hessian).ker := by
  apply Submodule.span_le.mpr
  rintro η ⟨j, rfl⟩
  change (ContinuousLinearMap.id ℝ F - hessian) (centeredFieldRealTranslationDerivative j) = 0
  exact hessian_complement_spatial_zero_mode j

lemma hessian_eq_self_on_translationSpace (η : F)
    (hη : η ∈ hessianTranslationSpace) : hessian η = η := by
  have hz := hessianTranslationSpace_le_kernel hη
  change η - hessian η = 0 at hz
  exact (sub_eq_zero.mp hz).symm

end StrongCoupling.Pekar

end
