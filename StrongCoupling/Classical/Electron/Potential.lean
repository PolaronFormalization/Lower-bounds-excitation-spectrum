module

public import StrongCoupling.Classical.Electron.GroundState
public import StrongCoupling.Classical.Uniqueness.Phase

/-!
# The potential form on H¹
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2 StrongCoupling.Analysis.Sobolev StrongCoupling.Analysis.Riesz

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open MeasureTheory Filter
open scoped InnerProductSpace ContDiff
namespace StrongCoupling.Pekar

private lemma integrated_real_complex_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [InnerProductSpace ℂ E] (x y : E) :
    ⟪x, y⟫_ℝ = (⟪x, y⟫_ℂ).re := by
  have hr := norm_add_sq_real x y
  have hc := norm_add_sq (𝕜 := ℂ) x y
  change ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + 2 * (⟪x, y⟫_ℂ).re + ‖y‖ ^ 2 at hc
  linarith

private lemma ground_real_first_ae (u : WeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy u = massEnergy 1)
    (r : ℝ³ → ℝ) (hr : ContDiff ℝ ∞ r)
    (hu : u.val (MultiIndex.zero 1) =ᵐ[volume] (fun x => (r x : ℂ))) (j : Fin 3) :
    u.val (firstIndex j) =ᵐ[volume]
      (fun x => (fderiv ℝ r x (axis j) : ℂ)) := by
  have heq : minimizerRepresentative u = (fun x => (r x : ℂ)) :=
    continuous_eq_of_ae_eq_volume (continuous_minimizerRepresentative u)
      (Complex.ofRealCLM.continuous.comp hr.continuous)
      ((minimizerRepresentative_ae u hmass henergy).symm.trans hu)
  filter_upwards [minimizerRepresentative_first_ae u hmass henergy j] with x hx
  rw [heq] at hx
  have hd := Complex.ofRealCLM.hasFDerivAt.comp x
    ((hr.differentiable (by simp) x).hasFDerivAt)
  have he := congrArg (fun L : ℝ³ →L[ℝ] ℂ => L (axis j)) hd.fderiv
  have he' : fderiv ℝ (fun y => (r y : ℂ)) x (axis j) =
      (fderiv ℝ r x (axis j) : ℂ) := by
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply] using he
  exact hx.symm.trans he'

private lemma compact_graph_first_ae (φ : Test) (j : Fin 3) :
    (ofTest 1 φ).val (firstIndex j) =ᵐ[volume]
      ((Test.coordinateDerivative j φ).val : ℝ³ → ℂ) := by
  rw [ofTest_first_coordinate]
  exact Test.toLp_ae 2 (Test.coordinateDerivative j φ)

/-- Pairing the electron gradient with a compact test is the ordinary
integral of the corresponding real classical derivatives. -/
lemma classical_gradient_pairing (u : WeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy u = massEnergy 1)
    (r : ℝ³ → ℝ) (hr : ContDiff ℝ ∞ r)
    (hu : u.val (MultiIndex.zero 1) =ᵐ[volume] (fun x => (r x : ℂ)))
    (φ : Test) :
    Integrable (fun x => ∑ j : Fin 3, (fderiv ℝ r x (axis j)) *
      ((Test.coordinateDerivative j φ).val x).re) volume ∧
    ⟪gradientMap u, gradientMap (ofTest 1 φ)⟫_ℝ =
      ∫ x, ∑ j : Fin 3, (fderiv ℝ r x (axis j)) *
        ((Test.coordinateDerivative j φ).val x).re := by
  let f := fun j => u.val (firstIndex j)
  let g := fun j => (ofTest 1 φ).val (firstIndex j)
  let A := fun j x => (fderiv ℝ r x (axis j)) *
    ((Test.coordinateDerivative j φ).val x).re
  have hAE (j : Fin 3) : (fun x => ⟪f j x, g j x⟫_ℝ) =ᵐ[volume] A j := by
    filter_upwards [ground_real_first_ae u hmass henergy r hr hu j,
      compact_graph_first_ae φ j] with x hx hy
    change ⟪u.val (firstIndex j) x, (ofTest 1 φ).val (firstIndex j) x⟫_ℝ = _
    rw [hx, hy, integrated_real_complex_inner, RCLike.inner_apply']
    change (star (fderiv ℝ r x (axis j) : ℂ) *
      (Test.coordinateDerivative j φ).val x).re = _
    simp only [Complex.star_def, Complex.conj_ofReal, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rfl
  have hAi (j : Fin 3) : Integrable (A j) volume :=
    (L2.integrable_inner (𝕜 := ℝ) (f j) (g j)).congr (hAE j)
  refine ⟨integrable_finsetSum Finset.univ (fun j _ => hAi j), ?_⟩
  rw [PiLp.inner_apply (𝕜 := ℝ)]
  change (∑ j : Fin 3, ⟪f j, g j⟫_ℝ) = ∫ x, ∑ j : Fin 3, A j x
  rw [integral_finsetSum Finset.univ (fun j _ => hAi j)]
  apply Finset.sum_congr rfl
  intro j _
  rw [L2.inner_def (𝕜 := ℝ) (f j) (g j)]
  exact integral_congr_ae (hAE j)

private lemma compact_gradient_integral (φ : Test) :
    Integrable (fun x => ∑ j : Fin 3, ‖(Test.coordinateDerivative j φ).val x‖ ^ 2) volume ∧
    (∫ x, ∑ j : Fin 3, ‖(Test.coordinateDerivative j φ).val x‖ ^ 2) =
      gradientNorm (ofTest 1 φ) ^ 2 := by
  let f := fun j => (ofTest 1 φ).val (firstIndex j)
  have hAE (j : Fin 3) : (fun x => ‖f j x‖ ^ 2) =ᵐ[volume]
      (fun x => ‖(Test.coordinateDerivative j φ).val x‖ ^ 2) := by
    filter_upwards [compact_graph_first_ae φ j] with x hx
    exact congrArg (fun z : ℂ => ‖z‖ ^ 2) hx
  have hi (j : Fin 3) : Integrable
      (fun x => ‖(Test.coordinateDerivative j φ).val x‖ ^ 2) volume :=
    ((Lp.memLp (f j)).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)).congr (hAE j)
  refine ⟨integrable_finsetSum Finset.univ (fun j _ => hi j), ?_⟩
  rw [integral_finsetSum Finset.univ (fun j _ => hi j)]
  have he (j : Fin 3) : (∫ x, ‖(Test.coordinateDerivative j φ).val x‖ ^ 2) = ‖f j‖ ^ 2 := by
    rw [MathPhys.L2.norm_sq (𝕜 := ℂ) (f j)]
    exact integral_congr_ae (hAE j).symm
  simp only [he]
  exact (Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))).symm

/-- The electron form at a compact product ψq equals the integral of ψ²|∇q|². -/
theorem compact_groundState_transform (u : WeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy u = massEnergy 1)
    (r : ℝ³ → ℝ) (hr : ContDiff ℝ ∞ r)
    (hu : u.val (MultiIndex.zero 1) =ᵐ[volume] (fun x => (r x : ℂ)))
    (q : Test) :
    Integrable (fun x => (r x) ^ 2 * ∑ j : Fin 3,
      ‖(Test.coordinateDerivative j q).val x‖ ^ 2) volume ∧
    electronForm u (ofTest 1 (Test.groundStateProduct r hr q)) =
      ∫ x, (r x) ^ 2 * ∑ j : Fin 3, ‖(Test.coordinateDerivative j q).val x‖ ^ 2 := by
  let H := Test.groundStateProduct r hr q
  let E := Test.groundStateEulerTest r hr q
  let X := fun x => ∑ j : Fin 3, ‖(Test.coordinateDerivative j H).val x‖ ^ 2
  let Y := fun x => ∑ j : Fin 3, (fderiv ℝ r x (axis j)) *
    ((Test.coordinateDerivative j E).val x).re
  let Z := fun x => (r x) ^ 2 * ∑ j : Fin 3, ‖(Test.coordinateDerivative j q).val x‖ ^ 2
  obtain ⟨hXi, hXe⟩ := compact_gradient_integral H
  obtain ⟨hYi, hYe⟩ := classical_gradient_pairing u hmass henergy r hr hu E
  have hlocal (x : ℝ³) : X x - Y x = Z x := by
    change (∑ j : Fin 3, ‖(Test.coordinateDerivative j H).val x‖ ^ 2) -
      (∑ j : Fin 3, (fderiv ℝ r x (axis j)) *
        ((Test.coordinateDerivative j E).val x).re) = _
    rw [← Finset.sum_sub_distrib]
    change (∑ j : Fin 3, (‖(Test.coordinateDerivative j H).val x‖ ^ 2 -
      (fderiv ℝ r x (axis j)) * ((Test.coordinateDerivative j E).val x).re)) =
      (r x) ^ 2 * ∑ j : Fin 3, ‖(Test.coordinateDerivative j q).val x‖ ^ 2
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => compact_groundState_directional_identity r hr q j x)
  have hZi : Integrable Z volume := (hXi.sub hYi).congr (Eventually.of_forall hlocal)
  refine ⟨hZi, ?_⟩
  have hform := groundState_form_pairing u hmass henergy r hr hu q
  change electronForm u (ofTest 1 H) = ∫ x, Z x
  change electronForm u (ofTest 1 H) =
    gradientNorm (ofTest 1 H) ^ 2 -
      ⟪gradientMap u, gradientMap (ofTest 1 E)⟫_ℝ at hform
  rw [hform, ← hXe, hYe, ← integral_sub hXi hYi]
  exact integral_congr_ae (Eventually.of_forall hlocal)

end StrongCoupling.Pekar

end

section

open MeasureTheory Filter
open scoped InnerProductSpace Topology
namespace StrongCoupling.Pekar

private lemma potential_real_complex_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [InnerProductSpace ℂ E] (x y : E) :
    ⟪x, y⟫_ℝ = (⟪x, y⟫_ℂ).re := by
  have hr := norm_add_sq_real x y
  have hc := norm_add_sq (𝕜 := ℂ) x y
  change ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + 2 * (⟪x, y⟫_ℂ).re + ‖y‖ ^ 2 at hc
  linarith

private lemma re_inner_potentialMul_self (u h : WeakSpace 1) :
    (⟪potentialMul u (h.val (MultiIndex.zero 1)), h.val (MultiIndex.zero 1)⟫_ℂ).re =
      (1 / (2 * Real.pi)) * coulombPairing (electronDensity h) (electronDensity u) := by
  let f := h.val (MultiIndex.zero 1)
  have he := Complex.reCLM.integral_comp_comm
    (L2.integrable_inner (𝕜 := ℂ) (potentialMul u f) f)
  change (∫ x, (⟪potentialMul u f x, f x⟫_ℂ).re) =
    (∫ x, ⟪potentialMul u f x, f x⟫_ℂ).re at he
  rw [L2.inner_def (𝕜 := ℂ) (potentialMul u f) f, ← he]
  calc
    _ = ∫ x, (1 / (2 * Real.pi)) * (electronDensity h x *
        ∫ y, ‖x - y‖⁻¹ * electronDensity u y) := by
      apply integral_congr_ae
      filter_upwards [potentialMul_ae u f] with x hx

      rw [hx, RCLike.inner_apply', eulerPotential_eq_ofReal]
      change (star (((((1 / (2 * Real.pi)) *
        ∫ y, ‖x - y‖⁻¹ * electronDensity u y : ℝ) : ℂ) * f x)) * f x).re =
        (1 / (2 * Real.pi)) * (‖f x‖ ^ 2 * ∫ y, ‖x - y‖⁻¹ * electronDensity u y)
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, star_mul, Complex.star_def,
        Complex.conj_ofReal, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.conj_re, Complex.conj_im]
      ring
    _ = _ := integral_const_mul _ _

/-- The Coulomb pairing is exactly the bounded potential diagonal,
with the factor two and U=(2π)^(-1) Cρ. -/
theorem density_potential_self (u h : WeakSpace 1) :
    2 * ⟪optimalField u, optimalField h⟫_ℝ =
      ⟪potentialMul u (h.val (MultiIndex.zero 1)), h.val (MultiIndex.zero 1)⟫_ℝ := by
  rw [potential_real_complex_inner, potential_real_complex_inner]
  have hp := re_inner_densityValue
    (memLp_electronDensity_one u) (memLp_electronDensity_three u)
    (memLp_electronDensity_one h) (memLp_electronDensity_three h)
  rw [← optimalField_eq_densityValue, ← optimalField_eq_densityValue] at hp
  rw [coulombPairing_symm (memLp_electronDensity_one u)
    (memLp_electronDensity_three u) (memLp_electronDensity_one h)
    (memLp_electronDensity_three h)] at hp
  rw [hp, re_inner_potentialMul_self]
  field_simp [Real.pi_ne_zero]
 ; ring

lemma electronForm_eq_potential (u h : WeakSpace 1) :
    electronForm u h = gradientNorm h ^ 2 -
      3 * massEnergy 1 * ‖h.val (MultiIndex.zero 1)‖ ^ 2 -
      ⟪potentialMul u (h.val (MultiIndex.zero 1)), h.val (MultiIndex.zero 1)⟫_ℝ := by
  unfold electronForm
  rw [density_potential_self]

private lemma continuous_potentialMul_at_minimizer (u : WeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy u = massEnergy 1) : Continuous (potentialMul u) := by
  obtain ⟨C, _, hc⟩ := exists_complex_minimizer_potential_derivative_bounds
    u hmass henergy 2 (by norm_num)
  have hb : ∀ᵐ x ∂volume, ‖eulerPotential u x‖ ≤ C (MultiIndex.zero 2) :=
    Eventually.of_forall (fun x => hc (MultiIndex.zero 2) x)
  let hm := (eulerPotential_continuous u).measurable
  let M : L²₃ →L[ℂ] L²₃ :=
    boundedMultiplier (E := ℂ) (μ := (volume : Measure ℝ³))
      (eulerPotential u) hm hb
  have heq : potentialMul u = (fun f : L²₃ => M f) := by
    funext f
    apply Lp.ext
    have hM : (fun x => eulerPotential u x * f x) =ᵐ[volume] M f := by
      simpa only [smul_eq_mul] using
        boundedMultiplier_ae (eulerPotential u) hm hb f
    exact (potentialMul_ae u f).trans hM
  rw [heq]
  exact M.continuous

/-- The bounded potential makes the electron form continuous on H¹. -/
theorem continuous_electronForm (u : WeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy u = massEnergy 1) : Continuous (electronForm u) := by
  have hz : Continuous (fun h : WeakSpace 1 => h.val (MultiIndex.zero 1)) :=
    (coordinate 1 (MultiIndex.zero 1)).continuous
  have hp := continuous_potentialMul_at_minimizer u hmass henergy
  have hc : Continuous (fun h : WeakSpace 1 => gradientNorm h ^ 2 -
      3 * massEnergy 1 * ‖h.val (MultiIndex.zero 1)‖ ^ 2 -
      ⟪potentialMul u (h.val (MultiIndex.zero 1)), h.val (MultiIndex.zero 1)⟫_ℝ) := by
    simpa only [Pi.sub_def, Pi.mul_def, Pi.pow_apply, Function.comp_def] using
      ((continuous_gradientNorm.pow 2).sub
        (continuous_const.mul (hz.norm.pow 2))).sub ((hp.comp hz).inner hz)
  have heq : electronForm u = (fun h : WeakSpace 1 => gradientNorm h ^ 2 -
      3 * massEnergy 1 * ‖h.val (MultiIndex.zero 1)‖ ^ 2 -
      ⟪potentialMul u (h.val (MultiIndex.zero 1)), h.val (MultiIndex.zero 1)⟫_ℝ) :=
    funext (electronForm_eq_potential u)
  rw [heq]
  exact hc

/-- In particular, compact-core convergence preserves the form value. -/
theorem electronForm_tendsto_of_sobolev_tendsto (u h : WeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy u = massEnergy 1)
    (f : ℕ → WeakSpace 1) (hf : Tendsto f atTop (𝓝 h)) :
    Tendsto (fun n => electronForm u (f n)) atTop (𝓝 (electronForm u h)) :=
  ((continuous_electronForm u hmass henergy).tendsto h).comp hf

end StrongCoupling.Pekar

end
