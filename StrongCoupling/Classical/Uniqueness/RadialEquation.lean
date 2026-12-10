module

public import MathPhys.Analysis.Measure.Multiplier
public import StrongCoupling.Analysis.Riesz
public import StrongCoupling.Analysis.Riesz.NearField
public import StrongCoupling.Analysis.Riesz.RadialIntegration
public import StrongCoupling.Analysis.Riesz.RealDensities
public import StrongCoupling.Analysis.Sobolev
public import StrongCoupling.Analysis.Sobolev.Derivatives
public import StrongCoupling.Analysis.Sobolev.EllipticRegularity
public import StrongCoupling.Analysis.Sobolev.EllipticTests
public import StrongCoupling.Analysis.Sobolev.Modulus
public import StrongCoupling.Analysis.Sobolev.Motions
public import StrongCoupling.Analysis.Sobolev.Representatives
public import StrongCoupling.Analysis.Sobolev.Test
public import StrongCoupling.Analysis.Sobolev.WeakGraph
public import StrongCoupling.Analysis.Sobolev.Weights
public import StrongCoupling.Classical.Decay.Barrier
public import StrongCoupling.Classical.Functional.Basic
public import StrongCoupling.Classical.Functional.Polarization
public import StrongCoupling.Classical.Reflection.EulerEquation
public import StrongCoupling.Classical.Reflection.StrictPositivity
public import StrongCoupling.Classical.Reflection.YukawaRepresentation
public import StrongCoupling.Classical.Regularity.Bootstrap
public import StrongCoupling.Analysis.Riesz.Newton
public import StrongCoupling.Classical.Uniqueness.Symmetry

/-!
# The radial Euler equation at and away from the origin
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
open scoped Interval Topology ENNReal
namespace StrongCoupling.Analysis.Riesz

private lemma radial_weight_integrable_of_spatial {ρ : ℝ → ℝ} (hρ : Measurable ρ)
    (hn : ∀ s : ℝ, 0 ≤ s → 0 ≤ ρ s)
    (hi : Integrable (fun x : ℝ³ => ρ ‖x‖) volume) :
    IntegrableOn (fun s : ℝ => s ^ 2 * ρ s) (Ioi 0) volume := by
  have hfinite : (∫⁻ x : ℝ³, ENNReal.ofReal (ρ ‖x‖)) < ∞ :=
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall (fun x => hn ‖x‖ (norm_nonneg x)))).mp hi.2
  rw [lintegral_radial_spatial (fun s => ENNReal.ofReal (ρ s)) hρ.ennreal_ofReal] at hfinite
  have hc : ENNReal.ofReal (4 * Real.pi) ≠ 0 :=
    ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity : 0 < 4 * Real.pi))
  have hr := ENNReal.lt_top_of_mul_ne_top_right (ne_of_lt hfinite) hc
  have hm : Measurable (fun s : ℝ => s ^ 2 * ρ s) := by fun_prop
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] (fun s => s ^ 2 * ρ s) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact mul_nonneg (sq_nonneg _) (hn s (le_of_lt hs))
  apply (hasFiniteIntegral_iff_ofReal hnonneg).mpr
  simpa only [ENNReal.ofReal_mul (sq_nonneg _)] using hr

theorem newton_radial_square_integrable {ρ : ℝ → ℝ} (hρ : Measurable ρ)
    (hn : ∀ s : ℝ, 0 ≤ s → 0 ≤ ρ s)
    (h₁ : MemLp (fun x : ℝ³ => ρ ‖x‖) 1 volume) :
    IntegrableOn (fun s : ℝ => s ^ 2 * ρ s) (Ioi 0) volume :=
  radial_weight_integrable_of_spatial hρ hn (memLp_one_iff_integrable.mp h₁)

theorem newton_radial_first_integrable {ρ : ℝ → ℝ} (hρ : Measurable ρ)
    (hn : ∀ s : ℝ, 0 ≤ s → 0 ≤ ρ s)
    (h₁ : MemLp (fun x : ℝ³ => ρ ‖x‖) 1 volume)
    (h₃ : MemLp (fun x : ℝ³ => ρ ‖x‖) 3 volume) :
    IntegrableOn (fun s : ℝ => s * ρ s) (Ioi 0) volume := by
  have hi : Integrable (fun x : ℝ³ => ‖x‖⁻¹ * ρ ‖x‖) volume := by
    simpa only [zero_sub, norm_neg] using
      integrable_real_coulombIntegrand h₁ h₃ (0 : ℝ³)
  have hw := radial_weight_integrable_of_spatial
    (show Measurable (fun s : ℝ => s⁻¹ * ρ s) by fun_prop)
    (fun s hs => mul_nonneg (inv_nonneg.mpr hs) (hn s hs)) hi
  apply hw.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hs0 : 0 < s := hs
  change s ^ 2 * (s⁻¹ * ρ s) = s * ρ s
  field_simp [hs0.ne']

theorem newton_radial_kernel_integrable {ρ : ℝ → ℝ} (hρ : Measurable ρ)
    (hn : ∀ s : ℝ, 0 ≤ s → 0 ≤ ρ s)
    (h₁ : MemLp (fun x : ℝ³ => ρ ‖x‖) 1 volume)
    {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun s : ℝ => (s ^ 2 / max r s) * ρ s) (Ioi 0) volume := by
  have hi := (newton_radial_square_integrable hρ hn h₁).const_mul (1 / r)
  have hm : Measurable (fun s : ℝ => (s ^ 2 / max r s) * ρ s) := by fun_prop
  apply hi.mono' hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hs0 : 0 < s := hs
  have hmax : 0 < max r s := hr.trans_le (le_max_left _ _)
  have hρs := hn s hs0.le
  change ‖(s ^ 2 / max r s) * ρ s‖ ≤ (1 / r) * (s ^ 2 * ρ s)
  rw [Real.norm_of_nonneg (mul_nonneg (div_nonneg (sq_nonneg _) hmax.le) hρs)]
  have hb := mul_le_mul_of_nonneg_left
    (one_div_le_one_div_of_le hr (le_max_left r s)) (mul_nonneg (sq_nonneg s) hρs)
  convert hb using 1 <;> ring

private lemma radial_integral_split {g : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hg : IntegrableOn g (Ioi 0) volume) :
    (∫ s in Ioi (0 : ℝ), g s) = (∫ s in Ioc (0 : ℝ) r, g s) + ∫ s in Ioi r, g s := by
  have hd : Disjoint (Ioc (0 : ℝ) r) (Ioi r) := by
    apply disjoint_left.mpr
    intro s hs ht
    exact not_lt_of_ge hs.2 ht
  rw [← Ioc_union_Ioi_eq_Ioi hr.le]
  exact setIntegral_union hd measurableSet_Ioi
    (hg.mono_set (fun _ hs => hs.1)) (hg.mono_set (fun _ hs => hr.trans hs))

theorem newton_radial_kernel_split {ρ : ℝ → ℝ} (hρ : Measurable ρ)
    (hn : ∀ s : ℝ, 0 ≤ s → 0 ≤ ρ s)
    (h₁ : MemLp (fun x : ℝ³ => ρ ‖x‖) 1 volume)
    {r : ℝ} (hr : 0 < r) :
    (∫ s in Ioi (0 : ℝ), (s ^ 2 / max r s) * ρ s) =
      (∫ s in (0 : ℝ)..r, s ^ 2 * ρ s) / r + ∫ s in Ioi r, s * ρ s := by
  rw [radial_integral_split hr (newton_radial_kernel_integrable hρ hn h₁ hr)]
  apply congrArg₂ (fun a b : ℝ => a + b)
  · calc
      _ = ∫ s in Ioc (0 : ℝ) r, (1 / r) * (s ^ 2 * ρ s) := by
        apply setIntegral_congr_fun measurableSet_Ioc
        intro s hs
        change (s ^ 2 / max r s) * ρ s = (1 / r) * (s ^ 2 * ρ s)
        rw [max_eq_left hs.2]
        ring
      _ = _ := by
        rw [integral_const_mul, intervalIntegral.integral_of_le hr.le]
        ring
  · apply setIntegral_congr_fun measurableSet_Ioi
    intro s hs
    have hsr : r < s := hs
    have hs0 : 0 < s := hr.trans hsr
    change (s ^ 2 / max r s) * ρ s = s * ρ s
    rw [max_eq_right hsr.le]
    field_simp [hs0.ne']

theorem newton_radial_first_tail {ρ : ℝ → ℝ} (hρ : Measurable ρ)
    (hn : ∀ s : ℝ, 0 ≤ s → 0 ≤ ρ s)
    (h₁ : MemLp (fun x : ℝ³ => ρ ‖x‖) 1 volume)
    (h₃ : MemLp (fun x : ℝ³ => ρ ‖x‖) 3 volume)
    {r : ℝ} (hr : 0 < r) :
    (∫ s in Ioi r, s * ρ s) = (∫ s in Ioi (0 : ℝ), s * ρ s) -
      ∫ s in (0 : ℝ)..r, s * ρ s := by
  have he := radial_integral_split hr (newton_radial_first_integrable hρ hn h₁ h₃)
  rw [← intervalIntegral.integral_of_le hr.le] at he
  linarith

theorem coulombPotential_radial_formula {ρ : ℝ → ℝ} (hρ : Measurable ρ)
    (hn : ∀ s : ℝ, 0 ≤ s → 0 ≤ ρ s)
    (h₁ : MemLp (fun x : ℝ³ => ρ ‖x‖) 1 volume)
    (h₃ : MemLp (fun x : ℝ³ => ρ ‖x‖) 3 volume)
    {r : ℝ} (hr : 0 < r) :
    (coulombPotential (fun x => (ρ ‖x‖ : ℂ)) (r • axis 2)).re =
      4 * Real.pi * ((∫ s in (0 : ℝ)..r, s ^ 2 * ρ s) / r + ∫ s in Ioi r, s * ρ s) := by
  rw [coulombPotential_radial_axis ρ h₁ h₃ hr, Complex.ofReal_re,
    newton_radial_kernel_split hρ hn h₁ hr]

theorem coulombPotential_radial_hasDerivAt {ρ : ℝ → ℝ} (hρ : Continuous ρ)
    (hn : ∀ s : ℝ, 0 ≤ s → 0 ≤ ρ s)
    (h₁ : MemLp (fun x : ℝ³ => ρ ‖x‖) 1 volume)
    (h₃ : MemLp (fun x : ℝ³ => ρ ‖x‖) 3 volume)
    {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun t : ℝ => (coulombPotential (fun x => (ρ ‖x‖ : ℂ))
      (t • axis 2)).re)
      (-(4 * Real.pi) * (∫ s in (0 : ℝ)..r, s ^ 2 * ρ s) / r ^ 2) r := by
  let C := ∫ s in Ioi (0 : ℝ), s * ρ s
  have hd := (newton_radial_combination_hasDerivAt ρ hρ C r hr.ne').const_mul (4 * Real.pi)
  have he : (fun t : ℝ => (coulombPotential (fun x => (ρ ‖x‖ : ℂ))
      (t • axis 2)).re) =ᶠ[𝓝 r]
      fun t => (4 * Real.pi) * ((∫ s in (0 : ℝ)..t, s ^ 2 * ρ s) / t + C -
        ∫ s in (0 : ℝ)..t, s * ρ s) := by
    filter_upwards [lt_mem_nhds hr] with t ht
    rw [coulombPotential_radial_formula hρ.measurable hn h₁ h₃ ht,
      newton_radial_first_tail hρ.measurable hn h₁ h₃ ht]
    dsimp only [C]
    ring
  convert hd.congr_of_eventuallyEq he using 1; ring

theorem coulombPotential_radial_deriv_neg {ρ : ℝ → ℝ} (hρ : Continuous ρ)
    (hn : ∀ s : ℝ, 0 ≤ s → 0 ≤ ρ s)
    (hp : ∀ s : ℝ, 0 < s → 0 < ρ s)
    (h₁ : MemLp (fun x : ℝ³ => ρ ‖x‖) 1 volume)
    (h₃ : MemLp (fun x : ℝ³ => ρ ‖x‖) 3 volume)
    {r : ℝ} (hr : 0 < r) :
    deriv (fun t : ℝ => (coulombPotential (fun x => (ρ ‖x‖ : ℂ))
      (t • axis 2)).re) r < 0 := by
  rw [(coulombPotential_radial_hasDerivAt hρ hn h₁ h₃ hr).deriv]
  have hJ : 0 < ∫ s in (0 : ℝ)..r, s ^ 2 * ρ s := by
    apply intervalIntegral.intervalIntegral_pos_of_pos_on
      (((continuous_id.pow 2).mul hρ).intervalIntegrable 0 r)
    · intro s hs
      exact mul_pos (sq_pos_of_pos hs.1) (hp s hs.1)
    · exact hr
  exact div_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (by linarith [Real.pi_pos]) hJ) (sq_pos_of_pos hr)

end StrongCoupling.Analysis.Riesz

end

section

open MeasureTheory Filter Set
open scoped ContDiff InnerProductSpace ENNReal Interval
namespace StrongCoupling.Pekar

def radialElectronProfile (u : RealWeakSpace 1) (r : ℝ) : ℝ :=
  (minimizerRepresentative (RealWeakSpace.toComplex u)
    (r • axis 2 + minimizerBarycenter u)).re

def radialDensityProfile (u : RealWeakSpace 1) (r : ℝ) : ℝ :=
  radialElectronProfile u r ^ 2

def radialPotentialProfile (u : RealWeakSpace 1) (r : ℝ) : ℝ :=
  (eulerPotential (RealWeakSpace.toComplex u)
    (r • axis 2 + minimizerBarycenter u)).re

lemma radialElectronProfile_continuous (u : RealWeakSpace 1) :
    Continuous (radialElectronProfile u) := by
  have hp : Continuous (fun r : ℝ => r • axis 2 + minimizerBarycenter u) :=
    (continuous_id.smul continuous_const).add continuous_const
  exact Complex.continuous_re.comp
    ((continuous_minimizerRepresentative (RealWeakSpace.toComplex u)).comp hp)

lemma radialDensityProfile_continuous (u : RealWeakSpace 1) :
    Continuous (radialDensityProfile u) :=
  (radialElectronProfile_continuous u).pow 2

lemma radialDensityProfile_nonneg (u : RealWeakSpace 1) (r : ℝ) :
    0 ≤ radialDensityProfile u r := sq_nonneg _

lemma radialElectronProfile_pos (u : RealWeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (hpos : ∀ᵐ x ∂volume, 0 ≤ (u.val (MultiIndex.zero 1) x).re) (r : ℝ) :
    0 < radialElectronProfile u r :=
  minimizerRepresentative_re_pos (RealWeakSpace.toComplex u) hmass
    (RealWeakSpace.coordinate_ae_real u (MultiIndex.zero 1)) hpos _

lemma radialDensityProfile_pos (u : RealWeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (hpos : ∀ᵐ x ∂volume, 0 ≤ (u.val (MultiIndex.zero 1) x).re) (r : ℝ) :
    0 < radialDensityProfile u r := sq_pos_of_pos (radialElectronProfile_pos u hmass hpos r)

lemma radialElectronProfile_contDiff (u : RealWeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy (RealWeakSpace.toComplex u) = massEnergy 1) :
    ContDiff ℝ ∞ (radialElectronProfile u) := by
  have hreal := RealWeakSpace.coordinate_ae_real u (MultiIndex.zero 1)
  have hs := (real_minimizer_smooth (RealWeakSpace.toComplex u) hmass henergy hreal).1
  have hp : ContDiff ℝ ∞ (fun r : ℝ => r • axis 2 + minimizerBarycenter u) :=
    (contDiff_id.smul contDiff_const).add contDiff_const
  exact Complex.reCLM.contDiff.comp (hs.comp hp)

lemma radialDensityProfile_eq_density (u : RealWeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (hpos : ∀ᵐ x ∂volume, 0 ≤ (u.val (MultiIndex.zero 1) x).re) (r : ℝ) :
    radialDensityProfile u r = minimizerDensityRepresentative u
      (r • axis 2 + minimizerBarycenter u) := by
  let z := minimizerRepresentative (RealWeakSpace.toComplex u)
    (r • axis 2 + minimizerBarycenter u)
  have hi : z.im = 0 := minimizerRepresentative_im (RealWeakSpace.toComplex u) hmass
    (RealWeakSpace.coordinate_ae_real u (MultiIndex.zero 1)) hpos _
  have he : z = (z.re : ℂ) := by apply Complex.ext <;> simp [hi]
  change z.re ^ 2 = ‖z‖ ^ 2
  calc
    _ = ‖(z.re : ℂ)‖ ^ 2 := by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    _ = _ := congrArg (fun w : ℂ => ‖w‖ ^ 2) he.symm

lemma minimizerDensity_centered_radial (u : RealWeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy (RealWeakSpace.toComplex u) = massEnergy 1)
    (hpos : ∀ᵐ x ∂volume, 0 ≤ (u.val (MultiIndex.zero 1) x).re)
    (x : ℝ³) :
    minimizerDensityRepresentative u (x + minimizerBarycenter u) =
      radialDensityProfile u ‖x‖ := by
  have hr : ‖(x + minimizerBarycenter u) - minimizerBarycenter u‖ =
      ‖(‖x‖ • axis 2 + minimizerBarycenter u) - minimizerBarycenter u‖ := by
    rw [add_sub_cancel_right, add_sub_cancel_right, norm_smul,
      Real.norm_of_nonneg (norm_nonneg x), axis_norm, mul_one]
  have he := congrArg (fun z : ℂ => ‖z‖ ^ 2)
    (minimizerRepresentative_radial u hmass henergy hpos _ _ hr)
  exact he.trans (radialDensityProfile_eq_density u hmass hpos ‖x‖).symm

private lemma canonical_density_ae (u : RealWeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy (RealWeakSpace.toComplex u) = massEnergy 1) :
    electronDensity (RealWeakSpace.toComplex u) =ᵐ[volume]
      minimizerDensityRepresentative u := by
  filter_upwards [minimizerRepresentative_ae (RealWeakSpace.toComplex u) hmass henergy] with x hx
  exact congrArg (fun z : ℂ => ‖z‖ ^ 2) hx

private lemma radialDensity_memLp (u : RealWeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy (RealWeakSpace.toComplex u) = massEnergy 1)
    (hpos : ∀ᵐ x ∂volume, 0 ≤ (u.val (MultiIndex.zero 1) x).re)
    {p : ENNReal} (hp : MemLp (electronDensity (RealWeakSpace.toComplex u)) p volume) :
    MemLp (fun x : ℝ³ => radialDensityProfile u ‖x‖) p volume := by
  have hh := (hp.ae_eq (canonical_density_ae u hmass henergy)).comp_measurePreserving
    (measurePreserving_add_right (volume : Measure ℝ³) (minimizerBarycenter u))
  exact hh.ae_eq (Eventually.of_forall (fun x => minimizerDensity_centered_radial u hmass henergy hpos x))

theorem radialDensityProfile_memLp_one (u : RealWeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy (RealWeakSpace.toComplex u) = massEnergy 1)
    (hpos : ∀ᵐ x ∂volume, 0 ≤ (u.val (MultiIndex.zero 1) x).re) :
    MemLp (fun x : ℝ³ => radialDensityProfile u ‖x‖) 1 volume :=
  radialDensity_memLp u hmass henergy hpos (memLp_electronDensity_one _)

theorem radialDensityProfile_memLp_three (u : RealWeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy (RealWeakSpace.toComplex u) = massEnergy 1)
    (hpos : ∀ᵐ x ∂volume, 0 ≤ (u.val (MultiIndex.zero 1) x).re) :
    MemLp (fun x : ℝ³ => radialDensityProfile u ‖x‖) 3 volume :=
  radialDensity_memLp u hmass henergy hpos (memLp_electronDensity_three _)

theorem coulombPotential_centered_radial (u : RealWeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy (RealWeakSpace.toComplex u) = massEnergy 1)
    (hpos : ∀ᵐ x ∂volume, 0 ≤ (u.val (MultiIndex.zero 1) x).re)
    (x : ℝ³) :
    eulerPotential (RealWeakSpace.toComplex u) (x + minimizerBarycenter u) =
      (1 / (2 * Real.pi) : ℂ) *
        coulombPotential (fun y => (radialDensityProfile u ‖y‖ : ℂ)) x := by
  let m := minimizerBarycenter u
  have hrep : coulombPotential
      (fun y => (electronDensity (RealWeakSpace.toComplex u) y : ℂ)) (x + m) =
      coulombPotential (fun y => (minimizerDensityRepresentative u y : ℂ)) (x + m) := by
    unfold coulombPotential
    apply integral_congr_ae
    filter_upwards [canonical_density_ae u hmass henergy] with y hy
    simp only [hy]
  change (1 / (2 * Real.pi) : ℂ) *
    coulombPotential (fun y => (electronDensity (RealWeakSpace.toComplex u) y : ℂ)) (x + m) = _
  rw [hrep]
  apply congrArg (fun z : ℂ => (1 / (2 * Real.pi) : ℂ) * z)
  have ht := (measurePreserving_add_right (volume : Measure ℝ³) m).integral_comp
    (Homeomorph.addRight m).measurableEmbedding
    (fun y : ℝ³ => (‖x + m - y‖⁻¹ : ℂ) *
      (minimizerDensityRepresentative u y : ℂ))
  unfold coulombPotential
  calc
    _ = ∫ y : ℝ³, (‖x + m - (y + m)‖⁻¹ : ℂ) *
        (minimizerDensityRepresentative u (y + m) : ℂ) := ht.symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with y
      have hv : x + m - (y + m) = x - y := by abel
      rw [hv, minimizerDensity_centered_radial u hmass henergy hpos]

theorem radialPotentialProfile_newton (u : RealWeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy (RealWeakSpace.toComplex u) = massEnergy 1)
    (hpos : ∀ᵐ x ∂volume, 0 ≤ (u.val (MultiIndex.zero 1) x).re)
    {r : ℝ} (hr : 0 < r) :
    radialPotentialProfile u r = 2 *
      ((∫ s in (0 : ℝ)..r, s ^ 2 * radialDensityProfile u s) / r +
        ∫ s in Ioi r, s * radialDensityProfile u s) := by
  have hn : ‖r • axis 2‖ = r := by
    rw [norm_smul, Real.norm_of_nonneg hr.le, axis_norm, mul_one]
  have hx : r • axis 2 ≠ 0 := norm_pos_iff.mp (by rw [hn]; exact hr)
  rw [radialPotentialProfile, coulombPotential_centered_radial u hmass henergy hpos,
    scaled_coulombPotential_radial_newton _
      (radialDensityProfile_memLp_one u hmass henergy hpos)
      (radialDensityProfile_memLp_three u hmass henergy hpos) _ hx,
    Complex.ofReal_re, hn,
    newton_radial_kernel_split (radialDensityProfile_continuous u).measurable
      (fun s _ => radialDensityProfile_nonneg u s)
      (radialDensityProfile_memLp_one u hmass henergy hpos) hr]

end StrongCoupling.Pekar

end

section

open MeasureTheory Filter Set
open scoped Interval
namespace StrongCoupling.Pekar

lemma radialPotentialProfile_continuous (u : RealWeakSpace 1) :
    Continuous (radialPotentialProfile u) := by
  have hp : Continuous (fun r : ℝ => r • axis 2 + minimizerBarycenter u) :=
    (continuous_id.smul continuous_const).add continuous_const
  exact Complex.continuous_re.comp
    ((eulerPotential_continuous (RealWeakSpace.toComplex u)).comp hp)

theorem radialPotentialProfile_eq_scaled_coulomb (u : RealWeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy (RealWeakSpace.toComplex u) = massEnergy 1)
    (hpos : ∀ᵐ x ∂volume, 0 ≤ (u.val (MultiIndex.zero 1) x).re) :
    radialPotentialProfile u = fun r : ℝ =>
      (1 / (2 * Real.pi) : ℝ) *
        (coulombPotential (fun x => (radialDensityProfile u ‖x‖ : ℂ)) (r • axis 2)).re := by
  funext r
  unfold radialPotentialProfile
  rw [coulombPotential_centered_radial u hmass henergy hpos]
  have hpref : (1 / (2 * Real.pi) : ℂ) = ((1 / (2 * Real.pi) : ℝ) : ℂ) := by
    simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_ofNat]
  rw [hpref, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

theorem radialPotentialProfile_zero (u : RealWeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy (RealWeakSpace.toComplex u) = massEnergy 1)
    (hpos : ∀ᵐ x ∂volume, 0 ≤ (u.val (MultiIndex.zero 1) x).re) :
    radialPotentialProfile u 0 =
      2 * ∫ s in Ioi (0 : ℝ), s * radialDensityProfile u s := by
  have ht := congrFun (radialPotentialProfile_eq_scaled_coulomb u hmass henergy hpos) 0
  rw [zero_smul, coulombPotential_radial_zero _
    (radialDensityProfile_memLp_one u hmass henergy hpos)
    (radialDensityProfile_memLp_three u hmass henergy hpos), Complex.ofReal_re] at ht
  rw [ht]
  field_simp [Real.pi_ne_zero]
  ring

theorem radialPotentialProfile_hasDerivAt (u : RealWeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy (RealWeakSpace.toComplex u) = massEnergy 1)
    (hpos : ∀ᵐ x ∂volume, 0 ≤ (u.val (MultiIndex.zero 1) x).re)
    {r : ℝ} (hr : 0 < r) :
    HasDerivAt (radialPotentialProfile u)
      (-2 * (∫ s in (0 : ℝ)..r, s ^ 2 * radialDensityProfile u s) / r ^ 2) r := by
  have hd := (coulombPotential_radial_hasDerivAt
    (radialDensityProfile_continuous u)
    (fun s _ => radialDensityProfile_nonneg u s)
    (radialDensityProfile_memLp_one u hmass henergy hpos)
    (radialDensityProfile_memLp_three u hmass henergy hpos) hr).const_mul
      (1 / (2 * Real.pi) : ℝ)
  rw [radialPotentialProfile_eq_scaled_coulomb u hmass henergy hpos]
  convert hd using 1
  field_simp [Real.pi_ne_zero, hr.ne']
  ring

theorem radialPotentialProfile_deriv_neg (u : RealWeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy (RealWeakSpace.toComplex u) = massEnergy 1)
    (hpos : ∀ᵐ x ∂volume, 0 ≤ (u.val (MultiIndex.zero 1) x).re)
    {r : ℝ} (hr : 0 < r) : deriv (radialPotentialProfile u) r < 0 := by
  rw [(radialPotentialProfile_hasDerivAt u hmass henergy hpos hr).deriv]
  have hJ : 0 < ∫ s in (0 : ℝ)..r, s ^ 2 * radialDensityProfile u s := by
    apply intervalIntegral.intervalIntegral_pos_of_pos_on
      (((continuous_id.pow 2).mul (radialDensityProfile_continuous u)).intervalIntegrable 0 r)
    · intro s hs
      exact mul_pos (sq_pos_of_pos hs.1) (sq_pos_of_pos (radialElectronProfile_pos u hmass hpos s))
    · exact hr
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num : (-2 : ℝ) < 0) hJ)
    (sq_pos_of_pos hr)

end StrongCoupling.Pekar

end

section

open MeasureTheory Filter Set
open scoped ContDiff InnerProductSpace
namespace StrongCoupling.Pekar

private def indexTwoToFour (β : MultiIndex 2) : MultiIndex 4 :=
  ⟨β.val, β.property.trans (by norm_num)⟩

private def orderFourToTwo (g : WeakSpace 4) : WeakSpace 2 := by
  let v : Ambient 2 := WithLp.toLp 2 (fun β => g.val (indexTwoToFour β))
  refine ⟨v, (mem_weakGraph_iff v).mpr ?_⟩
  intro β φ
  exact ((mem_weakGraph_iff g.val).mp g.property) (indexTwoToFour β) φ

private lemma orderFourToTwo_zero (g : WeakSpace 4) :
    (orderFourToTwo g).val (MultiIndex.zero 2) = g.val (MultiIndex.zero 4) := rfl

private lemma classical_rep_eq_minimizer (u : WeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy u = massEnergy 1)
    (g : WeakSpace 4)
    (hg : g.val (MultiIndex.zero 4) = u.val (MultiIndex.zero 1)) :
    classicalRepresentative g = minimizerRepresentative u := by
  have hrep := classicalRepresentative_ae (r := 2) g
  rw [hg] at hrep
  exact continuous_eq_of_ae_eq_volume
    (classicalRepresentative_contDiff (r := 2) g).continuous
    (continuous_minimizerRepresentative u)
    (hrep.trans (minimizerRepresentative_ae u hmass henergy))

private lemma second_derivative_ae (u : WeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy u = massEnergy 1)
    (g : WeakSpace 4)
    (hg : g.val (MultiIndex.zero 4) = u.val (MultiIndex.zero 1)) (j : Fin 3) :
    (orderFourToTwo g).val (MultiIndex.pureAxis 2 j) =ᵐ[volume]
      fun x => fderiv ℝ (fun y => fderiv ℝ (minimizerRepresentative u) y (axis j))
        x (axis j) := by
  let β := indexTwoToFour (MultiIndex.pureAxis 2 j)
  have hβ : β.degree ≤ 2 := by
    change (∑ k : Fin 3, (MultiIndex.pureAxis 2 j).val k) ≤ 2
    exact (MultiIndex.pureAxis 2 j).property
  have hd := (classicalRepresentative_derivative (r := 2) g β hβ).2.2
  rw [classical_rep_eq_minimizer u hmass henergy g hg] at hd
  have hword : β.word = [j, j] := by fin_cases j <;> rfl
  rw [hword] at hd
  exact hd.symm

/-- The classical coordinate Laplacian of the fixed ordinary representative. -/
def classicalLaplacian (u : WeakSpace 1)
    (x : ℝ³) : ℂ :=
  ∑ j : Fin 3, fderiv ℝ
    (fun y => fderiv ℝ (minimizerRepresentative u) y (axis j))
    x (axis j)

/-- The continuous ordinary Yukawa representative satisfies the
classical equation with μ=−3e(1) and the potential U=(1/(2π))Cρ. -/
theorem real_minimizer_classical_euler (u : WeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy u = massEnergy 1)
    (hu : ∀ᵐ x ∂volume, (u.val (MultiIndex.zero 1) x).im = 0)
    (x : ℝ³) :
    -classicalLaplacian u x +
      ((-3 * massEnergy 1 : ℝ) : ℂ) * minimizerRepresentative u x =
      eulerPotential u x * minimizerRepresentative u x := by
  obtain ⟨g, hg⟩ := exists_minimizer_all_sobolev u hmass henergy hu 4
  let v := orderFourToTwo g
  let μ : ℝ := -3 * massEnergy 1
  have hz : v.val (MultiIndex.zero 2) = u.val (MultiIndex.zero 1) :=
    (orderFourToTwo_zero g).trans hg
  have hsource := (weakLaplacianEquation_iff_fourier_ae μ
    (u.val (MultiIndex.zero 1)) (potentialTimesElectron u)).mp
      (minimizer_weakLaplacianEquation u hmass henergy)
  have hsymbol := ellipticTestOperator_fourier_ae μ v
  rw [hz] at hsymbol
  have hclass : ellipticTestOperator μ v = potentialTimesElectron u := by
    apply (physicalFourier ℝ³ ℂ).injective
    apply Lp.ext
    exact hsymbol.trans hsource
  let a := fun j : Fin 3 => v.val (MultiIndex.pureAxis 2 j)
  let z := v.val (MultiIndex.zero 2)
  have hcoords : ∀ᵐ y : ℝ³ ∂volume, ∀ j : Fin 3,
      a j y = fderiv ℝ (fun t => fderiv ℝ (minimizerRepresentative u) t (axis j))
        y (axis j) :=
    ae_all_iff.mpr (fun j => second_derivative_ae u hmass henergy g hg j)
  have hzrep : z =ᵐ[volume] minimizerRepresentative u := by
    change v.val (MultiIndex.zero 2) =ᵐ[volume] _
    rw [hz]
    exact minimizerRepresentative_ae u hmass henergy
  have hae : (fun y : ℝ³ =>
      -(∑ j : Fin 3, fderiv ℝ
        (fun t => fderiv ℝ (minimizerRepresentative u) t (axis j)) y (axis j)) +
        (μ : ℂ) * minimizerRepresentative u y) =ᵐ[volume]
      fun y => eulerPotential u y * minimizerRepresentative u y := by
    filter_upwards [Lp.coeFn_add (-(∑ j, a j)) ((μ : ℂ) • z),
      Lp.coeFn_neg (∑ j, a j), Lp.coeFn_fun_finsetSum Finset.univ a,
      Lp.coeFn_smul (μ : ℂ) z, hcoords, hzrep,
      potentialMul_ae u (u.val (MultiIndex.zero 1)),
      minimizerRepresentative_ae u hmass henergy]
        with y hadd hneg hsum hsmul hc hzr hp hur
    change potentialTimesElectron u y = eulerPotential u y *
      u.val (MultiIndex.zero 1) y at hp
    have he := congrArg (fun f : L²₃ => f y) hclass
    rw [ellipticTestOperator_apply] at he
    change (-(∑ j, a j) + (μ : ℂ) • z) y = potentialTimesElectron u y at he
    rw [hadd, Pi.add_apply, hneg, Pi.neg_apply, hsum, hsmul, Pi.smul_apply,
      smul_eq_mul, hzr, hp, hur] at he
    simpa only [hc] using he
  have hs := (real_minimizer_smooth u hmass henergy hu).1
  have hc₁ (j : Fin 3) : ContDiff ℝ ∞
      (fun y : ℝ³ => fderiv ℝ (minimizerRepresentative u) y (axis j)) := by
    have hd : ContDiff ℝ ∞
        (fderiv ℝ (minimizerRepresentative u)) :=
      (contDiff_infty_iff_fderiv.mp hs).2
    exact hd.clm_apply
      (contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ³ => axis j))
  have hc₂ (j : Fin 3) : Continuous (fun y : ℝ³ => fderiv ℝ
      (fun t => fderiv ℝ (minimizerRepresentative u) t (axis j)) y (axis j)) :=
    ((hc₁ j).continuous_fderiv (by simp)).clm_apply
      (continuous_const : Continuous (fun _ : ℝ³ => axis j))
  have hleft : Continuous (fun y : ℝ³ =>
      -(∑ j : Fin 3, fderiv ℝ
        (fun t => fderiv ℝ (minimizerRepresentative u) t (axis j)) y (axis j)) +
        (μ : ℂ) * minimizerRepresentative u y) :=
    (continuous_finsetSum Finset.univ (fun j _ => hc₂ j)).neg.add
      (continuous_const.mul hs.continuous)
  have he := continuous_eq_of_ae_eq_volume hleft
    ((eulerPotential_continuous u).mul hs.continuous) hae
  exact congrFun he x

end StrongCoupling.Pekar

end

section

open MeasureTheory
open scoped ContDiff
namespace StrongCoupling.Pekar

lemma radialElectronProfile_even (u : RealWeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy (RealWeakSpace.toComplex u) = massEnergy 1)
    (hpos : ∀ᵐ x ∂volume, 0 ≤ (u.val (MultiIndex.zero 1) x).re) (r : ℝ) :
    radialElectronProfile u (-r) = radialElectronProfile u r := by
  apply congrArg Complex.re
    (minimizerRepresentative_radial u hmass henergy hpos
      ((-r) • axis 2 + minimizerBarycenter u)
      (r • axis 2 + minimizerBarycenter u) ?_)
  simp only [add_sub_cancel_right, norm_smul, Real.norm_eq_abs, abs_neg]

lemma radialElectronProfile_deriv_zero (u : RealWeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy (RealWeakSpace.toComplex u) = massEnergy 1)
    (hpos : ∀ᵐ x ∂volume, 0 ≤ (u.val (MultiIndex.zero 1) x).re) :
    deriv (radialElectronProfile u) 0 = 0 := by
  have hd : HasDerivAt (radialElectronProfile u)
      (deriv (radialElectronProfile u) 0) 0 :=
    ((radialElectronProfile_contDiff u hmass henergy).differentiable (by simp)).differentiableAt.hasDerivAt
  have hdneg := hd.comp_of_eq 0 ((hasDerivAt_id (0 : ℝ)).neg) (by simp)
  have he : radialElectronProfile u ∘ (fun r : ℝ => -r) =
      radialElectronProfile u := by
    funext r
    exact radialElectronProfile_even u hmass henergy hpos r
  change HasDerivAt (radialElectronProfile u ∘ (fun r : ℝ => -r))
    (deriv (radialElectronProfile u) 0 * (-1)) 0 at hdneg
  rw [he] at hdneg
  have hh := hd.unique hdneg
  nlinarith

end StrongCoupling.Pekar

end

section

open scoped ContDiff InnerProductSpace Topology
namespace StrongCoupling.Pekar

lemma radialNorm_hasFDerivAt (x : ℝ³) (hx : x ≠ 0) :
    HasFDerivAt (fun y : ℝ³ => ‖y‖)
      ((1 / (2 * ‖x‖)) • (2 • innerSL ℝ x)) x := by
  have hd := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))
  simpa only [Real.sqrt_sq (norm_nonneg _)] using hd

lemma radialNorm_fderiv_apply (x v : ℝ³) (hx : x ≠ 0) :
    fderiv ℝ (fun y : ℝ³ => ‖y‖) x v = ⟪v, x⟫_ℝ / ‖x‖ := by
  rw [(radialNorm_hasFDerivAt x hx).fderiv]
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
  rw [real_inner_comm v x]
  field_simp [norm_ne_zero_iff.mpr hx]
  ring

def radialNormDirection (v x : ℝ³) : ℝ :=
  ⟪v, x⟫_ℝ * ‖x‖⁻¹

lemma radialNormDirection_hasFDerivAt (v x : ℝ³) (hx : x ≠ 0) :
    HasFDerivAt (radialNormDirection v)
      (⟪v, x⟫_ℝ • ((-(‖x‖ ^ 2)⁻¹) •
        ((1 / (2 * ‖x‖)) • (2 • innerSL ℝ x))) +
        ‖x‖⁻¹ • innerSL ℝ v) x := by
  exact (innerSL ℝ v).hasFDerivAt.mul
    ((hasDerivAt_inv (norm_ne_zero_iff.mpr hx)).comp_hasFDerivAt x
      (radialNorm_hasFDerivAt x hx))

lemma radialNormDirection_fderiv_apply (v x : ℝ³) (hx : x ≠ 0) :
    fderiv ℝ (radialNormDirection v) x v =
      ‖v‖ ^ 2 / ‖x‖ - ⟪v, x⟫_ℝ ^ 2 / ‖x‖ ^ 3 := by
  rw [(radialNormDirection_hasFDerivAt v x hx).fderiv]
  simp only [add_apply, smul_apply, innerSL_apply_apply,
    smul_eq_mul, real_inner_self_eq_norm_sq]
  rw [real_inner_comm v x]
  field_simp [norm_ne_zero_iff.mpr hx]
  ring

lemma euclidean_norm_second_direction (v x : ℝ³) (hx : x ≠ 0) :
    fderiv ℝ (fun y => fderiv ℝ (fun z : ℝ³ => ‖z‖) y v) x v =
      ‖v‖ ^ 2 / ‖x‖ - ⟪v, x⟫_ℝ ^ 2 / ‖x‖ ^ 3 := by
  have he : (fun y => fderiv ℝ (fun z : ℝ³ => ‖z‖) y v) =ᶠ[𝓝 x]
      radialNormDirection v := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy
    change y ≠ 0 at hy
    rw [radialNorm_fderiv_apply y v hy]
    rfl
  rw [he.fderiv_eq]
  exact radialNormDirection_fderiv_apply v x hx

lemma euclidean_norm_laplacian (x : ℝ³) (hx : x ≠ 0) :
    barrierLaplacian (fun y : ℝ³ => ‖y‖) x = 2 / ‖x‖ := by
  unfold barrierLaplacian
  simp_rw [euclidean_norm_second_direction _ x hx, axis_norm]
  have hi (j : Fin 3) : ⟪axis j, x⟫_ℝ = x j := by
    simp [axis, EuclideanSpace.inner_single_left]
  simp_rw [hi]
  have hn : (x 0)^2 + (x 1)^2 + (x 2)^2 = ‖x‖ ^ 2 := by
    simpa only [Fin.sum_univ_three] using (EuclideanSpace.real_norm_sq_eq x).symm
  rw [Fin.sum_univ_three]
  field_simp [norm_ne_zero_iff.mpr hx]
  nlinarith [hn]

end StrongCoupling.Pekar

end

section

open scoped ContDiff InnerProductSpace Topology
namespace StrongCoupling.Pekar

lemma radialComposition_direction (Q : ℝ → ℝ) (hQ : ContDiff ℝ ∞ Q)
    (x v : ℝ³) (hx : x ≠ 0) :
    fderiv ℝ (fun y : ℝ³ => Q ‖y‖) x v =
      deriv Q ‖x‖ * radialNormDirection v x := by
  have hd := ((hQ.differentiable (by simp)) ‖x‖).hasDerivAt.comp_hasFDerivAt x
    (radialNorm_hasFDerivAt x hx)
  change (fderiv ℝ (Q ∘ (norm : ℝ³ → ℝ)) x) v = _
  rw [hd.fderiv]
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
  unfold radialNormDirection
  rw [real_inner_comm v x]
  field_simp [norm_ne_zero_iff.mpr hx]
  ring

lemma radialComposition_second_direction (Q : ℝ → ℝ) (hQ : ContDiff ℝ ∞ Q)
    (x v : ℝ³) (hx : x ≠ 0) :
    fderiv ℝ (fun y => fderiv ℝ (fun z : ℝ³ => Q ‖z‖) y v) x v =
      deriv (deriv Q) ‖x‖ * (⟪v, x⟫_ℝ / ‖x‖) ^ 2 +
      deriv Q ‖x‖ * (‖v‖ ^ 2 / ‖x‖ - ⟪v, x⟫_ℝ ^ 2 / ‖x‖ ^ 3) := by
  have hQ' : ContDiff ℝ ∞ (deriv Q) := (contDiff_infty_iff_deriv.mp hQ).2
  have he : (fun y => fderiv ℝ (fun z : ℝ³ => Q ‖z‖) y v) =ᶠ[𝓝 x]
      (fun y : ℝ³ => deriv Q ‖y‖ * radialNormDirection v y) := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy
    exact radialComposition_direction Q hQ y v hy
  rw [he.fderiv_eq]
  have hp := ((hQ'.differentiable (by simp)) ‖x‖).hasDerivAt.comp_hasFDerivAt x
    (radialNorm_hasFDerivAt x hx)
  change HasFDerivAt (fun y : ℝ³ => deriv Q ‖y‖) _ x at hp
  change (fderiv ℝ ((fun y : ℝ³ => deriv Q ‖y‖) *
    radialNormDirection v) x) v = _
  rw [fderiv_mul hp.differentiableAt
    (radialNormDirection_hasFDerivAt v x hx).differentiableAt]
  simp only [add_apply, smul_apply, smul_eq_mul]
  rw [radialNormDirection_fderiv_apply v x hx,
    radialComposition_direction (deriv Q) hQ' x v hx]
  unfold radialNormDirection
  simp only [div_eq_mul_inv]
  ring

lemma radialComposition_laplacian (Q : ℝ → ℝ) (hQ : ContDiff ℝ ∞ Q)
    (x : ℝ³) (hx : x ≠ 0) :
    barrierLaplacian (fun y : ℝ³ => Q ‖y‖) x =
      deriv (deriv Q) ‖x‖ + 2 / ‖x‖ * deriv Q ‖x‖ := by
  unfold barrierLaplacian
  simp_rw [radialComposition_second_direction Q hQ x _ hx, axis_norm]
  have hi (j : Fin 3) : ⟪axis j, x⟫_ℝ = x j := by
    simp [axis, EuclideanSpace.inner_single_left]
  simp_rw [hi]
  have hn : (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 = ‖x‖ ^ 2 := by
    simpa only [Fin.sum_univ_three] using (EuclideanSpace.real_norm_sq_eq x).symm
  simp only [Fin.sum_univ_three]
  calc
    _ = deriv (deriv Q) ‖x‖ *
        (((x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2) / ‖x‖ ^ 2) +
        deriv Q ‖x‖ * (3 / ‖x‖ -
          ((x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2) / ‖x‖ ^ 3) := by
      simp only [div_pow]
      ring
    _ = _ := by
      rw [hn]
      field_simp [norm_ne_zero_iff.mpr hx]
      ring

end StrongCoupling.Pekar

end

section

open MeasureTheory
open scoped ContDiff InnerProductSpace
namespace StrongCoupling.Pekar

private lemma centered_real_direction (f : ℝ³ → ℂ)
    (hf : Differentiable ℝ f) (b x v : ℝ³) :
    fderiv ℝ (fun y => (f (y + b)).re) x v = (fderiv ℝ f (x + b) v).re := by
  have hd := Complex.reCLM.hasFDerivAt.comp x
    ((hf (x + b)).hasFDerivAt.comp x ((hasFDerivAt_id x).add_const b))
  have hd' : HasFDerivAt (fun y : ℝ³ => (f (y + b)).re)
      (Complex.reCLM.comp (fderiv ℝ f (x + b))) x := by
    simpa only [Function.comp_def, id_eq, Complex.reCLM_apply, ContinuousLinearMap.comp_id] using hd
  rw [hd'.fderiv]
  rfl

private lemma centered_real_second (f : ℝ³ → ℂ)
    (hf : ContDiff ℝ ∞ f) (b x v : ℝ³) :
    fderiv ℝ (fun y => fderiv ℝ (fun z => (f (z + b)).re) y v) x v =
      (fderiv ℝ (fun y => fderiv ℝ f y v) (x + b) v).re := by
  have he : (fun y => fderiv ℝ (fun z => (f (z + b)).re) y v) =
      fun y => (fderiv ℝ f (y + b) v).re := by
    funext y
    exact centered_real_direction f (hf.differentiable (by simp)) b y v
  rw [he]
  have hdf : ContDiff ℝ ∞ (fderiv ℝ f) := (contDiff_infty_iff_fderiv.mp hf).2
  have hdir : ContDiff ℝ ∞ (fun y => fderiv ℝ f y v) :=
    hdf.clm_apply (contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ³ => v))
  exact centered_real_direction _ (hdir.differentiable (by simp)) b x v

lemma centered_real_profile (u : RealWeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy (RealWeakSpace.toComplex u) = massEnergy 1)
    (hpos : ∀ᵐ x ∂volume, 0 ≤ (u.val (MultiIndex.zero 1) x).re) :
    (fun x : ℝ³ =>
      (minimizerRepresentative (RealWeakSpace.toComplex u)
        (x + minimizerBarycenter u)).re) =
      fun x => radialElectronProfile u ‖x‖ := by
  funext x
  apply congrArg Complex.re (minimizerRepresentative_radial u hmass henergy hpos
    (x + minimizerBarycenter u)
    (‖x‖ • axis 2 + minimizerBarycenter u) ?_)
  simp only [add_sub_cancel_right, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg x), axis_norm, mul_one]

/-- Exact radial second-order equation with μ=−3e(1), for positive radii. -/
theorem radialElectronProfile_second_euler (u : RealWeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy (RealWeakSpace.toComplex u) = massEnergy 1)
    (hpos : ∀ᵐ x ∂volume, 0 ≤ (u.val (MultiIndex.zero 1) x).re)
    {r : ℝ} (hr : 0 < r) :
    deriv (deriv (radialElectronProfile u)) r +
      2 / r * deriv (radialElectronProfile u) r =
      (-3 * massEnergy 1 - radialPotentialProfile u r) *
        radialElectronProfile u r := by
  let f := RealWeakSpace.toComplex u
  let b := minimizerBarycenter u
  let x : ℝ³ := r • axis 2
  have hreal := RealWeakSpace.coordinate_ae_real u (MultiIndex.zero 1)
  have hs := (real_minimizer_smooth f hmass henergy hreal).1
  have hn : ‖x‖ = r := by
    simp only [x, norm_smul, Real.norm_eq_abs, abs_of_pos hr, axis_norm, mul_one]
  have hx : x ≠ 0 := norm_pos_iff.mp (by rw [hn]; exact hr)
  have ht : barrierLaplacian
      (fun y : ℝ³ => (minimizerRepresentative f (y + b)).re) x =
      (classicalLaplacian f (x + b)).re := by
    unfold barrierLaplacian classicalLaplacian
    simp_rw [centered_real_second _ hs b x]
    simp only [Fin.sum_univ_three, Complex.add_re]
  have he := congrArg Complex.re
    (real_minimizer_classical_euler f hmass henergy hreal (x + b))
  have him := minimizerRepresentative_im f hmass hreal hpos (x + b)
  simp only [Complex.add_re, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, sub_zero, him, mul_zero] at he
  rw [← ht, centered_real_profile u hmass henergy hpos,
    radialComposition_laplacian _
      (radialElectronProfile_contDiff u hmass henergy) x hx, hn] at he
  change -(deriv (deriv (radialElectronProfile u)) r +
      2 / r * deriv (radialElectronProfile u) r) +
      (-3 * massEnergy 1) * radialElectronProfile u r =
      radialPotentialProfile u r * radialElectronProfile u r at he
  linarith

/-- The ordinary flux ODE, derived from the weak Euler equation. -/
theorem radialElectronProfile_flux_hasDerivAt (u : RealWeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy (RealWeakSpace.toComplex u) = massEnergy 1)
    (hpos : ∀ᵐ x ∂volume, 0 ≤ (u.val (MultiIndex.zero 1) x).re)
    {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun s => s ^ 2 * deriv (radialElectronProfile u) s)
      (r ^ 2 * (-3 * massEnergy 1 - radialPotentialProfile u r) *
        radialElectronProfile u r) r := by
  have hQ' : ContDiff ℝ ∞ (deriv (radialElectronProfile u)) :=
    (contDiff_infty_iff_deriv.mp (radialElectronProfile_contDiff u hmass henergy)).2
  have hd := ((hasDerivAt_id r).pow 2).mul
    (((hQ'.differentiable (by simp)) r).hasDerivAt)
  simp only [Pi.pow_apply, id_eq] at hd
  convert hd using 1 <;> try rfl
  simp only [Nat.cast_ofNat]
  calc
    _ = r ^ 2 * (deriv (deriv (radialElectronProfile u)) r +
        2 / r * deriv (radialElectronProfile u) r) := by
      rw [radialElectronProfile_second_euler u hmass henergy hpos hr]
      ring
    _ = _ := by
      field_simp [hr.ne']
      ring

end StrongCoupling.Pekar

end
