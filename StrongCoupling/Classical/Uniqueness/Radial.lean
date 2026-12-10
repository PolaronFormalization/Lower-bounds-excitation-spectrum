module

public import MathPhys.Analysis.Measure.Multiplier
public import Mathlib.Topology.MetricSpace.Bounded
public import StrongCoupling.Analysis.Riesz
public import StrongCoupling.Analysis.Sobolev
public import StrongCoupling.Analysis.Sobolev.EllipticTests
public import StrongCoupling.Analysis.Sobolev.Modulus
public import StrongCoupling.Analysis.Sobolev.Test
public import StrongCoupling.Analysis.Sobolev.WeakGraph
public import StrongCoupling.Classical.Decay.Barrier
public import StrongCoupling.Classical.Functional.Basic
public import StrongCoupling.Classical.Functional.Infimum
public import StrongCoupling.Classical.Functional.Polarization
public import StrongCoupling.Classical.Reflection.EulerEquation
public import StrongCoupling.Classical.Reflection.StrictPositivity
public import StrongCoupling.Classical.Uniqueness.Laplacian
public import StrongCoupling.Classical.Uniqueness.Profile
public import StrongCoupling.Classical.Uniqueness.RadialEquation
public import StrongCoupling.Classical.Uniqueness.Symmetry
public import StrongCoupling.Classical.Uniqueness.VolterraKernel
public import StrongCoupling.Classical.Uniqueness.VolterraScaling
public import StrongCoupling.Classical.Uniqueness.VolterraUniqueness

/-!
# Uniqueness of positive radial minimizers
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
open scoped Topology
namespace StrongCoupling.Pekar

theorem radialPotentialProfile_tendsto_zero (u : RealWeakSpace 1) :
    Tendsto (radialPotentialProfile u) atTop (𝓝 0) := by
  let b := minimizerBarycenter u
  have hb (r : ℝ) : r - ‖b‖ ≤ ‖r • axis 2 + b‖ := by
    have ht := norm_sub_le (r • axis 2 + b) b
    simp only [add_sub_cancel_right, norm_smul, Real.norm_eq_abs,
      axis_norm, mul_one] at ht
    linarith [le_abs_self r]
  have hsub : Tendsto (fun r : ℝ => r - ‖b‖) atTop atTop := by
    apply tendsto_atTop.2
    intro z
    filter_upwards [eventually_ge_atTop (z + ‖b‖)] with t ht
    linarith
  have hn : Tendsto (fun r : ℝ => ‖r • axis 2 + b‖) atTop atTop :=
    tendsto_atTop_mono hb hsub
  have ht : Tendsto (fun r : ℝ => r • axis 2 + b) atTop
      (cocompact ℝ³) :=
    tendsto_cocompact_of_tendsto_dist_comp_atTop (0 : ℝ³)
      (by simpa only [dist_zero_right] using hn)
  have hv := coulombPotential_tendsto_zero (RealWeakSpace.toComplex u)
  have h := (Complex.continuous_re.tendsto (0 : ℂ)).comp (hv.comp ht)
  change Tendsto (radialPotentialProfile u) atTop (𝓝 (0 : ℝ)) at h
  exact h

end StrongCoupling.Pekar

end

section

open MeasureTheory Filter
namespace StrongCoupling.Pekar

/-- A normalized minimizer supplies the bounded potential and weak solution
used in the Volterra comparison. -/
theorem exists_volterra_weak_solution (u : RealWeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy (RealWeakSpace.toComplex u) = massEnergy 1)
    (hpos : ∀ᵐ x ∂volume, 0 ≤ (u.val (MultiIndex.zero 1) x).re) :
    ∃ p f : L²₃,
      p =ᵐ[volume] (fun x => (volterraProfile u ‖x‖ : ℂ)) ∧
      f =ᵐ[volume] (fun x =>
        (((2 - radialVolterraPotential (volterraProfile u) ‖x‖) *
          volterraProfile u ‖x‖ : ℝ) : ℂ)) ∧
      WeakLaplacianEquation 1 p f := by
  let M : ℝ := volterraScale u ^ 2 * radialPotentialProfile u 0
  have hV0 : 0 < radialPotentialProfile u 0 :=
    eulerPotential_re_pos (RealWeakSpace.toComplex u) hmass _
  have hM : 0 ≤ M := mul_nonneg (sq_nonneg _) hV0.le
  have hW (r : ℝ) (hr : 0 ≤ r) :
      0 ≤ radialVolterraPotential (volterraProfile u) r ∧
      radialVolterraPotential (volterraProfile u) r ≤ M := by
    refine ⟨radialVolterraPotential_nonneg _ hr, ?_⟩
    rw [volterraProfile_potential u hmass henergy hpos hr]
    have hV : 0 ≤ radialPotentialProfile u (volterraScale u * r) :=
      (eulerPotential_re_pos (RealWeakSpace.toComplex u) hmass _).le
    exact mul_le_mul_of_nonneg_left (sub_le_self _ hV) (sq_nonneg _)
  let c : ℝ³ → ℂ := fun x =>
    ((2 - radialVolterraPotential (volterraProfile u) ‖x‖ : ℝ) : ℂ)
  have hc : Measurable c :=
    Complex.ofRealCLM.continuous.measurable.comp
      (measurable_const.sub (volterraPotential_norm_continuous u hmass henergy).measurable)
  have hb : ∀ᵐ x ∂(volume : Measure ℝ³), ‖c x‖ ≤ 2 + M := by
    apply Eventually.of_forall
    intro x
    have hx := hW ‖x‖ (norm_nonneg x)
    change ‖((2 - radialVolterraPotential (volterraProfile u) ‖x‖ : ℝ) : ℂ)‖ ≤ _
    rw [Complex.norm_real, Real.norm_eq_abs]
    apply abs_le.mpr
    constructor <;> linarith
  let hp := volterraRepresentative_memLp_two u hmass henergy hpos
  let p : L²₃ := hp.toLp (volterraRepresentative u)
  let f : L²₃ := boundedMultiplier c hc hb p
  have hpraw : p =ᵐ[volume] volterraRepresentative u := hp.coeFn_toLp
  have hfraw : f =ᵐ[volume] (fun x => c x * volterraRepresentative u x) := by
    filter_upwards [(boundedMultiplier_ae c hc hb p).symm, hpraw] with x hx hy
    change f x = c x * p x at hx
    rw [hx, hy]
  have hw : WeakLaplacianEquation 1 p f :=
    weakLaplacianEquation_of_classical 1 p f (volterraRepresentative u)
      (fun x => c x * volterraRepresentative u x)
      (volterraRepresentative_contDiff u hmass henergy) hpraw hfraw
      (fun x => by
        simpa only [Complex.ofReal_one, one_mul, c] using
          volterraRepresentative_classical_equation u hmass henergy hpos x)
  refine ⟨p, f, ?_, ?_, hw⟩
  · exact hpraw.trans (Eventually.of_forall (volterraRepresentative_radial u hmass henergy hpos))
  · filter_upwards [hfraw] with x hx
    rw [hx, volterraRepresentative_radial u hmass henergy hpos]
    change ((2 - radialVolterraPotential (volterraProfile u) ‖x‖ : ℝ) : ℂ) *
      (volterraProfile u ‖x‖ : ℂ) = _
    exact (Complex.ofReal_mul _ _).symm

end StrongCoupling.Pekar

end

section

open MeasureTheory Filter Set
open scoped Topology
namespace StrongCoupling.Pekar

private theorem volterraPotential_tendsto_atTop (u : RealWeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy (RealWeakSpace.toComplex u) = massEnergy 1)
    (hpos : ∀ᵐ x ∂volume, 0 ≤ (u.val (MultiIndex.zero 1) x).re) :
    Tendsto (radialVolterraPotential (volterraProfile u)) atTop
      (𝓝 (volterraScale u ^ 2 * radialPotentialProfile u 0)) := by
  let t := volterraScale u
  have ht : 0 < t := volterraScale_pos u hmass henergy hpos
  have htr : Tendsto (fun r : ℝ => t * r) atTop atTop :=
    tendsto_id.const_mul_atTop ht
  have hv := (radialPotentialProfile_tendsto_zero u).comp htr
  have hh := (tendsto_const_nhds (x := radialPotentialProfile u 0)).sub hv
  have hh' := hh.const_mul (t ^ 2)
  have he : (fun r : ℝ => radialVolterraPotential (volterraProfile u) r) =ᶠ[atTop]
      (fun r => t ^ 2 * (radialPotentialProfile u 0 - radialPotentialProfile u (t * r))) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
    exact volterraProfile_potential u hmass henergy hpos hr
  have h := hh'.congr' he.symm
  simpa only [sub_zero] using h

theorem volterraScale_eq_of_profiles_eq
    (u v : RealWeakSpace 1)
    (hmu : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (heu : electronEnergy (RealWeakSpace.toComplex u) = massEnergy 1)
    (hpu : ∀ᵐ x ∂volume, 0 ≤ (u.val (MultiIndex.zero 1) x).re)
    (hmv : ‖v.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (hev : electronEnergy (RealWeakSpace.toComplex v) = massEnergy 1)
    (hpv : ∀ᵐ x ∂volume, 0 ≤ (v.val (MultiIndex.zero 1) x).re)
    (heq : EqOn (volterraProfile u) (volterraProfile v) (Ici 0)) :
    volterraScale u = volterraScale v := by
  have hW : (fun r : ℝ => radialVolterraPotential (volterraProfile u) r) =ᶠ[atTop]
      (fun r => radialVolterraPotential (volterraProfile v) r) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
    apply radialVolterraPotential_congr_prefix _ _ hr ⟨hr, le_refl r⟩
    intro s hs
    exact heq hs.1
  have hlimu := volterraPotential_tendsto_atTop u hmu heu hpu
  have hlimv := volterraPotential_tendsto_atTop v hmv hev hpv
  have hlimv' := hlimv.congr' hW.symm
  have hlim : volterraScale u ^ 2 * radialPotentialProfile u 0 =
      volterraScale v ^ 2 * radialPotentialProfile v 0 :=
    tendsto_nhds_unique hlimu hlimv'
  have hnu := volterraScale_normalization u hmu heu hpu
  have hnv := volterraScale_normalization v hmv hev hpv
  have hμ : 0 < -3 * massEnergy 1 := by linarith [massEnergy_one_neg]
  have hsq : volterraScale u ^ 2 = volterraScale v ^ 2 := by
    nlinarith [hlim, hnu, hnv]
  nlinarith [hsq, volterraScale_pos u hmu heu hpu,
    volterraScale_pos v hmv hev hpv]

end StrongCoupling.Pekar

end

section

open MeasureTheory Set
namespace StrongCoupling.Pekar

private lemma volterraProfile_initial_not_lt (u v : RealWeakSpace 1)
    (hmassu : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergyu : electronEnergy (RealWeakSpace.toComplex u) = massEnergy 1)
    (hposu : ∀ᵐ x ∂volume, 0 ≤ (u.val (MultiIndex.zero 1) x).re)
    (hmassv : ‖v.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergyv : electronEnergy (RealWeakSpace.toComplex v) = massEnergy 1)
    (hposv : ∀ᵐ x ∂volume, 0 ≤ (v.val (MultiIndex.zero 1) x).re)
    (hlt : volterraProfile u 0 < volterraProfile v 0) : False := by
  obtain ⟨pu, fu, hpu, hfu, hwu⟩ := exists_volterra_weak_solution u hmassu henergyu hposu
  obtain ⟨pv, fv, hpv, hfv, hwv⟩ := exists_volterra_weak_solution v hmassv henergyv hposv
  apply radialVolterra_cross_testing_contradiction pv pu fv fu
    (fun x => volterraProfile v ‖x‖) (fun x => volterraProfile u ‖x‖)
    (fun x => radialVolterraPotential (volterraProfile v) ‖x‖)
    (fun x => radialVolterraPotential (volterraProfile u) ‖x‖)
    hwv hwu hpv hpu hfv hfu
    (fun x => volterraProfile_pos v hmassv henergyv hposv ‖x‖)
    (fun x => volterraProfile_pos u hmassu henergyu hposu ‖x‖)
  intro x hx
  exact radialVolterra_potential_strict_comparison
    (volterraProfile v) (volterraProfile u)
    (volterraProfile_contDiff v hmassv henergyv)
    (volterraProfile_contDiff u hmassu henergyu)
    (fun r hr => volterraProfile_flux_hasDerivAt v hmassv henergyv hposv hr)
    (fun r hr => volterraProfile_flux_hasDerivAt u hmassu henergyu hposu hr)
    (fun r _ => volterraProfile_pos u hmassu henergyu hposu r)
    hlt (norm_pos_iff.mpr hx)

/-- The normalized radial Volterra profile is independent of the
chosen real nonnegative normalized Pekar minimizer. -/
theorem volterraProfile_eq (u v : RealWeakSpace 1)
    (hmassu : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergyu : electronEnergy (RealWeakSpace.toComplex u) = massEnergy 1)
    (hposu : ∀ᵐ x ∂volume, 0 ≤ (u.val (MultiIndex.zero 1) x).re)
    (hmassv : ‖v.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergyv : electronEnergy (RealWeakSpace.toComplex v) = massEnergy 1)
    (hposv : ∀ᵐ x ∂volume, 0 ≤ (v.val (MultiIndex.zero 1) x).re) :
    EqOn (volterraProfile u) (volterraProfile v) (Ici 0) := by
  have hzero : volterraProfile u 0 = volterraProfile v 0 := by
    rcases lt_trichotomy (volterraProfile u 0) (volterraProfile v 0) with h | h | h
    · exact (volterraProfile_initial_not_lt u v hmassu henergyu hposu hmassv henergyv hposv h).elim
    · exact h
    · exact (volterraProfile_initial_not_lt v u hmassv henergyv hposv hmassu henergyu hposu h).elim
  exact radialVolterra_flux_unique (volterraProfile u) (volterraProfile v)
    (volterraProfile_contDiff u hmassu henergyu)
    (volterraProfile_contDiff v hmassv henergyv)
    (fun r hr => volterraProfile_flux_hasDerivAt u hmassu henergyu hposu hr)
    (fun r hr => volterraProfile_flux_hasDerivAt v hmassv henergyv hposv hr)
    hzero

end StrongCoupling.Pekar

end

section

open MeasureTheory Set
namespace StrongCoupling.Pekar

/-- The original centered electron profiles coincide at nonnegative
radii for any two real nonnegative normalized Pekar minimizers. -/
theorem radialElectronProfile_eqOn (u v : RealWeakSpace 1)
    (hmassu : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergyu : electronEnergy (RealWeakSpace.toComplex u) = massEnergy 1)
    (hposu : ∀ᵐ x ∂volume, 0 ≤ (u.val (MultiIndex.zero 1) x).re)
    (hmassv : ‖v.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergyv : electronEnergy (RealWeakSpace.toComplex v) = massEnergy 1)
    (hposv : ∀ᵐ x ∂volume, 0 ≤ (v.val (MultiIndex.zero 1) x).re) :
    EqOn (radialElectronProfile u) (radialElectronProfile v) (Ici 0) := by
  have hq := volterraProfile_eq u v hmassu henergyu hposu hmassv henergyv hposv
  have ht := volterraScale_eq_of_profiles_eq u v hmassu henergyu hposu hmassv henergyv hposv hq
  have htu := volterraScale_pos u hmassu henergyu hposu
  have hA : 0 < Real.sqrt (1 / (2 * Real.pi)) * volterraScale u ^ 2 :=
    mul_pos (Real.sqrt_pos.mpr (by positivity)) (sq_pos_of_pos htu)
  intro r hr
  have he := hq (show r / volterraScale u ∈ Ici 0 from div_nonneg hr htu.le)
  unfold volterraProfile at he
  rw [← ht] at he
  have harg : volterraScale u * (r / volterraScale u) = r := by
    field_simp [htu.ne']
  rw [harg] at he
  exact mul_left_cancel₀ hA.ne' he

/-- The profiles also agree on the entire scalar line by the proved
centered reflection symmetry. -/
theorem radialElectronProfile_eq (u v : RealWeakSpace 1)
    (hmassu : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergyu : electronEnergy (RealWeakSpace.toComplex u) = massEnergy 1)
    (hposu : ∀ᵐ x ∂volume, 0 ≤ (u.val (MultiIndex.zero 1) x).re)
    (hmassv : ‖v.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergyv : electronEnergy (RealWeakSpace.toComplex v) = massEnergy 1)
    (hposv : ∀ᵐ x ∂volume, 0 ≤ (v.val (MultiIndex.zero 1) x).re) :
    radialElectronProfile u = radialElectronProfile v := by
  have he := radialElectronProfile_eqOn u v hmassu henergyu hposu hmassv henergyv hposv
  funext r
  by_cases hr : 0 ≤ r
  · exact he hr
  · have hnr : 0 ≤ -r := neg_nonneg.mpr (le_of_not_ge hr)
    calc
      radialElectronProfile u r = radialElectronProfile u (-r) :=
        (radialElectronProfile_even u hmassu henergyu hposu r).symm
      _ = radialElectronProfile v (-r) := he hnr
      _ = radialElectronProfile v r :=
        radialElectronProfile_even v hmassv henergyv hposv r

/-- The same original ordinary complex representatives agree after
translation by their finite barycenters. -/
theorem minimizerRepresentative_centered_eq (u v : RealWeakSpace 1)
    (hmassu : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergyu : electronEnergy (RealWeakSpace.toComplex u) = massEnergy 1)
    (hposu : ∀ᵐ x ∂volume, 0 ≤ (u.val (MultiIndex.zero 1) x).re)
    (hmassv : ‖v.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergyv : electronEnergy (RealWeakSpace.toComplex v) = massEnergy 1)
    (hposv : ∀ᵐ x ∂volume, 0 ≤ (v.val (MultiIndex.zero 1) x).re) :
    (fun x : ℝ³ => minimizerRepresentative (RealWeakSpace.toComplex u)
      (x + minimizerBarycenter u)) =
    (fun x => minimizerRepresentative (RealWeakSpace.toComplex v)
      (x + minimizerBarycenter v)) := by
  have hQ := radialElectronProfile_eq u v hmassu henergyu hposu hmassv henergyv hposv
  funext x
  apply Complex.ext
  · calc
      (minimizerRepresentative (RealWeakSpace.toComplex u)
          (x + minimizerBarycenter u)).re = radialElectronProfile u ‖x‖ :=
        congrFun (centered_real_profile u hmassu henergyu hposu) x
      _ = radialElectronProfile v ‖x‖ := congrFun hQ ‖x‖
      _ = (minimizerRepresentative (RealWeakSpace.toComplex v)
          (x + minimizerBarycenter v)).re :=
        (congrFun (centered_real_profile v hmassv henergyv hposv) x).symm
  · exact (minimizerRepresentative_im (RealWeakSpace.toComplex u) hmassu
      (RealWeakSpace.coordinate_ae_real u (MultiIndex.zero 1)) hposu _).trans
        (minimizerRepresentative_im (RealWeakSpace.toComplex v) hmassv
          (RealWeakSpace.coordinate_ae_real v (MultiIndex.zero 1)) hposv _).symm

end StrongCoupling.Pekar

end
