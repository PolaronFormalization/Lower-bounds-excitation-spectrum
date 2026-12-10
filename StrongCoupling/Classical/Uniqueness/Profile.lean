module

public import MathPhys.Analysis.Measure.Multiplier
public import StrongCoupling.Analysis.Riesz
public import StrongCoupling.Analysis.Sobolev
public import StrongCoupling.Analysis.Sobolev.Derivatives
public import StrongCoupling.Analysis.Sobolev.Modulus
public import StrongCoupling.Analysis.Sobolev.Motions
public import StrongCoupling.Analysis.Sobolev.WeakGraph
public import StrongCoupling.Classical.Decay.Barrier
public import StrongCoupling.Classical.Functional.Basic
public import StrongCoupling.Classical.Functional.Polarization
public import StrongCoupling.Classical.Reflection.EulerEquation
public import StrongCoupling.Classical.Reflection.StrictPositivity
public import StrongCoupling.Classical.Regularity.Bootstrap
public import StrongCoupling.Classical.Uniqueness.Laplacian
public import StrongCoupling.Classical.Uniqueness.Monotonicity
public import StrongCoupling.Classical.Uniqueness.RadialEquation
public import StrongCoupling.Classical.Uniqueness.Symmetry
public import StrongCoupling.Classical.Uniqueness.VolterraKernel
public import StrongCoupling.Classical.Uniqueness.VolterraScaling

/-!
# The normalized Volterra profile of a minimizer
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2
open StrongCoupling.Analysis.Sobolev StrongCoupling.Analysis.Riesz

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open MeasureTheory Set
open scoped ContDiff Interval
namespace StrongCoupling.Pekar

def volterraGap (u : RealWeakSpace 1) : ℝ :=
  radialPotentialProfile u 0 - (-3 * massEnergy 1)

def volterraScale (u : RealWeakSpace 1) : ℝ :=
  (Real.sqrt (volterraGap u))⁻¹

def volterraProfile (u : RealWeakSpace 1) (r : ℝ) : ℝ :=
  (Real.sqrt (1 / (2 * Real.pi)) * volterraScale u ^ 2) *
    radialElectronProfile u (volterraScale u * r)

lemma volterraGap_pos (u : RealWeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy (RealWeakSpace.toComplex u) = massEnergy 1)
    (hpos : ∀ᵐ x ∂volume, 0 ≤ (u.val (MultiIndex.zero 1) x).re) :
    0 < volterraGap u :=
  sub_pos.mpr (radialPotentialProfile_zero_gt_mu u hmass henergy hpos)

lemma volterraScale_pos (u : RealWeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy (RealWeakSpace.toComplex u) = massEnergy 1)
    (hpos : ∀ᵐ x ∂volume, 0 ≤ (u.val (MultiIndex.zero 1) x).re) :
    0 < volterraScale u :=
  inv_pos.mpr (Real.sqrt_pos.mpr (volterraGap_pos u hmass henergy hpos))

lemma volterraScale_normalization (u : RealWeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy (RealWeakSpace.toComplex u) = massEnergy 1)
    (hpos : ∀ᵐ x ∂volume, 0 ≤ (u.val (MultiIndex.zero 1) x).re) :
    volterraScale u ^ 2 *
      (-3 * massEnergy 1 - radialPotentialProfile u 0) = -1 := by
  have hd := volterraGap_pos u hmass henergy hpos
  have hs := Real.sq_sqrt hd.le
  have hsn : Real.sqrt (volterraGap u) ≠ 0 := (Real.sqrt_pos.mpr hd).ne'
  have he : -3 * massEnergy 1 - radialPotentialProfile u 0 =
      -volterraGap u := by unfold volterraGap; ring
  rw [he]
  change (Real.sqrt (volterraGap u))⁻¹ ^ 2 * (-volterraGap u) = -1
  field_simp [hsn]
  nlinarith [hs]

lemma volterraProfile_contDiff (u : RealWeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy (RealWeakSpace.toComplex u) = massEnergy 1) :
    ContDiff ℝ ∞ (volterraProfile u) := by
  have hcomp : ContDiff ℝ ∞ (fun s : ℝ =>
      radialElectronProfile u (volterraScale u * s)) :=
    (radialElectronProfile_contDiff u hmass henergy).comp
      (show ContDiff ℝ ∞ (fun s : ℝ => volterraScale u * s) from
        contDiff_const.mul contDiff_id)
  exact (show ContDiff ℝ ∞ (fun _ : ℝ =>
    Real.sqrt (1 / (2 * Real.pi)) * volterraScale u ^ 2) from contDiff_const).mul hcomp

lemma volterraProfile_pos (u : RealWeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy (RealWeakSpace.toComplex u) = massEnergy 1)
    (hpos : ∀ᵐ x ∂volume, 0 ≤ (u.val (MultiIndex.zero 1) x).re) (r : ℝ) :
    0 < volterraProfile u r := by
  exact mul_pos
    (mul_pos (Real.sqrt_pos.mpr (by positivity))
      (sq_pos_of_pos (volterraScale_pos u hmass henergy hpos)))
    (radialElectronProfile_pos u hmass hpos _)

/-- The factor 2π converts the physical potential drop to the
source's Volterra potential with coefficient 4π. -/
theorem radialElectronProfile_volterraPotential (u : RealWeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy (RealWeakSpace.toComplex u) = massEnergy 1)
    (hpos : ∀ᵐ x ∂volume, 0 ≤ (u.val (MultiIndex.zero 1) x).re)
    {r : ℝ} (hr : 0 ≤ r) :
    radialVolterraPotential (radialElectronProfile u) r =
      2 * Real.pi * (radialPotentialProfile u 0 - radialPotentialProfile u r) := by
  by_cases hrz : r = 0
  · subst r
    simp [radialVolterraPotential_zero]
  have hrp : 0 < r := lt_of_le_of_ne hr (Ne.symm hrz)
  have ht := newton_radial_first_tail (radialDensityProfile_continuous u).measurable
    (fun s _ => radialDensityProfile_nonneg u s)
    (radialDensityProfile_memLp_one u hmass henergy hpos)
    (radialDensityProfile_memLp_three u hmass henergy hpos) hrp
  rw [radialVolterraPotential_eq_accumulated _ (radialElectronProfile_continuous u),
    radialPotentialProfile_zero u hmass henergy hpos,
    radialPotentialProfile_newton u hmass henergy hpos hrp, ht]
  change 4 * Real.pi * ((∫ s in (0 : ℝ)..r, s * radialDensityProfile u s) -
      (∫ s in (0 : ℝ)..r, s ^ 2 * radialDensityProfile u s) / r) = _
  ring

end StrongCoupling.Pekar

end

section

open MeasureTheory
open scoped ContDiff
namespace StrongCoupling.Pekar

lemma volterraProfile_hasDerivAt (u : RealWeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy (RealWeakSpace.toComplex u) = massEnergy 1) (r : ℝ) :
    HasDerivAt (volterraProfile u)
      ((Real.sqrt (1 / (2 * Real.pi)) * volterraScale u ^ 2) *
        (deriv (radialElectronProfile u) (volterraScale u * r) * volterraScale u)) r := by
  let t := volterraScale u
  let A : ℝ := Real.sqrt (1 / (2 * Real.pi)) * t ^ 2
  have hdQ := (((radialElectronProfile_contDiff u hmass henergy).differentiable
    (by simp)) (t * r)).hasDerivAt
  have hi : HasDerivAt (fun s : ℝ => t * s) t r := hasDerivAt_const_mul t
  have hcomp : HasDerivAt (fun s : ℝ => radialElectronProfile u (t * s))
      (deriv (radialElectronProfile u) (t * r) * t) r := by
    exact hdQ.comp r hi
  have hd : HasDerivAt (fun s : ℝ => A * radialElectronProfile u (t * s))
      (A * (deriv (radialElectronProfile u) (t * r) * t)) r :=
    (hasDerivAt_const_mul A).comp r hcomp
  exact hd

lemma volterraProfile_deriv_zero (u : RealWeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy (RealWeakSpace.toComplex u) = massEnergy 1)
    (hpos : ∀ᵐ x ∂volume, 0 ≤ (u.val (MultiIndex.zero 1) x).re) :
    deriv (volterraProfile u) 0 = 0 := by
  rw [(volterraProfile_hasDerivAt u hmass henergy 0).deriv, mul_zero,
    radialElectronProfile_deriv_zero u hmass henergy hpos]
  ring

lemma volterraProfile_potential (u : RealWeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy (RealWeakSpace.toComplex u) = massEnergy 1)
    (hpos : ∀ᵐ x ∂volume, 0 ≤ (u.val (MultiIndex.zero 1) x).re)
    {r : ℝ} (hr : 0 ≤ r) :
    radialVolterraPotential (volterraProfile u) r =
      volterraScale u ^ 2 * (radialPotentialProfile u 0 -
        radialPotentialProfile u (volterraScale u * r)) := by
  let t := volterraScale u
  have ht := volterraScale_pos u hmass henergy hpos
  have hc : Real.sqrt (1 / (2 * Real.pi)) ^ 2 = (1 / (2 * Real.pi) : ℝ) :=
    Real.sq_sqrt (by positivity)
  change radialVolterraPotential (fun s =>
    (Real.sqrt (1 / (2 * Real.pi)) * t ^ 2) * radialElectronProfile u (t * s)) r = _
  rw [radialVolterraPotential_scale_nonneg _ _ t r ht hr,
    radialElectronProfile_volterraPotential u hmass henergy hpos (mul_nonneg ht.le hr)]
  rw [mul_pow, hc]
  change _ = t ^ 2 * (radialPotentialProfile u 0 - radialPotentialProfile u (t * r))
  field_simp [ht.ne', Real.pi_ne_zero]
  ring

/-- The normalized minimizer profile solves (r²q')'=r²(W[q]−1)q. -/
theorem volterraProfile_flux_hasDerivAt (u : RealWeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy (RealWeakSpace.toComplex u) = massEnergy 1)
    (hpos : ∀ᵐ x ∂volume, 0 ≤ (u.val (MultiIndex.zero 1) x).re)
    {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun s : ℝ => s ^ 2 * deriv (volterraProfile u) s)
      (r ^ 2 * radialVolterraNonlinearity (volterraProfile u) r) r := by
  let t := volterraScale u
  let A : ℝ := Real.sqrt (1 / (2 * Real.pi)) * t ^ 2
  have ht : 0 < t := volterraScale_pos u hmass henergy hpos
  have hderiv (s : ℝ) : deriv (volterraProfile u) s =
      A * (deriv (radialElectronProfile u) (t * s) * t) :=
    (volterraProfile_hasDerivAt u hmass henergy s).deriv
  have he : (fun s : ℝ => s ^ 2 * deriv (volterraProfile u) s) =
      fun s => (A / t) * ((t * s) ^ 2 * deriv (radialElectronProfile u) (t * s)) := by
    funext s
    rw [hderiv]
    field_simp [ht.ne']

  have hdQ := radialElectronProfile_flux_hasDerivAt u hmass henergy hpos (mul_pos ht hr)
  have hd := (hdQ.comp r ((hasDerivAt_id r).const_mul t)).const_mul (A / t)
  change HasDerivAt (fun s : ℝ => (A / t) *
    ((t * s) ^ 2 * deriv (radialElectronProfile u) (t * s))) _ r at hd
  rw [← he] at hd
  have hnorm := volterraScale_normalization u hmass henergy hpos
  have hW := volterraProfile_potential u hmass henergy hpos hr.le
  have hcoeff : radialVolterraPotential (volterraProfile u) r - 1 =
      t ^ 2 * (-3 * massEnergy 1 - radialPotentialProfile u (t * r)) := by
    change t ^ 2 * (-3 * massEnergy 1 - radialPotentialProfile u 0) = -1 at hnorm
    rw [hW]
    change t ^ 2 * (radialPotentialProfile u 0 - radialPotentialProfile u (t * r)) - 1 = _
    nlinarith [hnorm]
  convert hd using 1
  unfold radialVolterraNonlinearity
  rw [hcoeff]
  change r ^ 2 * (t ^ 2 * (-3 * massEnergy 1 - radialPotentialProfile u (t * r)) *
    (A * radialElectronProfile u (t * r))) = _
  field_simp [ht.ne']

end StrongCoupling.Pekar

end

section

open MeasureTheory Filter
open scoped ContDiff
namespace StrongCoupling.Pekar

def volterraRepresentative (u : RealWeakSpace 1)
    (x : ℝ³) : ℂ :=
  ((Real.sqrt (1 / (2 * Real.pi)) * volterraScale u ^ 2 : ℝ) : ℂ) *
    minimizerRepresentative (RealWeakSpace.toComplex u)
      (volterraScale u • x + minimizerBarycenter u)

lemma volterraRepresentative_contDiff (u : RealWeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy (RealWeakSpace.toComplex u) = massEnergy 1) :
    ContDiff ℝ ∞ (volterraRepresentative u) := by
  have hs := (real_minimizer_smooth (RealWeakSpace.toComplex u) hmass henergy
    (RealWeakSpace.coordinate_ae_real u (MultiIndex.zero 1))).1
  have hscale : ContDiff ℝ ∞ (fun x : ℝ³ => volterraScale u • x) :=
    (show ContDiff ℝ ∞ (fun _ : ℝ³ => volterraScale u) from
      contDiff_const).smul contDiff_id
  have ha : ContDiff ℝ ∞ (fun x : ℝ³ =>
      volterraScale u • x + minimizerBarycenter u) :=
    hscale.add contDiff_const
  exact contDiff_const.mul (hs.comp ha)

/-- The ordinary representative agrees pointwise with the scalar radial
profile, including the origin. -/
lemma volterraRepresentative_radial (u : RealWeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy (RealWeakSpace.toComplex u) = massEnergy 1)
    (hpos : ∀ᵐ x ∂volume, 0 ≤ (u.val (MultiIndex.zero 1) x).re)
    (x : ℝ³) :
    volterraRepresentative u x = (volterraProfile u ‖x‖ : ℂ) := by
  have ht := volterraScale_pos u hmass henergy hpos
  have hr := congrFun (centered_real_profile u hmass henergy hpos)
    (volterraScale u • x)
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos ht] at hr
  have hi := minimizerRepresentative_im (RealWeakSpace.toComplex u) hmass
    (RealWeakSpace.coordinate_ae_real u (MultiIndex.zero 1)) hpos
    (volterraScale u • x + minimizerBarycenter u)
  have he : minimizerRepresentative (RealWeakSpace.toComplex u)
      (volterraScale u • x + minimizerBarycenter u) =
      (radialElectronProfile u (volterraScale u * ‖x‖) : ℂ) := by
    apply Complex.ext
    · simpa only [Complex.ofReal_re] using hr
    · simpa only [Complex.ofReal_im] using hi
  unfold volterraRepresentative volterraProfile
  rw [he]
  push_cast
  ring

lemma volterraRepresentative_memLp_two (u : RealWeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy (RealWeakSpace.toComplex u) = massEnergy 1)
    (hpos : ∀ᵐ x ∂volume, 0 ≤ (u.val (MultiIndex.zero 1) x).re) :
    MemLp (volterraRepresentative u) 2 (volume : Measure ℝ³) := by
  let t := volterraScale u
  let b := minimizerBarycenter u
  have ht : t ≠ 0 := (volterraScale_pos u hmass henergy hpos).ne'
  have hψ : MemLp (minimizerRepresentative (RealWeakSpace.toComplex u)) 2
      (volume : Measure ℝ³) :=
    (Lp.memLp (u.val (MultiIndex.zero 1))).ae_eq
      (minimizerRepresentative_ae (RealWeakSpace.toComplex u) hmass henergy)
  have htrans : MemLp (fun x : ℝ³ =>
      minimizerRepresentative (RealWeakSpace.toComplex u) (x + b)) 2 volume := by
    simpa only [Function.comp_def, sub_neg_eq_add] using
      hψ.comp_measurePreserving (measurePreserving_spatialTranslation (-b))
  have hmap : MemLp (fun x : ℝ³ =>
      minimizerRepresentative (RealWeakSpace.toComplex u) (x + b)) 2
      (Measure.map (fun x : ℝ³ => t • x) volume) := by
    rw [Measure.map_addHaar_smul (volume : Measure ℝ³) ht]
    exact htrans.smul_measure ENNReal.ofReal_ne_top
  have hc := hmap.comp_of_map (measurable_const_smul t).aemeasurable
  have hA := hc.const_smul ((Real.sqrt (1 / (2 * Real.pi)) * t ^ 2 : ℝ) : ℂ)
  change MemLp (fun x : ℝ³ =>
    ((Real.sqrt (1 / (2 * Real.pi)) * t ^ 2 : ℝ) : ℂ) *
      minimizerRepresentative (RealWeakSpace.toComplex u) (t • x + b))
    2 (volume : Measure ℝ³) at hA
  exact hA

end StrongCoupling.Pekar

end

section

open MeasureTheory Filter
open scoped ContDiff
namespace StrongCoupling.Pekar

lemma volterraProfile_second_equation (u : RealWeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy (RealWeakSpace.toComplex u) = massEnergy 1)
    (hpos : ∀ᵐ x ∂volume, 0 ≤ (u.val (MultiIndex.zero 1) x).re)
    {r : ℝ} (hr : 0 < r) :
    deriv (deriv (volterraProfile u)) r + 2 / r * deriv (volterraProfile u) r =
      radialVolterraNonlinearity (volterraProfile u) r := by
  have hq' := (contDiff_infty_iff_deriv.mp (volterraProfile_contDiff u hmass henergy)).2
  have hd := ((hasDerivAt_id r).pow 2).mul (((hq'.differentiable (by simp)) r).hasDerivAt)
  have he := hd.unique (volterraProfile_flux_hasDerivAt u hmass henergy hpos hr)
  simp only [Pi.pow_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] at he
  apply mul_left_cancel₀ (pow_ne_zero 2 hr.ne')
  calc
    r ^ 2 * (deriv (deriv (volterraProfile u)) r +
        2 / r * deriv (volterraProfile u) r) =
        2 * r * deriv (volterraProfile u) r +
          r ^ 2 * deriv (deriv (volterraProfile u)) r := by
      field_simp [hr.ne']
      ring
    _ = _ := he

lemma volterraPotential_norm_continuous (u : RealWeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy (RealWeakSpace.toComplex u) = massEnergy 1) :
    Continuous (fun x : ℝ³ =>
      radialVolterraPotential (volterraProfile u) ‖x‖) := by
  change Continuous (radialVolterraPotential (volterraProfile u) ∘
    (norm : ℝ³ → ℝ))
  exact (radialVolterraPotential_continuousOn _
    (volterraProfile_contDiff u hmass henergy).continuous).comp_continuous continuous_norm
      (fun x => norm_nonneg x)

/-- Actual all-point normalized PDE, including the spatial origin. -/
theorem volterraRepresentative_classical_equation (u : RealWeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy (RealWeakSpace.toComplex u) = massEnergy 1)
    (hpos : ∀ᵐ x ∂volume, 0 ≤ (u.val (MultiIndex.zero 1) x).re)
    (x : ℝ³) :
    -spatialClassicalLaplacian (volterraRepresentative u) x + volterraRepresentative u x =
      ((2 - radialVolterraPotential (volterraProfile u) ‖x‖ : ℝ) : ℂ) *
        volterraRepresentative u x := by
  have hrep := volterraRepresentative_contDiff u hmass henergy
  have hfn : volterraRepresentative u = fun y : ℝ³ =>
      (volterraProfile u ‖y‖ : ℂ) :=
    funext (volterraRepresentative_radial u hmass henergy hpos)
  have hreal : ContDiff ℝ ∞ (fun y : ℝ³ => volterraProfile u ‖y‖) := by
    have he : (fun y : ℝ³ => (volterraRepresentative u y).re) =
        fun y => volterraProfile u ‖y‖ := by
      funext y
      rw [volterraRepresentative_radial u hmass henergy hpos, Complex.ofReal_re]
    rw [← he]
    exact Complex.reCLM.contDiff.comp hrep
  have hae : (fun y : ℝ³ =>
      -spatialClassicalLaplacian (volterraRepresentative u) y + volterraRepresentative u y)
      =ᵐ[volume] fun y => ((2 - radialVolterraPotential (volterraProfile u) ‖y‖ : ℝ) : ℂ) *
        volterraRepresentative u y := by
    filter_upwards [show ∀ᵐ y ∂(volume : Measure ℝ³), y ≠ 0 by
      exact ae_iff.mpr (by simp)] with y hy
    have hLap : spatialClassicalLaplacian (volterraRepresentative u) y =
        (radialVolterraNonlinearity (volterraProfile u) ‖y‖ : ℂ) := by
      rw [hfn, spatialClassicalLaplacian_ofReal _ hreal,
        radialComposition_laplacian _ (volterraProfile_contDiff u hmass henergy) y hy,
        volterraProfile_second_equation u hmass henergy hpos (norm_pos_iff.mpr hy)]
    rw [hLap, volterraRepresentative_radial u hmass henergy hpos]
    unfold radialVolterraNonlinearity
    push_cast
    ring
  have hleft : Continuous (fun y : ℝ³ =>
      -spatialClassicalLaplacian (volterraRepresentative u) y + volterraRepresentative u y) :=
    (spatialClassicalLaplacian_continuous hrep).neg.add hrep.continuous
  have hright : Continuous (fun y : ℝ³ =>
      ((2 - radialVolterraPotential (volterraProfile u) ‖y‖ : ℝ) : ℂ) * volterraRepresentative u y) :=
    (Complex.ofRealCLM.continuous.comp
      (continuous_const.sub (volterraPotential_norm_continuous u hmass henergy))).mul hrep.continuous
  exact congrFun (continuous_eq_of_ae_eq_volume hleft hright hae) x

end StrongCoupling.Pekar

end
