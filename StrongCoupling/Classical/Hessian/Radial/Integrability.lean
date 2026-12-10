module

public import MathPhys.Analysis.Measure.Multiplier
public import StrongCoupling.Analysis.Riesz.Coulomb
public import StrongCoupling.Analysis.Sobolev
public import StrongCoupling.Analysis.Sobolev.Regularity
public import StrongCoupling.Classical.Functional.CrossDensity
public import StrongCoupling.Classical.Hessian.Radial.Local
public import StrongCoupling.Classical.Hessian.Radial.Profile
public import StrongCoupling.Classical.Uniqueness.RadialEquation

/-!
# Square integrability and the signed radial Newton formula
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
open scoped Interval
namespace StrongCoupling.Pekar

private lemma radialHomogeneousVolterraTerm_bound_by_moment
    (q v : ℝ → ℝ) (hq : Continuous q) (hv : Continuous v)
    (hi : IntegrableOn (fun s : ℝ => s * |q s * v s|) (Ioi 0) volume)
    {r : ℝ} (hr : 0 ≤ r) :
    |radialHomogeneousVolterraTerm q v r| ≤
      (8 * Real.pi * ∫ s in Ioi (0 : ℝ), s * |q s * v s|) * |q r| := by
  by_cases hz : r = 0
  · subst r
    rw [radialHomogeneousVolterraTerm_zero, abs_zero]
    have hM : 0 ≤ ∫ s in Ioi (0 : ℝ), s * |q s * v s| := by
      apply integral_nonneg_of_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      exact mul_nonneg hs.le (abs_nonneg _)
    positivity
  have hrp : 0 < r := lt_of_le_of_ne hr (Ne.symm hz)
  have hk : Continuous (radialVolterraKernel r) :=
    continuous_id.mul (continuous_const.sub (continuous_id.div_const r))
  have hfi : IntegrableOn (fun s => radialVolterraKernel r s * q s * v s) (Ioc 0 r) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hr).mp
      (((hk.mul hq).mul hv).intervalIntegrable 0 r)
  have hgi := hi.mono_set (show Ioc (0 : ℝ) r ⊆ Ioi 0 from fun s hs => hs.1)
  have hmono : (∫ s in Ioc (0 : ℝ) r, |radialVolterraKernel r s * q s * v s|) ≤
      ∫ s in Ioc (0 : ℝ) r, s * |q s * v s| := by
    apply integral_mono_ae hfi.norm hgi
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hkn := radialVolterraKernel_nonneg hrp ⟨hs.1.le, hs.2⟩
    have hkb : radialVolterraKernel r s ≤ s := by
      unfold radialVolterraKernel
      calc
        s * (1 - s / r) ≤ s * 1 := mul_le_mul_of_nonneg_left
          (sub_le_self 1 (div_nonneg hs.1.le hr)) hs.1.le
        _ = s := mul_one _
    rw [Real.norm_eq_abs, mul_assoc, abs_mul, abs_of_nonneg hkn]
    exact mul_le_mul_of_nonneg_right hkb (abs_nonneg _)
  have htail : (∫ s in Ioc (0 : ℝ) r, s * |q s * v s|) ≤
      ∫ s in Ioi (0 : ℝ), s * |q s * v s| := by
    apply setIntegral_mono_set hi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      exact mul_nonneg hs.le (abs_nonneg _)
    · exact Eventually.of_forall (fun s hs => hs.1)
  have hb : |∫ s in (0 : ℝ)..r, radialVolterraKernel r s * q s * v s| ≤
      ∫ s in Ioi (0 : ℝ), s * |q s * v s| := by
    rw [intervalIntegral.integral_of_le hr, ← Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm _).trans (hmono.trans htail)
  unfold radialHomogeneousVolterraTerm
  rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 8 * Real.pi)]
  calc
    _ ≤ (8 * Real.pi * |q r|) *
        (∫ s in Ioi (0 : ℝ), s * |q s * v s|) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by ring

/-- For radial H¹ representatives q and v, W(q,v) lies in L² even when v changes sign. -/
theorem radialHomogeneousVolterraTerm_memLp_two
    (q v : ℝ → ℝ) (hq : Continuous q) (hv : Continuous v)
    (g h : WeakSpace 1)
    (hg : g.val (MultiIndex.zero 1) =ᵐ[volume]
      (fun x => (q ‖x‖ : ℂ)))
    (hh : h.val (MultiIndex.zero 1) =ᵐ[volume]
      (fun x => (v ‖x‖ : ℂ))) :
    MemLp (fun x : ℝ³ =>
      (radialHomogeneousVolterraTerm q v ‖x‖ : ℂ)) 2 volume := by
  let ρ : ℝ → ℝ := fun s => |q s * v s|
  have hρae : (fun x : ℝ³ => ‖crossDensity g h x‖) =ᵐ[volume]
      (fun x => ρ ‖x‖) := by
    filter_upwards [hg, hh] with x hx hy
    change |(star (g.val (MultiIndex.zero 1) x) *
      h.val (MultiIndex.zero 1) x).re| = _
    rw [hx, hy]
    have hs : star (q ‖x‖ : ℂ) = (q ‖x‖ : ℂ) := by
      simp only [Complex.star_def, Complex.conj_ofReal]
    rw [hs, ← Complex.ofReal_mul, Complex.ofReal_re]
  have h₁ : MemLp (fun x : ℝ³ => ρ ‖x‖) 1 volume :=
    (memLp_congr_ae hρae).mp (crossDensity_memLp_one g h).norm
  have h₃ : MemLp (fun x : ℝ³ => ρ ‖x‖) 3 volume :=
    (memLp_congr_ae hρae).mp (crossDensity_memLp_three g h).norm
  have hi := newton_radial_first_integrable (hq.mul hv).abs.measurable
    (fun s hs => abs_nonneg (q s * v s)) h₁ h₃
  let M : ℝ := ∫ s in Ioi (0 : ℝ), s * |q s * v s|
  have hM : 0 ≤ M := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact mul_nonneg hs.le (abs_nonneg _)
  have hqae : (fun x : ℝ³ => ‖g.val (MultiIndex.zero 1) x‖) =ᵐ[volume]
      (fun x => |q ‖x‖|) := by
    filter_upwards [hg] with x hx
    rw [hx, Complex.norm_real, Real.norm_eq_abs]
  have hq₂ : MemLp (fun x : ℝ³ => |q ‖x‖|) 2 volume :=
    (memLp_congr_ae hqae).mp (Lp.memLp (g.val (MultiIndex.zero 1))).norm
  have hb : MemLp (fun x : ℝ³ => (8 * Real.pi * M) * |q ‖x‖|) 2 volume :=
    hq₂.const_mul _
  have hcont : Continuous (fun x : ℝ³ =>
      (radialHomogeneousVolterraTerm q v ‖x‖ : ℂ)) := by
    have hc : Continuous (fun x : ℝ³ => radialHomogeneousVolterraTerm q v ‖x‖) :=
      (radialHomogeneousVolterraTerm_continuousOn q v hq hv).comp_continuous continuous_norm
        (fun x => norm_nonneg x)
    exact Complex.ofRealCLM.continuous.comp hc
  apply hb.mono' hcont.aestronglyMeasurable
  exact Eventually.of_forall (fun x => by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact radialHomogeneousVolterraTerm_bound_by_moment q v hq hv hi (norm_nonneg x))

/-- The scalar radial profile of the unit Choquard solution. -/
def unitChoquardRadialProfile (r : ℝ) : ℝ :=
  (unitChoquardRepresentative (r • axis 2)).re

lemma unitChoquardRadialProfile_continuous : Continuous unitChoquardRadialProfile := by
  have hc : Continuous (fun r : ℝ => r • axis 2) := by fun_prop
  exact Complex.continuous_re.comp (unitChoquardRepresentative_contDiff.continuous.comp hc)

lemma unitChoquardRepresentative_radial_profile (x : ℝ³) :
    unitChoquardRepresentative x = (unitChoquardRadialProfile ‖x‖ : ℂ) := by
  have he := unitChoquardRepresentative_radial x (‖x‖ • axis 2)
    (by simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg x),
      axis_norm, mul_one])
  apply Complex.ext
  · change (unitChoquardRepresentative x).re =
      (unitChoquardRepresentative (‖x‖ • axis 2)).re
    exact congrArg Complex.re he
  · simp only [unitChoquardRepresentative_im, Complex.ofReal_im]

/-- The signed W term for the Q and any continuous real radial H¹
representative is L². This is proved before using any sign of the candidate. -/
theorem unitChoquard_volterraTerm_memLp_two
    (v : ℝ → ℝ) (hv : Continuous v) (h : WeakSpace 1)
    (hh : h.val (MultiIndex.zero 1) =ᵐ[volume]
      (fun x => (v ‖x‖ : ℂ))) :
    MemLp (fun x : ℝ³ =>
      (radialHomogeneousVolterraTerm unitChoquardRadialProfile v ‖x‖ : ℂ)) 2 volume := by
  apply radialHomogeneousVolterraTerm_memLp_two unitChoquardRadialProfile v
    unitChoquardRadialProfile_continuous hv unitChoquard h
    (unitChoquard_zeroth_ae.trans
      (Eventually.of_forall unitChoquardRepresentative_radial_profile)) hh

end StrongCoupling.Pekar

end

section

open MeasureTheory Filter Set
open scoped Interval
namespace StrongCoupling.Pekar

theorem signed_radial_newton_first_integrable (ρ : ℝ → ℝ) (hρ : Continuous ρ)
    (h₁ : MemLp (fun x : ℝ³ => ρ ‖x‖) 1 volume)
    (h₃ : MemLp (fun x : ℝ³ => ρ ‖x‖) 3 volume) :
    IntegrableOn (fun s : ℝ => s * ρ s) (Ioi 0) volume := by
  have h₁a : MemLp (fun x : ℝ³ => |ρ ‖x‖|) 1 volume := by
    simpa only [Real.norm_eq_abs] using h₁.norm
  have h₃a : MemLp (fun x : ℝ³ => |ρ ‖x‖|) 3 volume := by
    simpa only [Real.norm_eq_abs] using h₃.norm
  have hi := newton_radial_first_integrable hρ.abs.measurable (fun s hs => abs_nonneg _)
    h₁a h₃a
  apply hi.mono' (continuous_id.mul hρ).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  change |s * ρ s| ≤ s * |ρ s|
  rw [abs_mul, abs_of_pos hs]

private lemma signed_kernel_integrable (ρ : ℝ → ℝ) (hρ : Continuous ρ)
    (h₁ : MemLp (fun x : ℝ³ => ρ ‖x‖) 1 volume)
    {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun s : ℝ => (s ^ 2 / max r s) * ρ s) (Ioi 0) volume := by
  have h₁a : MemLp (fun x : ℝ³ => |ρ ‖x‖|) 1 volume := by
    simpa only [Real.norm_eq_abs] using h₁.norm
  have hi := newton_radial_kernel_integrable hρ.abs.measurable (fun s hs => abs_nonneg _) h₁a hr
  have hm : Measurable (fun s : ℝ => (s ^ 2 / max r s) * ρ s) := by fun_prop
  apply hi.mono' hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg
    (div_nonneg (sq_nonneg s) (hr.trans_le (le_max_left r s)).le)]

/-- Newton's potential drop for an signed radial L¹∩L³ density. -/
theorem signed_radial_newton_drop (ρ : ℝ → ℝ) (hρ : Continuous ρ)
    (h₁ : MemLp (fun x : ℝ³ => ρ ‖x‖) 1 volume)
    (h₃ : MemLp (fun x : ℝ³ => ρ ‖x‖) 3 volume)
    {r : ℝ} (hr : 0 ≤ r) :
    coulombPotential (fun x => (ρ ‖x‖ : ℂ)) 0 -
        coulombPotential (fun x => (ρ ‖x‖ : ℂ)) (r • axis 2) =
      ((4 * Real.pi * ∫ s in (0 : ℝ)..r, radialVolterraKernel r s * ρ s : ℝ) : ℂ) := by
  by_cases hrz : r = 0
  · subst r
    simp
  have hrp : 0 < r := lt_of_le_of_ne hr (Ne.symm hrz)
  have hfirst := signed_radial_newton_first_integrable ρ hρ h₁ h₃
  have hkernel := signed_kernel_integrable ρ hρ h₁ hrp
  let F : ℝ → ℝ := fun s => s * ρ s - (s ^ 2 / max r s) * ρ s
  have hFi : IntegrableOn F (Ioi 0) volume := hfirst.sub hkernel
  have hsplit : (∫ s in Ioi (0 : ℝ), F s) =
      (∫ s in Ioc (0 : ℝ) r, F s) + ∫ s in Ioi r, F s := by
    have hd : Disjoint (Ioc (0 : ℝ) r) (Ioi r) := by
      apply disjoint_left.mpr
      intro s hs ht
      exact not_lt_of_ge hs.2 ht
    rw [← Ioc_union_Ioi_eq_Ioi hr]
    exact setIntegral_union hd measurableSet_Ioi
      (hFi.mono_set (fun _ hs => hs.1)) (hFi.mono_set (fun _ hs => hrp.trans hs))
  have htail : (∫ s in Ioi r, F s) = 0 := by
    calc
      _ = ∫ s in Ioi r, (0 : ℝ) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro s hs
        dsimp only [F]
        rw [max_eq_right hs.le]
        field_simp [(hrp.trans hs).ne']
        ring
      _ = 0 := by simp
  have hprefix : (∫ s in Ioc (0 : ℝ) r, F s) =
      ∫ s in (0 : ℝ)..r, radialVolterraKernel r s * ρ s := by
    rw [intervalIntegral.integral_of_le hr]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro s hs
    dsimp only [F, radialVolterraKernel]
    rw [max_eq_left hs.2]
    ring
  have hdiff : (∫ s in Ioi (0 : ℝ), s * ρ s) -
      (∫ s in Ioi (0 : ℝ), (s ^ 2 / max r s) * ρ s) =
      ∫ s in (0 : ℝ)..r, radialVolterraKernel r s * ρ s := by
    rw [← integral_sub hfirst hkernel]
    change (∫ s in Ioi (0 : ℝ), F s) = _
    rw [hsplit, htail, add_zero, hprefix]
  rw [coulombPotential_radial_zero ρ h₁ h₃, coulombPotential_radial_axis ρ h₁ h₃ hrp,
    ← Complex.ofReal_sub, ← mul_sub, hdiff]

lemma signed_radial_newton_drop_spatial (ρ : ℝ → ℝ) (hρ : Continuous ρ)
    (h₁ : MemLp (fun x : ℝ³ => ρ ‖x‖) 1 volume)
    (h₃ : MemLp (fun x : ℝ³ => ρ ‖x‖) 3 volume)
    (x : ℝ³) :
    coulombPotential (fun y => (ρ ‖y‖ : ℂ)) 0 -
        coulombPotential (fun y => (ρ ‖y‖ : ℂ)) x =
      ((4 * Real.pi * ∫ s in (0 : ℝ)..‖x‖,
        radialVolterraKernel ‖x‖ s * ρ s : ℝ) : ℂ) := by
  by_cases hx : x = 0
  · subst x
    simp
  have he : coulombPotential (fun y => (ρ ‖y‖ : ℂ)) x =
      coulombPotential (fun y => (ρ ‖y‖ : ℂ)) (‖x‖ • axis 2) := by
    rw [coulombPotential_radial_newton ρ h₁ h₃ x hx,
      coulombPotential_radial_axis ρ h₁ h₃ (norm_pos_iff.mpr hx)]
  rw [he]
  exact signed_radial_newton_drop ρ hρ h₁ h₃ (norm_nonneg x)

end StrongCoupling.Pekar

end
