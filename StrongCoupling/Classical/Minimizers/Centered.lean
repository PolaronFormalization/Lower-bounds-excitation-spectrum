module

public import MathPhys.Analysis.Measure.Multiplier
public import StrongCoupling.Analysis.Riesz
public import StrongCoupling.Analysis.Riesz.NearField
public import StrongCoupling.Analysis.Sobolev
public import StrongCoupling.Analysis.Sobolev.Derivatives
public import StrongCoupling.Analysis.Sobolev.Embedding
public import StrongCoupling.Analysis.Sobolev.Modulus
public import StrongCoupling.Analysis.Sobolev.Motions
public import StrongCoupling.Analysis.Sobolev.RealIsometries
public import StrongCoupling.Analysis.Sobolev.Test
public import StrongCoupling.Analysis.Sobolev.Translation
public import StrongCoupling.Analysis.Sobolev.WeakGraph
public import StrongCoupling.Classical.Decay.Barrier
public import StrongCoupling.Classical.Decay.Derivatives
public import StrongCoupling.Classical.Functional.Basic
public import StrongCoupling.Classical.Functional.Polarization
public import StrongCoupling.Classical.Functional.SecondVariation
public import StrongCoupling.Classical.Minimizers.Existence
public import StrongCoupling.Classical.Minimizers.Translation
public import StrongCoupling.Classical.Reflection.EulerEquation
public import StrongCoupling.Classical.Reflection.StrictPositivity
public import StrongCoupling.Classical.Regularity.Bootstrap
public import StrongCoupling.Classical.Uniqueness.Monotonicity
public import StrongCoupling.Classical.Uniqueness.Orbit
public import StrongCoupling.Classical.Uniqueness.Phase
public import StrongCoupling.Classical.Uniqueness.Radial
public import StrongCoupling.Classical.Uniqueness.RadialEquation
public import StrongCoupling.Classical.Uniqueness.Symmetry

/-!
# The positive centered minimizer and its optimal field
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
namespace StrongCoupling.Pekar

theorem exists_positive_real_minimizer :
    ∃ v : RealWeakSpace 1,
      ‖v.val (MultiIndex.zero 1)‖ ^ 2 = 1 ∧
      electronEnergy (RealWeakSpace.toComplex v) = massEnergy 1 ∧
      ∀ x : ℝ³,
        0 < (minimizerRepresentative (RealWeakSpace.toComplex v) x).re := by
  obtain ⟨u, hm, he⟩ := exists_minimizer
  obtain ⟨v, θ, hmv, hev, hpos, him, hL2, hpoint⟩ :=
    exists_minimizer_constant_phase u hm he
  exact ⟨v, hmv, hev, hpos⟩

def referenceMinimizer : RealWeakSpace 1 :=
  Classical.choose exists_positive_real_minimizer

theorem referenceMinimizer_mass :
    ‖(referenceMinimizer.val) (MultiIndex.zero 1)‖ ^ 2 = 1 :=
  (Classical.choose_spec exists_positive_real_minimizer).1

theorem referenceMinimizer_energy :
    electronEnergy (RealWeakSpace.toComplex referenceMinimizer) =
      massEnergy 1 :=
  (Classical.choose_spec exists_positive_real_minimizer).2.1

theorem referenceMinimizer_pos (x : ℝ³) :
    0 < (minimizerRepresentative
      (RealWeakSpace.toComplex referenceMinimizer) x).re :=
  (Classical.choose_spec exists_positive_real_minimizer).2.2 x

end StrongCoupling.Pekar

end

section

open MeasureTheory Filter
namespace StrongCoupling.Pekar

def centeredRealMinimizer : RealWeakSpace 1 :=
  realTranslation 1 (-minimizerBarycenter referenceMinimizer)
    referenceMinimizer

def centeredMinimizer : WeakSpace 1 :=
  RealWeakSpace.toComplex centeredRealMinimizer

def centeredRepresentative : ℝ³ → ℂ :=
  minimizerRepresentative centeredMinimizer

lemma referenceMinimizer_nonneg_ae :
    ∀ᵐ x ∂volume, 0 ≤ (referenceMinimizer.val (MultiIndex.zero 1) x).re := by
  filter_upwards [minimizerRepresentative_ae (RealWeakSpace.toComplex referenceMinimizer)
    referenceMinimizer_mass referenceMinimizer_energy] with x hx
  change referenceMinimizer.val (MultiIndex.zero 1) x = _ at hx
  rw [hx]
  exact (referenceMinimizer_pos x).le

lemma centeredRealMinimizer_mass :
    ‖centeredRealMinimizer.val (MultiIndex.zero 1)‖ ^ 2 = 1 := by
  unfold centeredRealMinimizer
  rw [realTranslation_coordinate, (lpTranslation 2 _).norm_map]
  exact referenceMinimizer_mass

lemma centeredMinimizer_mass :
    ‖centeredMinimizer.val (MultiIndex.zero 1)‖ ^ 2 = 1 :=
  centeredRealMinimizer_mass

lemma centeredMinimizer_energy : electronEnergy centeredMinimizer = massEnergy 1 := by
  change electronEnergy (translate 1
    (-minimizerBarycenter referenceMinimizer)
    (RealWeakSpace.toComplex referenceMinimizer)) = massEnergy 1
  rw [electronEnergy_translate]
  exact referenceMinimizer_energy

lemma centeredRepresentative_ae :
    centeredMinimizer.val (MultiIndex.zero 1) =ᵐ[volume] centeredRepresentative :=
  minimizerRepresentative_ae centeredMinimizer
    centeredMinimizer_mass centeredMinimizer_energy

/-- The ordinary centered representative is literally the barycenter shift
of the already chosen ordinary representative. -/
lemma centeredRepresentative_translate (x : ℝ³) :
    centeredRepresentative x =
      minimizerRepresentative (RealWeakSpace.toComplex referenceMinimizer)
        (x + minimizerBarycenter referenceMinimizer) := by
  let b := minimizerBarycenter referenceMinimizer
  have hpull := (measurePreserving_sub_right (volume : Measure ℝ³) (-b)).quasiMeasurePreserving.ae
      (minimizerRepresentative_ae (RealWeakSpace.toComplex referenceMinimizer)
        referenceMinimizer_mass referenceMinimizer_energy)
  have hshift : centeredMinimizer.val (MultiIndex.zero 1) =ᵐ[volume]
      (fun y => minimizerRepresentative (RealWeakSpace.toComplex referenceMinimizer)
        (y + b)) := by
    filter_upwards [realTranslation_coordinate_ae 1 (-b) referenceMinimizer
      (MultiIndex.zero 1), hpull] with y hy hz
    change centeredMinimizer.val (MultiIndex.zero 1) y = _ at hy
    change referenceMinimizer.val (MultiIndex.zero 1) (y - -b) =
      minimizerRepresentative (RealWeakSpace.toComplex referenceMinimizer) (y - -b) at hz
    rw [hy]
    simpa only [sub_neg_eq_add] using hz
  have he := continuous_eq_of_ae_eq_volume
    (continuous_minimizerRepresentative centeredMinimizer)
    ((continuous_minimizerRepresentative (RealWeakSpace.toComplex referenceMinimizer)).comp
      (continuous_id.add continuous_const)) (centeredRepresentative_ae.symm.trans hshift)
  exact congrFun he x

lemma centeredRepresentative_pos (x : ℝ³) :
    0 < (centeredRepresentative x).re := by
  rw [centeredRepresentative_translate]
  exact referenceMinimizer_pos _

lemma centeredRealMinimizer_nonneg_ae :
    ∀ᵐ x ∂volume, 0 ≤ (centeredRealMinimizer.val (MultiIndex.zero 1) x).re := by
  filter_upwards [centeredRepresentative_ae] with x hx
  change centeredRealMinimizer.val (MultiIndex.zero 1) x = _ at hx
  rw [hx]
  exact (centeredRepresentative_pos x).le

lemma centeredRepresentative_im (x : ℝ³) :
    (centeredRepresentative x).im = 0 :=
  minimizerRepresentative_im centeredMinimizer centeredMinimizer_mass
    (RealWeakSpace.coordinate_ae_real centeredRealMinimizer (MultiIndex.zero 1))
    centeredRealMinimizer_nonneg_ae x

lemma centeredRepresentative_radial (x y : ℝ³) (hxy : ‖x‖ = ‖y‖) :
    centeredRepresentative x = centeredRepresentative y := by
  rw [centeredRepresentative_translate, centeredRepresentative_translate]
  apply minimizerRepresentative_radial referenceMinimizer referenceMinimizer_mass
    referenceMinimizer_energy referenceMinimizer_nonneg_ae
  simpa only [add_sub_cancel_right] using hxy

lemma centeredRealMinimizer_barycenter : minimizerBarycenter centeredRealMinimizer = 0 := by
  have he := minimizerRepresentative_radial_center_unique centeredRealMinimizer
    centeredRealMinimizer_mass centeredMinimizer_energy
    centeredRealMinimizer_nonneg_ae (0 : ℝ³)
    (fun x y hxy => centeredRepresentative_radial x y (by simpa only [sub_zero] using hxy))
  exact he.symm

end StrongCoupling.Pekar

end

section

open MeasureTheory Filter Set
open scoped ContDiff Topology
namespace StrongCoupling.Pekar

lemma centeredRepresentative_contDiff : ContDiff ℝ ∞ centeredRepresentative :=
  (real_minimizer_smooth centeredMinimizer centeredMinimizer_mass
    centeredMinimizer_energy
    (RealWeakSpace.coordinate_ae_real centeredRealMinimizer (MultiIndex.zero 1))).1

lemma centeredRepresentative_axis_strictAnti :
    StrictAntiOn (fun r : ℝ => (centeredRepresentative (r • axis 2)).re) (Ici 0) := by
  have he : (fun r : ℝ => (centeredRepresentative (r • axis 2)).re) =
      radialElectronProfile centeredRealMinimizer := by
    funext r
    unfold radialElectronProfile
    rw [centeredRealMinimizer_barycenter, add_zero]
    rfl
  rw [he]
  apply strictAntiOn_of_deriv_neg (convex_Ici 0)
    (radialElectronProfile_continuous centeredRealMinimizer).continuousOn
  intro r hr
  have hr0 : 0 < r := by simpa only [interior_Ici, mem_Ioi] using hr
  exact radialElectronProfile_deriv_neg centeredRealMinimizer
    centeredRealMinimizer_mass centeredMinimizer_energy centeredRealMinimizer_nonneg_ae hr0

lemma centeredRepresentative_strict_radial {x y : ℝ³}
    (hxy : ‖x‖ < ‖y‖) : (centeredRepresentative y).re < (centeredRepresentative x).re := by
  have hx : centeredRepresentative x = centeredRepresentative (‖x‖ • axis 2) := by
    apply centeredRepresentative_radial
    simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg x), axis_norm, mul_one]
  have hy : centeredRepresentative y = centeredRepresentative (‖y‖ • axis 2) := by
    apply centeredRepresentative_radial
    simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg y), axis_norm, mul_one]
  rw [hx, hy]
  exact centeredRepresentative_axis_strictAnti (norm_nonneg x) (norm_nonneg y) hxy

theorem centeredRepresentative_exponential_decay {a : ℝ} (ha : 0 < a)
    (haμ : a < Real.sqrt (-3 * massEnergy 1)) :
    (∀ w : List (Fin 3), ∃ B : ℝ, 0 ≤ B ∧ ∀ x : ℝ³,
      ‖coordinateWordDerivative w centeredRepresentative x‖ ≤ B * Real.exp (-a * ‖x‖)) ∧
    ∀ n : ℕ, Integrable (fun x : ℝ³ =>
      ‖x‖ ^ n * ‖centeredRepresentative x‖ ^ 2) volume :=
  real_minimizer_exponential_decay centeredRealMinimizer centeredRealMinimizer_mass
    centeredMinimizer_energy centeredRealMinimizer_nonneg_ae ha haμ

/-- The centered real nonnegative normalized reference is unique on the
original graph, when centering is specified by the barycenter. -/
theorem centeredRealMinimizer_unique (v : RealWeakSpace 1)
    (hmass : ‖v.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy (RealWeakSpace.toComplex v) = massEnergy 1)
    (hpos : ∀ᵐ x ∂volume, 0 ≤ (v.val (MultiIndex.zero 1) x).re)
    (hcenter : minimizerBarycenter v = 0) : v = centeredRealMinimizer := by
  have he := minimizerRepresentative_centered_eq v centeredRealMinimizer
    hmass henergy hpos centeredRealMinimizer_mass centeredMinimizer_energy
    centeredRealMinimizer_nonneg_ae
  have hrep : minimizerRepresentative (RealWeakSpace.toComplex v) =
      centeredRepresentative := by
    funext x
    have hx := congrFun he x
    simpa only [hcenter, centeredRealMinimizer_barycenter, add_zero,
      centeredRepresentative, centeredMinimizer] using hx
  have hclass : v.val (MultiIndex.zero 1) =
      centeredRealMinimizer.val (MultiIndex.zero 1) := by
    apply Lp.ext
    filter_upwards [minimizerRepresentative_ae (RealWeakSpace.toComplex v) hmass henergy,
      centeredRepresentative_ae] with x hx hy
    change v.val (MultiIndex.zero 1) x = centeredRealMinimizer.val (MultiIndex.zero 1) x
    change v.val (MultiIndex.zero 1) x =
      minimizerRepresentative (RealWeakSpace.toComplex v) x at hx
    change centeredRealMinimizer.val (MultiIndex.zero 1) x = centeredRepresentative x at hy
    rw [hx, hy, hrep]
  have hg : RealWeakSpace.toComplex v = centeredMinimizer :=
    weakSpace_zeroth_injective 1 hclass
  apply Subtype.ext
  exact congrArg (fun x : WeakSpace 1 => x.val) hg

/-- The exact complete orbit of the single centered reference. -/
theorem minimizer_iff_translate_centered (v : WeakSpace 1) :
    (‖v.val (MultiIndex.zero 1)‖ ^ 2 = 1 ∧ electronEnergy v = massEnergy 1) ↔
      ∃ (θ : ℝ) (a : ℝ³),
        v = Complex.exp ((θ : ℂ) * Complex.I) • translate 1 a centeredMinimizer :=
  minimizer_iff_translation_phase centeredMinimizer centeredMinimizer_mass
    centeredMinimizer_energy v

lemma centeredPotential_continuous : Continuous (eulerPotential centeredMinimizer) :=
  eulerPotential_continuous _

lemma centeredPotential_vanishes : Tendsto (eulerPotential centeredMinimizer)
    (cocompact ℝ³) (𝓝 0) := coulombPotential_tendsto_zero _

local instance pekarCenteredReferencePropertiescenteredFactThree : Fact (1 ≤ (3 : ENNReal)) := ⟨by norm_num⟩

lemma centeredPotential_bounded :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ³, ‖eulerPotential centeredMinimizer x‖ ≤ C := by
  let ρ : ℝ³ → ℂ := fun x => (electronDensity centeredMinimizer x : ℂ)
  have h₁ : MemLp ρ 1 volume := (memLp_electronDensity_one centeredMinimizer).ofReal
  have h₃ : MemLp ρ 3 volume := (memLp_electronDensity_three centeredMinimizer).ofReal
  let B : ℝ := (8 * Real.pi / 3) ^ (2 / 3 : ℝ) * ‖h₃.toLp ρ‖ + ‖h₁.toLp ρ‖
  refine ⟨‖(1 / (2 * Real.pi) : ℂ)‖ * B, by dsimp only [B]; positivity, ?_⟩
  intro x
  unfold eulerPotential
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  simpa only [mul_one, inv_one, one_mul] using norm_coulombPotential_le h₁ h₃ 1 (by norm_num) x

end StrongCoupling.Pekar

end

section

open MeasureTheory
open scoped InnerProductSpace
namespace StrongCoupling.Pekar

def centeredField : L²₃ :=
  optimalField centeredMinimizer

theorem centeredField_jointEnergy :
    jointEnergy centeredMinimizer centeredField = massEnergy 1 := by
  rw [jointEnergy_eq_add_sq]
  simp only [centeredField, sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero]
  exact centeredMinimizer_energy

end StrongCoupling.Pekar

end
