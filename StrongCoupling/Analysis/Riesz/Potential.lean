module

public import MathPhys.Analysis.Measure.Multiplier
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Topology.UniformSpace.UniformApproximation
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import StrongCoupling.Analysis.Riesz.Approximation
public import StrongCoupling.Analysis.Riesz.Coulomb
public import StrongCoupling.Analysis.Riesz.Fourier
public import StrongCoupling.Analysis.Riesz.NearField
public import StrongCoupling.Analysis.Sobolev

/-!
# Continuity and decay of Coulomb potentials
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2
open StrongCoupling.Analysis.Sobolev

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open MeasureTheory Filter Set
open scoped Topology
namespace StrongCoupling.Analysis.Riesz

lemma norm_coulombPotential_le_of_support_bound (φ : Test)
    (R : ℝ) (hR : ∀ y ∈ tsupport φ.val, ‖y‖ ≤ R)
    (x : ℝ³) (hx : R < ‖x‖) :
    ‖coulombPotential φ.val x‖ ≤ (‖x‖ - R)⁻¹ * (∫ y, ‖φ.val y‖) := by
  have hp : 0 < ‖x‖ - R := sub_pos.mpr hx
  have hb (y : ℝ³) :
      ‖(‖x - y‖ : ℂ)⁻¹ * φ.val y‖ ≤ (‖x‖ - R)⁻¹ * ‖φ.val y‖ := by
    by_cases hz : φ.val y = 0
    · simp only [hz, mul_zero, norm_zero]
      exact le_refl 0
    have hy : ‖y‖ ≤ R := hR y (subset_tsupport φ.val hz)
    have hd : ‖x‖ - R ≤ ‖x - y‖ := by linarith [norm_sub_norm_le x y]
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hp hd) (norm_nonneg _)
  calc
    ‖coulombPotential φ.val x‖ ≤ ∫ y, ‖(‖x - y‖ : ℂ)⁻¹ * φ.val y‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ y, (‖x‖ - R)⁻¹ * ‖φ.val y‖ :=
      integral_mono_of_nonneg (Eventually.of_forall (fun _ => norm_nonneg _))
        (φ.val.integrable.norm.const_mul _) (Eventually.of_forall hb)
    _ = _ := integral_const_mul _ _

/-- The potential of a compact smooth density vanishes at infinity. -/
theorem coulombPotential_compactTest_tendsto_zero (φ : Test) :
    Tendsto (coulombPotential φ.val) (cocompact ℝ³) (𝓝 0) := by
  obtain ⟨R, _, hR⟩ := φ.property.isBounded.exists_pos_norm_le
  have hn : Tendsto (fun x : ℝ³ => ‖x‖)
      (cocompact ℝ³) atTop := tendsto_norm_cocompact_atTop
  have hd : Tendsto (fun x : ℝ³ => ‖x‖ - R)
      (cocompact ℝ³) atTop := by
    simpa only [sub_eq_add_neg] using tendsto_atTop_add_const_right _ (-R) hn
  have hi : Tendsto (fun x : ℝ³ =>
      (‖x‖ - R)⁻¹ * (∫ y, ‖φ.val y‖)) (cocompact ℝ³) (𝓝 0) := by
    simpa only [Function.comp_def, zero_mul] using
      (tendsto_inv_atTop_zero.comp hd).mul_const (∫ y, ‖φ.val y‖)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ hi
  exact (hn.eventually (eventually_gt_atTop R)).mono
    (fun x hx => norm_coulombPotential_le_of_support_bound φ R hR x hx)

end StrongCoupling.Analysis.Riesz

end

section

open MeasureTheory Filter
open scoped Topology ENNReal NNReal Convolution
namespace StrongCoupling.Analysis.Riesz

lemma locallyIntegrable_complexCoulombKernel :
    LocallyIntegrable (fun z : ℝ³ => (‖z‖ : ℂ)⁻¹) volume := by
  have h15 : (1 : ℝ≥0∞) ≤ 3 / 2 := by
    have he : ((3 / 2 : ℝ≥0) : ℝ≥0∞) = (3 / 2 : ℝ≥0∞) := by
      rw [ENNReal.coe_div (by norm_num : (2 : ℝ≥0) ≠ 0)]
      norm_num
    rw [← he]
    exact_mod_cast (show (1 : ℝ≥0) ≤ 3 / 2 by
      exact_mod_cast (show (1 : ℝ) ≤ 3 / 2 by norm_num))
  have hn : LocallyIntegrable (fun z : ℝ³ =>
      (localCoulombKernel 1 z : ℂ)) volume :=
    (memLp_localCoulombKernel 1 (by norm_num)).ofReal.locallyIntegrable h15
  have hf : MemLp (farCoulombKernel 1) ∞ (volume : Measure ℝ³) := by
    apply memLp_top_of_bound (measurable_farCoulombKernel 1).aestronglyMeasurable 1
    exact Eventually.of_forall (fun z => by
      rw [Real.norm_of_nonneg (farCoulombKernel_nonneg 1 z)]
      simpa only [inv_one] using farCoulombKernel_le (by norm_num : (0 : ℝ) < 1) z)
  have hfar : LocallyIntegrable (fun z : ℝ³ =>
      (farCoulombKernel 1 z : ℂ)) volume := hf.ofReal.locallyIntegrable (by simp)
  apply (hn.add hfar).congr
  exact Eventually.of_forall (fun z => by
    change (localCoulombKernel 1 z : ℂ) + (farCoulombKernel 1 z : ℂ) = (‖z‖ : ℂ)⁻¹
    rw [← Complex.ofReal_add, local_add_farCoulombKernel, Complex.ofReal_inv])

/-- For a compact smooth density, convolution with the locally integrable kernel is continuous. -/
theorem continuous_coulombPotential_compactTest (φ : Test) :
    Continuous (coulombPotential φ.val) := by
  let K : ℝ³ → ℂ := fun z => (‖z‖ : ℂ)⁻¹
  have he : coulombPotential φ.val =
      (φ.val ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] K) := by
    funext x
    change (∫ y, (‖x - y‖ : ℂ)⁻¹ * φ.val y) = ∫ y, φ.val y * K (x - y)
    apply integral_congr_ae
    exact Eventually.of_forall (fun y => mul_comm _ _)
  rw [he]
  exact φ.property.continuous_convolution_left (ContinuousLinearMap.mul ℝ ℂ)
    φ.val.continuous locallyIntegrable_complexCoulombKernel

end StrongCoupling.Analysis.Riesz

end

section

open MeasureTheory Filter
open scoped Topology ENNReal
namespace StrongCoupling.Analysis.Riesz
local instance potentialThree : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩

lemma coulombPotential_sub {ρ σ : ℝ³ → ℂ}
    (hρ₁ : MemLp ρ 1 volume) (hρ₃ : MemLp ρ 3 volume)
    (hσ₁ : MemLp σ 1 volume) (hσ₃ : MemLp σ 3 volume)
    (x : ℝ³) :
    coulombPotential (ρ - σ) x = coulombPotential ρ x - coulombPotential σ x := by
  unfold coulombPotential
  simp_rw [Pi.sub_apply, mul_sub]
  exact integral_sub (integrable_coulombPotential hρ₁ hρ₃ x)
    (integrable_coulombPotential hσ₁ hσ₃ x)

/-- The same representative is compared in both Lp classes. -/
lemma norm_coulombPotential_sub_le {ρ σ : ℝ³ → ℂ}
    (hρ₁ : MemLp ρ 1 volume) (hρ₃ : MemLp ρ 3 volume)
    (hσ₁ : MemLp σ 1 volume) (hσ₃ : MemLp σ 3 volume)
    (x : ℝ³) :
    ‖coulombPotential ρ x - coulombPotential σ x‖ ≤
      (8 * Real.pi / 3) ^ (2 / 3 : ℝ) * ‖hρ₃.toLp ρ - hσ₃.toLp σ‖ +
        ‖hρ₁.toLp ρ - hσ₁.toLp σ‖ := by
  rw [← coulombPotential_sub hρ₁ hρ₃ hσ₁ hσ₃ x]
  have hb := norm_coulombPotential_le (hρ₁.sub hσ₁) (hρ₃.sub hσ₃) 1 (by norm_num) x
  change ‖coulombPotential (ρ - σ) x‖ ≤
    ((8 * Real.pi / 3) ^ (2 / 3 : ℝ) * 1) * ‖(hρ₃.sub hσ₃).toLp (ρ - σ)‖ +
      (1 : ℝ)⁻¹ * ‖(hρ₁.sub hσ₁).toLp (ρ - σ)‖ at hb
  rw [MemLp.toLp_sub, MemLp.toLp_sub] at hb
  simpa only [mul_one, inv_one, one_mul] using hb

/-- The fixed cutoff/mollifier compact sequence gives uniform convergence of the potentials. -/
theorem exists_uniform_compactCoulomb_approximation {ρ : ℝ³ → ℂ}
    (h₁ : MemLp ρ 1 volume) (h₃ : MemLp ρ 3 volume) :
    ∃ φ : ℕ → Test,
      TendstoUniformly (fun n => coulombPotential (φ n).val) (coulombPotential ρ) atTop := by
  let p : Bool → ℝ≥0∞ := fun b => if b then 3 else 1
  let (b : Bool) : Fact (1 ≤ p b) := by cases b <;> dsimp [p] <;> infer_instance
  have hp : ∀ b, p b ≠ ⊤ := by intro b; cases b <;> norm_num [p]
  have hu : ∀ b, MemLp ρ (p b) volume := by
    intro b
    cases b
    · exact h₁
    · exact h₃
  obtain ⟨φ, hφ⟩ := exists_simultaneous_compactSchwartzTest_approximation p hp ρ hu
  have hn₁ : Tendsto (fun n => ‖((φ n).val.memLp 1 volume).toLp (φ n).val - h₁.toLp ρ‖)
      atTop (𝓝 0) := by
    have hh := (tendsto_iff_dist_tendsto_zero).mp (hφ false)
    change Tendsto (fun n => dist
      (((φ n).val.memLp 1 volume).toLp (φ n).val) (h₁.toLp ρ)) atTop (𝓝 0) at hh
    simpa only [dist_eq_norm] using hh
  have hn₃ : Tendsto (fun n => ‖((φ n).val.memLp 3 volume).toLp (φ n).val - h₃.toLp ρ‖)
      atTop (𝓝 0) := by
    have hh := (tendsto_iff_dist_tendsto_zero).mp (hφ true)
    change Tendsto (fun n => dist
      (((φ n).val.memLp 3 volume).toLp (φ n).val) (h₃.toLp ρ)) atTop (𝓝 0) at hh
    simpa only [dist_eq_norm] using hh
  have hb : Tendsto (fun n => (8 * Real.pi / 3) ^ (2 / 3 : ℝ) *
      ‖((φ n).val.memLp 3 volume).toLp (φ n).val - h₃.toLp ρ‖ +
        ‖((φ n).val.memLp 1 volume).toLp (φ n).val - h₁.toLp ρ‖) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_add] using
      (hn₃.const_mul ((8 * Real.pi / 3) ^ (2 / 3 : ℝ))).add hn₁
  refine ⟨φ, Metric.tendstoUniformly_iff.mpr ?_⟩
  intro ε hε
  filter_upwards [hb.eventually (Iio_mem_nhds hε)] with n hn
  intro x
  rw [dist_comm, dist_eq_norm]
  exact lt_of_le_of_lt (norm_coulombPotential_sub_le
    ((φ n).val.memLp 1 volume) ((φ n).val.memLp 3 volume) h₁ h₃ x) hn

end StrongCoupling.Analysis.Riesz

end

section

open MeasureTheory Filter
open scoped Topology ENNReal
namespace StrongCoupling.Analysis.Riesz
local instance potentialThree2 : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- The source C0 conclusion for the same L1/L3 density representative. -/
theorem coulombPotential_continuous_vanishes {ρ : ℝ³ → ℂ}
    (h₁ : MemLp ρ 1 volume) (h₃ : MemLp ρ 3 volume) :
    Continuous (coulombPotential ρ) ∧
      Tendsto (coulombPotential ρ) (cocompact ℝ³) (𝓝 0) := by
  obtain ⟨φ, hφ⟩ := exists_uniform_compactCoulomb_approximation h₁ h₃
  refine ⟨hφ.continuous (Eventually.of_forall (fun n =>
    continuous_coulombPotential_compactTest (φ n))).frequently, ?_⟩
  exact hφ.tendsto_of_eventually_tendsto
    (Eventually.of_forall (fun n => coulombPotential_compactTest_tendsto_zero (φ n)))
    tendsto_const_nhds

/-- The essentially bounded class is constructed from the pointwise estimate. -/
theorem coulombPotential_memLp_top {ρ : ℝ³ → ℂ}
    (h₁ : MemLp ρ 1 volume) (h₃ : MemLp ρ 3 volume) :
    MemLp (coulombPotential ρ) ∞ volume := by
  apply memLp_top_of_bound (coulombPotential_continuous_vanishes h₁ h₃).1.aestronglyMeasurable
    ((8 * Real.pi / 3) ^ (2 / 3 : ℝ) * ‖h₃.toLp ρ‖ + ‖h₁.toLp ρ‖)
  exact Eventually.of_forall (fun x => by
    simpa only [mul_one, inv_one, one_mul] using
      norm_coulombPotential_le h₁ h₃ 1 (by norm_num) x)

/-- An L∞ bound for the Coulomb potential in terms of the L¹ and L³ norms of its source. -/
theorem norm_coulombPotential_top_le {ρ : ℝ³ → ℂ}
    (h₁ : MemLp ρ 1 volume) (h₃ : MemLp ρ 3 volume) (R : ℝ) (hR : 0 < R) :
    ‖(coulombPotential_memLp_top h₁ h₃).toLp (coulombPotential ρ)‖ ≤
      ((8 * Real.pi / 3) ^ (2 / 3 : ℝ) * R) * ‖h₃.toLp ρ‖ + R⁻¹ * ‖h₁.toLp ρ‖ := by
  rw [Lp.norm_toLp, eLpNorm_exponent_top (coulombPotential_memLp_top h₁ h₃).aestronglyMeasurable]
  have hb := eLpNormEssSup_le_of_ae_bound (μ := (volume : Measure ℝ³))
    (Eventually.of_forall (norm_coulombPotential_le h₁ h₃ R hR))
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
  simpa only [ENNReal.toReal_ofReal (show 0 ≤
    ((8 * Real.pi / 3) ^ (2 / 3 : ℝ) * R) * ‖h₃.toLp ρ‖ + R⁻¹ * ‖h₁.toLp ρ‖ by positivity)] using hr

end StrongCoupling.Analysis.Riesz

end
