module

public import StrongCoupling.Classical.Electron.Kernel
public import StrongCoupling.Classical.Electron.Splitting

/-!
# The electron spectral gap
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2 StrongCoupling.Analysis.Sobolev StrongCoupling.Analysis.Riesz StrongCoupling.Analysis.Compactness

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open MeasureTheory Filter Metric
open scoped Topology InnerProductSpace
namespace StrongCoupling.Pekar

theorem exists_electronPotential_pairing_bound (u : WeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy u = massEnergy 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : L²₃,
      |⟪potentialMul u f, f⟫_ℝ| ≤ C * ‖f‖ ^ 2 := by
  obtain ⟨B, _, hB⟩ := exists_complex_minimizer_potential_derivative_bounds
    u hmass henergy 2 (by norm_num)
  have hb : ∀ᵐ x ∂(volume : Measure ℝ³),
      ‖eulerPotential u x‖ ≤ B (MultiIndex.zero 2) :=
    Eventually.of_forall (hB (MultiIndex.zero 2))
  let hm := (eulerPotential_continuous u).measurable
  let M : L²₃ →L[ℂ] L²₃ :=
    boundedMultiplier (E := ℂ) (μ := (volume : Measure ℝ³))
      (eulerPotential u) hm hb
  have hM (f : L²₃) : potentialMul u f = M f := by
    apply Lp.ext
    have hh := boundedMultiplier_ae (eulerPotential u) hm hb f
    exact (potentialMul_ae u f).trans (by simpa only [smul_eq_mul] using hh)
  refine ⟨‖M‖, ContinuousLinearMap.opNorm_nonneg M, ?_⟩
  intro f
  rw [hM]
  calc
    |⟪M f, f⟫_ℝ| ≤ ‖M f‖ * ‖f‖ := abs_real_inner_le_norm _ _
    _ ≤ (‖M‖ * ‖f‖) * ‖f‖ := mul_le_mul_of_nonneg_right (M.le_opNorm f) (norm_nonneg _)
    _ = ‖M‖ * ‖f‖ ^ 2 := by ring

/-- Bounded form values at fixed mass give an H¹ bound. -/
theorem electronForm_normalized_sublevel_bounded (u : WeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy u = massEnergy 1) (A : ℝ) :
    ∃ B : ℝ, ∀ h : WeakSpace 1,
      ‖h.val (MultiIndex.zero 1)‖ ^ 2 = 1 → electronForm u h ≤ A → ‖h‖ ≤ B := by
  obtain ⟨C, hC, hb⟩ := exists_electronPotential_pairing_bound u hmass henergy
  refine ⟨Real.sqrt (max (A + C + 1) 0), ?_⟩
  intro h hm ha
  have hpot := (le_abs_self ⟪potentialMul u (h.val (MultiIndex.zero 1)),
    h.val (MultiIndex.zero 1)⟫_ℝ).trans (hb _)
  rw [hm, mul_one] at hpot
  rw [electronForm_eq_potential] at ha
  have hn := firstOrder_norm_sq h
  have hT : gradientNorm h ^ 2 ≤ A + C := by
    rw [hm] at ha
    have he := massEnergy_one_neg
    nlinarith
  have hsq : ‖h‖ ^ 2 ≤ max (A + C + 1) 0 := by
    rw [hn, hm]
    exact (by linarith : 1 + gradientNorm h ^ 2 ≤ A + C + 1).trans (le_max_left _ _)
  exact (Real.le_sqrt (norm_nonneg _) (le_max_right _ _)).mpr hsq

end StrongCoupling.Pekar

end

section

open MeasureTheory Filter Metric
open scoped Topology InnerProductSpace ContDiff
namespace StrongCoupling.Pekar

/-- The positive free remainder prevents loss of mass in a hypothetical
normalized orthogonal sequence whose electron form tends to zero. -/
theorem electronForm_no_normalized_zero_sequence (u : WeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy u = massEnergy 1)
    (r : ℝ³ → ℝ) (hr : ContDiff ℝ ∞ r) (hpos : ∀ x, 0 < r x)
    (hu : u.val (MultiIndex.zero 1) =ᵐ[volume] (fun x => (r x : ℂ)))
    (v : ℕ → WeakSpace 1)
    (hv : ∀ n, ‖(v n).val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (ho : ∀ n, ⟪(v n).val (MultiIndex.zero 1), u.val (MultiIndex.zero 1)⟫_ℂ = 0)
    (ha : Tendsto (fun n => electronForm u (v n)) atTop (𝓝 0)) : False := by
  obtain ⟨A, hA⟩ := (Metric.isBounded_range_of_tendsto _ ha).exists_norm_le
  obtain ⟨B, hB⟩ := electronForm_normalized_sublevel_bounded u hmass henergy A
  have hb (n : ℕ) : ‖v n‖ ≤ B := hB (v n) (hv n)
    ((le_abs_self _).trans (hA _ ⟨n, rfl⟩))
  obtain ⟨σ, hσ, g, hg, hw, hliminf, hcoord, hlocal⟩ :=
    WeakSpace.exists_weak_boundedSet_subsequence v hb
  have hl (R : ℝ) (_hR : 0 < R) := hlocal (closedBall (0 : ℝ³) R)
    (isBounded_closedBall)
  have hs := electronForm_weak_local_splitting u (fun n => v (σ n)) g hw hl
  have hav := ha.comp hσ.tendsto_atTop
  have hfree : ∀ n, 0 ≤ gradientNorm (v (σ n) - g) ^ 2 -
      3 * massEnergy 1 * ‖(v (σ n) - g).val (MultiIndex.zero 1)‖ ^ 2 := by
    intro n
    have he : 3 * massEnergy 1 ≤ 0 := by linarith [massEnergy_one_neg]
    exact sub_nonneg.mpr ((mul_nonpos_of_nonpos_of_nonneg he (sq_nonneg _)).trans (sq_nonneg _))
  have hsum : Tendsto (fun n => electronForm u g +
      (gradientNorm (v (σ n) - g) ^ 2 -
        3 * massEnergy 1 * ‖(v (σ n) - g).val (MultiIndex.zero 1)‖ ^ 2))
      atTop (𝓝 0) := by
    convert hav.sub hs using 1
    · funext n
      dsimp only [Function.comp_def]
      ring
    · simp
  have hgle : electronForm u g ≤ 0 :=
    ge_of_tendsto hsum (Eventually.of_forall (fun n => le_add_of_nonneg_right (hfree n)))
  have hgz : electronForm u g = 0 :=
    le_antisymm hgle (electronForm_nonneg u hmass henergy g)
  obtain ⟨c, hc⟩ := electronForm_null u g hmass henergy r hr hpos hu hgz
  have horth : ⟪g.val (MultiIndex.zero 1), u.val (MultiIndex.zero 1)⟫_ℂ = 0 := by
    have hh := hcoord (MultiIndex.zero 1) (u.val (MultiIndex.zero 1))
    have hh0 : Tendsto (fun n => ⟪(v (σ n)).val (MultiIndex.zero 1),
        u.val (MultiIndex.zero 1)⟫_ℂ) atTop (𝓝 0) := by
      simpa only [ho] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 0))
    exact tendsto_nhds_unique hh hh0
  have hunorm : ‖u.val (MultiIndex.zero 1)‖ = 1 := by
    nlinarith [norm_nonneg (u.val (MultiIndex.zero 1))]
  have hc0 : c = 0 := by
    rw [hc] at horth
    change ⟪c • u.val (MultiIndex.zero 1), u.val (MultiIndex.zero 1)⟫_ℂ = 0 at horth
    rw [inner_smul_left, inner_self_eq_norm_sq_to_K, hunorm] at horth
    change star c * (1 : ℂ) ^ 2 = 0 at horth
    rw [one_pow, mul_one] at horth
    exact star_eq_zero.mp horth
  have hg0 : g = 0 := by simpa only [hc0, zero_smul] using hc
  have hfree0 : Tendsto (fun n => gradientNorm (v (σ n)) ^ 2 -
      3 * massEnergy 1 * ‖(v (σ n)).val (MultiIndex.zero 1)‖ ^ 2)
      atTop (𝓝 0) := by
    simpa only [hg0, sub_zero, electronForm_zero, zero_add] using hsum
  have hmu : -3 * massEnergy 1 ≤ 0 := by
    apply ge_of_tendsto hfree0
    apply Eventually.of_forall
    intro n
    rw [hv (σ n), mul_one]
    nlinarith [sq_nonneg (gradientNorm (v (σ n)))]
  linarith [massEnergy_one_neg]

end StrongCoupling.Pekar

end

section

open MeasureTheory Filter
open scoped Topology InnerProductSpace ContDiff
namespace StrongCoupling.Pekar

private theorem exists_normalized_electron_gap (u : WeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy u = massEnergy 1)
    (r : ℝ³ → ℝ) (hr : ContDiff ℝ ∞ r) (hpos : ∀ x, 0 < r x)
    (hu : u.val (MultiIndex.zero 1) =ᵐ[volume] (fun x => (r x : ℂ))) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ h : WeakSpace 1,
      ‖h.val (MultiIndex.zero 1)‖ ^ 2 = 1 →
      ⟪h.val (MultiIndex.zero 1), u.val (MultiIndex.zero 1)⟫_ℂ = 0 →
      γ ≤ electronForm u h := by
  by_contra hn
  push Not at hn
  have hex (n : ℕ) := hn (1 / (n + 1 : ℝ)) (by positivity)
  choose v hv ho ha using hex
  have ht : Tendsto (fun n => electronForm u (v n)) atTop (𝓝 0) :=
    squeeze_zero (fun n => electronForm_nonneg u hmass henergy (v n))
      (fun n => (ha n).le) (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  exact electronForm_no_normalized_zero_sequence u hmass henergy r hr hpos hu v hv ho ht

/-- A strictly positive L² gap, proved from compactness and nullspace simplicity. -/
theorem exists_electronForm_l2_gap (u : WeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy u = massEnergy 1)
    (r : ℝ³ → ℝ) (hr : ContDiff ℝ ∞ r) (hpos : ∀ x, 0 < r x)
    (hu : u.val (MultiIndex.zero 1) =ᵐ[volume] (fun x => (r x : ℂ))) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ h : WeakSpace 1,
      ⟪h.val (MultiIndex.zero 1), u.val (MultiIndex.zero 1)⟫_ℂ = 0 →
      γ * ‖h.val (MultiIndex.zero 1)‖ ^ 2 ≤ electronForm u h := by
  obtain ⟨γ, hγ, hgap⟩ := exists_normalized_electron_gap u hmass henergy r hr hpos hu
  refine ⟨γ, hγ, ?_⟩
  intro h ho
  by_cases hz : ‖h.val (MultiIndex.zero 1)‖ = 0
  · rw [hz, zero_pow (by decide : 2 ≠ 0), mul_zero]
    exact electronForm_nonneg u hmass henergy h
  let c : ℝ := ‖h.val (MultiIndex.zero 1)‖⁻¹
  have hcunit : c ^ 2 * ‖h.val (MultiIndex.zero 1)‖ ^ 2 = 1 := by
    dsimp [c]
    rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hz)]
  have hmc : ‖(c • h).val (MultiIndex.zero 1)‖ ^ 2 = 1 := by
    change ‖c • h.val (MultiIndex.zero 1)‖ ^ 2 = 1
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    exact hcunit
  have hoc : ⟪(c • h).val (MultiIndex.zero 1), u.val (MultiIndex.zero 1)⟫_ℂ = 0 := by
    change ⟪(c : ℂ) • h.val (MultiIndex.zero 1), u.val (MultiIndex.zero 1)⟫_ℂ = 0
    rw [inner_smul_left, ho, mul_zero]
  have hh := hgap (c • h) hmc hoc
  rw [electronForm_real_smul] at hh
  calc
    γ * ‖h.val (MultiIndex.zero 1)‖ ^ 2 ≤
        (c ^ 2 * electronForm u h) * ‖h.val (MultiIndex.zero 1)‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hh (sq_nonneg _)
    _ = (c ^ 2 * ‖h.val (MultiIndex.zero 1)‖ ^ 2) * electronForm u h := by ring
    _ = electronForm u h := by rw [hcunit, one_mul]

/-- On the orthogonal complement, the electron form is equivalent to
the H¹ norm, with finite positive constants. -/
theorem exists_electronForm_h1_equivalence (u : WeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy u = massEnergy 1)
    (r : ℝ³ → ℝ) (hr : ContDiff ℝ ∞ r) (hpos : ∀ x, 0 < r x)
    (hu : u.val (MultiIndex.zero 1) =ᵐ[volume] (fun x => (r x : ℂ))) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ h : WeakSpace 1,
      ⟪h.val (MultiIndex.zero 1), u.val (MultiIndex.zero 1)⟫_ℂ = 0 →
      c * ‖h‖ ^ 2 ≤ electronForm u h ∧ electronForm u h ≤ C * ‖h‖ ^ 2 := by
  obtain ⟨γ, hγ, hgap⟩ := exists_electronForm_l2_gap u hmass henergy r hr hpos hu
  obtain ⟨B, hB, hb⟩ := exists_electronPotential_pairing_bound u hmass henergy
  have he : 0 < -3 * massEnergy 1 := by linarith [massEnergy_one_neg]
  have hd : 0 < γ + B + 1 := by positivity
  refine ⟨γ / (γ + B + 1), 1 - 3 * massEnergy 1 + B,
    div_pos hγ hd, by linarith, ?_⟩
  intro h ho
  have hp := hb (h.val (MultiIndex.zero 1))
  have hpup := (abs_le.mp hp).2
  have hplow := (abs_le.mp hp).1
  have ha := electronForm_eq_potential u h
  have hn := firstOrder_norm_sq h
  have hm : 0 ≤ ‖h.val (MultiIndex.zero 1)‖ ^ 2 := sq_nonneg _
  have hT : 0 ≤ gradientNorm h ^ 2 := sq_nonneg _
  have hfree : 0 ≤ (-3 * massEnergy 1) * ‖h.val (MultiIndex.zero 1)‖ ^ 2 :=
    mul_nonneg he.le hm
  have hgraph : ‖h‖ ^ 2 ≤ electronForm u h +
      (B + 1) * ‖h.val (MultiIndex.zero 1)‖ ^ 2 := by nlinarith
  have h1 := mul_le_mul_of_nonneg_left hgraph hγ.le
  have h2 := mul_le_mul_of_nonneg_left (hgap h ho) (by linarith : 0 ≤ B + 1)
  constructor
  · rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hd).mpr
    nlinarith
  · rw [hn]
    have hcoef : 0 ≤ -3 * massEnergy 1 + B := by linarith
    have ht := mul_nonneg hcoef hT
    have hm' := mul_nonneg (by linarith : 0 ≤ B) hm
    nlinarith

end StrongCoupling.Pekar

end
