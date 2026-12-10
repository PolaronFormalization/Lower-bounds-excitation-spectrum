module

public import StrongCoupling.Classical.Functional.Coercivity

/-!
# Continuity of the Pekar field map

On a bounded subset of H¹ the optimal field is Lipschitz in the L² distance
of the electron functions. The proof compares the density difference with
the product of the sum and difference of the electron functions. Symmetry
of the Coulomb kernel puts the H¹ bound on the sum and the L² bound on
the difference. This also gives continuity of the electron energy.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter
open scoped InnerProductSpace Topology NNReal
open StrongCoupling.Analysis.Sobolev StrongCoupling.Analysis.Riesz

namespace StrongCoupling.Pekar

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ volume

/-- The coefficient `C_S^(3/2)` in the L² estimate for the field difference. -/
def densityMapConstant : ℝ := (4 / Real.sqrt 3) * Real.sqrt (4 / Real.sqrt 3)

lemma densityMapConstant_pos : 0 < densityMapConstant := by
  unfold densityMapConstant
  positivity

lemma densityMapConstant_eq_rpow :
    densityMapConstant = (4 / Real.sqrt 3) ^ (3 / 2 : ℝ) := by
  have hp : 0 < (4 / Real.sqrt 3 : ℝ) := by positivity
  unfold densityMapConstant
  calc
    _ = (4 / Real.sqrt 3) ^ (1 : ℝ) * (4 / Real.sqrt 3) ^ (1 / 2 : ℝ) := by
      rw [Real.rpow_one, Real.sqrt_eq_rpow (4 / Real.sqrt 3)]
    _ = (4 / Real.sqrt 3) ^ ((1 : ℝ) + 1 / 2) := (Real.rpow_add hp _ _).symm
    _ = _ := by norm_num

lemma densityMapConstant_sq : densityMapConstant ^ 2 = coercivityConstant := by
  rw [densityMapConstant, coercivityConstant, mul_pow, Real.sq_sqrt (by positivity)]
  ring

private theorem coulombPotential_le_of_small (u : WeakSpace 1) (hu : ‖u‖ ≤ 1 / 2) (x : ℝ³) :
    (∫ y, ‖x - y‖⁻¹ * electronDensity u y) ≤ 2 * (4 * Real.pi) := by
  have hb : ‖u‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hu 2
  rw [firstOrder_norm_sq] at hb
  have hg : gradientNorm u ≤ 1 / 2 := by
    nlinarith [sq_nonneg ‖u.val (MultiIndex.zero 1)‖]
  have hs : ‖toLpSix u‖ ≤ 2 / Real.sqrt 3 := by
    exact (toLpSix_norm_le u).trans
      ((mul_le_mul_of_nonneg_left hg (by positivity : (0 : ℝ) ≤ 4 / Real.sqrt 3)).trans_eq
        (by ring))
  have h6 : ‖toLpSix u‖ ^ 6 ≤ 3 := by
    apply (pow_le_pow_left₀ (norm_nonneg _) hs 6).trans
    rw [div_pow, show (6 : ℕ) = 2 * 3 by norm_num, pow_mul (Real.sqrt 3),
      Real.sq_sqrt (by norm_num)]
    norm_num
  have h := (coulombPotential_bound (measurable_electronDensity u) (electronDensity_nonneg u)
    (memLp_electronDensity_one u) (memLp_electronDensity_three u) x).2
  rw [integral_electronDensity, integral_electronDensity_cube] at h
  linarith [Real.two_le_pi, sq_nonneg (gradientNorm u)]

/-- The Coulomb potential of an H¹ electron is uniformly bounded in space. -/
theorem coulombPotential_electronDensity_le (u : WeakSpace 1) (x : ℝ³) :
    (∫ y, ‖x - y‖⁻¹ * electronDensity u y) ≤
      4 * Real.pi * coercivityConstant * ‖u‖ ^ 2 := by
  by_cases hu : u = 0
  · subst u
    have hz : electronDensity 0 =ᵐ[volume] (fun _ => 0) := by
      simpa using electronDensity_real_smul_ae 0 0
    rw [integral_eq_zero_of_ae]
    · simp
    · filter_upwards [hz] with y hy
      simp [hy]
  have hr : 0 < 2 * ‖u‖ := by positivity
  let c := (2 * ‖u‖)⁻¹
  have hc : ‖c • u‖ ≤ 1 / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_eq_div]
    exact (div_le_iff₀ hr).mpr (by linarith)
  have he : (∫ y, ‖x - y‖⁻¹ * electronDensity (c • u) y) =
      c ^ 2 * ∫ y, ‖x - y‖⁻¹ * electronDensity u y := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [electronDensity_real_smul_ae c u] with y hy
    rw [hy]
    ring
  have h := coulombPotential_le_of_small _ hc x
  unfold c at he
  rw [he, inv_pow, inv_mul_le_iff₀ (pow_pos hr _)] at h
  have hs : 2 ≤ 4 / Real.sqrt 3 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have hC : 8 ≤ coercivityConstant :=
    le_trans (by norm_num : (8 : ℝ) ≤ 2 ^ 3) (pow_le_pow_left₀ (by norm_num) hs 3)
  calc
    _ ≤ _ := h
    _ = 4 * Real.pi * 8 * ‖u‖ ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC (by positivity))
      (sq_nonneg _)

private def differenceDensity (u v : WeakSpace 1) (x : ℝ³) : ℝ :=
  ‖electronDensity u x - electronDensity v x‖

private lemma measurable_differenceDensity (u v : WeakSpace 1) :
    Measurable (differenceDensity u v) :=
  ((measurable_electronDensity u).sub (measurable_electronDensity v)).norm

private lemma memLp_differenceDensity_one (u v : WeakSpace 1) :
    MemLp (differenceDensity u v) 1 volume :=
  ((memLp_electronDensity_one u).sub (memLp_electronDensity_one v)).norm

private lemma memLp_differenceDensity_three (u v : WeakSpace 1) :
    MemLp (differenceDensity u v) 3 volume :=
  ((memLp_electronDensity_three u).sub (memLp_electronDensity_three v)).norm

private lemma differenceDensity_le (u v : WeakSpace 1) :
    ∀ᵐ x ∂volume, differenceDensity u v x ≤
      ‖(u + v).val (MultiIndex.zero 1) x‖ * ‖(u - v).val (MultiIndex.zero 1) x‖ := by
  let U := u.val (MultiIndex.zero 1)
  let V := v.val (MultiIndex.zero 1)
  filter_upwards [Lp.coeFn_add U V, Lp.coeFn_sub U V] with x ha hs
  change ‖‖U x‖ ^ 2 - ‖V x‖ ^ 2‖ ≤ ‖(U + V) x‖ * ‖(U - V) x‖
  have he : ‖U x‖ ^ 2 - ‖V x‖ ^ 2 = ⟪U x + V x, U x - V x⟫_ℝ := by
    rw [inner_sub_right, inner_add_left, inner_add_left, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, real_inner_comm (V x)]
    ring
  rw [ha, hs, Pi.add_apply, Pi.sub_apply, he]
  exact norm_inner_le_norm _ _

private theorem norm_optimalField_sub_sq_le_pairing (u v : WeakSpace 1) :
    ‖optimalField u - optimalField v‖ ^ 2 ≤
      1 / (4 * Real.pi) * coulombPairing (differenceDensity u v) (differenceDensity u v) := by
  have h := potential_energy (measurable_differenceDensity u v) (fun _ => norm_nonneg _)
    (memLp_differenceDensity_one u v) (memLp_differenceDensity_three u v)
  have hi (w : WeakSpace 1) :
      ∀ᵐ x ∂volume, Integrable (fun y => rieszKernel (x - y) * electronDensity w y) volume :=
    integrable_densityField_ae _ (memLp_six w)
  rw [MathPhys.L2.norm_sq (𝕜 := ℂ), coulombPairing, ← h.2]
  apply integral_mono_ae ((Lp.memLp _).integrable_norm_pow (p := 2) (by norm_num))
    (h.1.integrable_norm_pow (p := 2) (by norm_num))
  filter_upwards [Lp.coeFn_sub (optimalField u) (optimalField v), optimalField_ae u,
    optimalField_ae v, hi u, hi v] with x hs hu hv hiu hiv
  rw [hs, Pi.sub_apply, hu, hv, ← Complex.ofReal_sub, Complex.norm_real, ← integral_sub hiu hiv]
  apply pow_le_pow_left₀ (norm_nonneg _)
  apply (norm_integral_le_integral_norm _).trans
  apply le_trans _ (le_abs_self _)
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards with y
  rw [← mul_sub, norm_mul, Real.norm_of_nonneg (rieszKernel_nonneg _)]
  rfl

private def interaction (ρ σ : ℝ³ → ℝ) (q : ℝ³ × ℝ³) : ℝ :=
  ρ q.1 * (‖q.1 - q.2‖⁻¹ * σ q.2)

private theorem interaction_integral {ρ σ : ℝ³ → ℝ}
    (hi : Integrable (interaction ρ σ) (volume.prod volume)) :
    (∫ q, interaction ρ σ q ∂volume.prod volume) = coulombPairing ρ σ := by
  rw [integral_prod _ hi]
  simp only [interaction, integral_const_mul, coulombPairing]

private theorem integrable_interaction (z w : WeakSpace 1) :
    Integrable (interaction (electronDensity z) (electronDensity w)) (volume.prod volume) := by
  let ρ := electronDensity z + electronDensity w
  have hz := measurable_electronDensity z
  have hw := measurable_electronDensity w
  have hzn := electronDensity_nonneg z
  have hwn := electronDensity_nonneg w
  have hn (x : ℝ³) : 0 ≤ ρ x := add_nonneg (hzn x) (hwn x)
  have hi : Integrable (interaction ρ ρ) (volume.prod volume) :=
    integrable_coulombEnergy (hz.add hw) hn
      ((memLp_electronDensity_one z).add (memLp_electronDensity_one w))
      ((memLp_electronDensity_three z).add (memLp_electronDensity_three w))
  have hm : Measurable (interaction (electronDensity z) (electronDensity w)) :=
    (hz.comp measurable_fst).mul
      ((measurable_fst.sub measurable_snd).norm.fun_inv.mul (hw.comp measurable_snd))
  apply hi.mono' hm.aestronglyMeasurable
  filter_upwards with q
  unfold interaction
  rw [Real.norm_of_nonneg (mul_nonneg (hzn _) (mul_nonneg (by positivity) (hwn _)))]
  exact mul_le_mul (le_add_of_nonneg_right (hwn _))
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hzn _)) (by positivity))
    (mul_nonneg (by positivity) (hwn _)) (hn _)

/-- Exchange the two integration variables in one term of the arithmetic–geometric
mean bound. This places the squared difference in the outer integral. -/
private theorem differencePairing_le (u v : WeakSpace 1) :
    coulombPairing (differenceDensity u v) (differenceDensity u v) ≤
      coulombPairing (electronDensity (u - v)) (electronDensity (u + v)) := by
  let f := interaction (differenceDensity u v) (differenceDensity u v)
  let g := interaction (electronDensity (u - v)) (electronDensity (u + v))
  have hf : Integrable f (volume.prod volume) :=
    integrable_coulombEnergy (measurable_differenceDensity u v) (fun _ => norm_nonneg _)
      (memLp_differenceDensity_one u v) (memLp_differenceDensity_three u v)
  have hg : Integrable g (volume.prod volume) := integrable_interaction _ _
  have hpoint : (fun q => 2 * f q) ≤ᵐ[volume.prod volume] g + g ∘ Prod.swap := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (differenceDensity_le u v),
      Measure.quasiMeasurePreserving_snd.ae (differenceDensity_le u v)] with q hx hy
    let a := fun x => ‖(u + v).val (MultiIndex.zero 1) x‖
    let b := fun x => ‖(u - v).val (MultiIndex.zero 1) x‖
    have h : differenceDensity u v q.1 * differenceDensity u v q.2 ≤
        (a q.1 * b q.1) * (a q.2 * b q.2) :=
      mul_le_mul hx hy (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    have ht : 2 * (differenceDensity u v q.1 * differenceDensity u v q.2) ≤
        b q.1 ^ 2 * a q.2 ^ 2 + b q.2 ^ 2 * a q.1 ^ 2 := by
      nlinarith [sq_nonneg (b q.1 * a q.2 - b q.2 * a q.1)]
    change 2 * (differenceDensity u v q.1 * (‖q.1 - q.2‖⁻¹ * differenceDensity u v q.2)) ≤
      b q.1 ^ 2 * (‖q.1 - q.2‖⁻¹ * a q.2 ^ 2) +
      b q.2 ^ 2 * (‖q.2 - q.1‖⁻¹ * a q.1 ^ 2)
    rw [norm_sub_rev q.2 q.1]
    convert mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ ‖q.1 - q.2‖⁻¹) using 1 <;> ring
  have he := integral_mono_ae (hf.const_mul 2) (hg.add hg.swap) hpoint
  rw [integral_const_mul, integral_add' hg hg.swap] at he
  have hs : (∫ q, (g ∘ Prod.swap) q ∂volume.prod volume) = ∫ q, g q ∂volume.prod volume :=
    integral_prod_swap g
  rw [hs] at he
  rw [← interaction_integral hf, ← interaction_integral hg]
  change (∫ q, f q ∂volume.prod volume) ≤ ∫ q, g q ∂volume.prod volume
  linarith

private theorem interaction_le (z w : WeakSpace 1) :
    coulombPairing (electronDensity z) (electronDensity w) ≤
      ‖z.val (MultiIndex.zero 1)‖ ^ 2 * (4 * Real.pi * coercivityConstant * ‖w‖ ^ 2) := by
  have hi : Integrable (fun x => electronDensity z x *
      ∫ y, ‖x - y‖⁻¹ * electronDensity w y) volume := by
    simpa only [interaction, integral_const_mul] using (integrable_interaction z w).integral_prod_left
  rw [← integral_electronDensity, ← integral_mul_const]
  exact integral_mono hi ((memLp_one_iff_integrable.mp (memLp_electronDensity_one z)).mul_const _)
    fun x => mul_le_mul_of_nonneg_left (coulombPotential_electronDensity_le w x)
      (electronDensity_nonneg z x)

/-- The L² distance between electron functions controls their optimal fields
on H¹-bounded sets. -/
theorem norm_optimalField_sub_le_l2 (u v : WeakSpace 1) :
    ‖optimalField u - optimalField v‖ ≤
      densityMapConstant * (‖u‖ + ‖v‖) *
        ‖u.val (MultiIndex.zero 1) - v.val (MultiIndex.zero 1)‖ := by
  have hC := densityMapConstant_pos
  change ‖optimalField u - optimalField v‖ ≤
    densityMapConstant * (‖u‖ + ‖v‖) * ‖(u - v).val (MultiIndex.zero 1)‖
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (norm_add_le u v) hC.le) (norm_nonneg _))
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  apply (norm_optimalField_sub_sq_le_pairing u v).trans
  apply le_trans (mul_le_mul_of_nonneg_left
    ((differencePairing_le u v).trans (interaction_le _ _)) (by positivity))
  rw [mul_pow, mul_pow, densityMapConstant_sq]
  apply le_of_eq
  field_simp

theorem norm_optimalField_sub_le_l2_of_norm_le {B : ℝ} (u v : WeakSpace 1)
    (hu : ‖u‖ ≤ B) (hv : ‖v‖ ≤ B) :
    ‖optimalField u - optimalField v‖ ≤
      (2 * densityMapConstant * B) *
        ‖u.val (MultiIndex.zero 1) - v.val (MultiIndex.zero 1)‖ := by
  apply (norm_optimalField_sub_le_l2 u v).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have hm := mul_le_mul_of_nonneg_left (add_le_add hu hv) densityMapConstant_pos.le
  nlinarith

private lemma density_zeroth_difference_norm_le (u v : WeakSpace 1) :
    ‖u.val (MultiIndex.zero 1) - v.val (MultiIndex.zero 1)‖ ≤ ‖u - v‖ := by
  change ‖(u - v).val (MultiIndex.zero 1)‖ ≤ ‖u - v‖
  have he := firstOrder_norm_sq (u - v)
  nlinarith [norm_nonneg (u - v), norm_nonneg ((u - v).val (MultiIndex.zero 1)),
    sq_nonneg (gradientNorm (u - v))]

theorem norm_optimalField_sub_le (u v : WeakSpace 1) :
    ‖optimalField u - optimalField v‖ ≤
      densityMapConstant * (‖u‖ + ‖v‖) * ‖u - v‖ :=
  (norm_optimalField_sub_le_l2 u v).trans (mul_le_mul_of_nonneg_left
    (density_zeroth_difference_norm_le u v)
    (mul_nonneg densityMapConstant_pos.le (add_nonneg (norm_nonneg _) (norm_nonneg _))))

theorem norm_optimalField_sub_le_of_norm_le {B : ℝ} (u v : WeakSpace 1)
    (hu : ‖u‖ ≤ B) (hv : ‖v‖ ≤ B) :
    ‖optimalField u - optimalField v‖ ≤ (2 * densityMapConstant * B) * ‖u - v‖ := by
  have hB : 0 ≤ B := (norm_nonneg u).trans hu
  exact (norm_optimalField_sub_le_l2_of_norm_le u v hu hv).trans
    (mul_le_mul_of_nonneg_left (density_zeroth_difference_norm_le u v)
      (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) densityMapConstant_pos.le) hB))

theorem optimalField_lipschitzOn_closedBall {B : ℝ} (hB : 0 ≤ B) :
    LipschitzOnWith ⟨2 * densityMapConstant * B,
      mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) densityMapConstant_pos.le) hB⟩ optimalField
      (Metric.closedBall (0 : WeakSpace 1) B) := by
  apply lipschitzOnWith_iff_dist_le_mul.mpr
  intro u hu v hv
  have hu' : ‖u‖ ≤ B := by simpa only [Metric.mem_closedBall, dist_zero_right] using hu
  have hv' : ‖v‖ ≤ B := by simpa only [Metric.mem_closedBall, dist_zero_right] using hv
  rw [dist_eq_norm, dist_eq_norm]
  change ‖optimalField u - optimalField v‖ ≤
    (2 * densityMapConstant * B) * ‖u - v‖
  exact norm_optimalField_sub_le_of_norm_le u v hu' hv'

theorem continuous_optimalField : Continuous optimalField := by
  apply continuous_iff_seqContinuous.mpr
  intro v u hv
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hc : Tendsto (fun n => densityMapConstant * (‖v n‖ + ‖u‖)) atTop
      (𝓝 (densityMapConstant * (‖u‖ + ‖u‖))) :=
    tendsto_const_nhds.mul (((continuous_norm.tendsto u).comp hv).add tendsto_const_nhds)
  have he := hc.mul (tendsto_iff_norm_sub_tendsto_zero.mp hv)
  apply squeeze_zero (fun n => norm_nonneg _)
    (fun n => norm_optimalField_sub_le (v n) u)
  simpa only [mul_zero] using he

theorem continuous_electronEnergy : Continuous electronEnergy :=
  (continuous_gradientNorm.pow 2).sub (continuous_optimalField.norm.pow 2)

lemma optimalField_zero : optimalField (0 : WeakSpace 1) = 0 := by
  have h := optimalField_real_smul 0 (0 : WeakSpace 1)
  simpa only [zero_smul, zero_pow (by decide : (2 : ℕ) ≠ 0), Complex.ofReal_zero] using h

/-- Every optimal field is real almost everywhere. -/
lemma optimalField_im_ae (u : WeakSpace 1) : ∀ᵐ x ∂volume, (optimalField u x).im = 0 := by
  filter_upwards [optimalField_ae u] with x hx
  rw [hx, Complex.ofReal_im]

theorem norm_optimalField_le_quadratic (u : WeakSpace 1) :
    ‖optimalField u‖ ≤ densityMapConstant * ‖u‖ ^ 2 := by
  have hz : ‖u.val (MultiIndex.zero 1)‖ ≤ ‖u‖ := by
    have he := firstOrder_norm_sq u
    nlinarith [norm_nonneg u, norm_nonneg (u.val (MultiIndex.zero 1)),
      sq_nonneg (gradientNorm u)]
  have h := norm_optimalField_sub_le_l2 u (0 : WeakSpace 1)
  have hzero : (0 : WeakSpace 1).val (MultiIndex.zero 1) = (0 : L²₃) :=
    (coordinate 1 (MultiIndex.zero 1)).map_zero
  rw [norm_zero, hzero, optimalField_zero, sub_zero, sub_zero, add_zero] at h
  calc
    _ ≤ densityMapConstant * ‖u‖ * ‖u.val (MultiIndex.zero 1)‖ := h
    _ ≤ densityMapConstant * ‖u‖ * ‖u‖ := mul_le_mul_of_nonneg_left hz
      (mul_nonneg densityMapConstant_pos.le (norm_nonneg u))
    _ = _ := by ring

end StrongCoupling.Pekar
