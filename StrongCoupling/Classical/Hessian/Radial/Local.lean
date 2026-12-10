module

public import MathPhys.Analysis.Measure.Multiplier
public import StrongCoupling.Analysis.Riesz.Coulomb
public import StrongCoupling.Analysis.Sobolev
public import StrongCoupling.Analysis.Sobolev.Regularity
public import StrongCoupling.Classical.Uniqueness.VolterraKernel

/-!
# The Volterra term on short intervals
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
open scoped Interval
namespace StrongCoupling.Pekar

/-- The linear Volterra term Wv with coefficient 8π. -/
def radialHomogeneousVolterraTerm (Q v : ℝ → ℝ) (r : ℝ) : ℝ :=
  8 * Real.pi * Q r *
    ∫ s in (0 : ℝ)..r, radialVolterraKernel r s * Q s * v s

lemma radialHomogeneousVolterraTerm_zero (Q v : ℝ → ℝ) :
    radialHomogeneousVolterraTerm Q v 0 = 0 := by
  simp [radialHomogeneousVolterraTerm]

private lemma abs_kernel_integral_le (f : ℝ → ℝ)
    {r D : ℝ} (hf : ContinuousOn f (Icc 0 r)) (hr : 0 ≤ r) (_hD : 0 ≤ D)
    (hb : ∀ s ∈ Icc 0 r, |f s| ≤ D) :
    |∫ s in (0 : ℝ)..r, radialVolterraKernel r s * f s| ≤ r ^ 2 / 6 * D := by
  by_cases hz : r = 0
  · subst r
    simp
  have hrp : 0 < r := lt_of_le_of_ne hr (Ne.symm hz)
  have hk : Continuous (radialVolterraKernel r) :=
    continuous_id.mul (continuous_const.sub (continuous_id.div_const r))
  have hi := intervalIntegral.abs_integral_le_integral_abs
    (μ := (volume : Measure ℝ)) (f := fun s => radialVolterraKernel r s * f s) hr
  have hm := intervalIntegral.integral_mono_on hr
    ((hk.continuousOn.mul hf).abs.intervalIntegrable_of_Icc hr)
    ((hk.mul continuous_const).intervalIntegrable (μ := (volume : Measure ℝ)) 0 r)
    (fun s hs => show |radialVolterraKernel r s * f s| ≤
      radialVolterraKernel r s * D from by
      rw [abs_mul, abs_of_nonneg (radialVolterraKernel_nonneg hrp hs)]
      exact mul_le_mul_of_nonneg_left (hb s hs) (radialVolterraKernel_nonneg hrp hs))
  calc
    _ ≤ ∫ s in (0 : ℝ)..r, radialVolterraKernel r s * D := hi.trans hm
    _ = _ := by rw [intervalIntegral.integral_mul_const, integral_radialVolterraKernel hr]

/-- On [0,R], the exact W term is bounded by (4π/3) R² B² times
the supremum bound for v. This is the linear bound used at the origin. -/
theorem abs_radialHomogeneousVolterraTerm_le (Q v : ℝ → ℝ)
    (hQ : Continuous Q) (hv : Continuous v) {R B D : ℝ}
    (hR : 0 ≤ R) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hQb : ∀ s ∈ Icc 0 R, |Q s| ≤ B)
    (hvb : ∀ s ∈ Icc 0 R, |v s| ≤ D)
    {r : ℝ} (hr : r ∈ Icc 0 R) :
    |radialHomogeneousVolterraTerm Q v r| ≤
      ((4 * Real.pi / 3) * R ^ 2 * B ^ 2) * D := by
  have hi := abs_kernel_integral_le (fun s => Q s * v s) (hQ.mul hv).continuousOn hr.1
    (mul_nonneg hB hD) (fun s hs => by
      rw [abs_mul]
      exact mul_le_mul (hQb s ⟨hs.1, hs.2.trans hr.2⟩)
        (hvb s ⟨hs.1, hs.2.trans hr.2⟩) (abs_nonneg _) hB)
  have hs : r ^ 2 ≤ R ^ 2 := (sq_le_sq₀ hr.1 hR).mpr hr.2
  have his : |∫ s in (0 : ℝ)..r, radialVolterraKernel r s * (Q s * v s)| ≤
      R ^ 2 / 6 * (B * D) := hi.trans
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hs (by norm_num))
      (mul_nonneg hB hD))
  have he : (fun s => radialVolterraKernel r s * Q s * v s) =
      (fun s => radialVolterraKernel r s * (Q s * v s)) := by
    funext s
    ring
  unfold radialHomogeneousVolterraTerm
  rw [he, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 8 * Real.pi)]
  calc
    _ ≤ (8 * Real.pi * B) * (R ^ 2 / 6 * (B * D)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hQb r hr) (by positivity)) his
        (abs_nonneg _) (by positivity)
    _ = _ := by ring

lemma radialHomogeneousVolterraTerm_eq_polarization (Q v : ℝ → ℝ)
    (hQ : Continuous Q) (hv : Continuous v) (r : ℝ) :
    radialHomogeneousVolterraTerm Q v r = Q r / 2 *
      (radialVolterraPotential (fun s => Q s + v s) r -
        radialVolterraPotential (fun s => Q s - v s) r) := by
  change radialHomogeneousVolterraTerm Q v r = Q r / 2 *
    (radialVolterraPotential (Q + v) r - radialVolterraPotential (Q - v) r)
  rw [radialVolterraPotential_sub _ _ (hQ.add hv) (hQ.sub hv)]
  simp only [Pi.add_apply, Pi.sub_apply]
  have he : (fun s => radialVolterraKernel r s *
      ((Q s + v s) ^ 2 - (Q s - v s) ^ 2)) =
      (fun s => 4 * (radialVolterraKernel r s * Q s * v s)) := by
    funext s
    ring
  rw [he, intervalIntegral.integral_const_mul]
  unfold radialHomogeneousVolterraTerm
  ring

lemma radialHomogeneousVolterraTerm_continuousOn (Q v : ℝ → ℝ)
    (hQ : Continuous Q) (hv : Continuous v) :
    ContinuousOn (radialHomogeneousVolterraTerm Q v) (Ici 0) := by
  have he : radialHomogeneousVolterraTerm Q v = fun r => Q r / 2 *
      (radialVolterraPotential (fun s => Q s + v s) r -
        radialVolterraPotential (fun s => Q s - v s) r) := by
    funext r
    exact radialHomogeneousVolterraTerm_eq_polarization Q v hQ hv r
  rw [he]
  exact (hQ.div_const 2).continuousOn.mul
    ((radialVolterraPotential_continuousOn _ (hQ.add hv)).sub
      (radialVolterraPotential_continuousOn _ (hQ.sub hv)))

/-- Zero initial data force the solution to vanish wherever the Volterra
estimate gives a strict contraction. -/
theorem radialHomogeneousVolterra_zero_on_small_interval (Q V v : ℝ → ℝ)
    (hQ : Continuous Q) (hV : Continuous V) (hv : Continuous v)
    {R B C : ℝ} (hR : 0 ≤ R) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hQb : ∀ s ∈ Icc 0 R, |Q s| ≤ B)
    (hVb : ∀ s ∈ Icc 0 R, |V s| ≤ C)
    (hsmall : R ^ 2 / 6 * (1 + C + (4 * Real.pi / 3) * R ^ 2 * B ^ 2) < 1)
    (heq : ∀ r ∈ Icc 0 R, v r = ∫ s in (0 : ℝ)..r,
      radialVolterraKernel r s *
        ((1 - V s) * v s + radialHomogeneousVolterraTerm Q v s)) :
    EqOn v (fun _ => 0) (Icc 0 R) := by
  obtain ⟨t, ht, hmax⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) R)).exists_isMaxOn
    ⟨0, by simp [hR]⟩ hv.abs.continuousOn
  let D : ℝ := |v t|
  have hD : 0 ≤ D := abs_nonneg _
  have hvb : ∀ s ∈ Icc 0 R, |v s| ≤ D := fun s hs => hmax hs
  let L : ℝ := 1 + C + (4 * Real.pi / 3) * R ^ 2 * B ^ 2
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hN : ContinuousOn (fun s => (1 - V s) * v s +
      radialHomogeneousVolterraTerm Q v s) (Icc 0 t) :=
    ((continuous_const.sub hV).mul hv).continuousOn.add
      ((radialHomogeneousVolterraTerm_continuousOn Q v hQ hv).mono (fun s hs => hs.1))
  have hb : ∀ s ∈ Icc 0 t, |(1 - V s) * v s +
      radialHomogeneousVolterraTerm Q v s| ≤ L * D := by
    intro s hs
    have hsR : s ∈ Icc 0 R := ⟨hs.1, hs.2.trans ht.2⟩
    have ha : |1 - V s| ≤ 1 + C := by
      have hVs := abs_le.mp (hVb s hsR)
      apply abs_le.mpr
      constructor <;> linarith [hVs.1, hVs.2]
    have hm : |(1 - V s) * v s| ≤ (1 + C) * D := by
      rw [abs_mul]
      exact mul_le_mul ha (hvb s hsR) (abs_nonneg _) (by positivity)
    have hw := abs_radialHomogeneousVolterraTerm_le Q v hQ hv hR hB hD hQb hvb hsR
    exact (abs_add_le _ _).trans (by dsimp only [L]; nlinarith)
  have hi := abs_kernel_integral_le _ hN ht.1 (mul_nonneg hL hD) hb
  rw [← heq t ht] at hi
  have hs : t ^ 2 ≤ R ^ 2 := (sq_le_sq₀ ht.1 hR).mpr ht.2
  have hDb : D ≤ (R ^ 2 / 6 * L) * D := by
    calc
      D ≤ t ^ 2 / 6 * (L * D) := hi
      _ ≤ R ^ 2 / 6 * (L * D) := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hs (by norm_num)) (mul_nonneg hL hD)
      _ = _ := by ring
  have hD0 : D = 0 := by
    change R ^ 2 / 6 * L < 1 at hsmall
    nlinarith
  intro s hs
  have h := hvb s hs
  rw [hD0] at h
  exact abs_eq_zero.mp (le_antisymm h (abs_nonneg _))

end StrongCoupling.Pekar

end
