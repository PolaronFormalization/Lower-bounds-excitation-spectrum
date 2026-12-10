module

public import MathPhys.Analysis.Measure.Multiplier
public import StrongCoupling.Analysis.Riesz.Coulomb
public import StrongCoupling.Analysis.Sobolev
public import StrongCoupling.Analysis.Sobolev.Motions
public import StrongCoupling.Classical.Electron.Splitting
public import StrongCoupling.Classical.Functional.FieldEnergy
public import StrongCoupling.Classical.Minimizers.CrossTerm
public import StrongCoupling.Classical.Hessian.Variations.Quadratic

/-!
# Splitting the Hessian form under local L² convergence
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2
open StrongCoupling.Analysis.Sobolev StrongCoupling.Analysis.Riesz StrongCoupling.Pekar

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open MeasureTheory Filter
open scoped ENNReal Topology InnerProductSpace
namespace StrongCoupling.Pekar
local instance instSplittingLeThree : Fact (1 ≤ (3 : ENNReal)) := ⟨by norm_num⟩
local instance instSplittingLeSixFifths : Fact (1 ≤ (6 / 5 : ENNReal)) := ⟨by
  have he : ENNReal.ofReal (6 / 5 : ℝ) = (6 / 5 : ENNReal) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  rw [← he]
  simpa using ENNReal.ofReal_le_ofReal (show (1 : ℝ) ≤ 6 / 5 by norm_num)⟩

private lemma centeredCrossDensity_add_ae (h k : WeakSpace 1) :
    crossDensity centeredMinimizer (h + k) =ᵐ[volume]
      (fun x => crossDensity centeredMinimizer h x +
        crossDensity centeredMinimizer k x) := by
  filter_upwards [Lp.coeFn_add (h.val (MultiIndex.zero 1))
    (k.val (MultiIndex.zero 1))] with x hx
  change (h + k).val (MultiIndex.zero 1) x =
    h.val (MultiIndex.zero 1) x +
      k.val (MultiIndex.zero 1) x at hx
  simp only [crossDensity, hx, mul_add, Complex.add_re]

private lemma centeredCrossField_add (h k : WeakSpace 1) :
    crossDensityField centeredMinimizer (h + k) =
      crossDensityField centeredMinimizer h +
        crossDensityField centeredMinimizer k := by
  let hA := (crossDensity_memLp_sixFifths centeredMinimizer (h + k)).ofReal
    (K := ℂ)
  let hB := (crossDensity_memLp_sixFifths centeredMinimizer h).ofReal
    (K := ℂ)
  let hC := (crossDensity_memLp_sixFifths centeredMinimizer k).ofReal
    (K := ℂ)
  have he : hA.toLp (fun x =>
      (crossDensity centeredMinimizer (h + k) x : ℂ)) =
      hB.toLp (fun x => (crossDensity centeredMinimizer h x : ℂ)) +
      hC.toLp (fun x => (crossDensity centeredMinimizer k x : ℂ)) := by
    apply Lp.ext
    filter_upwards [hA.coeFn_toLp, hB.coeFn_toLp, hC.coeFn_toLp,
      centeredCrossDensity_add_ae h k,
      Lp.coeFn_add (hB.toLp (fun x =>
        (crossDensity centeredMinimizer h x : ℂ)))
        (hC.toLp (fun x =>
          (crossDensity centeredMinimizer k x : ℂ)))]
      with x ha hb hc hr hs
    simp only [Pi.add_apply] at hs
    calc
      _ = (crossDensity centeredMinimizer (h + k) x : ℂ) := ha
      _ = (crossDensity centeredMinimizer h x : ℂ) +
          (crossDensity centeredMinimizer k x : ℂ) := by rw [hr]; push_cast; ring
      _ = _ := (hs.trans (congrArg₂ (· + ·) hb hc)).symm
  change dualSobolevOperator
      (hA.toLp (fun x => (crossDensity centeredMinimizer (h + k) x : ℂ))) = _
  rw [he]
  exact dualSobolevOperator.map_add _ _

/-- Local Rellich compactness gives norm compactness of the linearized
density field at the centered minimizer. -/
theorem quarticLinearField_tendsto_of_local_l2
    (v : ℕ → WeakSpace 1) (g : WeakSpace 1)
    (M : ℝ) (hb : ∀ n, ‖v n - g‖ ≤ M)
    (hl : ∀ R : ℝ, 0 < R → Tendsto (fun n =>
      LpToLpRestrictCLM ℝ³ ℂ ℂ volume 2 (Metric.closedBall 0 R)
        ((v n).val (MultiIndex.zero 1))) atTop
      (𝓝 (LpToLpRestrictCLM ℝ³ ℂ ℂ volume 2 (Metric.closedBall 0 R)
        (g.val (MultiIndex.zero 1))))) :
    Tendsto (fun n : ℕ => quarticLinearField (v n)) (atTop : Filter ℕ)
      (𝓝 (quarticLinearField g) : Filter L²₃) := by
  have hr : ∀ R : ℝ, 0 < R → Tendsto (fun n =>
      LpToLpRestrictCLM ℝ³ ℂ ℂ volume 2 (Metric.closedBall 0 R)
        ((v n - g).val (MultiIndex.zero 1))) atTop (𝓝 0) := by
    intro R hR
    let L := (LpToLpRestrictCLM ℝ³ ℂ ℂ volume 2
      (Metric.closedBall 0 R)).comp (coordinate 1 (MultiIndex.zero 1))
    have ht := (hl R hR).sub_const
      (LpToLpRestrictCLM ℝ³ ℂ ℂ volume 2 (Metric.closedBall 0 R)
        (g.val (MultiIndex.zero 1)))
    change Tendsto (fun n => L (v n - g)) atTop (𝓝 0)
    change Tendsto (fun n => L (v n) - L g) atTop (𝓝 (L g - L g)) at ht
    simpa only [sub_self,map_sub] using ht
  have hz (n : ℕ) : ‖(v n - g).val (MultiIndex.zero 1)‖ ≤
      ‖coordinate 1 (MultiIndex.zero 1)‖ * M := by
    let L := coordinate 1 (MultiIndex.zero 1)
    change ‖L (v n-g)‖ ≤ ‖L‖ * M
    exact (L.le_opNorm (v n-g)).trans
      (mul_le_mul_of_nonneg_left (hb n) L.opNorm_nonneg)
  have ht := crossDensityField_tendsto_zero_of_local_l2
    centeredMinimizer (fun n => v n - g)
      (‖coordinate 1 (MultiIndex.zero 1)‖ * M) hz hr
  have he (n : ℕ) : crossDensityField centeredMinimizer (v n - g) +
      crossDensityField centeredMinimizer g =
      crossDensityField centeredMinimizer (v n) := by
    rw [← centeredCrossField_add, sub_add_cancel]
  have ht' : Tendsto (fun n => crossDensityField centeredMinimizer (v n))
      atTop (𝓝 (crossDensityField centeredMinimizer g)) := by
    simpa only [he,zero_add] using ht.add_const (crossDensityField centeredMinimizer g)
  simpa only [quarticLinearField] using (ht'.const_smul (2 : ℝ))

/-- The precise free remainder in the weak/local constrained quadratic
splitting. This retains gradient and mass defects for the gap contradiction. -/
theorem quadraticForm_weak_local_splitting
    (v : ℕ → WeakSpace 1) (g : WeakSpace 1)
    (hw : ∀ y : WeakSpace 1,
      Tendsto (fun n => ⟪v n,y⟫_ℂ) atTop (𝓝 ⟪g,y⟫_ℂ))
    (hl : ∀ R : ℝ, 0 < R → Tendsto (fun n =>
      LpToLpRestrictCLM ℝ³ ℂ ℂ volume 2 (Metric.closedBall 0 R)
        ((v n).val (MultiIndex.zero 1))) atTop
      (𝓝 (LpToLpRestrictCLM ℝ³ ℂ ℂ volume 2 (Metric.closedBall 0 R)
        (g.val (MultiIndex.zero 1))))) :
    Tendsto (fun n => quadraticForm (v n) - quadraticForm g -
      (gradientNorm (v n-g) ^ 2 -
        3 * massEnergy 1 * ‖(v n-g).val (MultiIndex.zero 1)‖ ^ 2))
      atTop (𝓝 0) := by
  obtain ⟨M,hM⟩ := norm_bounded_of_weak v g hw
  have hb (n : ℕ) : ‖v n-g‖ ≤ M+‖g‖ :=
    (norm_sub_le _ _).trans (add_le_add (hM n) le_rfl)
  have hf := quarticLinearField_tendsto_of_local_l2 v g _ hb hl
  have hs := (hf.norm.pow 2).sub_const (‖quarticLinearField g‖ ^ 2)
  have ha := electronForm_weak_local_splitting centeredMinimizer v g hw hl
  have hh := ha.sub hs
  convert hh using 1
  · funext n
    simp only [quadraticForm]
    ring
  · simp

end StrongCoupling.Pekar

end
