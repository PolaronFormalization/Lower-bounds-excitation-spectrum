module

public import MathPhys.Analysis.Measure.Multiplier
public import StrongCoupling.Analysis.Riesz.Coulomb
public import StrongCoupling.Analysis.Sobolev
public import StrongCoupling.Analysis.Sobolev.Motions
public import StrongCoupling.Classical.Electron.Gap
public import StrongCoupling.Classical.Functional.FieldEnergy
public import StrongCoupling.Classical.Hessian.Constraints
public import StrongCoupling.Classical.Hessian.RealForms
public import StrongCoupling.Classical.Minimizers.Centered
public import StrongCoupling.Classical.Stability.RealCompactness
public import StrongCoupling.Classical.Stability.Splitting

/-!
# Coercivity on the complement of the symmetry directions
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
open scoped Topology InnerProductSpace BigOperators ContDiff
namespace StrongCoupling.Pekar

private def tangentValue : RealWeakSpace 1 →ₗ[ℝ] L²₃ where
  toFun h := h.val (MultiIndex.zero 1)
  map_add' _ _ := by with_unfolding_all rfl
  map_smul' _ _ := by with_unfolding_all rfl

private lemma value_real_inner_eq_re (x y : L²₃) :
    ⟪x,y⟫_ℝ = (⟪x,y⟫_ℂ).re := by
  have hr := norm_add_sq_real x y
  have hc := norm_add_sq (𝕜 := ℂ) x y
  change ‖x+y‖^2 = ‖x‖^2 + 2 * (⟪x,y⟫_ℂ).re + ‖y‖^2 at hc
  linarith

private lemma tangent_constraint_limit
    (v : ℕ → RealWeakSpace 1) (g : RealWeakSpace 1)
    (hc : ∀ y : L²₃,
      Tendsto (fun n => ⟪(v n).val (MultiIndex.zero 1),y⟫_ℂ) atTop
        (𝓝 ⟪g.val (MultiIndex.zero 1),y⟫_ℂ))
    (y : L²₃)
    (ho : ∀ n, ⟪y,(v n).val (MultiIndex.zero 1)⟫_ℝ = 0) :
    ⟪y,g.val (MultiIndex.zero 1)⟫_ℝ = 0 := by
  have he (x : L²₃) : (⟪x,y⟫_ℂ).re = ⟪y,x⟫_ℝ := by
    rw [← value_real_inner_eq_re,real_inner_comm]
  have ht := (Complex.continuous_re.tendsto _).comp (hc y)
  simp only [Function.comp_def,he,ho] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

/-- Orthogonality to the derivative span kills every constrained null vector.
No inverse Gram estimate is needed for this zero-vector conclusion. -/
theorem realTangent_null_eq_zero (h : RealWeakSpace 1)
    (ho : ⟪centeredMinimizer.val (MultiIndex.zero 1),
      h.val (MultiIndex.zero 1)⟫_ℝ = 0)
    (hd : ∀ j : Fin 3, ⟪(centeredRealDerivativeMode j).val (MultiIndex.zero 1),
      h.val (MultiIndex.zero 1)⟫_ℝ = 0)
    (hq : quadraticForm (RealWeakSpace.toComplex h) = 0) : h = 0 := by
  have hb : physicalLinearizedRealForm h h = 0 := by
    rw [physicalLinearizedRealForm_self]
    exact hq
  obtain ⟨c,hc⟩ := (constrainedHessian_kernel_iff h).mp ⟨ho,hb⟩
  have hv := congrArg tangentValue hc
  simp only [map_sum,map_smul] at hv
  have hz : ⟪tangentValue h,tangentValue h⟫_ℝ = 0 := by
    calc
      _ = ⟪∑ j : Fin 3, c j • tangentValue (centeredRealDerivativeMode j),tangentValue h⟫_ℝ :=
        congrArg (fun x : L²₃ => ⟪x,tangentValue h⟫_ℝ) hv
      _ = 0 := by simp only [sum_inner,real_inner_smul_left,show ∀ j, ⟪tangentValue
          (centeredRealDerivativeMode j),tangentValue h⟫_ℝ = 0 from hd,mul_zero,Finset.sum_const_zero]
  have hz' : h.val (MultiIndex.zero 1) = 0 := by
    exact inner_self_eq_zero.mp hz
  have hh : RealWeakSpace.toComplex h = 0 := by
    apply weakSpace_zeroth_injective 1
    exact hz'
  apply Subtype.ext
  with_unfolding_all exact (congrArg (fun x : WeakSpace 1 => x.val) hh)

/-- A unit-H¹, mass/translation-orthogonal real sequence cannot have Q→0. -/
theorem realTangent_no_normalized_zero_sequence
    (v : ℕ → RealWeakSpace 1)
    (hv : ∀ n, ‖v n‖ = 1)
    (ho : ∀ n, ⟪centeredMinimizer.val (MultiIndex.zero 1),
      (v n).val (MultiIndex.zero 1)⟫_ℝ = 0)
    (hd : ∀ n, ∀ j : Fin 3, ⟪(centeredRealDerivativeMode j).val (MultiIndex.zero 1),
      (v n).val (MultiIndex.zero 1)⟫_ℝ = 0)
    (hq : Tendsto (fun n => quadraticForm (RealWeakSpace.toComplex (v n)))
      atTop (𝓝 0)) : False := by
  obtain ⟨σ,hσ,g,hg,hw,hc,hl⟩ := realTangent_exists_weak_local_subsequence v
    (fun n => (hv n).le)
  let w (n : ℕ) := RealWeakSpace.toComplex (v (σ n))
  let z := RealWeakSpace.toComplex g
  have hlocal (R : ℝ) (_ : 0 < R) := hl (Metric.closedBall (0 : ℝ³) R)
    (Metric.isBounded_closedBall)
  have hs := quadraticForm_weak_local_splitting w z hw hlocal
  have hqs := hq.comp hσ.tendsto_atTop
  have hfree (n : ℕ) : 0 ≤ gradientNorm (w n-z)^2 -
      3 * massEnergy 1 * ‖(w n-z).val (MultiIndex.zero 1)‖^2 := by
    have he : 3 * massEnergy 1 ≤ 0 := by linarith [massEnergy_one_neg]
    exact sub_nonneg.mpr ((mul_nonpos_of_nonpos_of_nonneg he (sq_nonneg _)).trans (sq_nonneg _))
  have ht : Tendsto (fun n => quadraticForm z +
      (gradientNorm (w n-z)^2 - 3 * massEnergy 1 *
        ‖(w n-z).val (MultiIndex.zero 1)‖^2)) atTop (𝓝 0) := by
    convert hqs.sub hs using 1
    · funext n
      change _ = quadraticForm (w n) - _
      ring
    · simp
  have hgle : quadraticForm z ≤ 0 :=
    ge_of_tendsto ht (Eventually.of_forall (fun n => le_add_of_nonneg_right (hfree n)))
  have hgo := tangent_constraint_limit (fun n => v (σ n)) g
    (hc (MultiIndex.zero 1)) _ (fun n => ho (σ n))
  have hgd (j : Fin 3) := tangent_constraint_limit (fun n => v (σ n)) g
    (hc (MultiIndex.zero 1)) _ (fun n => hd (σ n) j)
  have hgz : quadraticForm z = 0 := le_antisymm hgle (quadraticForm_nonneg z hgo)
  have hg0 : g = 0 := realTangent_null_eq_zero g hgo hgd hgz
  have hz0 : z = 0 := by dsimp only [z]; rw [hg0]; rfl
  have hq0 : quadraticForm (0 : WeakSpace 1) = 0 := by
    have hh : |quadraticForm (0 : WeakSpace 1)| ≤ 0 := by
      simpa using (quadraticForm_abs_le (0 : WeakSpace 1))
    exact abs_nonpos_iff.mp hh
  have hfree0 : Tendsto (fun n => gradientNorm (w n)^2 -
      3 * massEnergy 1 * ‖(w n).val (MultiIndex.zero 1)‖^2) atTop (𝓝 0) := by
    simpa only [hz0,sub_zero,hq0,zero_add] using ht
  let c : ℝ := min 1 (-3 * massEnergy 1)
  have hcp : 0 < c := lt_min (by norm_num) (by linarith [massEnergy_one_neg])
  have hlower (n : ℕ) : c ≤ gradientNorm (w n)^2 -
      3 * massEnergy 1 * ‖(w n).val (MultiIndex.zero 1)‖^2 := by
    have hn := firstOrder_norm_sq (w n)
    have hu : ‖w n‖ = 1 := hv (σ n)
    rw [hu] at hn
    have h1 := mul_le_mul_of_nonneg_right (min_le_left (1 : ℝ) (-3 * massEnergy 1))
      (sq_nonneg (gradientNorm (w n)))
    have h2 := mul_le_mul_of_nonneg_right (min_le_right (1 : ℝ) (-3 * massEnergy 1))
      (sq_nonneg ‖(w n).val (MultiIndex.zero 1)‖)
    dsimp only [c]
    nlinarith
  have hc0 : c ≤ 0 := ge_of_tendsto hfree0 (Eventually.of_forall hlower)
  linarith

private theorem exists_normalized_real_tangent_gap :
    ∃ κ : ℝ, 0 < κ ∧ ∀ h : RealWeakSpace 1,
      ‖h‖ = 1 →
      ⟪centeredMinimizer.val (MultiIndex.zero 1),h.val (MultiIndex.zero 1)⟫_ℝ = 0 →
      (∀ j : Fin 3, ⟪(centeredRealDerivativeMode j).val (MultiIndex.zero 1),
        h.val (MultiIndex.zero 1)⟫_ℝ = 0) →
      κ ≤ quadraticForm (RealWeakSpace.toComplex h) := by
  by_contra hn
  push Not at hn
  have hex (n : ℕ) := hn (1 / (n + 1 : ℝ)) (by positivity)
  choose v hv ho hd hq using hex
  have ht : Tendsto (fun n => quadraticForm (RealWeakSpace.toComplex (v n)))
      atTop (𝓝 0) := squeeze_zero (fun n => quadraticForm_nonneg _ (ho n))
        (fun n => (hq n).le) (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  exact realTangent_no_normalized_zero_sequence v hv ho hd ht

private lemma real_tangent_Q_smul (c : ℝ) (h : RealWeakSpace 1) :
    quadraticForm (RealWeakSpace.toComplex (c • h)) =
      c ^ 2 * quadraticForm (RealWeakSpace.toComplex h) := by
  calc
    _ = physicalLinearizedRealForm (c • h) (c • h) :=
      (physicalLinearizedRealForm_self _).symm
    _ = c ^ 2 * physicalLinearizedRealForm h h := by
      rw [physicalLinearizedRealForm_smul_left,physicalLinearizedRealForm_smul_right]
      ring
    _ = _ := by rw [physicalLinearizedRealForm_self]

/-- The real tangent gap controls the full H¹ norm. -/
theorem exists_realTangent_h1_gap :
    ∃ κ : ℝ, 0 < κ ∧ ∀ h : RealWeakSpace 1,
      ⟪centeredMinimizer.val (MultiIndex.zero 1),h.val (MultiIndex.zero 1)⟫_ℝ = 0 →
      (∀ j : Fin 3, ⟪(centeredRealDerivativeMode j).val (MultiIndex.zero 1),
        h.val (MultiIndex.zero 1)⟫_ℝ = 0) →
      κ * ‖h‖ ^ 2 ≤ quadraticForm (RealWeakSpace.toComplex h) := by
  obtain ⟨κ,hκ,hgap⟩ := exists_normalized_real_tangent_gap
  refine ⟨κ,hκ,?_⟩
  intro h ho hd
  by_cases hz : ‖h‖ = 0
  · rw [hz,zero_pow (by decide : 2 ≠ 0),mul_zero]
    exact quadraticForm_nonneg _ ho
  let c : ℝ := ‖h‖⁻¹
  have hcunit : c ^ 2 * ‖h‖ ^ 2 = 1 := by
    dsimp only [c]
    rw [inv_pow,inv_mul_cancel₀ (pow_ne_zero 2 hz)]
  have hnc : ‖c • h‖ = 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_nonneg (norm_nonneg h),inv_mul_cancel₀ hz]
  have hoc : ⟪centeredMinimizer.val (MultiIndex.zero 1),
      (c • h).val (MultiIndex.zero 1)⟫_ℝ = 0 := by
    change ⟪centeredMinimizer.val (MultiIndex.zero 1),
      c • h.val (MultiIndex.zero 1)⟫_ℝ = 0
    rw [real_inner_smul_right,ho,mul_zero]
  have hdc (j : Fin 3) : ⟪(centeredRealDerivativeMode j).val (MultiIndex.zero 1),
      (c • h).val (MultiIndex.zero 1)⟫_ℝ = 0 := by
    change ⟪(centeredRealDerivativeMode j).val (MultiIndex.zero 1),
      c • h.val (MultiIndex.zero 1)⟫_ℝ = 0
    rw [real_inner_smul_right,hd j,mul_zero]
  have hh := hgap (c • h) hnc hoc hdc
  rw [real_tangent_Q_smul] at hh
  calc
    κ * ‖h‖ ^ 2 ≤ (c ^ 2 * quadraticForm (RealWeakSpace.toComplex h)) * ‖h‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hh (sq_nonneg _)
    _ = (c ^ 2 * ‖h‖ ^ 2) * quadraticForm (RealWeakSpace.toComplex h) := by ring
    _ = _ := by rw [hcunit,one_mul]

/-- The real and imaginary parts give a constrained lower bound in the full H¹ norm. -/
theorem constrained_tangent_gap :
    ∃ κ : ℝ, 0 < κ ∧ ∀ h k : RealWeakSpace 1,
      ⟪centeredMinimizer.val (MultiIndex.zero 1),h.val (MultiIndex.zero 1)⟫_ℝ = 0 →
      ⟪centeredMinimizer.val (MultiIndex.zero 1),k.val (MultiIndex.zero 1)⟫_ℝ = 0 →
      (∀ j : Fin 3, ⟪(centeredRealDerivativeMode j).val (MultiIndex.zero 1),
        h.val (MultiIndex.zero 1)⟫_ℝ = 0) →
      κ * (‖h‖ ^ 2 + ‖k‖ ^ 2) ≤ quadraticForm
        (RealWeakSpace.toComplex h + Complex.I • RealWeakSpace.toComplex k) := by
  obtain ⟨cr,hcr,hr⟩ := exists_realTangent_h1_gap
  have hprofile : centeredMinimizer.val (MultiIndex.zero 1) =ᵐ[volume]
      (fun x => ((centeredRepresentative x).re : ℂ)) := by
    filter_upwards [centeredRepresentative_ae] with x hx
    rw [hx]
    apply Complex.ext
    · rfl
    · exact centeredRepresentative_im x
  have hs : ContDiff ℝ ∞ (fun x => (centeredRepresentative x).re) :=
    Complex.reCLM.contDiff.comp centeredRepresentative_contDiff
  obtain ⟨ca,C,hca,hC,ha⟩ := exists_electronForm_h1_equivalence
    centeredMinimizer centeredMinimizer_mass centeredMinimizer_energy
    (fun x => (centeredRepresentative x).re) hs centeredRepresentative_pos hprofile
  refine ⟨min cr ca,lt_min hcr hca,?_⟩
  intro h k ho hk hd
  have hko : ⟪(RealWeakSpace.toComplex k).val (MultiIndex.zero 1),
      centeredMinimizer.val (MultiIndex.zero 1)⟫_ℂ = 0 := by
    apply Complex.ext
    · rw [← value_real_inner_eq_re,real_inner_comm]
      exact hk
    · exact L2.inner_im_eq_zero_of_real_ae _ _
        (RealWeakSpace.coordinate_ae_real k (MultiIndex.zero 1))
        (RealWeakSpace.coordinate_ae_real centeredRealMinimizer (MultiIndex.zero 1))
  have hreal := hr h ho hd
  have himag := (ha (RealWeakSpace.toComplex k) hko).1
  have h1 := mul_le_mul_of_nonneg_right (min_le_left cr ca) (sq_nonneg ‖h‖)
  have h2 := mul_le_mul_of_nonneg_right (min_le_right cr ca) (sq_nonneg ‖k‖)
  rw [quarticQ_real_imag_split,physicalLinearizedRealForm_self]
  change min cr ca * (‖h‖^2+‖k‖^2) ≤ _
  change ca * ‖k‖^2 ≤ _ at himag
  nlinarith

end StrongCoupling.Pekar

end
