module

public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import StrongCoupling.Analysis.Sobolev.ChainRule
public import StrongCoupling.Analysis.Sobolev.WeakGraph

/-!
# The modulus of a complex H¹ function

Approximating the absolute value by smooth maps gives a real H¹ representative
and the pointwise bound on its gradient.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open Filter
open scoped Topology ContDiff InnerProductSpace
namespace StrongCoupling.Analysis.Sobolev

/-- Positive denominator in the regularized modulus. -/
def regularizedModulusRadius (ε : ℝ) (z : ℂ) : ℝ :=
  Real.sqrt (Complex.normSq z + ε^2)

/-- A smooth approximation to the modulus that vanishes at the origin. -/
def regularizedModulus (ε : ℝ) (z : ℂ) : ℂ :=
  ((regularizedModulusRadius ε z - ε : ℝ) : ℂ)

lemma regularizedModulusRadius_pos {ε : ℝ} (hε : 0 < ε) (z : ℂ) :
    0 < regularizedModulusRadius ε z :=
  Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) (sq_pos_of_pos hε))

lemma regularizedModulusRadius_norm_le (ε : ℝ) (z : ℂ) :
    ‖z‖ ≤ regularizedModulusRadius ε z := by
  rw [Complex.norm_def]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ε))

lemma regularizedModulus_contDiff {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ ∞ (regularizedModulus ε) := by
  have hn : ContDiff ℝ ∞ (fun z : ℂ => Complex.normSq z + ε^2) := by
    simpa only [Complex.normSq_eq_norm_sq] using (contDiff_norm_sq ℝ).add contDiff_const
  exact Complex.ofRealCLM.contDiff.comp
    ((hn.sqrt (fun z => (add_pos_of_nonneg_of_pos (Complex.normSq_nonneg z)
      (sq_pos_of_pos hε)).ne')).sub contDiff_const)

@[simp] lemma regularizedModulus_zero {ε : ℝ} (hε : 0 < ε) : regularizedModulus ε 0 = 0 := by
  simp [regularizedModulus, regularizedModulusRadius, Real.sqrt_sq hε.le]

lemma regularizedModulus_im (ε : ℝ) (z : ℂ) : (regularizedModulus ε z).im = 0 := rfl

lemma regularizedModulus_re_nonneg {ε : ℝ} (hε : 0 < ε) (z : ℂ) :
    0 ≤ (regularizedModulus ε z).re := by
  change 0 ≤ regularizedModulusRadius ε z - ε
  have he : ε ≤ regularizedModulusRadius ε z := by
    calc
      ε = Real.sqrt (ε^2) := (Real.sqrt_sq hε.le).symm
      _ ≤ regularizedModulusRadius ε z :=
        Real.sqrt_le_sqrt (le_add_of_nonneg_left (Complex.normSq_nonneg z))
  linarith

lemma norm_regularizedModulus_le {ε : ℝ} (hε : 0 < ε) (z : ℂ) :
    ‖regularizedModulus ε z‖ ≤ ‖z‖ := by
  change ‖((regularizedModulusRadius ε z - ε : ℝ) : ℂ)‖ ≤ ‖z‖
  rw [Complex.norm_real]
  have hnonneg : 0 ≤ regularizedModulusRadius ε z - ε := regularizedModulus_re_nonneg hε z
  rw [Real.norm_of_nonneg hnonneg]
  have hle : regularizedModulusRadius ε z ≤ ‖z‖ + ε := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨add_nonneg (norm_nonneg z) hε.le, ?_⟩
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [mul_nonneg (norm_nonneg z) hε.le]
  linarith

private lemma regularizedModulus_real_inner (z w : ℂ) :
    ⟪z, w⟫_ℝ = (star z * w).re := by
  have hi := real_inner_eq_re_inner (𝕜 := ℂ) z w
  change ⟪z, w⟫_ℝ = (inner ℂ z w).re at hi
  rw [RCLike.inner_apply'] at hi
  exact hi

/-- Exact real differential of the complex-valued map. -/
theorem fderiv_regularizedModulus_apply {ε : ℝ} (hε : 0 < ε) (z w : ℂ) :
    fderiv ℝ (regularizedModulus ε) z w =
      (((star z * w).re / regularizedModulusRadius ε z : ℝ) : ℂ) := by
  have hn : HasFDerivAt (fun y : ℂ => Complex.normSq y + ε^2)
      (2 • innerSL ℝ z) z := by
    simpa only [Complex.normSq_eq_norm_sq] using
      (hasStrictFDerivAt_norm_sq z).hasFDerivAt.add_const (ε^2)
  have hs := hn.sqrt (add_pos_of_nonneg_of_pos (Complex.normSq_nonneg z) (sq_pos_of_pos hε)).ne'
  have hc := Complex.ofRealCLM.hasFDerivAt.comp z (hs.sub_const ε)
  have he := congrArg (fun L : ℂ →L[ℝ] ℂ => L w) hc.fderiv
  simp only [ContinuousLinearMap.comp_apply, smul_apply,
    innerSL_apply_apply, Complex.ofRealCLM_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat] at he
  change fderiv ℝ (regularizedModulus ε) z w =
    (((1 / (2 * regularizedModulusRadius ε z)) * (2 * ⟪z, w⟫_ℝ) : ℝ) : ℂ) at he
  rw [he, regularizedModulus_real_inner]
  congr 1
  field_simp [(regularizedModulusRadius_pos hε z).ne']

/-- Uniform differential bound one, using complex Cauchy--Schwarz. -/
theorem norm_fderiv_regularizedModulus_le {ε : ℝ} (hε : 0 < ε) (z : ℂ) :
    ‖fderiv ℝ (regularizedModulus ε) z‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro w
  rw [one_mul, fderiv_regularizedModulus_apply hε, Complex.norm_real, Real.norm_eq_abs,
    abs_div, abs_of_pos (regularizedModulusRadius_pos hε z)]
  apply (div_le_iff₀ (regularizedModulusRadius_pos hε z)).mpr
  have hi : |(star z * w).re| ≤ ‖z‖ * ‖w‖ := by
    rw [← regularizedModulus_real_inner]
    exact abs_real_inner_le_norm z w
  exact hi.trans ((mul_le_mul_of_nonneg_right (regularizedModulusRadius_norm_le ε z)
    (norm_nonneg w)).trans_eq (mul_comm _ _))

lemma tendsto_regularizedModulusRadius (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0)) (z : ℂ) :
    Tendsto (fun n => regularizedModulusRadius (ε n) z) atTop (𝓝 ‖z‖) := by
  have hin : Tendsto (fun n => Complex.normSq z + ε n ^ 2) atTop (𝓝 (Complex.normSq z)) := by
    simpa only [zero_pow (by norm_num : (2 : ℕ) ≠ 0), add_zero] using
      (tendsto_const_nhds (x := Complex.normSq z)).add (hε.pow 2)
  simpa only [Function.comp_def, regularizedModulusRadius, Complex.norm_def] using
    (Real.continuous_sqrt.tendsto (Complex.normSq z)).comp hin

/-- Pointwise value limit is the complex embedding of the modulus. -/
theorem tendsto_regularizedModulus (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0)) (z : ℂ) :
    Tendsto (fun n => regularizedModulus (ε n) z) atTop (𝓝 (‖z‖ : ℂ)) := by
  have ht := (tendsto_regularizedModulusRadius ε hε z).sub hε
  simpa only [Function.comp_def, regularizedModulus, sub_zero] using
    (Complex.continuous_ofReal.tendsto (‖z‖ - 0)).comp ht

/-- Differential limit on every vector, totalized to zero at z=0. -/
theorem tendsto_fderiv_regularizedModulus_apply (ε : ℕ → ℝ)
    (hεpos : ∀ n, 0 < ε n) (hε : Tendsto ε atTop (𝓝 0)) (z w : ℂ) :
    Tendsto (fun n => fderiv ℝ (regularizedModulus (ε n)) z w) atTop
      (𝓝 (if z = 0 then (0 : ℂ) else (((star z * w).re / ‖z‖ : ℝ) : ℂ))) := by
  by_cases hz : z = 0
  · subst z
    have he (n : ℕ) : fderiv ℝ (regularizedModulus (ε n)) 0 w = 0 := by
      rw [fderiv_regularizedModulus_apply (hεpos n)]
      simp
    simp only [he, ite_true]
    exact tendsto_const_nhds
  · simp only [hz, ite_false]
    have ht : Tendsto (fun n => (star z * w).re / regularizedModulusRadius (ε n) z)
        atTop (𝓝 ((star z * w).re / ‖z‖)) :=
      tendsto_const_nhds.div (tendsto_regularizedModulusRadius ε hε z) (norm_ne_zero_iff.mpr hz)
    have hc := (Complex.continuous_ofReal.tendsto ((star z * w).re / ‖z‖)).comp ht
    simpa only [Function.comp_def, fderiv_regularizedModulus_apply (hεpos _)] using hc

end StrongCoupling.Analysis.Sobolev

end

section

open MeasureTheory Filter
namespace StrongCoupling.Analysis.Sobolev

def RealWeakSpace.toComplex {m : ℕ} (g : RealWeakSpace m) :
    WeakSpace m :=
  ⟨g.val, ((mem_realWeakGraph_iff g.val).mp g.property).1⟩

@[simp] lemma RealWeakSpace.toComplex_coordinate {m : ℕ}
    (g : RealWeakSpace m) (β : MultiIndex m) :
    (RealWeakSpace.toComplex g).val β = g.val β := rfl

@[simp] lemma RealWeakSpace.norm_toComplex {m : ℕ}
    (g : RealWeakSpace m) : ‖RealWeakSpace.toComplex g‖ = ‖g‖ := rfl

theorem RealWeakSpace.coordinate_ae_real {m : ℕ}
    (g : RealWeakSpace m) (β : MultiIndex m) :
    ∀ᵐ x ∂volume, (g.val β x).im = 0 := by
  have hfix := ((mem_realWeakGraph_iff g.val).mp g.property).2 β
  have hs := l2Conjugation_ae (g.val β)
  rw [hfix] at hs
  filter_upwards [hs] with x hx
  have hi := congrArg Complex.im hx
  change (g.val β x).im = -(g.val β x).im at hi
  linarith

end StrongCoupling.Analysis.Sobolev

end

section

open MeasureTheory Filter
open scoped Topology NNReal InnerProductSpace
namespace StrongCoupling.Analysis.Sobolev

/-- The radial real differential, with its singular value totalized to zero. -/
def modulusDifferential (z w : ℂ) : ℂ :=
  if z = 0 then 0 else (((star z * w).re / ‖z‖ : ℝ) : ℂ)

lemma modulusDifferential_im (z w : ℂ) : (modulusDifferential z w).im = 0 := by
  unfold modulusDifferential
  split_ifs <;> simp

lemma norm_modulusDifferential_le (z w : ℂ) : ‖modulusDifferential z w‖ ≤ ‖w‖ := by
  let ε := fun n : ℕ => 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have ht := tendsto_fderiv_regularizedModulus_apply ε hε
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) z w
  apply le_of_tendsto ht.norm
  apply Eventually.of_forall
  intro n
  exact ((fderiv ℝ (regularizedModulus (ε n)) z).le_opNorm w).trans
    ((mul_le_mul_of_nonneg_right (norm_fderiv_regularizedModulus_le (hε n) z)
      (norm_nonneg w)).trans_eq (one_mul _))

private lemma conjugation_fixed_of_ae_im_zero (u : L²₃)
    (hu : ∀ᵐ x ∂volume, (u x).im = 0) : l2Conjugation u = u := by
  apply Lp.ext
  filter_upwards [l2Conjugation_ae u, hu] with x hx him
  rw [hx]
  apply Complex.ext <;> simp [him]

/-- The modulus of a complex H¹ function belongs to real H¹. Its pointwise gradient norm
is bounded by that of the original function almost everywhere. -/
theorem exists_modulus (g : WeakSpace 1) :
    ∃ v : RealWeakSpace 1,
      v.val (MultiIndex.zero 1) =ᵐ[volume]
        (fun x => (‖g.val (MultiIndex.zero 1) x‖ : ℂ)) ∧
      (∀ j : Fin 3, v.val (firstIndex j) =ᵐ[volume]
        (fun x => modulusDifferential (g.val (MultiIndex.zero 1) x)
          (g.val (firstIndex j) x))) ∧
      (∀ᵐ x : ℝ³ ∂volume,
        (∑ j : Fin 3, ‖v.val (firstIndex j) x‖^2) ≤
          ∑ j : Fin 3, ‖g.val (firstIndex j) x‖^2) := by
  classical
  let u := g.val (MultiIndex.zero 1)
  let ε := fun n : ℕ => 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hεlim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  let F := fun n => regularizedModulus (ε n)
  have hF (n : ℕ) : ContDiff ℝ 1 (F n) := (regularizedModulus_contDiff (hε n)).of_le (by simp)
  have hex (n : ℕ) := exists_smoothComposition (F n) (hF n)
    (regularizedModulus_zero (hε n)) (1 : ℝ≥0) (norm_fderiv_regularizedModulus_le (hε n)) g
  choose v hv0 hvd using hex
  have hq : ∃ q : L²₃, q =ᵐ[volume] (fun x => (‖u x‖ : ℂ)) ∧
      Tendsto (fun n => (v n).val (MultiIndex.zero 1)) atTop (𝓝 q) := by
    have hm (n : ℕ) : AEStronglyMeasurable (fun x => F n (u x)) volume :=
      (hF n).continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u)
    have hl : ∀ᵐ x : ℝ³ ∂volume,
        Tendsto (fun n => F n (u x)) atTop (𝓝 (‖u x‖ : ℂ)) :=
      Eventually.of_forall (fun x => tendsto_regularizedModulus ε hεlim (u x))
    have hg : Measurable (fun x => ‖u x‖) := (Lp.stronglyMeasurable u).norm.measurable
    have hi : Integrable (fun x => ‖u x‖^2) volume :=
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)
    obtain ⟨hs, hf, ht⟩ := MathPhys.L2.tendsto_toLp_of_dominated (𝕜 := ℂ) hm hl hg hi
      (fun n => Eventually.of_forall (fun x => norm_regularizedModulus_le (hε n) (u x)))
    refine ⟨hf.toLp (fun x => (‖u x‖ : ℂ)), hf.coeFn_toLp, ?_⟩
    have he (n : ℕ) : (hs n).toLp (fun x => F n (u x)) =
        (v n).val (MultiIndex.zero 1) :=
      Lp.ext ((hs n).coeFn_toLp.trans (hv0 n).symm)
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simpa only [he] using ht
  obtain ⟨q, hqrep, hqt⟩ := hq
  have hdlim (j : Fin 3) : ∃ d : L²₃,
      d =ᵐ[volume] (fun x => modulusDifferential (u x) (g.val (firstIndex j) x)) ∧
      Tendsto (fun n => (v n).val (firstIndex j)) atTop (𝓝 d) := by
    let D := fun n (x : ℝ³) =>
      fderiv ℝ (F n) (u x) (g.val (firstIndex j) x)
    have hA (n : ℕ) : AEStronglyMeasurable (fun x => fderiv ℝ (F n) (u x)) volume :=
      ((hF n).continuous_fderiv (by simp)).comp_aestronglyMeasurable (Lp.aestronglyMeasurable u)
    have hm (n : ℕ) : AEStronglyMeasurable (D n) volume :=
      (memLp_operatorField_apply (fun x => fderiv ℝ (F n) (u x)) (hA n) (1 : ℝ≥0)
        (Eventually.of_forall (fun x => norm_fderiv_regularizedModulus_le (hε n) (u x)))
        (g.val (firstIndex j))).aestronglyMeasurable
    have hl : ∀ᵐ x : ℝ³ ∂volume, Tendsto (fun n => D n x) atTop
        (𝓝 (modulusDifferential (u x) (g.val (firstIndex j) x))) :=
      Eventually.of_forall (fun x => tendsto_fderiv_regularizedModulus_apply ε hε hεlim
        (u x) (g.val (firstIndex j) x))
    have hg : Measurable (fun x : ℝ³ => ‖g.val (firstIndex j) x‖) :=
      (Lp.stronglyMeasurable (g.val (firstIndex j))).norm.measurable
    have hi : Integrable (fun x => ‖g.val (firstIndex j) x‖^2) volume := by
      have hm' : MemLp (g.val (firstIndex j)) 2 volume := Lp.memLp _
      exact (memLp_two_iff_integrable_sq_norm hm'.aestronglyMeasurable).mp hm'
    have hb (n : ℕ) : ∀ᵐ x : ℝ³ ∂volume,
        ‖D n x‖ ≤ ‖g.val (firstIndex j) x‖ := by
      apply Eventually.of_forall
      intro x
      exact ((fderiv ℝ (F n) (u x)).le_opNorm _).trans
        ((mul_le_mul_of_nonneg_right (norm_fderiv_regularizedModulus_le (hε n) (u x))
          (norm_nonneg _)).trans_eq (one_mul _))
    obtain ⟨hs, hf, ht⟩ := MathPhys.L2.tendsto_toLp_of_dominated (𝕜 := ℂ) hm hl hg hi hb
    refine ⟨hf.toLp _, hf.coeFn_toLp, ?_⟩
    have he (n : ℕ) : (hs n).toLp (D n) = (v n).val (firstIndex j) :=
      Lp.ext ((hs n).coeFn_toLp.trans (hvd n j).symm)
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simpa only [he] using ht
  choose d hdrep hdt using hdlim
  have hweak (j : Fin 3) (φ : Test) :
      ⟪Test.toLp 2 φ, d j⟫_ℂ =
        -⟪Test.toLp 2 (Test.coordinateDerivative j φ), q⟫_ℂ := by
    have he (n : ℕ) : ⟪Test.toLp 2 φ, (v n).val (firstIndex j)⟫_ℂ =
        -⟪Test.toLp 2 (Test.coordinateDerivative j φ),
          (v n).val (MultiIndex.zero 1)⟫_ℂ :=
      weakSpace_adjacent_identity (v n) (MultiIndex.zero 1) j
        (by simp [MultiIndex.degree, MultiIndex.zero]) φ
    have hl : Tendsto (fun n => ⟪Test.toLp 2 φ, (v n).val (firstIndex j)⟫_ℂ)
        atTop (𝓝 ⟪Test.toLp 2 φ, d j⟫_ℂ) := tendsto_const_nhds.inner (hdt j)
    have hr : Tendsto (fun n =>
        -⟪Test.toLp 2 (Test.coordinateDerivative j φ),
          (v n).val (MultiIndex.zero 1)⟫_ℂ) atTop
        (𝓝 (-⟪Test.toLp 2 (Test.coordinateDerivative j φ), q⟫_ℂ)) :=
      (tendsto_const_nhds.inner hqt).neg
    rw [funext he] at hl
    exact tendsto_nhds_unique hl hr
  let w := firstOrderOfWeakDerivatives q d hweak
  have hqfix : l2Conjugation q = q := by
    apply conjugation_fixed_of_ae_im_zero
    filter_upwards [hqrep] with x hx
    exact congrArg Complex.im hx
  have hdfix (j : Fin 3) : l2Conjugation (d j) = d j := by
    apply conjugation_fixed_of_ae_im_zero
    filter_upwards [hdrep j] with x hx
    rw [hx]
    exact modulusDifferential_im _ _
  have hwreal : w.val ∈ realWeakGraph 1 := by
    apply (mem_realWeakGraph_iff _).mpr
    refine ⟨w.property, ?_⟩
    intro β
    obtain ⟨o, rfl⟩ := firstOrderIndexEquiv.surjective β
    cases o with
    | none =>
      change l2Conjugation (firstOrderCoordinates q d (MultiIndex.zero 1)) =
        firstOrderCoordinates q d (MultiIndex.zero 1)
      rw [firstOrderCoordinates_zero]
      exact hqfix
    | some j =>
      change l2Conjugation (firstOrderCoordinates q d (firstIndex j)) =
        firstOrderCoordinates q d (firstIndex j)
      rw [firstOrderCoordinates_first]
      exact hdfix j
  let r : RealWeakSpace 1 := ⟨w.val, hwreal⟩
  have hr0 : r.val (MultiIndex.zero 1) =ᵐ[volume] (fun x => (‖u x‖ : ℂ)) := by
    change firstOrderCoordinates q d (MultiIndex.zero 1) =ᵐ[volume] _
    rw [firstOrderCoordinates_zero]
    exact hqrep
  have hrd (j : Fin 3) : r.val (firstIndex j) =ᵐ[volume]
      (fun x => modulusDifferential (u x) (g.val (firstIndex j) x)) := by
    change firstOrderCoordinates q d (firstIndex j) =ᵐ[volume] _
    rw [firstOrderCoordinates_first]
    exact hdrep j
  refine ⟨r, hr0, hrd, ?_⟩
  have hall : ∀ᵐ x : ℝ³ ∂volume, ∀ j : Fin 3,
      r.val (firstIndex j) x = modulusDifferential (u x) (g.val (firstIndex j) x) := by
    rw [ae_all_iff]
    intro j
    filter_upwards [hrd j] with x hx
    exact hx
  filter_upwards [hall] with x hx
  apply Finset.sum_le_sum
  intro j _
  rw [hx j]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_modulusDifferential_le _ _) 2

end StrongCoupling.Analysis.Sobolev

end
