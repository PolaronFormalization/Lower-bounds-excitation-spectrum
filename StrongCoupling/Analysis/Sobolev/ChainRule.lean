module

public import MathPhys.Analysis.Measure.Dominated
public import Mathlib.Analysis.Calculus.FDeriv.Star
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas
public import StrongCoupling.Analysis.Sobolev.Embedding
public import StrongCoupling.Analysis.Sobolev.FirstOrder

/-!
# The H¹ chain rule for smooth maps with bounded derivative

Pass to the limit in a sequence of compactly supported smooth functions. Uniform
bounds on the differentials give L² convergence of the compositions and their
first weak derivatives.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open MeasureTheory Filter
open scoped Topology NNReal
namespace StrongCoupling.Analysis.Sobolev
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

lemma memLp_operatorField_apply (A : X → ℂ →L[ℝ] ℂ)
    (hA : AEStronglyMeasurable A μ) (C : ℝ≥0)
    (hC : ∀ᵐ x ∂μ, ‖A x‖ ≤ C) (v : Lp ℂ 2 μ) :
    MemLp (fun x => A x (v x)) 2 μ := by
  apply (Lp.memLp v).of_le_mul
    ((ContinuousLinearMap.apply ℝ ℂ).flip.aestronglyMeasurable_comp₂ hA (Lp.aestronglyMeasurable v))
  filter_upwards [hC] with x hx
  exact ((A x).le_opNorm (v x)).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))

/-- Pointwise action of a measurable, uniformly bounded field of real-linear maps on an L²
function. -/
def applyOperatorField (A : X → ℂ →L[ℝ] ℂ)
    (hA : AEStronglyMeasurable A μ) (C : ℝ≥0)
    (hC : ∀ᵐ x ∂μ, ‖A x‖ ≤ C) (v : Lp ℂ 2 μ) : Lp ℂ 2 μ :=
  (memLp_operatorField_apply A hA C hC v).toLp (fun x => A x (v x))

lemma applyOperatorField_ae (A : X → ℂ →L[ℝ] ℂ)
    (hA : AEStronglyMeasurable A μ) (C : ℝ≥0)
    (hC : ∀ᵐ x ∂μ, ‖A x‖ ≤ C) (v : Lp ℂ 2 μ) :
    applyOperatorField A hA C hC v =ᵐ[μ] fun x => A x (v x) :=
  MemLp.coeFn_toLp _

lemma norm_applyOperatorField_sub_le (A : X → ℂ →L[ℝ] ℂ)
    (hA : AEStronglyMeasurable A μ) (C : ℝ≥0)
    (hC : ∀ᵐ x ∂μ, ‖A x‖ ≤ C) (u v : Lp ℂ 2 μ) :
    ‖applyOperatorField A hA C hC u - applyOperatorField A hA C hC v‖ ≤
      (C : ℝ) * ‖u - v‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [applyOperatorField_ae A hA C hC u,
    applyOperatorField_ae A hA C hC v,
    Lp.coeFn_sub (applyOperatorField A hA C hC u) (applyOperatorField A hA C hC v),
    Lp.coeFn_sub u v, hC] with x hu hv hs hd hx
  simp only [Pi.sub_apply] at hs hd
  rw [hs, hu, hv, hd, ← map_sub]
  exact ((A x).le_opNorm (u x - v x)).trans
    (mul_le_mul_of_nonneg_right hx (norm_nonneg _))

/-- Dominated convergence gives strong convergence on each fixed L² vector. -/
theorem tendsto_applyOperatorField_fixed
    (Aₙ : ℕ → X → ℂ →L[ℝ] ℂ) (A : X → ℂ →L[ℝ] ℂ)
    (hAₙ : ∀ n, AEStronglyMeasurable (Aₙ n) μ) (hA : AEStronglyMeasurable A μ)
    (C : ℝ≥0) (hCₙ : ∀ n, ∀ᵐ x ∂μ, ‖Aₙ n x‖ ≤ C)
    (hC : ∀ᵐ x ∂μ, ‖A x‖ ≤ C)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => Aₙ n x) atTop (𝓝 (A x)))
    (v : Lp ℂ 2 μ) :
    Tendsto (fun n => applyOperatorField (Aₙ n) (hAₙ n) C (hCₙ n) v) atTop
      (𝓝 (applyOperatorField A hA C hC v)) := by
  have hm (n : ℕ) : AEStronglyMeasurable (fun x => Aₙ n x (v x)) μ :=
    (memLp_operatorField_apply (Aₙ n) (hAₙ n) C (hCₙ n) v).aestronglyMeasurable
  have hl : ∀ᵐ x ∂μ, Tendsto (fun n => Aₙ n x (v x)) atTop (𝓝 (A x (v x))) := by
    filter_upwards [hlim] with x hx
    exact ((ContinuousLinearMap.apply ℝ ℂ (v x)).continuous.tendsto (A x)).comp hx
  have hg : Measurable (fun x => (C : ℝ) * ‖v x‖) :=
    measurable_const.mul (Lp.stronglyMeasurable v).norm.measurable
  have hi : Integrable (fun x => ((C : ℝ) * ‖v x‖)^2) μ := by
    have hv : Integrable (fun x => ‖v x‖^2) μ :=
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).mp (Lp.memLp v)
    simpa only [mul_pow] using hv.const_mul ((C : ℝ)^2)
  have hb (n : ℕ) : ∀ᵐ x ∂μ, ‖Aₙ n x (v x)‖ ≤ (C : ℝ) * ‖v x‖ := by
    filter_upwards [hCₙ n] with x hx
    exact ((Aₙ n x).le_opNorm (v x)).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
  obtain ⟨hs, hf, ht⟩ := MathPhys.L2.tendsto_toLp_of_dominated (𝕜 := ℂ) hm hl hg hi hb
  have he (n : ℕ) : (hs n).toLp (fun x => Aₙ n x (v x)) =
      applyOperatorField (Aₙ n) (hAₙ n) C (hCₙ n) v := by
    apply Lp.ext
    exact (hs n).coeFn_toLp.trans (applyOperatorField_ae _ _ _ _ _).symm
  have he' : hf.toLp (fun x => A x (v x)) = applyOperatorField A hA C hC v := by
    apply Lp.ext
    exact hf.coeFn_toLp.trans (applyOperatorField_ae _ _ _ _ _).symm
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [he, he'] using ht

/-- Strong L² product convergence for simultaneously varying bounded real-linear operator
fields and strongly convergent L² vectors. -/
theorem tendsto_applyOperatorField
    (Aₙ : ℕ → X → ℂ →L[ℝ] ℂ) (A : X → ℂ →L[ℝ] ℂ)
    (hAₙ : ∀ n, AEStronglyMeasurable (Aₙ n) μ) (hA : AEStronglyMeasurable A μ)
    (C : ℝ≥0) (hCₙ : ∀ n, ∀ᵐ x ∂μ, ‖Aₙ n x‖ ≤ C)
    (hC : ∀ᵐ x ∂μ, ‖A x‖ ≤ C)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => Aₙ n x) atTop (𝓝 (A x)))
    (vₙ : ℕ → Lp ℂ 2 μ) (v : Lp ℂ 2 μ)
    (hv : Tendsto vₙ atTop (𝓝 v)) :
    Tendsto (fun n => applyOperatorField (Aₙ n) (hAₙ n) C (hCₙ n) (vₙ n)) atTop
      (𝓝 (applyOperatorField A hA C hC v)) := by
  have hfixed := tendsto_applyOperatorField_fixed Aₙ A hAₙ hA C hCₙ hC hlim v
  have hcap : Tendsto (fun n => (C : ℝ) * ‖vₙ n - v‖) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_iff_norm_sub_tendsto_zero.mp hv).const_mul (C : ℝ)
  have hmove : Tendsto (fun n => ‖applyOperatorField (Aₙ n) (hAₙ n) C (hCₙ n) (vₙ n) -
      applyOperatorField (Aₙ n) (hAₙ n) C (hCₙ n) v‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ => norm_nonneg _) (fun n =>
      norm_applyOperatorField_sub_le (Aₙ n) (hAₙ n) C (hCₙ n) (vₙ n) v) hcap
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _)
    (fun n => norm_sub_le_norm_sub_add_norm_sub _
      (applyOperatorField (Aₙ n) (hAₙ n) C (hCₙ n) v) _) _
  simpa only [zero_add] using hmove.add (tendsto_iff_norm_sub_tendsto_zero.mp hfixed)

end StrongCoupling.Analysis.Sobolev

end

section

open MeasureTheory
open scoped InnerProductSpace
namespace StrongCoupling.Analysis.Sobolev

lemma compactC1_memLp_two {f : ℝ³ → ℂ}
    (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f) : MemLp f 2 volume :=
  hf.continuous.memLp_of_hasCompactSupport hs

lemma compactC1_coordinate_memLp_two {f : ℝ³ → ℂ}
    (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f) (j : Fin 3) :
    MemLp (fun x => fderiv ℝ f x (axis j)) 2 volume := by
  have hc : Continuous (fun x => fderiv ℝ f x (axis j)) :=
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  exact hc.memLp_of_hasCompactSupport (hs.fderiv_apply ℝ (axis j))

/-- The ordinary integration-by-parts identity supplies the weak H¹ equations. -/
theorem compactC1_weakDerivative_inner {f : ℝ³ → ℂ}
    (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f) (j : Fin 3) (φ : Test) :
    ⟪Test.toLp 2 φ,
      (compactC1_coordinate_memLp_two hf hs j).toLp
        (fun x => fderiv ℝ f x (axis j))⟫_ℂ =
      -⟪Test.toLp 2 (Test.coordinateDerivative j φ),
        (compactC1_memLp_two hf hs).toLp f⟫_ℂ := by
  let ψ := Test.conj φ
  have hcψ : Continuous (fun x => fderiv ℝ ψ.val x (axis j)) :=
    ((ψ.val.smooth 1).continuous_fderiv (by simp)).clm_apply continuous_const
  have hcf : Continuous (fun x => fderiv ℝ f x (axis j)) :=
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hi₁ : Integrable (fun x => fderiv ℝ ψ.val x (axis j) * f x) volume :=
    (hcψ.mul hf.continuous).integrable_of_hasCompactSupport
      ((ψ.property.fderiv_apply ℝ (axis j)).mul_right)
  have hi₂ : Integrable (fun x => ψ.val x * fderiv ℝ f x (axis j)) volume :=
    (ψ.val.continuous.mul hcf).integrable_of_hasCompactSupport ψ.property.mul_right
  have hi₀ : Integrable (fun x => ψ.val x * f x) volume :=
    (ψ.val.continuous.mul hf.continuous).integrable_of_hasCompactSupport ψ.property.mul_right
  have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hi₁ hi₂ hi₀
    (fun x _ => (ψ.val.smooth 1).differentiable (by simp) x)
    (fun x _ => hf.differentiable (by simp) x)
  have hstar (x : ℝ³) :
      fderiv ℝ ψ.val x (axis j) = star (fderiv ℝ φ.val x (axis j)) := by
    change fderiv ℝ (fun y => star (φ.val y)) x (axis j) = _
    exact congrArg (fun L : ℝ³ →L[ℝ] ℂ => L (axis j))
      (fderiv_star (𝕜 := ℝ) (f := (φ.val : ℝ³ → ℂ)) (x := x))
  have hleft : ⟪Test.toLp 2 φ,
      (compactC1_coordinate_memLp_two hf hs j).toLp
        (fun x => fderiv ℝ f x (axis j))⟫_ℂ =
        ∫ x, ψ.val x * fderiv ℝ f x (axis j) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Test.toLp_ae 2 φ,
      (compactC1_coordinate_memLp_two hf hs j).coeFn_toLp] with x hφ hd
    rw [hφ, hd]
    exact RCLike.inner_apply' _ _
  have hright : ⟪Test.toLp 2 (Test.coordinateDerivative j φ),
      (compactC1_memLp_two hf hs).toLp f⟫_ℂ =
        ∫ x, fderiv ℝ ψ.val x (axis j) * f x := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Test.toLp_ae 2 (Test.coordinateDerivative j φ),
      (compactC1_memLp_two hf hs).coeFn_toLp] with x hφ hd
    rw [hφ, hd, hstar]
    exact RCLike.inner_apply' _ _
  rw [hleft, hright]
  exact hibp

/-- Canonical embedding of a compact C¹ function into the weak graph. -/
def ofCompactC1 {f : ℝ³ → ℂ}
    (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f) : WeakSpace 1 :=
  firstOrderOfWeakDerivatives
    ((compactC1_memLp_two hf hs).toLp f)
    (fun j => (compactC1_coordinate_memLp_two hf hs j).toLp
      (fun x => fderiv ℝ f x (axis j)))
    (compactC1_weakDerivative_inner hf hs)

@[simp] lemma ofCompactC1_zeroth {f : ℝ³ → ℂ}
    (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f) :
    (ofCompactC1 hf hs).val (MultiIndex.zero 1) =
      (compactC1_memLp_two hf hs).toLp f :=
  firstOrderCoordinates_zero _ _

@[simp] lemma ofCompactC1_first {f : ℝ³ → ℂ}
    (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f) (j : Fin 3) :
    (ofCompactC1 hf hs).val (firstIndex j) =
      (compactC1_coordinate_memLp_two hf hs j).toLp
        (fun x => fderiv ℝ f x (axis j)) :=
  firstOrderCoordinates_first _ _ _

end StrongCoupling.Analysis.Sobolev

end

section

open MeasureTheory Filter
open scoped Topology NNReal InnerProductSpace
namespace StrongCoupling.Analysis.Sobolev

/-- A smooth map fixing zero with globally bounded differential acts on H¹. Each of the
three first weak derivatives satisfies the chain rule. -/
theorem exists_smoothComposition
    (F : ℂ → ℂ) (hF : ContDiff ℝ 1 F) (hF0 : F 0 = 0)
    (C : ℝ≥0) (hC : ∀ z : ℂ, ‖fderiv ℝ F z‖ ≤ C) (g : WeakSpace 1) :
    ∃ v : WeakSpace 1,
      v.val (MultiIndex.zero 1) =ᵐ[volume]
        (fun x => F (g.val (MultiIndex.zero 1) x)) ∧
      ∀ j : Fin 3, v.val (firstIndex j) =ᵐ[volume]
        (fun x => fderiv ℝ F (g.val (MultiIndex.zero 1) x)
          (g.val (firstIndex j) x)) := by
  have hFd : Differentiable ℝ F := hF.differentiable (by simp)
  have hFc : Continuous (fderiv ℝ F) := hF.continuous_fderiv (by simp)
  have hLip : LipschitzWith C F := lipschitzWith_of_nnNorm_fderiv_le hFd
    (fun z => by exact_mod_cast hC z)
  obtain ⟨_, _, f, _, _, _, ht⟩ := exists_test_approximation 1 g
  have ht0 : Tendsto (fun n => Test.toLp 2 (f n)) atTop
      (𝓝 (g.val (MultiIndex.zero 1))) := by
    have h := ((coordinate 1 (MultiIndex.zero 1)).continuous.tendsto g).comp ht
    change Tendsto (fun n => (ofTest 1 (f n)).val (MultiIndex.zero 1))
      atTop (𝓝 (g.val (MultiIndex.zero 1))) at h
    simpa only [ofTest_zeroth] using h
  obtain ⟨σ, hσ, hae⟩ := exists_strictMono_tendsto_ae_representatives ht0
    (fun n => (Test.toLp_ae 2 (f n)).symm)
    (Eventually.of_forall (fun _ => rfl))
  let φ := fun n => f (σ n)
  let Aₙ := fun n (x : ℝ³) => fderiv ℝ F ((φ n).val x)
  let A := fun x : ℝ³ =>
    fderiv ℝ F (g.val (MultiIndex.zero 1) x)
  have hAₙ (n : ℕ) : AEStronglyMeasurable (Aₙ n) volume :=
    (hFc.comp (φ n).val.continuous).aestronglyMeasurable
  have hA : AEStronglyMeasurable A volume :=
    hFc.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)
  have hCₙ (n : ℕ) : ∀ᵐ x : ℝ³ ∂volume, ‖Aₙ n x‖ ≤ C :=
    Eventually.of_forall (fun x => hC ((φ n).val x))
  have hCA : ∀ᵐ x : ℝ³ ∂volume, ‖A x‖ ≤ C :=
    Eventually.of_forall (fun x => hC (g.val (MultiIndex.zero 1) x))
  have hAlim : ∀ᵐ x : ℝ³ ∂volume,
      Tendsto (fun n => Aₙ n x) atTop (𝓝 (A x)) := by
    filter_upwards [hae] with x hx
    exact (hFc.tendsto _).comp hx
  let q := hLip.compLp hF0 (g.val (MultiIndex.zero 1))
  let qₙ := fun n => hLip.compLp hF0 (Test.toLp 2 (φ n))
  let d := fun j => applyOperatorField A hA C hCA (g.val (firstIndex j))
  let dₙ := fun n j => applyOperatorField (Aₙ n) (hAₙ n) C (hCₙ n)
    (Test.toLp 2 (Test.coordinateDerivative j (φ n)))
  have hq : Tendsto qₙ atTop (𝓝 q) :=
    ((hLip.continuous_compLp hF0).tendsto _).comp (ht0.comp hσ.tendsto_atTop)
  have hd (j : Fin 3) : Tendsto (fun n => dₙ n j) atTop (𝓝 (d j)) := by
    have hv : Tendsto (fun n =>
        Test.toLp 2 (Test.coordinateDerivative j (φ n))) atTop
        (𝓝 (g.val (firstIndex j))) := by
      have h := ((coordinate 1 (firstIndex j)).continuous.tendsto g).comp
        (ht.comp hσ.tendsto_atTop)
      change Tendsto (fun n => (ofTest 1 (φ n)).val (firstIndex j)) atTop
        (𝓝 (g.val (firstIndex j))) at h
      simpa only [ofTest_first_coordinate] using h
    exact tendsto_applyOperatorField Aₙ A hAₙ hA C hCₙ hCA hAlim _ _ hv
  have hFn (n : ℕ) : ContDiff ℝ 1 (fun x => F ((φ n).val x)) :=
    hF.comp ((φ n).val.smooth 1)
  have hsFn (n : ℕ) : HasCompactSupport (fun x => F ((φ n).val x)) :=
    (φ n).property.comp_left hF0
  have hqeq (n : ℕ) :
      (compactC1_memLp_two (hFn n) (hsFn n)).toLp
        (fun x => F ((φ n).val x)) = qₙ n := by
    apply Lp.ext
    filter_upwards [(compactC1_memLp_two (hFn n) (hsFn n)).coeFn_toLp,
      hLip.coeFn_compLp hF0 (Test.toLp 2 (φ n)),
      Test.toLp_ae 2 (φ n)] with x hx hq hφ
    rw [hx]
    change F ((φ n).val x) = hLip.compLp hF0 (Test.toLp 2 (φ n)) x
    rw [hq]
    change F ((φ n).val x) = F (Test.toLp 2 (φ n) x)
    rw [hφ]
  have hdeq (n : ℕ) (j : Fin 3) :
      (compactC1_coordinate_memLp_two (hFn n) (hsFn n) j).toLp
        (fun x => fderiv ℝ (fun y => F ((φ n).val y)) x (axis j)) = dₙ n j := by
    apply Lp.ext
    filter_upwards [(compactC1_coordinate_memLp_two (hFn n) (hsFn n) j).coeFn_toLp,
      applyOperatorField_ae (Aₙ n) (hAₙ n) C (hCₙ n)
        (Test.toLp 2 (Test.coordinateDerivative j (φ n))),
      Test.toLp_ae 2 (Test.coordinateDerivative j (φ n))]
      with x hx hd hφ
    change _ = dₙ n j x
    rw [hx]
    change _ = applyOperatorField (Aₙ n) (hAₙ n) C (hCₙ n)
      (Test.toLp 2 (Test.coordinateDerivative j (φ n))) x
    rw [hd]
    change fderiv ℝ (F ∘ (φ n).val) x (axis j) =
      fderiv ℝ F ((φ n).val x)
        (Test.toLp 2 (Test.coordinateDerivative j (φ n)) x)
    rw [hφ, Test.coordinateDerivative_apply]
    exact congrArg (fun L : ℝ³ →L[ℝ] ℂ => L (axis j))
      (fderiv_comp (x := x) (hFd ((φ n).val x))
        (((φ n).val.smooth 1).differentiable (by simp) x))
  have hweak (j : Fin 3) (ψ : Test) :
      ⟪Test.toLp 2 ψ, d j⟫_ℂ =
        -⟪Test.toLp 2 (Test.coordinateDerivative j ψ), q⟫_ℂ := by
    have he (n : ℕ) : ⟪Test.toLp 2 ψ, dₙ n j⟫_ℂ =
        -⟪Test.toLp 2 (Test.coordinateDerivative j ψ), qₙ n⟫_ℂ := by
      have h := compactC1_weakDerivative_inner (hFn n) (hsFn n) j ψ
      rw [hqeq, hdeq] at h
      exact h
    have hl : Tendsto (fun n => ⟪Test.toLp 2 ψ, dₙ n j⟫_ℂ) atTop
        (𝓝 ⟪Test.toLp 2 ψ, d j⟫_ℂ) := tendsto_const_nhds.inner (hd j)
    have hr : Tendsto (fun n =>
        -⟪Test.toLp 2 (Test.coordinateDerivative j ψ), qₙ n⟫_ℂ)
        atTop (𝓝 (-⟪Test.toLp 2 (Test.coordinateDerivative j ψ), q⟫_ℂ)) :=
      (tendsto_const_nhds.inner hq).neg
    have heq := funext he
    rw [heq] at hl
    exact tendsto_nhds_unique hl hr
  refine ⟨firstOrderOfWeakDerivatives q d hweak, ?_, ?_⟩
  · change firstOrderCoordinates q d (MultiIndex.zero 1) =ᵐ[volume] _
    rw [firstOrderCoordinates_zero]
    exact hLip.coeFn_compLp hF0 _
  · intro j
    change firstOrderCoordinates q d (firstIndex j) =ᵐ[volume] _
    rw [firstOrderCoordinates_first]
    exact applyOperatorField_ae A hA C hCA _

end StrongCoupling.Analysis.Sobolev

end
