module

public import MathPhys.Analysis.Measure.Multiplier
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import StrongCoupling.Analysis.Riesz
public import StrongCoupling.Analysis.Sobolev
public import StrongCoupling.Analysis.Sobolev.Algebra
public import StrongCoupling.Analysis.Sobolev.ChainRule
public import StrongCoupling.Analysis.Sobolev.Core
public import StrongCoupling.Analysis.Sobolev.Cutoff
public import StrongCoupling.Analysis.Sobolev.Derivatives
public import StrongCoupling.Analysis.Sobolev.Embedding
public import StrongCoupling.Analysis.Sobolev.Identities
public import StrongCoupling.Analysis.Sobolev.Leibniz
public import StrongCoupling.Analysis.Sobolev.Mollification
public import StrongCoupling.Analysis.Sobolev.Multiplication
public import StrongCoupling.Analysis.Sobolev.ProductEstimate
public import StrongCoupling.Analysis.Sobolev.ProductRule
public import StrongCoupling.Analysis.Sobolev.Test
public import StrongCoupling.Analysis.Sobolev.WeakGraph
public import StrongCoupling.Analysis.Sobolev.WeightedNorm
public import StrongCoupling.Analysis.Sobolev.Weights

/-!
# Products with finite Sobolev regularity
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2
open StrongCoupling.Analysis.Sobolev StrongCoupling.Analysis.Riesz

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open MeasureTheory Filter
open scoped Topology ContDiff InnerProductSpace
namespace StrongCoupling.Analysis.Sobolev
local notation "E" => ℝ³

/-- No smoothness beyond C¹ is required in this extension of weak testing. -/
theorem weak_coordinate_identity_compact_c1 (j : Fin 3) (u v : L²₃)
    (hweak : ∀ φ : Test, ⟪Test.toLp 2 φ, v⟫_ℂ =
      -⟪Test.toLp 2 (Test.coordinateDerivative j φ), u⟫_ℂ)
    {f : E → ℂ} (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f) :
    ⟪(compactC1_memLp_two hf hs).toLp f, v⟫_ℂ =
      -⟪(compactC1_coordinate_memLp_two hf hs j).toLp
        (fun x => fderiv ℝ f x (axis j)), u⟫_ℂ := by
  let Ψ := ofCompactC1 hf hs
  obtain ⟨_, _, φ, _, _, _, ht⟩ := exists_test_approximation 1 Ψ
  have hzero := ((coordinate 1 (MultiIndex.zero 1)).continuous.tendsto Ψ).comp ht
  have hfirst := ((coordinate 1 (firstIndex j)).continuous.tendsto Ψ).comp ht
  change Tendsto (fun n => (ofTest 1 (φ n)).val (MultiIndex.zero 1)) atTop
    (𝓝 (Ψ.val (MultiIndex.zero 1))) at hzero
  change Tendsto (fun n => (ofTest 1 (φ n)).val (firstIndex j)) atTop
    (𝓝 (Ψ.val (firstIndex j))) at hfirst
  simp only [ofTest_zeroth, Ψ, ofCompactC1_zeroth] at hzero
  simp only [ofTest_first_coordinate, Ψ, ofCompactC1_first] at hfirst
  have hl := hzero.inner (𝕜 := ℂ) (tendsto_const_nhds (x := v))
  have hr := (hfirst.inner (𝕜 := ℂ) (tendsto_const_nhds (x := u))).neg
  have he : (fun n => ⟪Test.toLp 2 (φ n), v⟫_ℂ) =ᶠ[atTop]
      (fun n => -⟪Test.toLp 2 (Test.coordinateDerivative j (φ n)), u⟫_ℂ) :=
    Eventually.of_forall fun n => hweak (φ n)
  exact tendsto_nhds_unique (hl.congr' he) hr

private lemma bounded_star_bound {b : E → ℂ} {C : ℝ}
    (hC : ∀ᵐ x ∂volume, ‖b x‖ ≤ C) : ∀ᵐ x ∂volume, ‖star (b x)‖ ≤ C := by
  filter_upwards [hC] with x hx
  simpa only [norm_star] using hx

private lemma inner_bounded_star (b : E → ℂ) (hb : Measurable b) {C : ℝ}
    (hC : ∀ᵐ x ∂volume, ‖b x‖ ≤ C) (φ u : L²₃) :
    ⟪boundedMultiplier (fun x => star (b x)) (Complex.conjCLE.continuous.measurable.comp hb) (bounded_star_bound hC) φ, u⟫_ℂ =
      ⟪φ, boundedMultiplier b hb hC u⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [boundedMultiplier_ae (fun x => star (b x)) (Complex.conjCLE.continuous.measurable.comp hb) (bounded_star_bound hC) φ,
    boundedMultiplier_ae b hb hC u] with x hs hv
  rw [← hs, ← hv]
  simp; ring

/-- The represented product identity with exactly C¹ coefficient regularity.
This removes the infinite-smoothness prerequisite of the older test adapter. -/
theorem weak_coordinate_product_rule_c1 (j : Fin 3) (b : E → ℂ)
    (hb : ContDiff ℝ 1 b) {C D : ℝ}
    (hC : ∀ᵐ x ∂volume, ‖b x‖ ≤ C)
    (hD : ∀ᵐ x ∂volume, ‖coordinateCoefficientDerivative b j x‖ ≤ D)
    (u v : L²₃)
    (hweak : ∀ φ : Test, ⟪Test.toLp 2 φ, v⟫_ℂ =
      -⟪Test.toLp 2 (Test.coordinateDerivative j φ), u⟫_ℂ) :
    ∀ φ : Test,
      ⟪Test.toLp 2 φ,
        boundedMultiplier b hb.continuous.measurable hC v +
          boundedMultiplier (coordinateCoefficientDerivative b j)
            ((hb.continuous_fderiv (by simp)).clm_apply continuous_const).measurable hD u⟫_ℂ =
      -⟪Test.toLp 2 (Test.coordinateDerivative j φ),
        boundedMultiplier b hb.continuous.measurable hC u⟫_ℂ := by
  intro φ
  let db := coordinateCoefficientDerivative b j
  have hdb : Measurable db := ((hb.continuous_fderiv (by simp)).clm_apply continuous_const).measurable
  let B : L²₃ →L[ℂ] L²₃ := boundedMultiplier b hb.continuous.measurable hC
  let Bs : L²₃ →L[ℂ] L²₃ := boundedMultiplier (fun x => star (b x)) (Complex.conjCLE.continuous.measurable.comp hb.continuous.measurable) (bounded_star_bound hC)
  let Ds : L²₃ →L[ℂ] L²₃ := boundedMultiplier (fun x => star (db x)) (Complex.conjCLE.continuous.measurable.comp hdb) (bounded_star_bound hD)
  let ψ : E → ℂ := fun x => star (b x) * φ.val x
  have hstar : ContDiff ℝ 1 (fun x => star (b x)) := Complex.conjCLE.contDiff.comp hb
  have hψ : ContDiff ℝ 1 ψ := hstar.mul (φ.val.smooth 1)
  have hsψ : HasCompactSupport ψ := φ.property.mul_left
  have hdψ (x : E) : fderiv ℝ ψ x (axis j) =
      star (db x) * φ.val x + star (b x) * (Test.coordinateDerivative j φ).val x := by
    have hb' : DifferentiableAt ℝ b x := (hb.differentiable (by simp)) x
    have hφ' : DifferentiableAt ℝ φ.val x := φ.val.differentiableAt
    have hd := hb'.hasFDerivAt.star.mul hφ'.hasFDerivAt
    have he := congrArg (fun T : E →L[ℝ] ℂ => T (axis j)) hd.fderiv
    change fderiv ℝ ψ x (axis j) =
      star (b x) * fderiv ℝ φ.val x (axis j) +
        φ.val x * star (fderiv ℝ b x (axis j)) at he
    rw [he]
    change _ = star (fderiv ℝ b x (axis j)) * φ.val x +
      star (b x) * fderiv ℝ φ.val x (axis j)
    ring
  have he0 : (compactC1_memLp_two hψ hsψ).toLp ψ = Bs (Test.toLp 2 φ) := by
    apply Lp.ext
    filter_upwards [(compactC1_memLp_two hψ hsψ).coeFn_toLp,
      Test.toLp_ae 2 φ,
      boundedMultiplier_ae (fun x => star (b x)) (Complex.conjCLE.continuous.measurable.comp hb.continuous.measurable)
        (bounded_star_bound hC) (Test.toLp 2 φ)] with x hψx hφx hbx
    change star (b x) * Test.toLp 2 φ x = Bs (Test.toLp 2 φ) x at hbx
    change _ = Bs (Test.toLp 2 φ) x
    exact hψx.trans ((congrArg (fun z : ℂ => star (b x) * z) hφx).symm.trans hbx)
  have he1 : (compactC1_coordinate_memLp_two hψ hsψ j).toLp
      (fun x => fderiv ℝ ψ x (axis j)) =
        Ds (Test.toLp 2 φ) +
          Bs (Test.toLp 2 (Test.coordinateDerivative j φ)) := by
    apply Lp.ext
    filter_upwards [(compactC1_coordinate_memLp_two hψ hsψ j).coeFn_toLp,
      Test.toLp_ae 2 φ,
      Test.toLp_ae 2 (Test.coordinateDerivative j φ),
      boundedMultiplier_ae (fun x => star (db x)) (Complex.conjCLE.continuous.measurable.comp hdb) (bounded_star_bound hD) (Test.toLp 2 φ),
      boundedMultiplier_ae (fun x => star (b x)) (Complex.conjCLE.continuous.measurable.comp hb.continuous.measurable) (bounded_star_bound hC)
        (Test.toLp 2 (Test.coordinateDerivative j φ)),
      Lp.coeFn_add (Ds (Test.toLp 2 φ))
        (Bs (Test.toLp 2 (Test.coordinateDerivative j φ)))]
      with x hd hφx hdφx hdx hbx hadd
    change star (db x) * Test.toLp 2 φ x = Ds (Test.toLp 2 φ) x at hdx
    change star (b x) * Test.toLp 2 (Test.coordinateDerivative j φ) x =
      Bs (Test.toLp 2 (Test.coordinateDerivative j φ)) x at hbx
    simp only [Pi.add_apply] at hadd
    rw [hd, hdψ, hadd, ← hdx, ← hbx, hφx, hdφx]
  have hi := weak_coordinate_identity_compact_c1 j u v hweak hψ hsψ
  rw [he0, he1, inner_add_left] at hi
  dsimp only [Bs, Ds] at hi
  rw [inner_bounded_star b hb.continuous.measurable hC,
    inner_bounded_star db hdb hD, inner_bounded_star b hb.continuous.measurable hC] at hi
  change ⟪Test.toLp 2 φ, B v⟫_ℂ =
    -(⟪Test.toLp 2 φ, boundedMultiplier db hdb hD u⟫_ℂ +
      ⟪Test.toLp 2 (Test.coordinateDerivative j φ), B u⟫_ℂ) at hi
  change ⟪Test.toLp 2 φ, B v + boundedMultiplier db hdb hD u⟫_ℂ =
    -⟪Test.toLp 2 (Test.coordinateDerivative j φ), B u⟫_ℂ
  rw [inner_add_right, hi]
  ring

end StrongCoupling.Analysis.Sobolev

end

section

open MeasureTheory Filter
namespace StrongCoupling.Analysis.Sobolev

lemma polynomialWeight_mono {n m : ℕ} (hnm : n ≤ m)
    (k : ℝ³) :
    polynomialWeight n k ≤ polynomialWeight m k := by
  apply (sq_le_sq₀ (polynomialWeight_nonneg n k) (polynomialWeight_nonneg m k)).mp
  rw [polynomialWeight_sq, polynomialWeight_sq]
  exact pow_le_pow_right₀ (by nlinarith [sq_nonneg ‖k‖]) hnm

lemma memLp_weightedFourier_of_order_le {n m : ℕ} (hnm : n ≤ m)
    (g : WeakSpace m) :
    MemLp (weightedFourier n (g.val (MultiIndex.zero m))) 2
      (volume : Measure ℝ³) := by
  apply (memLp_weightedFourier_of_graph g).of_le_mul (c := 1)
    (aestronglyMeasurable_weightedFourier n _)
  filter_upwards [] with k
  change ‖(polynomialWeight n k : ℂ) *
      (physicalFourier ℝ³ ℂ) (g.val (MultiIndex.zero m)) k‖ ≤
    1 * ‖(polynomialWeight m k : ℂ) *
      (physicalFourier ℝ³ ℂ) (g.val (MultiIndex.zero m)) k‖
  rw [one_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (polynomialWeight_nonneg n k),
    Real.norm_of_nonneg (polynomialWeight_nonneg m k)]
  exact mul_le_mul_of_nonneg_right (polynomialWeight_mono hnm k) (norm_nonneg _)

/-- Every lower order is represented in its original graph by the same
L² electron class. This is the even-to-all-orders bootstrap adapter. -/
theorem exists_weakSpace_of_order_le {n m : ℕ} (hnm : n ≤ m)
    (g : WeakSpace m) :
    ∃ h : WeakSpace n,
      h.val (MultiIndex.zero n) = g.val (MultiIndex.zero m) :=
  (exists_weakSpace_iff_weightedFourier n _).mpr
    (memLp_weightedFourier_of_order_le hnm g)

end StrongCoupling.Analysis.Sobolev

end

section

open MeasureTheory Filter
namespace StrongCoupling.Analysis.Sobolev

lemma product_comm {m : ℕ} (hm : 2 ≤ m) (u v : WeakSpace m) :
    product hm u v = product hm v u := by
  apply weakSpace_zeroth_injective m
  apply Lp.ext
  filter_upwards [product_zeroth_ae hm u v,
    product_zeroth_ae hm v u] with x huv hvu
  rw [huv, hvu]
  exact mul_comm _ _

lemma product_add_left {m : ℕ} (hm : 2 ≤ m)
    (u v w : WeakSpace m) :
    product hm (u + v) w = product hm u w + product hm v w := by
  apply weakSpace_zeroth_injective m
  change (product hm (u + v) w).val (MultiIndex.zero m) =
    (product hm u w).val (MultiIndex.zero m) +
      (product hm v w).val (MultiIndex.zero m)
  apply Lp.ext
  filter_upwards [product_zeroth_ae hm (u + v) w,
    product_zeroth_ae hm u w, product_zeroth_ae hm v w,
    Lp.coeFn_add (u.val (MultiIndex.zero m)) (v.val (MultiIndex.zero m)),
    Lp.coeFn_add ((product hm u w).val (MultiIndex.zero m))
      ((product hm v w).val (MultiIndex.zero m))]
    with x huv hu hv hsum hprod
  simp only [Pi.add_apply] at hsum hprod
  rw [huv, hprod, hu, hv]
  change (u.val (MultiIndex.zero m) + v.val (MultiIndex.zero m)) x *
    w.val (MultiIndex.zero m) x = _
  rw [hsum]
  ring

lemma product_smul_left {m : ℕ} (hm : 2 ≤ m) (c : ℂ)
    (u v : WeakSpace m) :
    product hm (c • u) v = c • product hm u v := by
  apply weakSpace_zeroth_injective m
  change (product hm (c • u) v).val (MultiIndex.zero m) =
    c • (product hm u v).val (MultiIndex.zero m)
  apply Lp.ext
  filter_upwards [product_zeroth_ae hm (c • u) v,
    product_zeroth_ae hm u v,
    Lp.coeFn_smul c (u.val (MultiIndex.zero m)),
    Lp.coeFn_smul c ((product hm u v).val (MultiIndex.zero m))]
    with x hcu hu hscalar hprod
  simp only [Pi.smul_apply] at hscalar hprod
  rw [hcu, hprod, hu]
  change (c • u.val (MultiIndex.zero m)) x *
    v.val (MultiIndex.zero m) x = _
  rw [hscalar]
  simp only [smul_eq_mul]
  ring

lemma product_add_right {m : ℕ} (hm : 2 ≤ m)
    (u v w : WeakSpace m) :
    product hm u (v + w) = product hm u v + product hm u w := by
  rw [product_comm hm u (v + w), product_add_left,
    product_comm hm v u, product_comm hm w u]

lemma product_smul_right {m : ℕ} (hm : 2 ≤ m) (c : ℂ)
    (u v : WeakSpace m) :
    product hm u (c • v) = c • product hm u v := by
  rw [product_comm hm u (c • v), product_smul_left,
    product_comm hm v u]

/-- The graph multiplication is a bounded complex bilinear map. -/
theorem isBoundedBilinearMap_product {m : ℕ} (hm : 2 ≤ m) :
    IsBoundedBilinearMap ℂ (fun p : WeakSpace m × WeakSpace m =>
      product hm p.1 p.2) where
  add_left := product_add_left hm
  smul_left := product_smul_left hm
  add_right := product_add_right hm
  smul_right := product_smul_right hm
  bound := by
    refine ⟨testProductConstant m + 1, by
      linarith [testProductConstant_nonneg m], ?_⟩
    intro u v
    exact (product_norm_le hm u v).trans (by
      nlinarith [norm_nonneg u, norm_nonneg v, mul_nonneg (norm_nonneg u) (norm_nonneg v)])

 theorem continuous_sobolevProduct {m : ℕ} (hm : 2 ≤ m) :
    Continuous (fun p : WeakSpace m × WeakSpace m =>
      product hm p.1 p.2) :=
  (isBoundedBilinearMap_product hm).continuous

end StrongCoupling.Analysis.Sobolev

end

section

open MeasureTheory
namespace StrongCoupling.Analysis.Sobolev
variable {K X E : Type*} [RCLike K] [MeasurableSpace X]
  [MeasurableSpace K] [BorelSpace K] [NormedAddCommGroup E] [NormedSpace K E]
  {μ : Measure X}

/-- Almost-equal bounded coefficients give the identical represented operator. -/
theorem boundedMultiplier_eq_of_ae {a b : X → K} (ha : Measurable a) (hb : Measurable b)
    {C D : ℝ} (hC : ∀ᵐ x ∂μ, ‖a x‖ ≤ C) (hD : ∀ᵐ x ∂μ, ‖b x‖ ≤ D)
    (hab : a =ᵐ[μ] b) :
    boundedMultiplier (E := E) a ha hC = boundedMultiplier (E := E) b hb hD := by
  apply ContinuousLinearMap.ext
  intro u
  apply Lp.ext
  filter_upwards [boundedMultiplier_ae a ha hC u, boundedMultiplier_ae b hb hD u, hab]
    with x hau hbu hx
  rw [← hau, ← hbu, hx]

end StrongCoupling.Analysis.Sobolev

open MeasureTheory Finset
open scoped ContDiff InnerProductSpace
namespace StrongCoupling.Analysis.Sobolev
variable {m : ℕ}

lemma finiteContDiff_coefficientDerivative {b : ℝ³ → ℂ}
    (hb : ContDiff ℝ m b) (β : MultiIndex m) (k : ℕ)
    (horder : β.degree + k ≤ m) : ContDiff ℝ k (coefficientDerivative β b) := by
  exact coordinateWordDerivative_contDiff hb β.word k
    (by simpa only [MultiIndex.word_length] using horder)

lemma finiteCoefficient_measurable {b : ℝ³ → ℂ}
    (hb : ContDiff ℝ m b) (β : MultiIndex m) :
    Measurable (coefficientDerivative β b) :=
  (finiteContDiff_coefficientDerivative hb β 0
    (by simpa only [Nat.add_zero, MultiIndex.degree] using β.property)).continuous.measurable

lemma coordinate_coefficientDerivative_finite (β : MultiIndex m)
    {b : ℝ³ → ℂ} (hb : ContDiff ℝ m b) (j : Fin 3)
    (horder : β.degree + 1 ≤ m) :
    coordinateCoefficientDerivative (coefficientDerivative β b) j =
      coefficientDerivative (β.increment j horder) b := by
  have hp : (β.increment j horder).word.Perm (j :: β.word) :=
    (β.word_increment_perm j horder).trans (by simp)
  have hlen : (β.increment j horder).word.length ≤ m := by
    rw [MultiIndex.word_length, MultiIndex.degree_increment]
    exact horder
  exact (coordinateWordDerivative_perm hp hb hlen).symm

/-- Literal finite Leibniz coordinates, with natural coefficients and the bounded multiplier. -/
def finiteSobolevProductCoordinate (β : MultiIndex m) (b : ℝ³ → ℂ)
    (hb : ContDiff ℝ m b) (C : MultiIndex m → ℝ)
    (hC : ∀ γ : MultiIndex m, ∀ᵐ x ∂(volume : Measure ℝ³),
      ‖coefficientDerivative γ b x‖ ≤ C γ) (g : Ambient m) : L²₃ :=
  ∑ γ ∈ β.lowerBox, β.chooseCoeff γ •
    boundedMultiplier (coefficientDerivative γ b)
      (finiteCoefficient_measurable hb γ) (hC γ)
      (g (β.subIndex γ))

def finiteSobolevProductAmbient (b : ℝ³ → ℂ) (hb : ContDiff ℝ m b)
    (C : MultiIndex m → ℝ)
    (hC : ∀ γ : MultiIndex m, ∀ᵐ x ∂(volume : Measure ℝ³),
      ‖coefficientDerivative γ b x‖ ≤ C γ) (g : Ambient m) : Ambient m :=
  WithLp.toLp 2 (fun β => finiteSobolevProductCoordinate β b hb C hC g)

/-- First-order weak product identities and the finite-box Pascal recurrence give all
adjacent weak identities; the criterion then identifies the closed graph. -/
theorem finiteSobolevProductAmbient_mem (b : ℝ³ → ℂ) (hb : ContDiff ℝ m b)
    (C : MultiIndex m → ℝ)
    (hC : ∀ γ : MultiIndex m, ∀ᵐ x ∂(volume : Measure ℝ³),
      ‖coefficientDerivative γ b x‖ ≤ C γ)
    {g : Ambient m} (hg : g ∈ weakGraph m) :
    finiteSobolevProductAmbient b hb C hC g ∈ weakGraph m := by
  classical
  apply mem_weakGraph_of_adjacent_identities
  intro β j horder φ
  let H (γ δ : MultiIndex m) : L²₃ :=
    boundedMultiplier (coefficientDerivative γ b)
      (finiteCoefficient_measurable hb γ) (hC γ) (g δ)
  let L := innerSL ℂ (Test.toLp 2 φ)
  let K := innerSL ℂ (Test.toLp 2 (Test.coordinateDerivative j φ))
  have hweak (γ : {γ : MultiIndex m // γ ∈ β.lowerBox}) :
      L (H γ.val ((β.subIndex γ.val).increment j
          (MultiIndex.subIndex_increment_admissible β γ.val horder)) +
        H (γ.val.increment j (MultiIndex.increment_admissible γ.property horder))
          (β.subIndex γ.val)) = -K (H γ.val (β.subIndex γ.val)) := by
    have hγ : ContDiff ℝ 1 (coefficientDerivative γ.val b) :=
      finiteContDiff_coefficientDerivative hb γ.val 1
        (MultiIndex.increment_admissible γ.property horder)
    have hcoeff : coordinateCoefficientDerivative (coefficientDerivative γ.val b) j =
        coefficientDerivative
          (γ.val.increment j (MultiIndex.increment_admissible γ.property horder)) b :=
      coordinate_coefficientDerivative_finite (b := b) γ.val hb j
        (MultiIndex.increment_admissible γ.property horder)
    have hD : ∀ᵐ x ∂(volume : Measure ℝ³),
        ‖coordinateCoefficientDerivative (coefficientDerivative γ.val b) j x‖ ≤
          C (γ.val.increment j (MultiIndex.increment_admissible γ.property horder)) := by
      filter_upwards [hC
        (γ.val.increment j (MultiIndex.increment_admissible γ.property horder))] with x hx
      rw [congrFun hcoeff x]
      exact hx
    have hid := weak_coordinate_product_rule_c1 j (coefficientDerivative γ.val b)
      hγ (hC γ.val) hD
      (g (β.subIndex γ.val))
      (g ((β.subIndex γ.val).increment j
        (MultiIndex.subIndex_increment_admissible β γ.val horder)))
      (weakGraph_adjacent_identity hg (β.subIndex γ.val) j
        (MultiIndex.subIndex_increment_admissible β γ.val horder)) φ
    have hm := boundedMultiplier_eq_of_ae (E := ℂ)
      (μ := (volume : Measure ℝ³))
      ((hγ.continuous_fderiv (by simp)).clm_apply continuous_const).measurable
      (finiteCoefficient_measurable hb
        (γ.val.increment j (MultiIndex.increment_admissible γ.property horder)))
      hD (hC (γ.val.increment j (MultiIndex.increment_admissible γ.property horder)))
      (Filter.Eventually.of_forall (fun x => congrFun hcoeff x))
    rw [hm] at hid
    dsimp only [L, K, H]
    simp only [innerSL_apply_apply]
    exact hid
  change L (∑ γ ∈ (β.increment j horder).lowerBox,
      (β.increment j horder).chooseCoeff γ • H γ ((β.increment j horder).subIndex γ)) =
    -K (∑ γ ∈ β.lowerBox, β.chooseCoeff γ • H γ (β.subIndex γ))
  rw [MultiIndex.sum_chooseCoeff_increment β j horder H]
  rw [← Finset.sum_attach β.lowerBox (fun γ => β.chooseCoeff γ •
    H γ ((β.subIndex γ).increment j
      (MultiIndex.subIndex_increment_admissible β γ horder)))]
  rw [← Finset.sum_add_distrib]
  simp only [← nsmul_add]
  calc
    _ = ∑ γ ∈ β.lowerBox.attach, β.chooseCoeff γ.val •
        L (H γ.val ((β.subIndex γ.val).increment j
            (MultiIndex.subIndex_increment_admissible β γ.val horder)) +
          H (γ.val.increment j (MultiIndex.increment_admissible γ.property horder))
            (β.subIndex γ.val)) := by simp only [map_sum, map_nsmul]
    _ = ∑ γ ∈ β.lowerBox.attach, β.chooseCoeff γ.val • (-K (H γ.val (β.subIndex γ.val))) := by
      apply Finset.sum_congr rfl
      intro γ hγ
      rw [hweak γ]
    _ = _ := by
      rw [← Finset.sum_attach β.lowerBox (fun γ => β.chooseCoeff γ • H γ (β.subIndex γ))]
      simp only [map_sum, map_nsmul]
      simp only [smul_neg, Finset.sum_neg_distrib]

/-- A bounded finite-C^m coefficient acts in the weak Sobolev graph. -/
def finiteSobolevMultiplication (b : ℝ³ → ℂ) (hb : ContDiff ℝ m b)
    (C : MultiIndex m → ℝ)
    (hC : ∀ γ : MultiIndex m, ∀ᵐ x ∂(volume : Measure ℝ³),
      ‖coefficientDerivative γ b x‖ ≤ C γ) (g : WeakSpace m) : WeakSpace m :=
  ⟨finiteSobolevProductAmbient b hb C hC g.val, finiteSobolevProductAmbient_mem b hb C hC g.property⟩

/-- Each graph coordinate is the full admitted-order Leibniz sum. -/
theorem finiteSobolevMultiplication_coordinate (b : ℝ³ → ℂ) (hb : ContDiff ℝ m b)
    (C : MultiIndex m → ℝ)
    (hC : ∀ γ : MultiIndex m, ∀ᵐ x ∂(volume : Measure ℝ³),
      ‖coefficientDerivative γ b x‖ ≤ C γ)
    (g : WeakSpace m) (β : MultiIndex m) :
    (finiteSobolevMultiplication b hb C hC g).val β =
      ∑ γ ∈ β.lowerBox, β.chooseCoeff γ •
        boundedMultiplier (coefficientDerivative γ b)
          (finiteCoefficient_measurable hb γ) (hC γ)
          (g.val (β.subIndex γ)) := rfl

/-- The zeroth graph coordinate is the coefficient multiplier, not a new product class. -/
theorem finiteSobolevMultiplication_zeroth (b : ℝ³ → ℂ) (hb : ContDiff ℝ m b)
    (C : MultiIndex m → ℝ)
    (hC : ∀ γ : MultiIndex m, ∀ᵐ x ∂(volume : Measure ℝ³),
      ‖coefficientDerivative γ b x‖ ≤ C γ) (g : WeakSpace m) :
    (finiteSobolevMultiplication b hb C hC g).val (MultiIndex.zero m) =
      boundedMultiplier b hb.continuous.measurable (C := C (MultiIndex.zero m))
        (by simpa only [coefficientDerivative_zero] using hC (MultiIndex.zero m))
        (g.val (MultiIndex.zero m)) := by
  classical
  rw [finiteSobolevMultiplication_coordinate]
  simp only [MultiIndex.lowerBox_zero, Finset.sum_singleton,
    MultiIndex.chooseCoeff_self, one_nsmul, MultiIndex.subIndex_self,
    coefficientDerivative_zero]

/-- The constructed value represents the literal coefficient times the
original zeroth L² representative. -/
theorem finiteSobolevMultiplication_zeroth_ae (b : ℝ³ → ℂ)
    (hb : ContDiff ℝ m b) (C : MultiIndex m → ℝ)
    (hC : ∀ γ : MultiIndex m, ∀ᵐ x ∂(volume : Measure ℝ³),
      ‖coefficientDerivative γ b x‖ ≤ C γ) (g : WeakSpace m) :
    (finiteSobolevMultiplication b hb C hC g).val (MultiIndex.zero m) =ᵐ[volume]
      (fun x => b x * g.val (MultiIndex.zero m) x) := by
  rw [finiteSobolevMultiplication_zeroth]
  have hz : ∀ᵐ x ∂(volume : Measure ℝ³), ‖b x‖ ≤ C (MultiIndex.zero m) := by
    simpa only [coefficientDerivative_zero] using hC (MultiIndex.zero m)
  filter_upwards [boundedMultiplier_ae b hb.continuous.measurable hz
    (g.val (MultiIndex.zero m))] with x hx
  exact hx.symm

end StrongCoupling.Analysis.Sobolev

end
