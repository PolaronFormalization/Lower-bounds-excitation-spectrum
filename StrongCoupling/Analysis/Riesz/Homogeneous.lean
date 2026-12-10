module

public import MathPhys.Analysis.Measure.Multiplier
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import StrongCoupling.Analysis.Riesz.Coulomb
public import StrongCoupling.Analysis.Riesz.Fourier
public import StrongCoupling.Analysis.Sobolev

/-!
# The homogeneous Sobolev completion and its realization in L⁶
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2
open StrongCoupling.Analysis.Sobolev

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open MeasureTheory
open scoped ENNReal NNReal InnerProductSpace
namespace StrongCoupling.Analysis.Riesz

local instance homogeneousSix : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩
private lemma sixFifths_coe : ((6 / 5 : ℝ≥0) : ℝ≥0∞) = (6 / 5 : ℝ≥0∞) := by
  rw [ENNReal.coe_div (by norm_num : (5 : ℝ≥0) ≠ 0)]
  norm_num

local instance homogeneousSixFifths : Fact (1 ≤ (6 / 5 : ℝ≥0∞)) := ⟨by
  rw [← sixFifths_coe]
  exact_mod_cast (show (1 : ℝ≥0) ≤ 6 / 5 by exact_mod_cast (show (1 : ℝ) ≤ 6 / 5 by norm_num))⟩
local instance homogeneousHolder : ENNReal.HolderTriple (6 / 5) 6 1 := by
  constructor
  rw [← sixFifths_coe, ← ENNReal.coe_inv (by norm_num : (6 / 5 : ℝ≥0) ≠ 0)]
  have h6 : ((6 : ℝ≥0) : ℝ≥0∞) = 6 := by norm_num
  rw [← h6, ← ENNReal.coe_inv (by norm_num : (6 : ℝ≥0) ≠ 0), ← ENNReal.coe_add]
  norm_num

lemma integrable_compactTest_pairing_six (φ : Test)
    (u : Lp ℂ 6 (volume : Measure ℝ³)) :
    Integrable (fun x => star (φ.val x) * u x) volume := by
  exact (φ.val.memLp (6 / 5) volume).star.integrable_mul (Lp.memLp u)

/-- The ordinary conjugate-first integral on the L⁶ carrier. -/
def compactTestPairingSixLinear (φ : Test) :
    Lp ℂ 6 (volume : Measure ℝ³) →ₗ[ℂ] ℂ where
  toFun u := ∫ x, star (φ.val x) * u x
  map_add' u v := by
    calc
      (∫ x, star (φ.val x) * (u + v) x) =
          ∫ x, star (φ.val x) * u x + star (φ.val x) * v x := by
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_add u v] with x hx
        simp only [hx, Pi.add_apply, mul_add]
      _ = _ := integral_add (integrable_compactTest_pairing_six φ u)
        (integrable_compactTest_pairing_six φ v)
  map_smul' c u := by
    calc
      (∫ x, star (φ.val x) * (c • u) x) =
          ∫ x, c * (star (φ.val x) * u x) := by
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_smul c u] with x hx
        simp only [hx, Pi.smul_apply, smul_eq_mul]
        ring
      _ = _ := integral_const_mul c _

lemma compactTestPairingSixLinear_norm_le (φ : Test)
    (u : Lp ℂ 6 (volume : Measure ℝ³)) :
    ‖compactTestPairingSixLinear φ u‖ ≤
      ‖Test.toLp (6 / 5) φ‖ * ‖u‖ := by
  have hφ := (φ.val.memLp (6 / 5) volume).star
  have hu := Lp.memLp u
  have hh := eLpNorm_smul_le_mul_eLpNorm (p := (6 / 5 : ℝ≥0∞))
    (q := (6 : ℝ≥0∞)) (r := (1 : ℝ≥0∞))
    hφ.aestronglyMeasurable hu.aestronglyMeasurable
  have he : ‖∫ x, star (φ.val x) * u x‖ₑ ≤
      eLpNorm φ.val (6 / 5) volume * eLpNorm u 6 volume := by
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    change eLpNorm (fun x => star (φ.val x) * u x) 1 volume ≤ _ at hh
    have hOne : eLpNorm (fun x => star (φ.val x) * u x) 1 volume =
        ∫⁻ x, ‖star (φ.val x) * u x‖ₑ := by
      exact eLpNorm_one_eq_lintegral_eNorm
        (f := fun x => star (φ.val x) * u x)
        (hφ.aestronglyMeasurable.mul hu.aestronglyMeasurable)
    rw [hOne, eLpNorm_star] at hh
    exact hh
  have hr := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (φ.val.memLp (6 / 5) volume).eLpNorm_ne_top hu.eLpNorm_ne_top) he
  have hnorm : ‖Test.toLp (6 / 5) φ‖ =
      (eLpNorm φ.val (6 / 5) volume).toReal := by
    rw [Lp.norm_def, eLpNorm_congr_ae (Test.toLp_ae (6 / 5) φ)]
  simpa only [compactTestPairingSixLinear, LinearMap.coe_mk, AddHom.coe_mk,
    toReal_eNorm, ENNReal.toReal_mul, hnorm, Lp.norm_def] using hr

/-- Hölder with exponents 6/5 and 6 makes the integral a bounded complex map. -/
def compactTestPairingSix (φ : Test) :
    Lp ℂ 6 (volume : Measure ℝ³) →L[ℂ] ℂ :=
  (compactTestPairingSixLinear φ).mkContinuous
    ‖Test.toLp (6 / 5) φ‖ (compactTestPairingSixLinear_norm_le φ)

@[simp] lemma compactTestPairingSix_apply (φ : Test)
    (u : Lp ℂ 6 (volume : Measure ℝ³)) :
    compactTestPairingSix φ u = ∫ x, star (φ.val x) * u x := rfl

/-- Agreement on L²∩L⁶ uses representatives; the first slot is conjugated. -/
lemma compactTestPairingSix_eq_inner (φ : Test)
    (u₂ : L²₃)
    (u₆ : Lp ℂ 6 (volume : Measure ℝ³))
    (hu : u₆ =ᵐ[volume] u₂) :
    compactTestPairingSix φ u₆ = ⟪Test.toLp 2 φ, u₂⟫_ℂ := by
  rw [compactTestPairingSix_apply, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hu, Test.toLp_ae 2 φ] with x hx hφ
  simp only [hx, hφ, RCLike.inner_apply', starRingEnd_apply]

/-- The derivative test functional appearing with a minus sign in the weak equation. -/
def compactDerivativePairingSix (j : Fin 3) (φ : Test) :
    Lp ℂ 6 (volume : Measure ℝ³) →L[ℂ] ℂ :=
  compactTestPairingSix (Test.coordinateDerivative j φ)

lemma compactDerivativePairingSix_eq_inner (j : Fin 3) (φ : Test)
    (u₂ : L²₃)
    (u₆ : Lp ℂ 6 (volume : Measure ℝ³))
    (hu : u₆ =ᵐ[volume] u₂) :
    compactDerivativePairingSix j φ u₆ =
      ⟪Test.toLp 2 (Test.coordinateDerivative j φ), u₂⟫_ℂ :=
  compactTestPairingSix_eq_inner _ _ _ hu

/-- The sign in the weak derivative identity agrees with the H¹ graph. -/
lemma sobolev_weak_gradient_pairing_six (g : WeakSpace 1)
    (j : Fin 3) (φ : Test) :
    ⟪Test.toLp 2 φ, g.val (firstIndex j)⟫_ℂ =
      -compactDerivativePairingSix j φ (toLpSix g) := by
  rw [compactDerivativePairingSix_eq_inner j φ _ _ (toLpSix_ae g)]
  exact weakGraph_adjacent_identity g.property (MultiIndex.zero 1) j
    (by simp [MultiIndex.degree, MultiIndex.zero]) φ

end StrongCoupling.Analysis.Riesz

end

section

open MeasureTheory Filter
open scoped Topology ENNReal InnerProductSpace
namespace StrongCoupling.Analysis.Riesz

local instance homogeneousSix2 : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- The three weak L² derivatives, with their Euclidean product norm. -/
def gradientMap : WeakSpace 1 →L[ℂ]
    PiLp 2 (fun _ : Fin 3 => L²₃) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 3 => L²₃)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun j => coordinate 1 (firstIndex j)))

@[simp] lemma gradientMap_apply (g : WeakSpace 1) (j : Fin 3) :
    gradientMap g j = g.val (firstIndex j) := rfl

lemma gradientMap_norm (g : WeakSpace 1) :
    ‖gradientMap g‖ = gradientNorm g := by
  change ‖gradientMap g‖ = Real.sqrt (∑ j : Fin 3, ‖gradientMap g j‖ ^ 2)
  rw [← PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => L²₃) (gradientMap g)]
  exact (Real.sqrt_sq (norm_nonneg _)).symm

/-- The existing H¹-to-L⁶ value operation is complex linear on AE classes. -/
def toLpSixLinear : WeakSpace 1 →ₗ[ℂ]
    Lp ℂ 6 (volume : Measure ℝ³) where
  toFun := toLpSix
  map_add' g h := by
    apply Lp.ext
    filter_upwards [toLpSix_ae (g + h), toLpSix_ae g,
      toLpSix_ae h, Lp.coeFn_add (toLpSix g) (toLpSix h),
      Lp.coeFn_add (g.val (MultiIndex.zero 1))
        (h.val (MultiIndex.zero 1))] with x he hg hh hadd hgh
    exact he.trans (hgh.trans (by
      simp only [Pi.add_apply] at hadd ⊢
      rw [← hg, ← hh]
      exact hadd.symm))
  map_smul' c g := by
    apply Lp.ext
    filter_upwards [toLpSix_ae (c • g), toLpSix_ae g,
      Lp.coeFn_smul c (toLpSix g),
      Lp.coeFn_smul c (g.val (MultiIndex.zero 1))] with x he hg hc hc0
    exact he.trans (hc0.trans (by simpa only [Pi.smul_apply, hg, RingHom.id_apply] using hc.symm))

lemma gradient_ker_le_value_ker :
    LinearMap.ker gradientMap.toLinearMap ≤ LinearMap.ker toLpSixLinear := by
  intro g hg
  apply LinearMap.mem_ker.mpr
  apply norm_eq_zero.mp
  change ‖toLpSix g‖ = 0
  have hzero : gradientMap g = 0 := LinearMap.mem_ker.mp hg
  have hz : gradientNorm g = 0 := by
    rw [← gradientMap_norm, hzero, norm_zero]
  exact le_antisymm (by simpa only [hz, mul_zero] using toLpSix_norm_le g)
    (norm_nonneg _)

/-- The gradient range before completion, using only the H¹ graph. -/
def gradientRange : Submodule ℂ (PiLp 2 (fun _ : Fin 3 => L²₃)) :=
  LinearMap.range gradientMap.toLinearMap

/-- The L⁶ value descends to gradients: the sharp inequality eliminates the kernel. -/
def gradientRangeValueLinear : gradientRange →ₗ[ℂ]
    Lp ℂ 6 (volume : Measure ℝ³) :=
  (gradientMap.toLinearMap.rangeRestrict.liftOfSurjective
    gradientMap.toLinearMap.surjective_rangeRestrict)
    ⟨toLpSixLinear, by
      intro g hg
      apply gradient_ker_le_value_ker
      exact LinearMap.mem_ker.mpr (congrArg Subtype.val (LinearMap.mem_ker.mp hg))⟩

lemma gradientRangeValueLinear_apply (g : WeakSpace 1) :
    gradientRangeValueLinear (gradientMap.toLinearMap.rangeRestrict g) =
      toLpSix g := by
  unfold gradientRangeValueLinear
  exact LinearMap.equivOfSurjective_apply
    (f := gradientMap.toLinearMap.rangeRestrict)
    (g := toLpSixLinear)
    gradientMap.toLinearMap.surjective_rangeRestrict _

lemma gradientRangeValueLinear_norm_le (q : gradientRange) :
    ‖gradientRangeValueLinear q‖ ≤ (4 / Real.sqrt 3) * ‖q‖ := by
  obtain ⟨g, hg⟩ := q.property
  have hq : gradientMap.toLinearMap.rangeRestrict g = q := Subtype.ext hg
  rw [← hq, gradientRangeValueLinear_apply]
  change ‖toLpSix g‖ ≤ (4 / Real.sqrt 3) * ‖gradientMap g‖
  rw [gradientMap_norm]
  exact toLpSix_norm_le g

/-- The sharply bounded value map on the gradient range. -/
def gradientRangeValue : gradientRange →L[ℂ]
    Lp ℂ 6 (volume : Measure ℝ³) :=
  gradientRangeValueLinear.mkContinuous (4 / Real.sqrt 3) gradientRangeValueLinear_norm_le

/-- The gradient closure equals the closure of compact-test gradients.
Thus this closure is precisely the source's gradient completion of the compact core. -/
lemma closure_range_compactTestGradient :
    closure (Set.range (fun φ : Test =>
      gradientMap (ofTest 1 φ))) =
    closure (gradientRange : Set (PiLp 2 (fun _ : Fin 3 => L²₃))) := by
  apply le_antisymm
  · apply closure_mono
    rintro _ ⟨φ, rfl⟩
    exact ⟨ofTest 1 φ, rfl⟩
  · apply closure_minimal
    · rintro _ ⟨g, rfl⟩
      obtain ⟨_, _, f, _, _, _, ht⟩ := exists_test_approximation 1 g
      exact mem_closure_of_tendsto (gradientMap.continuous.tendsto g |>.comp ht)
        (Eventually.of_forall (fun n => Set.mem_range_self (f n)))
    · exact isClosed_closure

end StrongCoupling.Analysis.Riesz

end

section

open MeasureTheory Filter
open scoped Topology ENNReal InnerProductSpace
namespace StrongCoupling.Analysis.Riesz

local instance homogeneousSix3 : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- The complete closed subspace of L² gradients. -/
abbrev HomogeneousSobolevSpace := gradientRange.topologicalClosure

/-- The dense norm-preserving inclusion of the gradient range. -/
def homogeneousGradientInclusion : gradientRange →ₗᵢ[ℂ] HomogeneousSobolevSpace where
  toLinearMap := Submodule.inclusion gradientRange.le_topologicalClosure
  norm_map' _ := rfl

lemma denseRange_homogeneousGradientInclusion : DenseRange homogeneousGradientInclusion := by
  exact (denseRange_inclusion_iff gradientRange.le_topologicalClosure).mpr
    (by intro q hq; exact hq)

/-- The closure is exactly the gradient completion of the original compact core. -/
lemma homogeneousSobolevSpace_coe :
    (gradientRange.topologicalClosure : Set (PiLp 2 (fun _ : Fin 3 => L²₃))) =
      closure (Set.range (fun φ : Test =>
        gradientMap (ofTest 1 φ))) :=
  closure_range_compactTestGradient.symm

/-- The unique continuous extension of the sharply bounded value map. -/
def homogeneousSobolevValue : HomogeneousSobolevSpace →L[ℂ]
    Lp ℂ 6 (volume : Measure ℝ³) :=
  gradientRangeValue.extend homogeneousGradientInclusion.toContinuousLinearMap

lemma homogeneousSobolevValue_inclusion (q : gradientRange) :
    homogeneousSobolevValue (homogeneousGradientInclusion q) = gradientRangeValue q := by
  exact gradientRangeValue.extend_eq denseRange_homogeneousGradientInclusion
    homogeneousGradientInclusion.isometry.isUniformInducing q

/-- The source constant survives completion in the gradient norm. -/
theorem homogeneousSobolevValue_norm_le (q : HomogeneousSobolevSpace) :
    ‖homogeneousSobolevValue q‖ ≤ (4 / Real.sqrt 3) * ‖q‖ := by
  refine denseRange_homogeneousGradientInclusion.induction_on q
    (isClosed_le homogeneousSobolevValue.continuous.norm
      (continuous_const.mul continuous_norm)) ?_
  intro r
  rw [homogeneousSobolevValue_inclusion, homogeneousGradientInclusion.norm_map]
  exact gradientRangeValueLinear_norm_le r

/-- The completed gradient coordinates, as L² classes. -/
def homogeneousSobolevGradientCoordinate (j : Fin 3) :
    HomogeneousSobolevSpace →L[ℂ] L²₃ :=
  (PiLp.proj 2 (fun _ : Fin 3 => L²₃) j).comp
    gradientRange.topologicalClosure.subtypeL

@[simp] lemma homogeneousSobolevGradientCoordinate_apply (j : Fin 3)
    (q : HomogeneousSobolevSpace) : homogeneousSobolevGradientCoordinate j q = q.val j := rfl

/-- Completed coordinates are the weak gradient of the L⁶ value. Hölder
6/5–6 and L² duality justify passage from the dense range to its completion. -/
theorem homogeneousSobolev_weak_gradient (q : HomogeneousSobolevSpace)
    (j : Fin 3) (φ : Test) :
    ⟪Test.toLp 2 φ, q.val j⟫_ℂ =
      -compactDerivativePairingSix j φ (homogeneousSobolevValue q) := by
  have hc : IsClosed {q : HomogeneousSobolevSpace |
      ⟪Test.toLp 2 φ, homogeneousSobolevGradientCoordinate j q⟫_ℂ =
      -compactDerivativePairingSix j φ (homogeneousSobolevValue q)} :=
    isClosed_eq
      ((innerSL ℂ (Test.toLp 2 φ)).continuous.comp
        (homogeneousSobolevGradientCoordinate j).continuous)
      (((compactDerivativePairingSix j φ).continuous.comp homogeneousSobolevValue.continuous).neg)
  refine denseRange_homogeneousGradientInclusion.induction_on q hc ?_
  intro r
  obtain ⟨g, hg⟩ := r.property
  have hr : gradientMap.toLinearMap.rangeRestrict g = r := Subtype.ext hg
  rw [homogeneousSobolevValue_inclusion, ← hr]
  change ⟪Test.toLp 2 φ, gradientMap g j⟫_ℂ =
    -compactDerivativePairingSix j φ
      (gradientRangeValueLinear (gradientMap.toLinearMap.rangeRestrict g))
  rw [gradientRangeValueLinear_apply]
  exact sobolev_weak_gradient_pairing_six g j φ

/-- The value map has no invisible constants: a zero L⁶ value has zero gradient. -/
theorem homogeneousSobolevValue_injective : Function.Injective homogeneousSobolevValue := by
  intro q r hqr
  apply Subtype.ext
  apply WithLp.ofLp_injective 2
  funext j
  apply (Test.denseRange_toLp 2 (by norm_num)).eq_of_inner_right ℂ
  intro φ
  rw [homogeneousSobolev_weak_gradient, homogeneousSobolev_weak_gradient, hqr]

lemma homogeneousSobolevValue_eq_zero_iff (q : HomogeneousSobolevSpace) :
    homogeneousSobolevValue q = 0 ↔ q = 0 := by
  constructor
  · intro h
    apply homogeneousSobolevValue_injective
    simpa only [map_zero] using h
  · rintro rfl
    exact map_zero _

end StrongCoupling.Analysis.Riesz

end

section

open MeasureTheory
open scoped ENNReal
namespace StrongCoupling.Analysis.Riesz

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [ENNReal.HolderConjugate p q]

def conjugatePairing (g : Lp ℂ p μ) : Lp ℂ q μ →L[ℂ] ℂ :=
  (ContinuousLinearMap.mul ℂ ℂ).lpPairing μ p q (star g)

theorem conjugatePairing_apply (g : Lp ℂ p μ) (u : Lp ℂ q μ) :
    conjugatePairing g u = ∫ x, star (g x) * u x ∂μ := by
  rw [conjugatePairing, ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_star g] with x hx
  change (star g) x * u x = _
  rw [hx]
  rfl

omit [Fact (1 ≤ p)] [Fact (1 ≤ q)] [ENNReal.HolderConjugate p q] in
theorem integrable_conjugatePairing [Fact (1 ≤ p)] [Fact (1 ≤ q)] [ENNReal.HolderConjugate p q]
    (g : Lp ℂ p μ) (u : Lp ℂ q μ) :
    Integrable (fun x => star (g x) * u x) μ :=
  (Lp.memLp g).star.integrable_mul (Lp.memLp u)

omit [Fact (1 ≤ p)] in
private lemma norm_star_class (g : Lp ℂ p μ) : ‖star g‖ = ‖g‖ := by
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (Lp.coeFn_star g), eLpNorm_star]

theorem norm_conjugatePairing_apply_le (g : Lp ℂ p μ) (u : Lp ℂ q μ) :
    ‖conjugatePairing g u‖ ≤ ‖g‖ * ‖u‖ := by
  let B := ContinuousLinearMap.mul ℂ ℂ
  have he : conjugatePairing g u = L1.integral (B.holder 1 (star g) u) := by
    rw [conjugatePairing, ContinuousLinearMap.lpPairing_eq_integral, L1.integral_eq_integral]
    apply integral_congr_ae
    exact (B.coeFn_holder (star g) u).symm
  rw [he]
  calc
    _ ≤ ‖B.holder 1 (star g) u‖ := L1.norm_integral_le _
    _ ≤ ‖B‖ * ‖star g‖ * ‖u‖ := B.norm_holder_apply_apply_le (star g) u
    _ ≤ 1 * ‖star g‖ * ‖u‖ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_mul_le ℂ ℂ) (norm_nonneg _))
      (norm_nonneg _)
    _ = _ := by rw [one_mul, norm_star_class]

theorem norm_conjugatePairing_le (g : Lp ℂ p μ) :
    ‖(conjugatePairing g : Lp ℂ q μ →L[ℂ] ℂ)‖ ≤ ‖g‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (norm_conjugatePairing_apply_le g)

end StrongCoupling.Analysis.Riesz

end
