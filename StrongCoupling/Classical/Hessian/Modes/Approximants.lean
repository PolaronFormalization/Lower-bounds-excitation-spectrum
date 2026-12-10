module

public import StrongCoupling.Analysis.Sobolev.Limits
public import StrongCoupling.Classical.Functional.Basic
public import StrongCoupling.Classical.Hessian.Modes.CompactIdentity
public import StrongCoupling.Classical.Hessian.Modes.PairIdentity
public import StrongCoupling.Classical.Hessian.Modes.RealForm

/-!
# Control of the two-point remainder

For a null vector, choose real tests converging in the form domain and almost
everywhere. Their nonlocal remainders tend to zero.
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
open scoped Topology
namespace StrongCoupling.Pekar

theorem halfSpaceGround_equality_core_sequence
    (n : ℝ³) (hn : ‖n‖ = 1)
    (v : HalfSpaceRealZeroBoundarySpace n)
    (hv : halfSpaceForm n hn v = 0) :
    ∃ (φ : ℕ → HalfSpaceCompactTest n) (σ : ℕ → ℕ),
      (∀ k x, ((φ k).val.val x).im = 0) ∧ StrictMono σ ∧
      (∀ᵐ x ∂((volume : Measure ℝ³).restrict
        (positiveNormalHalfSpace n)),
        Tendsto (fun k => (halfSpaceSobolevRestriction n
          (ofTest 1 (φ (σ k)).val))
            (MultiIndex.zero 1) x) atTop
          (𝓝 (v.val.val (MultiIndex.zero 1) x))) ∧
      Tendsto (fun k => unitLinearizedRealForm
        (oddRealTestExtension n (φ (σ k)))
        (oddRealTestExtension n (φ (σ k)))) atTop (𝓝 0) := by
  obtain ⟨φ, hreal, hφ⟩ := exists_halfSpaceRealCore_approximation n v
  let vk : ℕ → HalfSpaceRealZeroBoundarySpace n := fun k =>
    halfSpaceGround_realCorePoint n (φ k) (hreal k)
  have hvk : Tendsto vk atTop (𝓝 v) :=
    tendsto_subtype_rng.mpr (tendsto_subtype_rng.mpr hφ)
  have henergy : Tendsto (fun k => unitLinearizedRealForm
        (oddRealTestExtension n (φ k))
        (oddRealTestExtension n (φ k))) atTop (𝓝 0) := by
    have ht := (continuous_halfSpaceForm n hn).tendsto v |>.comp hvk
    have hm : Tendsto (fun k => 2 * halfSpaceForm n hn (vk k))
        atTop (𝓝 (2 * halfSpaceForm n hn v)) :=
      (continuous_const.mul continuous_id).tendsto _ |>.comp ht
    rw [hv, mul_zero] at hm
    convert hm using 1
    funext k
    rw [halfSpaceForm,
      realOddExtension_core n hn (φ k) (hreal k)]
    ring
  have hzero : Tendsto (fun k =>
      (halfSpaceSobolevRestriction n (ofTest 1 (φ k).val))
        (MultiIndex.zero 1)) atTop
      (𝓝 (v.val.val (MultiIndex.zero 1))) := by
    exact ((PiLp.proj (𝕜 := ℝ) 2
      (fun _ : MultiIndex 1 =>
        Lp ℂ 2 ((volume : Measure ℝ³).restrict
          (positiveNormalHalfSpace n)))
      (MultiIndex.zero 1)).continuous.tendsto v.val.val).comp hφ
  obtain ⟨σ, hσ, hpoint⟩ := exists_strictMono_tendsto_ae_of_tendsto_L2 hzero
  exact ⟨φ, σ, hreal, hσ, hpoint, henergy.comp hσ.tendsto_atTop⟩

end StrongCoupling.Pekar

end

section

open MeasureTheory Filter
open scoped Topology
namespace StrongCoupling.Pekar

theorem halfSpaceGround_equality_ae_sequence
    (n : ℝ³) (hn : ‖n‖ = 1)
    (v : HalfSpaceRealZeroBoundarySpace n)
    (hv : halfSpaceForm n hn v = 0) :
    ∃ (φ : ℕ → HalfSpaceCompactTest n) (σ : ℕ → ℕ),
      (∀ k x, ((φ k).val.val x).im = 0) ∧ StrictMono σ ∧
      (∀ᵐ x ∂((volume : Measure ℝ³).restrict
        (positiveNormalHalfSpace n)),
        Tendsto (fun k => (φ (σ k)).val.val x) atTop
          (𝓝 (v.val.val (MultiIndex.zero 1) x))) ∧
      Tendsto (fun k => unitLinearizedRealForm
        (oddRealTestExtension n (φ (σ k)))
        (oddRealTestExtension n (φ (σ k)))) atTop (𝓝 0) := by
  obtain ⟨φ, σ, hreal, hσ, hpoint, henergy⟩ :=
    halfSpaceGround_equality_core_sequence n hn v hv
  let μ : Measure ℝ³ :=
    (volume : Measure ℝ³).restrict (positiveNormalHalfSpace n)
  have hrep (k : ℕ) :
      (halfSpaceSobolevRestriction n (ofTest 1 (φ (σ k)).val))
        (MultiIndex.zero 1) =ᵐ[μ]
          (φ (σ k)).val.val := by
    change LpToLpRestrictCLM ℝ³ ℂ ℂ volume 2
      (positiveNormalHalfSpace n)
      ((ofTest 1 (φ (σ k)).val).val
        (MultiIndex.zero 1)) =ᵐ[μ] _
    rw [ofTest_zeroth]
    exact (LpToLpRestrictCLM_coeFn ℂ (positiveNormalHalfSpace n)
      (Test.toLp 2 (φ (σ k)).val)).trans
        (ae_restrict_of_ae (Test.toLp_ae 2 (φ (σ k)).val))
  have hall : ∀ᵐ x ∂μ, ∀ k : ℕ,
      (halfSpaceSobolevRestriction n (ofTest 1 (φ (σ k)).val))
        (MultiIndex.zero 1) x = (φ (σ k)).val.val x :=
    ae_all_iff.mpr hrep
  refine ⟨φ, σ, hreal, hσ, ?_, henergy⟩
  filter_upwards [hpoint, hall] with x hx hr
  have heq : (fun k => (φ (σ k)).val.val x) =
      (fun k => (halfSpaceSobolevRestriction n
        (ofTest 1 (φ (σ k)).val))
          (MultiIndex.zero 1) x) := funext fun k => (hr k).symm
  rw [heq]
  exact hx

end StrongCoupling.Pekar

end

section

open MeasureTheory
namespace StrongCoupling.Pekar

theorem halfSpaceGround_difference_pair_integrable
    (n : ℝ³) (hn : ‖n‖ = 1)
    (φ : HalfSpaceCompactTest n) :
    IntegrableOn (fun t : ℝ³ × ℝ³ =>
      halfSpaceModeKernel n t.1 t.2 *
        (halfSpaceModeRepresentative n t.1).re *
        (halfSpaceModeRepresentative n t.2).re *
        (halfSpaceGroundRatioFunction n φ t.1 -
          halfSpaceGroundRatioFunction n φ t.2) ^ 2)
      (positiveNormalHalfSpace n ×ˢ positiveNormalHalfSpace n)
      ((volume : Measure ℝ³).prod volume) := by
  let H := positiveNormalHalfSpace n
  let ν : Measure ℝ³ := volume.restrict H
  let p : ℝ³ → ℝ := fun x =>
    (halfSpaceModeRepresentative n x).re
  let f : ℝ³ → ℝ := fun x => (φ.val.val x).re
  let q := halfSpaceGroundSquareFunction n φ
  let z := halfSpaceGroundRatioFunction n φ
  let A : ℝ³ × ℝ³ → ℝ :=
    fun t => halfSpaceModeKernel n t.1 t.2 * q t.1 * p t.2
  let B : ℝ³ × ℝ³ → ℝ :=
    fun t => halfSpaceModeKernel n t.1 t.2 * p t.1 * q t.2
  let C : ℝ³ × ℝ³ → ℝ :=
    fun t => halfSpaceModeKernel n t.1 t.2 * f t.1 * f t.2
  let D : ℝ³ × ℝ³ → ℝ :=
    fun t => halfSpaceModeKernel n t.1 t.2 * p t.1 * p t.2 *
      (z t.1 - z t.2) ^ 2
  have hiA : Integrable A (ν.prod ν) := by
    rw [show ν.prod ν =
      ((volume : Measure ℝ³).prod volume).restrict (H ×ˢ H)
      from Measure.prod_restrict H H]
    exact halfSpaceGround_source_pair_integrable n hn φ
  have hiB : Integrable B (ν.prod ν) := by
    apply hiA.swap.congr
    filter_upwards [] with t
    dsimp only [Function.comp_apply, Prod.swap, A, B]
    rw [halfSpaceModeKernel_symmetric n t.2 t.1]
    ring
  have hiC : Integrable C (ν.prod ν) := by
    rw [show ν.prod ν =
      ((volume : Measure ℝ³).prod volume).restrict (H ×ˢ H)
      from Measure.prod_restrict H H]
    exact halfSpaceGround_compact_nonlocal_integrable n hn φ
  have he (t : ℝ³ × ℝ³)
      (ht : t ∈ H ×ˢ H) : D t = A t + B t - 2 * C t := by
    have hpx : p t.1 ≠ 0 := (halfSpaceModeRepresentative_pos n ht.1).ne'
    have hpy : p t.2 ≠ 0 := (halfSpaceModeRepresentative_pos n ht.2).ne'
    have hqx : q t.1 = p t.1 * z t.1 ^ 2 := by
      dsimp only [q, p, z, halfSpaceGroundSquareFunction,
        halfSpaceGroundRatioFunction]
      rw [ite_eq_left ht.1, ite_eq_left ht.1]
      field_simp [hpx]
    have hqy : q t.2 = p t.2 * z t.2 ^ 2 := by
      dsimp only [q, p, z, halfSpaceGroundSquareFunction,
        halfSpaceGroundRatioFunction]
      rw [ite_eq_left ht.2, ite_eq_left ht.2]
      field_simp [hpy]
    have hfx : z t.1 * p t.1 = f t.1 :=
      halfSpaceGroundRatio_mul_mode n φ t.1 ht.1
    have hfy : z t.2 * p t.2 = f t.2 :=
      halfSpaceGroundRatio_mul_mode n φ t.2 ht.2
    dsimp only [D, A, B, C]
    rw [hqx, hqy, ← hfx, ← hfy]
    ring
  change Integrable D
    (((volume : Measure ℝ³).prod volume).restrict (H ×ˢ H))
  rw [← Measure.prod_restrict]
  apply ((hiA.add hiB).sub (hiC.const_mul 2)).congr
  rw [show ν.prod ν =
    ((volume : Measure ℝ³).prod volume).restrict (H ×ˢ H)
    from Measure.prod_restrict H H]
  filter_upwards [ae_restrict_mem
    ((isOpen_affinePositiveHalfSpace n 0).measurableSet.prod
      (isOpen_affinePositiveHalfSpace n 0).measurableSet)] with t ht
  dsimp only [Pi.add_apply, Pi.sub_apply]
  exact (he t ht).symm

end StrongCoupling.Pekar

end

section

open MeasureTheory Filter
open scoped ENNReal
namespace StrongCoupling.Pekar

def halfSpaceGroundDifferenceKernel
    (n : ℝ³) (φ : HalfSpaceCompactTest n)
    (t : ℝ³ × ℝ³) : ℝ :=
  halfSpaceModeKernel n t.1 t.2 *
    (halfSpaceModeRepresentative n t.1).re *
    (halfSpaceModeRepresentative n t.2).re *
    (halfSpaceGroundRatioFunction n φ t.1 -
      halfSpaceGroundRatioFunction n φ t.2) ^ 2

theorem halfSpaceGround_differenceKernel_nonneg_ae
    (n : ℝ³) (hn : ‖n‖ = 1)
    (φ : HalfSpaceCompactTest n) :
    0 ≤ᵐ[((volume : Measure ℝ³).restrict
      (positiveNormalHalfSpace n)).prod
      ((volume : Measure ℝ³).restrict
        (positiveNormalHalfSpace n))]
      halfSpaceGroundDifferenceKernel n φ := by
  let H := positiveNormalHalfSpace n
  have hne : ∀ᵐ t : ℝ³ × ℝ³
      ∂((volume : Measure ℝ³).prod volume), t.1 ≠ t.2 := by
    apply (Measure.ae_prod_iff_ae_ae (isClosed_diagonal.measurableSet.compl)).mpr
    apply Eventually.of_forall
    intro x
    filter_upwards [ae_pos_inverse_distance x] with y hy
    intro he
    have heq : x = y := by simpa using he
    rw [heq] at hy
    simp at hy
  rw [show ((volume : Measure ℝ³).restrict H).prod
      ((volume : Measure ℝ³).restrict H) =
      ((volume : Measure ℝ³).prod volume).restrict (H ×ˢ H)
    from Measure.prod_restrict H H]
  filter_upwards [ae_restrict_mem
      ((isOpen_affinePositiveHalfSpace n 0).measurableSet.prod
        (isOpen_affinePositiveHalfSpace n 0).measurableSet),
    ae_restrict_of_ae hne] with t ht hxy
  have hk := (halfSpaceModeKernel_pos n hn ht.1 ht.2 hxy).le
  have hp := (halfSpaceModeRepresentative_pos n ht.1).le
  have hq := (halfSpaceModeRepresentative_pos n ht.2).le
  dsimp only [halfSpaceGroundDifferenceKernel]
  positivity

theorem halfSpaceGround_differenceKernel_integral_le_form
    (n : ℝ³) (hn : ‖n‖ = 1)
    (φ : HalfSpaceCompactTest n) :
    (∫ t, halfSpaceGroundDifferenceKernel n φ t
      ∂(((volume : Measure ℝ³).restrict
        (positiveNormalHalfSpace n)).prod
        ((volume : Measure ℝ³).restrict
          (positiveNormalHalfSpace n)))) ≤
      unitLinearizedRealForm (oddRealTestExtension n φ)
        (oddRealTestExtension n φ) := by
  let H := positiveNormalHalfSpace n
  let ν : Measure ℝ³ := volume.restrict H
  have hi : Integrable (halfSpaceGroundDifferenceKernel n φ) (ν.prod ν) := by
    rw [show ν.prod ν =
      ((volume : Measure ℝ³).prod volume).restrict (H ×ˢ H)
      from Measure.prod_restrict H H]
    exact halfSpaceGround_difference_pair_integrable n hn φ
  have he := halfSpaceGround_compact_realForm_identity n hn φ
  have hint : (∫ t, halfSpaceGroundDifferenceKernel n φ t ∂(ν.prod ν)) =
      ∫ x in H, ∫ y in H,
        halfSpaceGroundDifferenceKernel n φ (x, y) := by
    rw [integral_prod _ hi]
  rw [hint]
  dsimp only [halfSpaceGroundDifferenceKernel]
  have hg (j : Fin 3) : 0 ≤ ∫ x in H,
      ((halfSpaceModeRepresentative n x).re) ^ 2 *
        (fderiv ℝ (halfSpaceGroundRatioFunction n φ) x
          (axis j)) ^ 2 := by
    apply setIntegral_nonneg (isOpen_affinePositiveHalfSpace n 0).measurableSet
    intro x hx
    positivity
  have hsum : 0 ≤ ∑ j : Fin 3, ∫ x in H,
      ((halfSpaceModeRepresentative n x).re) ^ 2 *
        (fderiv ℝ (halfSpaceGroundRatioFunction n φ) x
          (axis j)) ^ 2 := Finset.sum_nonneg (fun j _ => hg j)
  linarith

theorem halfSpaceGround_differenceKernel_lintegral_le_form
    (n : ℝ³) (hn : ‖n‖ = 1)
    (φ : HalfSpaceCompactTest n) :
    (∫⁻ t, ENNReal.ofReal (halfSpaceGroundDifferenceKernel n φ t)
      ∂(((volume : Measure ℝ³).restrict
        (positiveNormalHalfSpace n)).prod
        ((volume : Measure ℝ³).restrict
          (positiveNormalHalfSpace n)))) ≤
      ENNReal.ofReal (unitLinearizedRealForm
        (oddRealTestExtension n φ)
        (oddRealTestExtension n φ)) := by
  let ν : Measure ℝ³ :=
    volume.restrict (positiveNormalHalfSpace n)
  have hi : Integrable (halfSpaceGroundDifferenceKernel n φ) (ν.prod ν) := by
    rw [show ν.prod ν =
      ((volume : Measure ℝ³).prod volume).restrict
        (positiveNormalHalfSpace n ×ˢ positiveNormalHalfSpace n)
      from Measure.prod_restrict (positiveNormalHalfSpace n) (positiveNormalHalfSpace n)]
    exact halfSpaceGround_difference_pair_integrable n hn φ
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (halfSpaceGround_differenceKernel_nonneg_ae n hn φ)]
  exact ENNReal.ofReal_le_ofReal
    (halfSpaceGround_differenceKernel_integral_le_form n hn φ)

end StrongCoupling.Pekar

end
