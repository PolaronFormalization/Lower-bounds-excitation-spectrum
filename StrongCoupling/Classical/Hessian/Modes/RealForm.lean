module

public import StrongCoupling.Analysis.Sobolev.OddExtension
public import StrongCoupling.Classical.Functional.Basic
public import StrongCoupling.Classical.Hessian.Modes.CompactIdentity
public import StrongCoupling.Classical.Hessian.Modes.FormContinuity
public import StrongCoupling.Classical.Hessian.Modes.Ratios
public import StrongCoupling.Classical.Hessian.Modes.RealCore

/-!
# Positivity on the real zero-boundary space

Extend the compact-test identity by density and continuity of odd extension. This
proves nonnegativity for every real zero-boundary function.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2
open StrongCoupling.Analysis.Sobolev StrongCoupling.Analysis.Riesz

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open MeasureTheory Filter Set
namespace StrongCoupling.Pekar

theorem halfSpaceRealZeroBoundary_coordinate_ae
    (n : ℝ³) (v : HalfSpaceRealZeroBoundarySpace n)
    (β : MultiIndex 1) :
    ∀ᵐ x ∂((volume : Measure ℝ³).restrict
      (positiveNormalHalfSpace n)), (v.val.val β x).im = 0 := by
  have hv := congrArg (fun w : HalfSpaceSobolevAmbient n => w β) v.property
  have hp := halfSpaceRealProjection_coordinate_ae n v.val.val β
  rw [hv] at hp
  filter_upwards [hp] with x hx
  have hi := congrArg Complex.im hx
  simpa only [Complex.ofReal_im] using hi

theorem exists_halfSpaceRealZeroExtension
    (n : ℝ³) (hn : ‖n‖ = 1)
    (v : HalfSpaceRealZeroBoundarySpace n) :
    ∃ u : RealWeakSpace 1,
      (∀ β : MultiIndex 1,
        u.val β =ᵐ[volume]
          (positiveNormalHalfSpace n).indicator (v.val.val β)) ∧
      halfSpaceSobolevRestriction n (RealWeakSpace.toComplex u) =
        v.val.val := by
  obtain ⟨u, hu, hres⟩ := exists_halfSpaceZeroExtension n hn v.val
  have hreal (β : MultiIndex 1) :
      ∀ᵐ x ∂volume, (u.val β x).im = 0 := by
    have hinside := (ae_restrict_iff'
      (isOpen_affinePositiveHalfSpace n 0).measurableSet).mp
        (halfSpaceRealZeroBoundary_coordinate_ae n v β)
    filter_upwards [hu β, hinside] with x hx hi
    rw [hx]
    by_cases hmem : x ∈ positiveNormalHalfSpace n
    · rw [indicator_of_mem hmem]
      exact hi hmem
    · rw [indicator_of_notMem hmem]
      exact Complex.zero_im
  have hgraph : u.val ∈ realWeakGraph 1 := by
    apply (mem_realWeakGraph_iff u.val).mpr
    refine ⟨u.property, ?_⟩
    intro β
    apply Lp.ext
    filter_upwards [l2Conjugation_ae (u.val β), hreal β] with x hx hi
    rw [hx]
    apply Complex.ext <;> simp only [Complex.star_def,
      Complex.conj_re, Complex.conj_im, hi, neg_zero]
  let ur : RealWeakSpace 1 := ⟨u.val, hgraph⟩
  refine ⟨ur, ?_, ?_⟩
  · exact hu
  · exact hres

end StrongCoupling.Pekar

end

section

open MeasureTheory
namespace StrongCoupling.Pekar

theorem oddRealTestExtension_eq_compactOdd
    (n : ℝ³) (φ : HalfSpaceCompactTest n) :
    RealWeakSpace.toComplex (oddRealTestExtension n φ) =
      ofTest 1
        (compactHalfSpaceOddExtension n (realHalfSpaceTest n φ)) := by
  change ofTest 1
    (Test.ofRealFunction (oddRealTest n φ)
      (oddRealTest_smooth n φ)
      (oddRealTest_compact n φ)) = _
  congr 1
  ext x
  rw [Test.ofRealFunction_apply]
  simp only [oddRealTest, realHalfSpaceTest_apply,
    compactHalfSpaceOddExtension, Test.add_apply,
    Test.smul_apply, Test.compOrthogonal_apply,
    Complex.add_re, Complex.mul_re]
  simp only [Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im,
    neg_mul, one_mul, zero_mul, sub_eq_add_neg]
  push_cast
  ring

theorem oddRealTestExtension_restrict
    (n : ℝ³) (hn : ‖n‖ = 1)
    (φ : HalfSpaceCompactTest n) :
    halfSpaceSobolevRestriction n
      (RealWeakSpace.toComplex (oddRealTestExtension n φ)) =
      halfSpaceSobolevRestriction n
        (ofTest 1 (realHalfSpaceTest n φ).val) := by
  rw [oddRealTestExtension_eq_compactOdd]
  exact halfSpaceSobolevRestriction_compactHalfSpaceOddExtension n hn
    (realHalfSpaceTest n φ)

end StrongCoupling.Pekar

end

section

open MeasureTheory Filter
open scoped Topology
namespace StrongCoupling.Pekar

private theorem realCompactTest_projection_eq
    (n : ℝ³) (φ : HalfSpaceCompactTest n)
    (hφ : ∀ x, (φ.val.val x).im = 0) :
    realHalfSpaceTest n φ = φ := by
  apply Subtype.ext
  ext x
  rw [realHalfSpaceTest_apply]
  apply Complex.ext
  · simp
  · simp [hφ x]

theorem halfSpaceGround_oddInverse_real
    (n : ℝ³) (hn : ‖n‖ = 1)
    (v : HalfSpaceRealZeroBoundarySpace n) :
    (((oddHalfSpaceEquiv n hn).symm v.val).val).val ∈
      realWeakGraph 1 := by
  obtain ⟨φ, hreal, hφ⟩ := exists_halfSpaceRealCore_approximation n v
  let vk : ℕ → HalfSpaceZeroBoundarySpace n := fun k =>
    ⟨halfSpaceSobolevRestriction n (ofTest 1 (φ k).val),
      halfSpaceCompactTest_mem_zeroBoundaryGraph n (φ k)⟩
  have hvk : Tendsto vk atTop (𝓝 v.val) :=
    tendsto_subtype_rng.mpr hφ
  let gk : ℕ → ↥(oddSobolevGraph n) := fun k =>
    ⟨RealWeakSpace.toComplex (oddRealTestExtension n (φ k)),
      (mem_oddSobolevGraph_iff n _).mpr
        (oddRealTestExtension_odd n (φ k))⟩
  have hrestrict (k : ℕ) : oddSobolevRestriction n hn (gk k) = vk k := by
    apply Subtype.ext
    change halfSpaceSobolevRestriction n
      (RealWeakSpace.toComplex (oddRealTestExtension n (φ k))) =
      halfSpaceSobolevRestriction n (ofTest 1 (φ k).val)
    rw [oddRealTestExtension_restrict n hn (φ k),
      realCompactTest_projection_eq n (φ k) (hreal k)]
  have hgk : Tendsto gk atTop
      (𝓝 ((oddHalfSpaceEquiv n hn).symm v.val)) := by
    have ht := ((oddHalfSpaceEquiv n hn).symm.continuous.tendsto v.val).comp hvk
    convert ht using 1
    funext k
    apply (oddHalfSpaceEquiv n hn).injective
    dsimp only [Function.comp_apply]
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact hrestrict k
  have hraw : Tendsto (fun k => (gk k).val.val) atTop
      (𝓝 (((oddHalfSpaceEquiv n hn).symm v.val).val).val) := by
    exact ((continuous_subtype_val.comp continuous_subtype_val).tendsto _).comp hgk
  apply (isClosed_realWeakGraph 1).mem_of_tendsto hraw
  apply Eventually.of_forall
  intro k
  exact (oddRealTestExtension n (φ k)).property

end StrongCoupling.Pekar

end

section

open MeasureTheory
namespace StrongCoupling.Pekar

def realOddExtension
    (n : ℝ³) (hn : ‖n‖ = 1)
    (v : HalfSpaceRealZeroBoundarySpace n) : RealWeakSpace 1 :=
  ⟨(((oddHalfSpaceEquiv n hn).symm v.val).val).val,
    halfSpaceGround_oddInverse_real n hn v⟩

theorem continuous_realOddExtension
    (n : ℝ³) (hn : ‖n‖ = 1) :
    Continuous (realOddExtension n hn) := by
  have hc : Continuous (fun v : HalfSpaceRealZeroBoundarySpace n =>
      (((oddHalfSpaceEquiv n hn).symm v.val).val).val) :=
    (continuous_subtype_val.comp continuous_subtype_val).comp
      ((oddHalfSpaceEquiv n hn).symm.continuous.comp continuous_subtype_val)
  exact hc.subtype_mk _

def halfSpaceForm
    (n : ℝ³) (hn : ‖n‖ = 1)
    (v : HalfSpaceRealZeroBoundarySpace n) : ℝ :=
  (1 / 2 : ℝ) * unitLinearizedRealForm
    (realOddExtension n hn v)
    (realOddExtension n hn v)

theorem continuous_halfSpaceForm
    (n : ℝ³) (hn : ‖n‖ = 1) :
    Continuous (halfSpaceForm n hn) := by
  unfold halfSpaceForm
  exact continuous_const.mul
    (continuous_halfSpaceGround_full_realForm_diagonal.comp
      (continuous_realOddExtension n hn))

theorem realOddExtension_norm_sq
    (n : ℝ³) (hn : ‖n‖ = 1)
    (v : HalfSpaceRealZeroBoundarySpace n) :
    ‖realOddExtension n hn v‖ ^ 2 =
      2 * ‖v.val‖ ^ 2 := by
  exact oddHalfSpaceLinearEquiv_symm_norm_sq n hn v.val

end StrongCoupling.Pekar

end

section

open MeasureTheory
namespace StrongCoupling.Pekar

theorem halfSpaceGround_compact_realForm_nonneg
    (n : ℝ³) (hn : ‖n‖ = 1)
    (φ : HalfSpaceCompactTest n) :
    0 ≤ unitLinearizedRealForm
      (oddRealTestExtension n φ)
      (oddRealTestExtension n φ) := by
  have hs := (isOpen_affinePositiveHalfSpace n 0).measurableSet
  have hg (j : Fin 3) : 0 ≤ ∫ x in positiveNormalHalfSpace n,
      ((halfSpaceModeRepresentative n x).re) ^ 2 *
        (fderiv ℝ (halfSpaceGroundRatioFunction n φ) x
          (axis j)) ^ 2 := by
    apply setIntegral_nonneg hs
    intro x hx
    positivity
  have hk : 0 ≤ ∫ x in positiveNormalHalfSpace n,
      ∫ y in positiveNormalHalfSpace n,
        halfSpaceModeKernel n x y *
          (halfSpaceModeRepresentative n x).re *
          (halfSpaceModeRepresentative n y).re *
          (halfSpaceGroundRatioFunction n φ x -
            halfSpaceGroundRatioFunction n φ y) ^ 2 := by
    apply setIntegral_nonneg hs
    intro x hx
    apply setIntegral_nonneg_of_ae_restrict
    filter_upwards [ae_restrict_mem hs,
      ae_restrict_of_ae (ae_pos_inverse_distance x)] with y hy hd
    have hxy : x ≠ y := by
      intro he
      subst y
      simp at hd
    have hkernel := (halfSpaceModeKernel_pos n hn hx hy hxy).le
    have hpx := (halfSpaceModeRepresentative_pos n hx).le
    have hpy := (halfSpaceModeRepresentative_pos n hy).le
    positivity
  rw [halfSpaceGround_compact_realForm_identity n hn φ]
  have hsum : 0 ≤ ∑ j : Fin 3, ∫ x in positiveNormalHalfSpace n,
      ((halfSpaceModeRepresentative n x).re) ^ 2 *
        (fderiv ℝ (halfSpaceGroundRatioFunction n φ) x
          (axis j)) ^ 2 := Finset.sum_nonneg (fun j _ => hg j)
  linarith

end StrongCoupling.Pekar

end

section

open MeasureTheory Filter
open scoped Topology
namespace StrongCoupling.Pekar

private theorem realCompact_projection_eq
    (n : ℝ³) (φ : HalfSpaceCompactTest n)
    (hφ : ∀ x, (φ.val.val x).im = 0) :
    realHalfSpaceTest n φ = φ := by
  apply Subtype.ext
  ext x
  rw [realHalfSpaceTest_apply]
  apply Complex.ext <;> simp [hφ x]

def halfSpaceGround_realCorePoint
    (n : ℝ³) (φ : HalfSpaceCompactTest n)
    (hφ : ∀ x, (φ.val.val x).im = 0) :
    HalfSpaceRealZeroBoundarySpace n :=
  ⟨⟨halfSpaceSobolevRestriction n (ofTest 1 φ.val),
      halfSpaceCompactTest_mem_zeroBoundaryGraph n φ⟩, by
    change halfSpaceRealProjection n
      (halfSpaceSobolevRestriction n (ofTest 1 φ.val)) = _
    rw [halfSpaceRealProjection_compactCore,
      realCompact_projection_eq n φ hφ]⟩

theorem realOddExtension_core
    (n : ℝ³) (hn : ‖n‖ = 1)
    (φ : HalfSpaceCompactTest n)
    (hφ : ∀ x, (φ.val.val x).im = 0) :
    realOddExtension n hn
      (halfSpaceGround_realCorePoint n φ hφ) =
        oddRealTestExtension n φ := by
  let g : ↥(oddSobolevGraph n) :=
    ⟨RealWeakSpace.toComplex (oddRealTestExtension n φ),
      (mem_oddSobolevGraph_iff n _).mpr
        (oddRealTestExtension_odd n φ)⟩
  have hres : oddSobolevRestriction n hn g =
      (halfSpaceGround_realCorePoint n φ hφ).val := by
    apply Subtype.ext
    change halfSpaceSobolevRestriction n
      (RealWeakSpace.toComplex (oddRealTestExtension n φ)) =
        halfSpaceSobolevRestriction n (ofTest 1 φ.val)
    rw [oddRealTestExtension_restrict n hn φ,
      realCompact_projection_eq n φ hφ]
  have heq : (oddHalfSpaceEquiv n hn).symm
      (halfSpaceGround_realCorePoint n φ hφ).val = g := by
    apply (oddHalfSpaceEquiv n hn).injective
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact hres.symm
  apply Subtype.ext
  exact congrArg (fun w : ↥(oddSobolevGraph n) => w.val.val) heq

theorem halfSpaceForm_nonneg
    (n : ℝ³) (hn : ‖n‖ = 1)
    (v : HalfSpaceRealZeroBoundarySpace n) :
    0 ≤ halfSpaceForm n hn v := by
  obtain ⟨φ, hreal, hφ⟩ := exists_halfSpaceRealCore_approximation n v
  let vk : ℕ → HalfSpaceRealZeroBoundarySpace n := fun k =>
    halfSpaceGround_realCorePoint n (φ k) (hreal k)
  have hvk : Tendsto vk atTop (𝓝 v) :=
    tendsto_subtype_rng.mpr (tendsto_subtype_rng.mpr hφ)
  have hlim := (continuous_halfSpaceForm n hn).tendsto v |>.comp hvk
  apply isClosed_Ici.mem_of_tendsto hlim
  apply Eventually.of_forall
  intro k
  change 0 ≤ halfSpaceForm n hn (vk k)
  rw [halfSpaceForm,
    realOddExtension_core n hn (φ k) (hreal k)]
  exact mul_nonneg (by norm_num) (halfSpaceGround_compact_realForm_nonneg n hn (φ k))

end StrongCoupling.Pekar

end
