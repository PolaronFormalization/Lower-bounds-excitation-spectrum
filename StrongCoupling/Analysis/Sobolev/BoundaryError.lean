module

public import MathPhys.Analysis.Measure.Dominated
public import Mathlib.Analysis.Calculus.FDeriv.Const
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Group.Bounded
public import StrongCoupling.Analysis.Sobolev.BoundaryProfile
public import StrongCoupling.Analysis.Sobolev.Reflection
public import StrongCoupling.Analysis.Sobolev.Test

/-!
# Cutting off an odd function near its reflection plane

The linear vanishing of a smooth odd function compensates for the derivative of
the shrinking cutoff.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open Set
open scoped InnerProductSpace NNReal
namespace StrongCoupling.Analysis.Sobolev

/-- Oddness under the reflection forces the ordinary plane value zero. -/
lemma odd_normalReflection_vanishes_on_plane (n : ℝ³) (hn : ‖n‖ = 1)
    (f : ℝ³ → ℂ)
    (hodd : ∀ x, f (normalReflection n x) = -f x)
    (x : ℝ³) (hx : ⟪n, x⟫_ℝ = 0) : f x = 0 := by
  have he := hodd x
  rw [normalReflection_apply n hn, hx, mul_zero, zero_smul, sub_zero] at he
  exact CharZero.eq_neg_self_iff.mp he

/-- A compactly supported odd C¹ function vanishes at least linearly in the normal
coordinate. -/
theorem compactOdd_normalCoordinate_bound (n : ℝ³) (hn : ‖n‖ = 1)
    (f : ℝ³ → ℂ) (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f)
    (hodd : ∀ x, f (normalReflection n x) = -f x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ³, ‖f x‖ ≤ C * |⟪n, x⟫_ℝ| := by
  obtain ⟨C, hC⟩ := (hs.fderiv ℝ).exists_bound_of_continuous (hf.continuous_fderiv (by simp))
  have hC0 : 0 ≤ C := (norm_nonneg (fderiv ℝ f 0)).trans (hC 0)
  let bound : ℝ≥0 := ⟨C, hC0⟩
  have hLip : LipschitzWith bound f :=
    lipschitzWith_of_nnNorm_fderiv_le (hf.differentiable (by simp))
      (fun x => by exact_mod_cast hC x)
  refine ⟨C, hC0, ?_⟩
  intro x
  let y := x - ⟪n, x⟫_ℝ • n
  have hy : ⟪n, y⟫_ℝ = 0 := by
    dsimp [y]
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hn]
    ring
  have hfy : f y = 0 := odd_normalReflection_vanishes_on_plane n hn f hodd y hy
  have hdist : dist x y = |⟪n, x⟫_ℝ| := by
    rw [dist_eq_norm]
    have he : x - y = ⟪n, x⟫_ℝ • n := by dsimp [y]; abel
    rw [he, norm_smul, Real.norm_eq_abs, hn, mul_one]
  have hb := hLip.dist_le_mul x y
  have hcoe : (bound : ℝ) = C := rfl
  rw [hcoe] at hb
  simpa only [hfy, dist_zero_right, hdist] using hb

/-- Compactly supported smooth odd tests satisfy the same linear bound. -/
theorem compactTestOdd_normalCoordinate_bound (n : ℝ³) (hn : ‖n‖ = 1)
    (φ : Test) (hodd : ∀ x, φ.val (normalReflection n x) = -φ.val x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ³, ‖φ.val x‖ ≤ C * |⟪n, x⟫_ℝ| :=
  compactOdd_normalCoordinate_bound n hn φ.val (φ.val.smooth 1) φ.property hodd

end StrongCoupling.Analysis.Sobolev

end

section

open MeasureTheory Set Filter
open scoped Topology InnerProductSpace
namespace StrongCoupling.Analysis.Sobolev

def oddBoundaryCutoffError (n : ℝ³) (ε : ℝ) (j : Fin 3)
    (φ : Test) (x : ℝ³) : ℂ :=
  fderiv ℝ (halfSpaceBoundaryCutoff n ε) x (axis j) • φ.val x

lemma oddBoundaryCutoffError_memLp (n : ℝ³) (ε : ℝ)
    (j : Fin 3) (φ : Test) : MemLp (oddBoundaryCutoffError n ε j φ) 2 volume := by
  have hc : Continuous (fun x => fderiv ℝ (halfSpaceBoundaryCutoff n ε) x (axis j)) :=
    ((halfSpaceBoundaryCutoff_contDiff n ε).continuous_fderiv (by simp)).clm_apply continuous_const
  exact (hc.smul φ.val.continuous).memLp_of_hasCompactSupport φ.property.smul_left

def oddBoundaryCutoffErrorClass (n : ℝ³) (ε : ℝ)
    (j : Fin 3) (φ : Test) : L²₃ :=
  (oddBoundaryCutoffError_memLp n ε j φ).toLp (oddBoundaryCutoffError n ε j φ)

lemma oddBoundaryCutoffErrorClass_ae (n : ℝ³) (ε : ℝ)
    (j : Fin 3) (φ : Test) :
    oddBoundaryCutoffErrorClass n ε j φ =ᵐ[volume] oddBoundaryCutoffError n ε j φ :=
  MemLp.coeFn_toLp _

private lemma oddBoundaryCutoffError_eq_zero (n x : ℝ³)
    (ε : ℝ) (j : Fin 3) (φ : Test)
    (hθ : deriv halfSpaceBoundaryProfile (ε⁻¹ * ⟪n, x⟫_ℝ) = 0) :
    oddBoundaryCutoffError n ε j φ x = 0 := by
  rw [oddBoundaryCutoffError, fderiv_halfSpaceBoundaryCutoff_axis, hθ]
  simp

/-- A compactly supported L² majorant bounds the whole positive-scale family of errors,
using oddness only through its proved linear bound. -/
theorem exists_oddBoundaryCutoffError_majorant
    (n : ℝ³) (hn : ‖n‖ = 1) (φ : Test)
    (hodd : ∀ x, φ.val (normalReflection n x) = -φ.val x) :
    ∃ G : ℝ³ → ℝ, Measurable G ∧ Integrable (fun x => G x ^ 2) volume ∧
      ∀ ε : ℝ, 0 < ε → ∀ j : Fin 3, ∀ x : ℝ³,
        ‖oddBoundaryCutoffError n ε j φ x‖ ≤ G x := by
  obtain ⟨M, hM, hφ⟩ := compactTestOdd_normalCoordinate_bound n hn φ hodd
  obtain ⟨K, hK, hcut⟩ := exists_halfSpaceBoundaryCutoff_fderiv_bound
  let C := 2 * M * K
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg (by norm_num) hM) hK
  let G := (tsupport φ.val).indicator (fun _ => C)
  have hs : MeasurableSet (tsupport φ.val) := (isClosed_tsupport _).measurableSet
  have hg : Measurable G := measurable_const.indicator hs
  have hlp : MemLp G 2 (volume : Measure ℝ³) :=
    memLp_indicator_const 2 hs.nullMeasurableSet C (.inr φ.property.measure_lt_top.ne)
  refine ⟨G, hg, (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mp hlp, ?_⟩
  intro ε hε j x
  by_cases hx : x ∈ tsupport φ.val
  · rw [show G x = C from Set.indicator_of_mem hx _]
    by_cases hθ : deriv halfSpaceBoundaryProfile (ε⁻¹ * ⟪n, x⟫_ℝ) = 0
    · rw [oddBoundaryCutoffError_eq_zero n x ε j φ hθ, norm_zero]
      exact hC
    · have hm : ε⁻¹ * ⟪n, x⟫_ℝ ∈ tsupport (deriv halfSpaceBoundaryProfile) := subset_closure hθ
      have ht := tsupport_deriv_halfSpaceBoundaryProfile hm
      have hlo : ε ≤ ⟪n, x⟫_ℝ := by
        have hh : 1 ≤ ⟪n, x⟫_ℝ / ε := by simpa only [inv_mul_eq_div] using ht.1
        simpa only [one_mul] using (le_div_iff₀ hε).mp hh
      have hhi : ⟪n, x⟫_ℝ ≤ 2 * ε := by
        have hh : ⟪n, x⟫_ℝ / ε ≤ 2 := by simpa only [inv_mul_eq_div] using ht.2
        exact (div_le_iff₀ hε).mp hh
      have hd : ‖fderiv ℝ (halfSpaceBoundaryCutoff n ε) x (axis j)‖ ≤ K / ε :=
        ((fderiv ℝ (halfSpaceBoundaryCutoff n ε) x).le_opNorm _).trans
          (by rw [axis_norm, mul_one]; exact hcut n hn ε hε x)
      have hp : ‖φ.val x‖ ≤ M * (2 * ε) := by
        have hb := hφ x
        rw [abs_of_nonneg (hε.le.trans hlo)] at hb
        exact hb.trans (mul_le_mul_of_nonneg_left hhi hM)
      calc
        ‖oddBoundaryCutoffError n ε j φ x‖ =
            ‖fderiv ℝ (halfSpaceBoundaryCutoff n ε) x (axis j)‖ * ‖φ.val x‖ := norm_smul _ _
        _ ≤ (K / ε) * (M * (2 * ε)) :=
          mul_le_mul hd hp (norm_nonneg _) (div_nonneg hK hε.le)
        _ = C := by
          dsimp [C]
          field_simp [hε.ne']
  · have hφx : φ.val x = 0 := image_eq_zero_of_notMem_tsupport hx
    rw [show G x = 0 from Set.indicator_of_notMem hx _]
    simp only [oddBoundaryCutoffError, hφx, smul_zero, norm_zero, le_refl]

/-- The boundary error converges strongly to zero as the width of the transition strip
tends to zero. -/
theorem tendsto_oddBoundaryCutoffErrorClass_zero
    (n : ℝ³) (hn : ‖n‖ = 1) (φ : Test)
    (hodd : ∀ x, φ.val (normalReflection n x) = -φ.val x)
    (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k) (hlim : Tendsto ε atTop (𝓝 0)) (j : Fin 3) :
    Tendsto (fun k => oddBoundaryCutoffErrorClass n (ε k) j φ) atTop (𝓝 0) := by
  have hm (k : ℕ) : AEStronglyMeasurable (oddBoundaryCutoffError n (ε k) j φ) volume :=
    (oddBoundaryCutoffError_memLp n (ε k) j φ).aestronglyMeasurable
  have hl : ∀ᵐ x : ℝ³ ∂volume,
      Tendsto (fun k => oddBoundaryCutoffError n (ε k) j φ x) atTop (𝓝 (0 : ℂ)) := by
    apply Eventually.of_forall
    intro x
    by_cases hz : ⟪n, x⟫_ℝ = 0
    · have hφx := odd_normalReflection_vanishes_on_plane n hn φ.val hodd x hz
      have he (k : ℕ) : oddBoundaryCutoffError n (ε k) j φ x = 0 := by
        simp only [oddBoundaryCutoffError, hφx, smul_zero]
      simpa only [he] using (tendsto_const_nhds (x := (0 : ℂ)))
    · rcases lt_or_gt_of_ne hz with hneg | hpos
      · have he (k : ℕ) : oddBoundaryCutoffError n (ε k) j φ x = 0 := by
          apply oddBoundaryCutoffError_eq_zero
          apply deriv_halfSpaceBoundaryProfile_eq_zero_left
          rw [inv_mul_eq_div]
          exact (div_lt_one (hε k)).mpr (hneg.trans (hε k))
        simpa only [he] using (tendsto_const_nhds (x := (0 : ℂ)))
      · apply tendsto_const_nhds.congr'
        filter_upwards [hlim.eventually (gt_mem_nhds (half_pos hpos))] with k hk
        symm
        apply oddBoundaryCutoffError_eq_zero
        apply deriv_halfSpaceBoundaryProfile_eq_zero_right
        rw [inv_mul_eq_div]
        exact (lt_div_iff₀ (hε k)).mpr (by linarith)
  obtain ⟨G, hg, hi, hb⟩ := exists_oddBoundaryCutoffError_majorant n hn φ hodd
  obtain ⟨hs, hz, ht⟩ := MathPhys.L2.tendsto_toLp_of_dominated (𝕜 := ℂ) hm hl hg hi
    (fun k => Eventually.of_forall (hb (ε k) (hε k) j))
  have he (k : ℕ) : (hs k).toLp (oddBoundaryCutoffError n (ε k) j φ) =
      oddBoundaryCutoffErrorClass n (ε k) j φ :=
    Lp.ext ((hs k).coeFn_toLp.trans (oddBoundaryCutoffErrorClass_ae _ _ _ _).symm)
  have he0 : hz.toLp (fun _ : ℝ³ => (0 : ℂ)) = 0 :=
    Lp.ext (hz.coeFn_toLp.trans (Lp.coeFn_zero ℂ 2 volume).symm)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [he, he0] using ht

end StrongCoupling.Analysis.Sobolev

end

section

open MeasureTheory Set Filter
open scoped Topology InnerProductSpace
namespace StrongCoupling.Analysis.Sobolev

def compactHalfSpaceCutoff (n : ℝ³) (ε : ℝ)
    (φ : Test) : Test :=
  Test.ofFunction (fun x => halfSpaceBoundaryCutoff n ε x • φ.val x)
    (by simpa only [Pi.smul_def'] using
      (halfSpaceBoundaryCutoff_contDiff n ε).smul (φ.val.smooth (⊤ : ℕ∞)))
    (by simpa only [Pi.smul_def'] using
      (φ.property.smul_left (f := halfSpaceBoundaryCutoff n ε)))

@[simp] lemma compactHalfSpaceCutoff_apply (n : ℝ³) (ε : ℝ)
    (φ : Test) (x : ℝ³) :
    (compactHalfSpaceCutoff n ε φ).val x = halfSpaceBoundaryCutoff n ε x • φ.val x := rfl

lemma tsupport_compactHalfSpaceCutoff_subset_test (n : ℝ³)
    (ε : ℝ) (φ : Test) :
    tsupport (compactHalfSpaceCutoff n ε φ).val ⊆ tsupport φ.val :=
  tsupport_smul_subset_right (halfSpaceBoundaryCutoff n ε) φ.val

/-- The closed support lies at least ε inside the positive half-space. -/
lemma tsupport_compactHalfSpaceCutoff_subset (n : ℝ³)
    {ε : ℝ} (hε : 0 < ε) (φ : Test) :
    tsupport (compactHalfSpaceCutoff n ε φ).val ⊆
      {x : ℝ³ | ε ≤ ⟪n, x⟫_ℝ} := by
  apply closure_minimal
  · intro x hx
    by_contra hnot
    have hz := halfSpaceBoundaryCutoff_eq_zero n x hε (le_of_not_ge hnot)
    apply hx
    change halfSpaceBoundaryCutoff n ε x • φ.val x = 0
    rw [hz, zero_smul]
  · exact isClosed_le continuous_const (innerSL ℝ n).continuous

lemma tsupport_compactHalfSpaceCutoff_subset_positive (n : ℝ³)
    {ε : ℝ} (hε : 0 < ε) (φ : Test) :
    tsupport (compactHalfSpaceCutoff n ε φ).val ⊆ affinePositiveHalfSpace n 0 := by
  intro x hx
  exact hε.trans_le (tsupport_compactHalfSpaceCutoff_subset n hε φ hx)

lemma coordinateDerivative_compactHalfSpaceCutoff_apply
    (n : ℝ³) (ε : ℝ) (φ : Test)
    (j : Fin 3) (x : ℝ³) :
    (Test.coordinateDerivative j (compactHalfSpaceCutoff n ε φ)).val x =
      halfSpaceBoundaryCutoff n ε x • (Test.coordinateDerivative j φ).val x +
        oddBoundaryCutoffError n ε j φ x := by
  change fderiv ℝ (fun y => halfSpaceBoundaryCutoff n ε y • φ.val y) x (axis j) = _
  rw [fderiv_fun_smul
    ((halfSpaceBoundaryCutoff_contDiff n ε).differentiable (by simp)).differentiableAt
    φ.val.differentiableAt]
  rfl

lemma toLp_compactHalfSpaceCutoff (n : ℝ³) (ε : ℝ)
    (φ : Test) :
    Test.toLp 2 (compactHalfSpaceCutoff n ε φ) =
      halfSpaceBoundaryCutoffLp n ε (Test.toLp 2 φ) := by
  apply Lp.ext
  filter_upwards [Test.toLp_ae 2 (compactHalfSpaceCutoff n ε φ),
    halfSpaceBoundaryCutoffLp_ae n ε (Test.toLp 2 φ),
    Test.toLp_ae 2 φ] with x hcut hlp hφ
  rw [hcut, hlp, hφ]
  rfl

lemma toLp_coordinateDerivative_compactHalfSpaceCutoff
    (n : ℝ³) (ε : ℝ) (φ : Test) (j : Fin 3) :
    Test.toLp 2
        (Test.coordinateDerivative j (compactHalfSpaceCutoff n ε φ)) =
      halfSpaceBoundaryCutoffLp n ε
          (Test.toLp 2 (Test.coordinateDerivative j φ)) +
        oddBoundaryCutoffErrorClass n ε j φ := by
  apply Lp.ext
  filter_upwards [Test.toLp_ae 2
      (Test.coordinateDerivative j (compactHalfSpaceCutoff n ε φ)),
    halfSpaceBoundaryCutoffLp_ae n ε
      (Test.toLp 2 (Test.coordinateDerivative j φ)),
    Test.toLp_ae 2 (Test.coordinateDerivative j φ),
    oddBoundaryCutoffErrorClass_ae n ε j φ,
    Lp.coeFn_add (halfSpaceBoundaryCutoffLp n ε
      (Test.toLp 2 (Test.coordinateDerivative j φ)))
      (oddBoundaryCutoffErrorClass n ε j φ)] with x hd hc hφ he ha
  simp only [Pi.add_apply] at ha
  rw [hd, ha, hc, hφ, he]
  exact coordinateDerivative_compactHalfSpaceCutoff_apply n ε φ j x

end StrongCoupling.Analysis.Sobolev

end
