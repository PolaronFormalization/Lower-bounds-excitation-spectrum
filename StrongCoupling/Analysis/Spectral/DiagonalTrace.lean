module

public import Mathlib.Analysis.Normed.Lp.lpHolder
public import Mathlib.Analysis.Normed.Operator.Mul
public import StrongCoupling.Analysis.Spectral.OrderedEigenbasis
public import StrongCoupling.Analysis.Spectral.OrthonormalSeries

/-!
# Trace of a positive diagonal operator

The trace is defined by a supremum over finite orthonormal families.
For a Hilbert basis and summable nonnegative diagonal coefficients the
supremum is the sum of the coefficients. This works over ℝ and ℂ.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter
open scoped InnerProductSpace ENNReal NNReal

namespace HilbertBasis
variable {ι 𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Bounded diagonal multiplication transported through the Hilbert basis. -/
def weightedDiagonal (b : HilbertBasis ι 𝕜 H) (w : lp (fun _ : ι => 𝕜) ∞) : H →L[𝕜] H :=
  b.repr.symm.toLinearIsometry.toContinuousLinearMap.comp
    (((lp.holderL (p := ∞) (q := 2) 2
      (fun _ : ι => ContinuousLinearMap.mul 𝕜 𝕜)
      (K := 1) (fun _ => ContinuousLinearMap.opNorm_mul_le 𝕜 𝕜)) w).comp
        b.repr.toLinearIsometry.toContinuousLinearMap)

lemma weightedDiagonal_repr (b : HilbertBasis ι 𝕜 H) (w : lp (fun _ : ι => 𝕜) ∞)
    (x : H) (i : ι) : b.repr (b.weightedDiagonal w x) i = w i * b.repr x i := by
  change b.repr (b.repr.symm _) i = _
  rw [b.repr.apply_symm_apply]
  rfl

lemma weightedDiagonal_basis (b : HilbertBasis ι 𝕜 H) (w : lp (fun _ : ι => 𝕜) ∞)
    (i : ι) : b.weightedDiagonal w (b i) = w i • b i := by
  classical
  apply b.repr.injective
  ext j
  rw [weightedDiagonal_repr,map_smul,b.repr_self]
  by_cases h : i = j
  · subst j
    simp
  · simp [lp.single,h]

lemma weightedDiagonal_norm_le (b : HilbertBasis ι 𝕜 H) (w : lp (fun _ : ι => 𝕜) ∞) :
    ‖b.weightedDiagonal w‖ ≤ ‖w‖ := by
  let M := lp.holderL (p := ∞) (q := 2) 2
    (fun _ : ι => ContinuousLinearMap.mul 𝕜 𝕜)
    (K := 1) (fun _ => ContinuousLinearMap.opNorm_mul_le 𝕜 𝕜)
  have hM : ‖M‖ ≤ 1 := lp.norm_holderL_le _ _ _
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg w)
  intro x
  change ‖b.repr.symm (M w (b.repr x))‖ ≤ _
  rw [b.repr.symm.norm_map]
  calc
    _ ≤ ‖M w‖ * ‖b.repr x‖ := (M w).le_opNorm _
    _ ≤ (‖M‖ * ‖w‖) * ‖b.repr x‖ := mul_le_mul_of_nonneg_right (M.le_opNorm w) (norm_nonneg _)
    _ ≤ (1 * ‖w‖) * ‖b.repr x‖ := by gcongr
    _ = _ := by rw [b.repr.norm_map,one_mul]

/-- Continuous linear operators agree when their actions on the basis agree. -/
lemma ext_on_hilbertBasis (b : HilbertBasis ι 𝕜 H) (A B : H →L[𝕜] H)
    (he : ∀ i, A (b i) = B (b i)) : A = B := by
  ext x
  have hA : HasSum (fun i => b.repr x i • B (b i)) (A x) := by
    simpa only [map_smul,he] using (b.hasSum_repr x).mapL A
  have hB : HasSum (fun i => b.repr x i • B (b i)) (B x) := by
    simpa only [map_smul] using (b.hasSum_repr x).mapL B
  exact hA.unique hB

lemma weightedDiagonal_symmetric (b : HilbertBasis ι 𝕜 H)
    (w : lp (fun _ : ι => 𝕜) ∞) (hw : ∀ i, (starRingEnd 𝕜) (w i) = w i) :
    (b.weightedDiagonal w).IsSymmetric := by
  intro x y
  change ⟪b.weightedDiagonal w x,y⟫_𝕜 = ⟪x,b.weightedDiagonal w y⟫_𝕜
  rw [← b.repr.inner_map_map (b.weightedDiagonal w x) y,
    ← b.repr.inner_map_map x (b.weightedDiagonal w y),lp.inner_eq_tsum,lp.inner_eq_tsum]
  apply tsum_congr
  intro i
  rw [weightedDiagonal_repr,weightedDiagonal_repr]
  change ⟪w i • b.repr x i,b.repr y i⟫_𝕜 = ⟪b.repr x i,w i • b.repr y i⟫_𝕜
  rw [inner_smul_left,inner_smul_right,hw]

/-- Nonnegative real diagonal weights give a positive operator in either field. -/
lemma weightedDiagonal_positive (b : HilbertBasis ι 𝕜 H) (w : lp (fun _ : ι => 𝕜) ∞)
    (r : ι → ℝ) (hw : ∀ i, w i = (r i : 𝕜)) (hr : ∀ i, 0 ≤ r i) :
    (b.weightedDiagonal w).IsPositive := by
  have hstar (i : ι) : (starRingEnd 𝕜) (w i) = w i := by
    rw [hw]
    exact RCLike.conj_ofReal _
  refine ⟨b.weightedDiagonal_symmetric w hstar,?_⟩
  intro x
  have ht := (lp.hasSum_inner (b.repr (b.weightedDiagonal w x)) (b.repr x)).mapL
    (RCLike.reCLM : 𝕜 →L[ℝ] ℝ)
  have hterm (i : ι) : 0 ≤ RCLike.re ⟪b.repr (b.weightedDiagonal w x) i,b.repr x i⟫_𝕜 := by
    rw [weightedDiagonal_repr,hw]
    change 0 ≤ RCLike.re ⟪(r i : 𝕜) • b.repr x i,b.repr x i⟫_𝕜
    rw [inner_smul_left,RCLike.conj_ofReal,inner_self_eq_norm_sq_to_K]
    simpa only [← RCLike.ofReal_pow,← RCLike.ofReal_mul,RCLike.ofReal_re] using mul_nonneg (hr i) (sq_nonneg ‖b.repr x i‖)
  have hh : 0 ≤ ∑' i, (RCLike.reCLM : 𝕜 →L[ℝ] ℝ)
      ⟪b.repr (b.weightedDiagonal w x) i,b.repr x i⟫_𝕜 := tsum_nonneg hterm
  rw [ht.tsum_eq,b.repr.inner_map_map] at hh
  exact hh

end HilbertBasis

namespace ContinuousLinearMap
variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Supremum of diagonal sums over finite orthonormal families. -/
def orthonormalTrace (D : H →L[𝕜] H) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (f : Fin n → H) (_hf : Orthonormal 𝕜 f),
    ENNReal.ofReal (∑ j, RCLike.re ⟪f j,D (f j)⟫_𝕜)

lemma orthonormalTrace_family_le (D : H →L[𝕜] H) {n : ℕ}
    (f : Fin n → H) (hf : Orthonormal 𝕜 f) :
    ENNReal.ofReal (∑ j, RCLike.re ⟪f j,D (f j)⟫_𝕜) ≤ D.orthonormalTrace :=
  le_iSup_of_le n (le_iSup_of_le f (le_iSup_of_le hf le_rfl))

end ContinuousLinearMap
namespace HilbertBasis
variable {ι 𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

lemma weightedDiagonal_quadratic_hasSum (b : HilbertBasis ι 𝕜 H)
    (w : lp (fun _ : ι => 𝕜) ∞) (r : ι → ℝ) (hw : ∀ i, w i = (r i : 𝕜)) (x : H) :
    HasSum (fun i => r i * ‖b.repr x i‖ ^ 2) (RCLike.re ⟪x,b.weightedDiagonal w x⟫_𝕜) := by
  have ht := (lp.hasSum_inner (b.repr x) (b.repr (b.weightedDiagonal w x))).mapL
    (RCLike.reCLM : 𝕜 →L[ℝ] ℝ)
  have hterm (i : ι) :
      (RCLike.reCLM : 𝕜 →L[ℝ] ℝ) ⟪b.repr x i,b.repr (b.weightedDiagonal w x) i⟫_𝕜 =
        r i * ‖b.repr x i‖ ^ 2 := by
    rw [weightedDiagonal_repr,hw]
    change RCLike.re ⟪b.repr x i,(r i : 𝕜) • b.repr x i⟫_𝕜 = _
    rw [inner_smul_right,inner_self_eq_norm_sq_to_K]
    simp only [← RCLike.ofReal_pow,← RCLike.ofReal_mul,RCLike.ofReal_re]
  simp_rw [hterm] at ht
  with_unfolding_all simpa only [b.repr.inner_map_map,RCLike.reCLM_apply] using ht

/-- Source finite-family Bessel bound, with the diagonal sum. -/
lemma weightedDiagonal_finite_trace_le (b : HilbertBasis ι 𝕜 H)
    (w : lp (fun _ : ι => 𝕜) ∞) (r : ι → ℝ) (hw : ∀ i, w i = (r i : 𝕜))
    (hr : ∀ i, 0 ≤ r i) (hs : Summable r) {n : ℕ} (f : Fin n → H)
    (hf : Orthonormal 𝕜 f) :
    (∑ j, RCLike.re ⟪f j,b.weightedDiagonal w (f j)⟫_𝕜) ≤ ∑' i,r i := by
  classical
  have ht : HasSum (fun i => ∑ j : Fin n, r i * ‖b.repr (f j) i‖ ^ 2)
      (∑ j : Fin n, RCLike.re ⟪f j,b.weightedDiagonal w (f j)⟫_𝕜) :=
    hasSum_sum (fun j _ => b.weightedDiagonal_quadratic_hasSum w r hw (f j))
  have ht' : HasSum (fun i => r i * ∑ j : Fin n, ‖b.repr (f j) i‖ ^ 2)
      (∑ j : Fin n, RCLike.re ⟪f j,b.weightedDiagonal w (f j)⟫_𝕜) := by
    simpa only [Finset.mul_sum] using ht
  have hb (i : ι) : (∑ j : Fin n, ‖b.repr (f j) i‖ ^ 2) ≤ 1 := by
    have h := hf.sum_inner_products_le (x := b i) (s := Finset.univ)
    simpa only [b.repr_apply_apply,norm_inner_symm,b.orthonormal.norm_eq_one,one_pow] using h
  have hle := Summable.tsum_le_tsum
    (fun i => (mul_le_mul_of_nonneg_left (hb i) (hr i)).trans_eq (mul_one _)) ht'.summable hs
  rwa [ht'.tsum_eq] at hle

lemma weightedDiagonal_orthonormalTrace_le (b : HilbertBasis ι 𝕜 H)
    (w : lp (fun _ : ι => 𝕜) ∞) (r : ι → ℝ) (hw : ∀ i, w i = (r i : 𝕜))
    (hr : ∀ i, 0 ≤ r i) (hs : Summable r) :
    (b.weightedDiagonal w).orthonormalTrace ≤ ENNReal.ofReal (∑' i,r i) := by
  refine iSup_le fun n => iSup_le fun f => iSup_le fun hf => ?_
  exact ENNReal.ofReal_le_ofReal (b.weightedDiagonal_finite_trace_le w r hw hr hs f hf)

lemma weightedDiagonal_basis_quadratic (b : HilbertBasis ι 𝕜 H)
    (w : lp (fun _ : ι => 𝕜) ∞) (r : ι → ℝ) (hw : ∀ i, w i = (r i : 𝕜)) (i : ι) :
    RCLike.re ⟪b i,b.weightedDiagonal w (b i)⟫_𝕜 = r i := by
  rw [weightedDiagonal_basis,hw,inner_smul_right,inner_self_eq_norm_sq_to_K,b.orthonormal.norm_eq_one]
  simp

/-- The finite-family supremum equals the summable positive diagonal;
no pre-existing trace ideal or assumed basis-independence is used. -/
theorem weightedDiagonal_orthonormalTrace (b : HilbertBasis ι 𝕜 H)
    (w : lp (fun _ : ι => 𝕜) ∞) (r : ι → ℝ) (hw : ∀ i, w i = (r i : 𝕜))
    (hr : ∀ i, 0 ≤ r i) (hs : Summable r) :
    (b.weightedDiagonal w).orthonormalTrace = ENNReal.ofReal (∑' i,r i) := by
  classical
  let D := b.weightedDiagonal w
  have hu : D.orthonormalTrace ≤ ENNReal.ofReal (∑' i,r i) :=
    b.weightedDiagonal_orthonormalTrace_le w r hw hr hs
  have hfinite : D.orthonormalTrace ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hu
  have hpartial (s : Finset ι) : (∑ i ∈ s,r i) ≤ D.orthonormalTrace.toReal := by
    let q := (Fintype.equivFin s).symm
    let e : Fin (Fintype.card s) → H := fun j => b (q j).val
    have he : Orthonormal 𝕜 e := b.orthonormal.comp _ (Subtype.val_injective.comp q.injective)
    have hp := D.orthonormalTrace_family_le e he
    have hd (j : Fin (Fintype.card s)) : RCLike.re ⟪e j,D (e j)⟫_𝕜 = r (q j).val :=
      b.weightedDiagonal_basis_quadratic w r hw (q j).val
    simp_rw [hd] at hp
    rw [q.sum_comp (fun i : s => r i.val),Finset.sum_coe_sort] at hp
    have hreal := ENNReal.toReal_mono hfinite hp
    rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg (fun i _ => hr i))] at hreal
  have hsum : (∑' i,r i) ≤ D.orthonormalTrace.toReal := by
    by_contra hn
    have hev := (tendsto_order.mp hs.hasSum).1 D.orthonormalTrace.toReal (lt_of_not_ge hn)
    obtain ⟨s,hs'⟩ := hev.exists
    exact hs'.not_ge (hpartial s)
  apply le_antisymm hu
  have hl := ENNReal.ofReal_le_ofReal hsum
  rwa [ENNReal.ofReal_toReal hfinite] at hl

end HilbertBasis
