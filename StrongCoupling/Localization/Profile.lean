module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# A smooth partition of the unscaled particle number
-/

@[expose] public section

noncomputable section

open Set
open scoped NNReal ContDiff Topology

namespace StrongCoupling.Localization

/-- Smooth transition from zero to π/2 on the interval [1/2, 1]. -/
def cutoffAngle (t : ℝ) : ℝ := (Real.pi/2)*Real.smoothTransition (2*t-1)
def innerProfile (t : ℝ) : ℝ := Real.cos (cutoffAngle t)
def outerProfile (t : ℝ) : ℝ := Real.sin (cutoffAngle t)

lemma profiles_contDiff :
    ContDiff ℝ ∞ innerProfile ∧ ContDiff ℝ ∞ outerProfile := by
  constructor
  · unfold innerProfile cutoffAngle
    fun_prop
  · unfold outerProfile cutoffAngle
    fun_prop

lemma profiles_identity (t : ℝ) :
    innerProfile t^2+outerProfile t^2=1 :=
  Real.cos_sq_add_sin_sq _
lemma innerProfile_abs_le (t : ℝ) : |innerProfile t| ≤ 1 :=
  Real.abs_cos_le_one _
lemma outerProfile_abs_le (t : ℝ) : |outerProfile t| ≤ 1 :=
  Real.abs_sin_le_one _
lemma innerProfile_nonneg (t : ℝ) : 0 ≤ innerProfile t := by
  have hlo : 0 ≤ cutoffAngle t :=
    mul_nonneg (by positivity) (Real.smoothTransition.nonneg _)
  have hhi : cutoffAngle t ≤ Real.pi/2 := by
    exact (mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one _) (by positivity)).trans_eq (mul_one _)
  exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],hhi⟩
lemma profiles_below (t : ℝ) (ht : t ≤ 1/2) :
    innerProfile t=1 ∧ outerProfile t=0 := by
  have h := Real.smoothTransition.zero_of_nonpos (show 2*t-1 ≤ 0 by linarith only [ht])
  simp only [innerProfile,outerProfile,cutoffAngle,
    h,mul_zero,Real.cos_zero,Real.sin_zero,and_self]
lemma profiles_above (t : ℝ) (ht : 1 ≤ t) : innerProfile t=0 := by
  have h := Real.smoothTransition.one_of_one_le (show 1 ≤ 2*t-1 by linarith only [ht])
  simp only [innerProfile,cutoffAngle,h,mul_one,Real.cos_pi_div_two]

/-- Global Lipschitz constants obtained on the compact transition interval. -/
theorem exists_profiles_lipschitz :
    ∃ Lχ Lη : ℝ≥0, LipschitzWith Lχ innerProfile ∧
      LipschitzWith Lη outerProfile := by
  obtain ⟨K,hK⟩ := (Real.smoothTransition.contDiff (n := 1)).contDiffOn.exists_lipschitzOnWith
    (by norm_num) (convex_Icc (0:ℝ) 1) isCompact_Icc
  have hglobal : LipschitzWith K Real.smoothTransition := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have h := hK.dist_le_mul (projIcc 0 1 zero_le_one x) (projIcc 0 1 zero_le_one x).property
      (projIcc 0 1 zero_le_one y) (projIcc 0 1 zero_le_one y).property
    rw [Real.smoothTransition.projIcc,Real.smoothTransition.projIcc] at h
    have hc := (LipschitzWith.projIcc (a := (0:ℝ)) (b := 1) zero_le_one).dist_le_mul x y
    have hc' : dist ((projIcc 0 1 zero_le_one x : ℝ)) (projIcc 0 1 zero_le_one y) ≤ dist x y := by
      simpa only [NNReal.coe_one,one_mul,Subtype.dist_eq] using hc
    exact h.trans (mul_le_mul_of_nonneg_left hc' K.coe_nonneg)
  have hinput : LipschitzWith 2 (fun t : ℝ => 2*t-1) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq,Real.dist_eq]
    have he : (2*x-1)-(2*y-1)=2*(x-y) := by ring
    rw [he,abs_mul]
    norm_num
  have hangle := (ContinuousLinearMap.lsmul ℝ ℝ (Real.pi/2)).lipschitzWith.comp (hglobal.comp hinput)
  exact ⟨_,_,Real.lipschitzWith_cos.comp hangle,Real.lipschitzWith_sin.comp hangle⟩

def innerWeight (C0 α : ℝ) (n : ℕ) : ℝ :=
  innerProfile ((n:ℝ)/(2*C0*α^2))
def outerWeight (C0 α : ℝ) (n : ℕ) : ℝ :=
  outerProfile ((n:ℝ)/(2*C0*α^2))

lemma numberWeights_identity (C0 α : ℝ) (n : ℕ) :
    innerWeight C0 α n^2+outerWeight C0 α n^2=1 :=
  profiles_identity _
lemma innerWeight_above (C0 α : ℝ) (hC0 : 0 < C0) (hα : 0 < α)
    (n : ℕ) (hn : 2*C0*α^2 ≤ (n:ℝ)) : innerWeight C0 α n=0 :=
  profiles_above _ ((le_div_iff₀ (by positivity : 0 < 2*C0*α^2)).mpr
    (by simpa only [one_mul] using hn))
lemma outerWeight_below (C0 α : ℝ) (hC0 : 0 < C0) (hα : 0 < α)
    (n : ℕ) (hn : (n:ℝ) ≤ C0*α^2) : outerWeight C0 α n=0 :=
  (profiles_below _ ((div_le_iff₀ (by positivity : 0 < 2*C0*α^2)).mpr
    (by linarith only [hn]))).2

/-- The squared increments of both weights together cost at most a constant times α⁻⁴. -/
theorem exists_numberWeights_increment :
    ∃ K : ℝ, 0 < K ∧ ∀ C0 α : ℝ, 0 < C0 → 0 < α → ∀ n : ℕ,
      |innerWeight C0 α (n+1)-innerWeight C0 α n|^2+
      |outerWeight C0 α (n+1)-outerWeight C0 α n|^2 ≤
      K*(2*C0)⁻¹^2*α⁻¹^4 := by
  obtain ⟨Lχ,Lη,hχ,hη⟩ := exists_profiles_lipschitz
  refine ⟨(Lχ:ℝ)^2+(Lη:ℝ)^2+1,by positivity,?_⟩
  intro C0 α hC0 hα n
  let M := 2*C0*α^2
  have hM : 0 < M := by dsimp only [M]; positivity
  have he : |((n+1:ℕ):ℝ)/M-(n:ℝ)/M|=M⁻¹ := by
    rw [←sub_div,Nat.cast_add,Nat.cast_one,add_sub_cancel_left,one_div,abs_of_pos (inv_pos.mpr hM)]
  have hχ' := hχ.dist_le_mul (((n+1:ℕ):ℝ)/M) ((n:ℝ)/M)
  have hη' := hη.dist_le_mul (((n+1:ℕ):ℝ)/M) ((n:ℝ)/M)
  rw [Real.dist_eq,Real.dist_eq,he] at hχ' hη'
  have hχs := pow_le_pow_left₀ (abs_nonneg _) hχ' 2
  have hηs := pow_le_pow_left₀ (abs_nonneg _) hη' 2
  have hmajor : ((Lχ:ℝ)*M⁻¹)^2+((Lη:ℝ)*M⁻¹)^2 ≤
      ((Lχ:ℝ)^2+(Lη:ℝ)^2+1)*M⁻¹^2 := by
    nlinarith only [sq_nonneg M⁻¹]
  have h := (add_le_add hχs hηs).trans hmajor
  have hpow : M⁻¹^2=(2*C0)⁻¹^2*α⁻¹^4 := by
    dsimp only [M]
    rw [mul_inv_rev,inv_pow]
    ring
  rw [hpow] at h
  simpa only [mul_assoc,innerWeight,outerWeight,M] using h

end StrongCoupling.Localization
