module

public import MathPhys.Analysis.Operators.NonrealRange
public import MathPhys.Analysis.Operators.Resolvent

/-!
# Bounded inverses from a self-adjoint lower norm bound

A self-adjoint operator bounded below in norm is injective with closed
range. Its range is also dense because the orthogonal complement is its
kernel. The resulting inverse is everywhere defined, bounded, and lands
in the exact operator domain. No spectral theorem is required.
-/

@[expose] public section

noncomputable section

namespace LinearPMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem bijective_of_bound (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ u : A.domain, ‖(u : H)‖ ≤ C * ‖A u‖) :
    Function.Bijective A := by
  have hk : A.ker = ⊥ := by
    apply A.ker_eq_bot'.mpr
    intro u hu
    have h := hb u
    rw [hu, norm_zero, mul_zero] at h
    exact Subtype.ext (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))
  have ho : A.toFun.rangeᗮ = ⊥ := by
    rw [range_orthogonal A hA.dense_domain, isSelfAdjoint_def.mp hA, hk]
  let B : A.graph →L[ℂ] H := (ContinuousLinearMap.snd ℂ H H).comp A.graph.subtypeL
  have hB (v : A.graph) : ‖v‖ ≤ (C + 1) * ‖B v‖ := by
    obtain ⟨u, hu, ha⟩ := A.mem_graph_iff.mp v.property
    have h := hb u
    rw [hu, ha] at h
    change max ‖(v : H × H).1‖ ‖(v : H × H).2‖ ≤ (C + 1) * ‖(v : H × H).2‖
    apply max_le
    · nlinarith [norm_nonneg (v : H × H).2]
    · nlinarith [mul_nonneg hC (norm_nonneg (v : H × H).2)]
  have hR : B.range = A.toFun.range := by
    ext y
    constructor
    · rintro ⟨v, rfl⟩
      obtain ⟨u, _, ha⟩ := A.mem_graph_iff.mp v.property
      exact ⟨u, ha⟩
    · rintro ⟨u, rfl⟩
      exact ⟨⟨((u : H), A u), A.mem_graph u⟩, rfl⟩
  let : CompleteSpace A.graph := hA.isClosed.isComplete.completeSpace_coe
  have hK : 0 ≤ C + 1 := by linarith
  have hanti : AntilipschitzWith ⟨C + 1, hK⟩ B := B.antilipschitz_of_bound hB
  have hc : _root_.IsClosed (A.toFun.range : Set H) := by
    rw [← hR]
    exact hanti.isClosed_range B.uniformContinuous
  have hd := A.toFun.range.topologicalClosure_eq_top_iff.mpr ho
  rw [hc.submodule_topologicalClosure_eq] at hd
  exact ⟨A.ker_eq_bot.mp hk, LinearMap.range_eq_top.mp hd⟩

def inverseEquiv (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ u : A.domain, ‖(u : H)‖ ≤ C * ‖A u‖) :
    A.domain ≃ₗ[ℂ] H := LinearEquiv.ofBijective A.toFun (A.bijective_of_bound hA hC hb)

theorem inverseEquiv_bound (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ u : A.domain, ‖(u : H)‖ ≤ C * ‖A u‖) (f : H) :
    ‖((A.inverseEquiv hA hC hb).symm f : H)‖ ≤ C * ‖f‖ := by
  have h := hb ((A.inverseEquiv hA hC hb).symm f)
  change ‖((A.inverseEquiv hA hC hb).symm f : H)‖ ≤
    C * ‖A.inverseEquiv hA hC hb ((A.inverseEquiv hA hC hb).symm f)‖ at h
  rwa [LinearEquiv.apply_symm_apply] at h

/-- The bounded everywhere-defined inverse supplied by the lower norm bound. -/
def inverseOfBound (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ u : A.domain, ‖(u : H)‖ ≤ C * ‖A u‖) : H →L[ℂ] H :=
  (A.domain.subtype.comp (A.inverseEquiv hA hC hb).symm.toLinearMap).mkContinuous C
    (A.inverseEquiv_bound hA hC hb)

theorem inverseOfBound_norm_le (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ u : A.domain, ‖(u : H)‖ ≤ C * ‖A u‖) :
    ‖A.inverseOfBound hA hC hb‖ ≤ C :=
  (A.inverseOfBound hA hC hb).opNorm_le_bound hC (A.inverseEquiv_bound hA hC hb)

theorem inverseOfBound_isResolvent (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ u : A.domain, ‖(u : H)‖ ≤ C * ‖A u‖) :
    A.IsResolvent 0 (A.inverseOfBound hA hC hb) where
  mem_domain f := ((A.inverseEquiv hA hC hb).symm f).property
  left_inv f := by
    change A.inverseEquiv hA hC hb ((A.inverseEquiv hA hC hb).symm f) - (0 : ℂ) • _ = f
    rw [zero_smul, sub_zero, LinearEquiv.apply_symm_apply]
  right_inv u := by
    change (((A.inverseEquiv hA hC hb).symm (A u - (0 : ℂ) • (u : H))) : H) = (u : H)
    rw [zero_smul, sub_zero]
    exact congrArg Subtype.val ((A.inverseEquiv hA hC hb).symm_apply_apply u)

end LinearPMap
