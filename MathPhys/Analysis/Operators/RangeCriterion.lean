module

public import MathPhys.Analysis.Operators.Shift
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# The range criterion for self-adjointness

For a densely defined symmetric operator, surjectivity of the two opposite
imaginary shifts proves self-adjointness. The proof uses the orthogonal
complement of the range and the kernel of the adjoint, and retains exact
operator domains throughout.
-/

@[expose] public section

noncomputable section

open scoped Topology InnerProductSpace

namespace LinearPMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

lemma range_orthogonal (T : H →ₗ.[ℂ] H) (hd : Dense (T.domain : Set H)) :
    T.toFun.rangeᗮ = T.adjoint.ker := by
  ext y
  rw [Submodule.mem_orthogonal]
  constructor
  · intro hy
    have hw : ∀ x : T.domain, ⟪T x,y⟫_ℂ = ⟪(x : H), (0 : H)⟫_ℂ := by
      intro x
      simpa only [inner_zero_right] using hy (T x) (LinearMap.mem_range_self T.toFun x)
    have hmem := LinearPMap.mem_adjoint_domain_of_pairing T hw
    exact T.adjoint.mem_ker_iff.mpr ⟨⟨y,hmem⟩, rfl, LinearPMap.adjoint_apply_of_pairing T hd ⟨y,hmem⟩ hw⟩
  · intro hy
    obtain ⟨v, hv, hzero⟩ := T.adjoint.mem_ker_iff.mp hy
    rintro w ⟨x,rfl⟩
    change ⟪T x,y⟫_ℂ = 0
    rw [hv, adjoint_pairing T hd x v, hzero, inner_zero_right]
/-- Surjectivity of both imaginary shifts proves equality with the full adjoint. -/
lemma isSelfAdjoint_of_imaginary_ranges (T : H →ₗ.[ℂ] H) (hd : Dense (T.domain : Set H))
    (hs : T.IsFormalAdjoint T) {t : ℝ} (_ht : 0 < t)
    (hminus : Function.Surjective (LinearPMap.shift T ((t : ℂ) * Complex.I)))
    (hplus : Function.Surjective (LinearPMap.shift T (-((t : ℂ) * Complex.I)))) :
    IsSelfAdjoint T := by
  let z : ℂ := (t : ℂ) * Complex.I
  have hInc : T ≤ T.adjoint := LinearPMap.IsFormalAdjoint.le_adjoint hd hs
  apply LinearPMap.isSelfAdjoint_def.mpr
  apply le_antisymm _ hInc
  apply LinearPMap.le_of_le_graph
  intro p hp
  obtain ⟨y, hy⟩ := T.adjoint.mem_graph_iff'.mp hp
  obtain ⟨x, hx⟩ := hminus (T.adjoint y - z • (y : H))
  change T x - z • (x : H) = T.adjoint y - z • (y : H) at hx
  let xa : T.adjoint.domain := ⟨(x : H), hInc.1 x.property⟩
  have hxa : T.adjoint xa = T x := (hInc.2 (show (x : H) = (xa : H) from rfl)).symm
  let w : T.adjoint.domain := y - xa
  have hw : LinearPMap.shift T.adjoint z w = 0 := by
    change T.adjoint (y-xa) - z • ((y : H)-(x : H)) = 0
    rw [T.adjoint.map_sub, hxa]
    have he : (T.adjoint y - z • (y : H)) - (T x - z • (x : H)) = 0 := sub_eq_zero.mpr hx.symm
    convert he using 1; module
  have hz : (starRingEnd ℂ) (-z) = z := by simp [z]
  have horth : (w : H) ∈ (LinearPMap.shift T (-z)).toFun.rangeᗮ := by
    rw [range_orthogonal (LinearPMap.shift T (-z)) hd, LinearPMap.shift_adjoint T hd (-z), hz]
    exact (LinearPMap.shift T.adjoint z).mem_ker_iff.mpr ⟨w, rfl, hw⟩
  have hrange : (LinearPMap.shift T (-z)).toFun.range = ⊤ := LinearMap.range_eq_top.mpr hplus
  rw [hrange, Submodule.top_orthogonal_eq_bot] at horth
  have hwzero : (w : H) = 0 := by simpa only [Submodule.mem_bot] using horth
  change (y : H) - (x : H) = 0 at hwzero
  have hyx : (y : H) = (x : H) := sub_eq_zero.mp hwzero
  rw [hyx] at hx
  rw [← hy]
  refine T.mem_graph_iff.mpr ⟨⟨(x : H), x.property⟩, hyx.symm, ?_⟩
  change T x = T.adjoint y
  have he := congrArg (fun a : H => a + z • (x : H)) hx
  simpa only [sub_add_cancel] using he

end LinearPMap
