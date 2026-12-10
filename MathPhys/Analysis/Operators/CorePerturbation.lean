module

public import MathPhys.Analysis.Operators.Core
public import MathPhys.Analysis.Operators.KatoRellich

/-!
# Cores under relatively bounded perturbations

A perturbation with relative bound below one gives equivalent graph norms
on the complete, unchanged operator domain. Consequently a domain subspace
is a core for the original operator exactly when it is a core for the sum.
The self-adjoint version obtains closedness from Kato–Rellich.
-/

@[expose] public section

noncomputable section

open Filter
open scoped Topology InnerProductSpace

namespace LinearPMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private theorem action_tendsto {S : Submodule ℂ H} (A B : S →ₗ[ℂ] H)
    {a b : ℝ} (hB : ∀ u, ‖B u‖ ≤ a * ‖A u‖ + b * ‖(u : H)‖)
    (v : ℕ → S) (u : S)
    (hv : Tendsto (fun n => (v n : H)) atTop (𝓝 (u : H)))
    (hAv : Tendsto (fun n => A (v n)) atTop (𝓝 (A u))) :
    Tendsto (fun n => B (v n)) atTop (𝓝 (B u)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have htA := tendsto_iff_norm_sub_tendsto_zero.mp hAv
  have htv := tendsto_iff_norm_sub_tendsto_zero.mp hv
  apply squeeze_zero (fun n => norm_nonneg (B (v n) - B u))
    (fun n => ?_) (by simpa using (htA.const_mul a).add (htv.const_mul b))
  simpa only [_root_.map_sub, Submodule.coe_sub] using hB (v n - u)

/-- Graph-bounded perturbations carry cores forward whenever the sum is closed. -/
theorem HasCore.perturb {A : H →ₗ.[ℂ] H} {C : Submodule ℂ H}
    (h : A.HasCore C) (hA : A.IsClosed) (B : A.domain →ₗ[ℂ] H)
    (hAB : (A.perturb B).IsClosed) {a b : ℝ}
    (hB : ∀ u, ‖B u‖ ≤ a * ‖A u‖ + b * ‖(u : H)‖) :
    (A.perturb B).HasCore C := by
  apply hasCore_of_approximation _ hAB C h.le_domain
  intro u
  obtain ⟨v, hv, hv₁, hv₂⟩ := h.approximation hA u
  exact ⟨v, hv, hv₁,
    action_tendsto A.toFun (A.perturb B).toFun (A.perturb_norm_le B hB) v u hv₁ hv₂⟩

/-- A relative bound below one preserves exactly the same operator cores. -/
theorem hasCore_perturb_iff (A : H →ₗ.[ℂ] H) (hA : A.IsClosed)
    (B : A.domain →ₗ[ℂ] H) (hAB : (A.perturb B).IsClosed)
    {a b : ℝ} (ha : a < 1) (hb : 0 ≤ b)
    (hB : ∀ u, ‖B u‖ ≤ a * ‖A u‖ + b * ‖(u : H)‖) (C : Submodule ℂ H) :
    (A.perturb B).HasCore C ↔ A.HasCore C := by
  refine ⟨fun h => ?_, fun h => h.perturb hA B hAB hB⟩
  apply hasCore_of_approximation A hA C h.le_domain
  intro u
  obtain ⟨v, hv, hv₁, hv₂⟩ := h.approximation hAB u
  let c : ℝ := 1 + (1 + b) / (1 - a)
  have hrev (w : A.domain) : ‖A w‖ ≤
      c * ‖A.perturb B w‖ + c * ‖(w : H)‖ := by
    calc
      _ ≤ ‖(w : H)‖ + ‖A w‖ := le_add_of_nonneg_left (norm_nonneg _)
      _ ≤ c * (‖(w : H)‖ + ‖A.perturb B w‖) :=
        A.perturb_graph_reverse_bound B ha hb hB w
      _ = _ := by ring
  exact ⟨v, hv, hv₁, action_tendsto (A.perturb B).toFun A.toFun hrev v u hv₁ hv₂⟩

variable [CompleteSpace H]

/-- Kato–Rellich preserves all cores of the original self-adjoint operator. -/
theorem hasCore_perturb_iff_of_isSelfAdjoint (A : H →ₗ.[ℂ] H)
    (hA : IsSelfAdjoint A) (B : A.domain →ₗ[ℂ] H)
    (hsym : ∀ u v : A.domain, ⟪B u, (v : H)⟫_ℂ = ⟪(u : H), B v⟫_ℂ)
    {a b : ℝ} (ha : 0 ≤ a) (ha₁ : a < 1) (hb : 0 ≤ b)
    (hB : ∀ u, ‖B u‖ ≤ a * ‖A u‖ + b * ‖(u : H)‖) (C : Submodule ℂ H) :
    (A.perturb B).HasCore C ↔ A.HasCore C :=
  hasCore_perturb_iff A hA.isClosed B
    (A.perturb_isSelfAdjoint hA B hsym ha ha₁ hb hB).isClosed ha₁ hb hB C

end LinearPMap
