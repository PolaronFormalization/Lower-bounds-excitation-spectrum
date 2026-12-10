module

public import MathPhys.Analysis.Measure.OperatorField
public import MathPhys.Analysis.Operators.Inverse
public import MathPhys.Analysis.Operators.Resolvent

/-!
# Direct integrals constructed from bounded resolvents

Let `R(x)` be a uniformly bounded measurable field of injective operators.
Multiplication by `R` is injective on Bochner L², so its unbounded inverse
exists on its range. Subtracting a real constant `c` gives the direct
integral of any family whose resolvents at `-c` are `R(x)`.

The graph characterization is exact: `(u,v)` belongs to the global graph
if and only if `(u(x),v(x))` belongs to the fiber graph almost everywhere.
Both `u` and `v` are L² vectors, so this statement includes the necessary
square-integrability of the fiber action. No measurable choice of vectors
in varying operator domains is assumed.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace LinearPMap.IsResolvent

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {A : H →ₗ.[ℂ] H} {z : ℂ} {R : H →L[ℂ] H}

theorem injective (h : A.IsResolvent z R) : Function.Injective R := by
  intro f g hfg
  rw [← h.shift_input f, ← h.shift_input g]
  congr 1
  exact Subtype.ext hfg

/-- A two-sided resolvent determines the complete operator graph. -/
theorem graph_iff (h : A.IsResolvent z R) (u v : H) :
    (u, v) ∈ A.graph ↔ R (v - z • u) = u := by
  constructor
  · intro hp
    obtain ⟨w, hw, hAw⟩ := A.mem_graph_iff.mp hp
    have he := h.right_inv w
    change R (A w - z • (w : H)) = (w : H) at he
    rwa [hw, hAw] at he
  · intro he
    let w := h.input (v - z • u)
    have hw : (w : H) = u := he
    refine A.mem_graph_iff.mpr ⟨w, hw, ?_⟩
    have ha := h.shift_input (v - z • u)
    change A w - z • (w : H) = v - z • u at ha
    rw [hw] at ha
    exact sub_left_inj.mp ha

end LinearPMap.IsResolvent

namespace MathPhys.OperatorField

variable {X H : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (R : OperatorField μ H H) (hR : ∀ᵐ x ∂μ, Function.Injective (R x)) (c : ℝ)

/-- The direct-integral operator `R⁻¹ - c` on the range of the L² multiplier. -/
def directIntegral : L2 X H μ →ₗ.[ℂ] L2 X H μ :=
  (R.toL2.inverseOperator (R.toL2_injective hR)).shift (c : ℂ)

@[simp] theorem directIntegral_domain :
    (R.directIntegral hR c).domain = R.toL2.range := rfl

/-- The resolvent equation characterizes the exact global graph. -/
theorem directIntegral_resolvent_graph (u v : L2 X H μ) :
    (u, v) ∈ (R.directIntegral hR c).graph ↔
      ∀ᵐ x ∂μ, R x (v x + (c : ℂ) • u x) = u x := by
  rw [directIntegral, LinearPMap.shift_graph_iff,
    ContinuousLinearMap.inverseOperator_graph_iff, R.toL2_eq_iff]
  apply Filter.eventually_congr
  filter_upwards [Lp.coeFn_add v ((c : ℂ) • u), Lp.coeFn_smul (c : ℂ) u] with x h₁ h₂
  simp only [h₁, Pi.add_apply, h₂, Pi.smul_apply]

/-- The global graph is exactly the almost-everywhere fiber graph. -/
theorem directIntegral_graph_iff (A : X → H →ₗ.[ℂ] H)
    (hA : ∀ᵐ x ∂μ, (A x).IsResolvent (-(c : ℂ)) (R x)) (u v : L2 X H μ) :
    (u, v) ∈ (R.directIntegral hR c).graph ↔
      ∀ᵐ x ∂μ, (u x, v x) ∈ (A x).graph := by
  rw [R.directIntegral_resolvent_graph hR c]
  apply Filter.eventually_congr
  filter_upwards [hA] with x hx
  rw [hx.graph_iff]
  simp only [neg_smul, sub_neg_eq_add]

/-- Domain membership includes an L² representative of the fiber action. -/
theorem directIntegral_domain_iff (A : X → H →ₗ.[ℂ] H)
    (hA : ∀ᵐ x ∂μ, (A x).IsResolvent (-(c : ℂ)) (R x)) (u : L2 X H μ) :
    u ∈ (R.directIntegral hR c).domain ↔
      ∃ v : L2 X H μ, ∀ᵐ x ∂μ, (u x, v x) ∈ (A x).graph := by
  rw [LinearPMap.mem_domain_iff]
  exact exists_congr (fun v => R.directIntegral_graph_iff hR c A hA u v)

theorem directIntegral_apply (A : X → H →ₗ.[ℂ] H)
    (hA : ∀ᵐ x ∂μ, (A x).IsResolvent (-(c : ℂ)) (R x))
    (u : (R.directIntegral hR c).domain) :
    ∀ᵐ x ∂μ, ((u : L2 X H μ) x, (R.directIntegral hR c u) x) ∈ (A x).graph :=
  (R.directIntegral_graph_iff hR c A hA _ _).mp ((R.directIntegral hR c).mem_graph u)

theorem directIntegral_isClosed : (R.directIntegral hR c).IsClosed :=
  LinearPMap.shift_isClosed _ (R.toL2.inverseOperator_isClosed (R.toL2_injective hR)) _

/-- The multiplier is the genuine two-sided resolvent of the direct integral at `-c`. -/
theorem directIntegral_isResolvent :
    (R.directIntegral hR c).IsResolvent (-(c : ℂ)) R.toL2 where
  mem_domain f := LinearMap.mem_range_self _ f
  left_inv f := by
    change (R.toL2.inverseOperator (R.toL2_injective hR)
      ⟨R.toL2 f, _⟩ - (c : ℂ) • R.toL2 f) - (-(c : ℂ)) • R.toL2 f = f
    simp only [neg_smul, sub_neg_eq_add, sub_add_cancel]
    exact R.toL2.inverseOperator_left _ f
  right_inv u := by
    change R.toL2 ((R.toL2.inverseOperator (R.toL2_injective hR) u -
      (c : ℂ) • (u : L2 X H μ)) - (-(c : ℂ)) • (u : L2 X H μ)) = (u : L2 X H μ)
    simp only [neg_smul, sub_neg_eq_add, sub_add_cancel]
    exact R.toL2.inverseOperator_right _ u

variable [CompleteSpace H]

/-- A measurable field of self-adjoint resolvents constructs a self-adjoint direct integral. -/
theorem directIntegral_isSelfAdjoint (hs : ∀ᵐ x ∂μ, (R x).adjoint = R x) :
    IsSelfAdjoint (R.directIntegral hR c) :=
  LinearPMap.shift_isSelfAdjoint _
    (R.toL2.inverseOperator_isSelfAdjoint (R.toL2_injective hR) (R.toL2_adjoint_eq hs)) c

/-- A positive resolvent gives the expected lower bound for the direct integral. -/
theorem directIntegral_lower_bound (hs : ∀ᵐ x ∂μ, (R x).adjoint = R x)
    (hp : ∀ᵐ x ∂μ, ∀ v : H, 0 ≤ (⟪v, R x v⟫_ℂ).re)
    (u : (R.directIntegral hR c).domain) :
    -c * ‖(u : L2 X H μ)‖ ^ 2 ≤
      (⟪(u : L2 X H μ), R.directIntegral hR c u⟫_ℂ).re := by
  have hn := R.toL2.inverseOperator_nonneg (R.toL2_injective hR)
    (R.toL2_adjoint_eq hs) (R.toL2_nonneg hp) u
  change -c * ‖(u : L2 X H μ)‖ ^ 2 ≤
    (⟪(u : L2 X H μ), R.toL2.inverseOperator (R.toL2_injective hR) u -
      (c : ℂ) • (u : L2 X H μ)⟫_ℂ).re
  rw [inner_sub_right, inner_smul_right]
  simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  have hnorm := norm_sq_eq_re_inner (𝕜 := ℂ) (u : L2 X H μ)
  change ‖(u : L2 X H μ)‖ ^ 2 = (⟪(u : L2 X H μ), (u : L2 X H μ)⟫_ℂ).re at hnorm
  rw [← hnorm]
  linarith

end MathPhys.OperatorField
