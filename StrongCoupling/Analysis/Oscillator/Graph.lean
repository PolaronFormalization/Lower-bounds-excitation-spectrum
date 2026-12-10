module

public import MathPhys.Analysis.Operators.MultiplierCutoff
public import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
public import StrongCoupling.Analysis.Oscillator.Basis
public import StrongCoupling.Analysis.Oscillator.Test

/-!
# The graph of weak differentiation and multiplication by position
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory
open scoped Topology

noncomputable section

namespace StrongCoupling.Oscillator

abbrev State := Lp ℂ 2 (volume : Measure ℝ)

/-- Weak differentiation tested against compactly supported Schwartz functions. -/
def HasWeakDerivative (f g : State) : Prop :=
  ∀ φ : CompactSchwartzTest,
    inner ℂ (φ.val.toLp 2 volume) g =
      -inner ℂ ((SchwartzMap.derivCLM ℂ ℂ φ.val).toLp 2 volume) f

/-- The graph of weak differentiation. -/
def weakDerivativeGraph : Submodule ℂ (State × State) where
  carrier := {p | HasWeakDerivative p.1 p.2}
  zero_mem' := by intro φ; simp
  add_mem' := by
    intro p q hp hq φ
    change inner ℂ _ (p.2 + q.2) = -inner ℂ _ (p.1 + q.1)
    rw [inner_add_right, inner_add_right, hp φ, hq φ]
    ring
  smul_mem' := by
    intro a p hp φ
    change inner ℂ _ (a • p.2) = -inner ℂ _ (a • p.1)
    rw [inner_smul_right, inner_smul_right, hp φ]
    ring

theorem weakDerivativeGraph_closed : IsClosed (weakDerivativeGraph : Set (State × State)) := by
  change IsClosed {p : State × State | ∀ φ : CompactSchwartzTest,
    inner ℂ (φ.val.toLp 2 volume) p.2 =
      -inner ℂ ((SchwartzMap.derivCLM ℂ ℂ φ.val).toLp 2 volume) p.1}
  simp only [Set.ofPred_forall]
  apply isClosed_iInter
  intro φ
  exact isClosed_eq (continuous_const.inner continuous_snd)
    ((continuous_const.inner continuous_fst).neg)

/-- Density of compactly supported tests gives uniqueness of the weak derivative. -/
theorem HasWeakDerivative.unique {f g h : State}
    (hg : HasWeakDerivative f g) (hh : HasWeakDerivative f h) : g = h := by
  have hz : ∀ u : State, inner ℂ u (g - h) = 0 := by
    intro u
    refine CompactSchwartzTest.denseRange_toLp_two.induction_on u
      (isClosed_eq (continuous_id.inner continuous_const) continuous_const) ?_
    intro φ
    change inner ℂ (φ.val.toLp 2 volume) (g - h) = 0
    rw [inner_sub_right, hg φ, hh φ, sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (hz (g - h)))

/-- Multiplication by position on its maximal L² domain. -/
abbrev position := MathPhys.L2.realMultiplier (H := ℂ) (fun x : ℝ => x) volume

theorem position_closed : position.IsClosed :=
  MathPhys.L2.realMultiplier_closed measurable_id

/-- The three components of the oscillator graph with the Hilbert product norm. -/
abbrev GraphAmbient := PiLp 2 (fun _ : Fin 3 => State)

/-- A state, its weak derivative and its product with the position coordinate. -/
def graph : Submodule ℂ GraphAmbient :=
  weakDerivativeGraph.comap ((PiLp.projₗ 2 _ 0).prod (PiLp.projₗ 2 _ 1)) ⊓
    position.graph.comap ((PiLp.projₗ 2 _ 0).prod (PiLp.projₗ 2 _ 2))

theorem graph_closed : IsClosed (graph : Set GraphAmbient) := by
  exact (weakDerivativeGraph_closed.preimage
    ((PiLp.continuous_apply 2 (fun _ : Fin 3 => State) 0).prodMk (PiLp.continuous_apply 2 (fun _ : Fin 3 => State) 1))).inter
    (position_closed.preimage
      ((PiLp.continuous_apply 2 (fun _ : Fin 3 => State) 0).prodMk (PiLp.continuous_apply 2 (fun _ : Fin 3 => State) 2)))

instance : CompleteSpace graph := graph_closed.completeSpace_coe

/-- The oscillator graph imposes the weak derivative and position conditions simultaneously. -/
theorem mem_graph (u : GraphAmbient) :
    u ∈ graph ↔ HasWeakDerivative (u 0) (u 1) ∧ (u 0, u 2) ∈ position.graph := Iff.rfl

/-- The squared graph norm is the sum of the three squared L² norms. -/
theorem graph_norm_sq (u : graph) :
    ‖u‖ ^ 2 = ‖u.val 0‖ ^ 2 + ‖u.val 1‖ ^ 2 + ‖u.val 2‖ ^ 2 := by
  change ‖u.val‖ ^ 2 = _
  rw [PiLp.norm_sq_eq_of_L2]
  simp [Fin.sum_univ_succ, add_assoc]

/-- Approximation by compact cutoffs in the Schwartz topology extends weak differentiation to all
Schwartz tests. Both pairings pass to the limit by continuity. -/
theorem HasWeakDerivative.test_schwartz {f g : State}
    (h : HasWeakDerivative f g) (φ : SchwartzMap ℝ ℂ) :
    inner ℂ (φ.toLp 2 volume) g =
      -inner ℂ ((SchwartzMap.derivCLM ℂ ℂ φ).toLp 2 volume) f := by
  let T := SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure ℝ)
  have hc : IsClosed {φ : SchwartzMap ℝ ℂ |
      inner ℂ (T φ) g = -inner ℂ (T (SchwartzMap.derivCLM ℂ ℂ φ)) f} :=
    isClosed_eq (T.continuous.inner continuous_const)
      (((T.continuous.comp (SchwartzMap.derivCLM ℂ ℂ).continuous).inner continuous_const).neg)
  have hs : {φ : SchwartzMap ℝ ℂ | HasCompactSupport (φ : ℝ → ℂ)} ⊆
      {φ : SchwartzMap ℝ ℂ | inner ℂ (T φ) g =
        -inner ℂ (T (SchwartzMap.derivCLM ℂ ℂ φ)) f} := by
    intro ψ hψ
    exact h ⟨ψ, hψ⟩
  exact (closure_minimal hs hc) (SchwartzMap.dense_hasCompactSupport φ)

/-- The classical derivative of a Schwartz function is its weak derivative. -/
theorem hasWeakDerivative_schwartz (φ : SchwartzMap ℝ ℂ) :
    HasWeakDerivative (φ.toLp 2 volume)
      ((SchwartzMap.derivCLM ℂ ℂ φ).toLp 2 volume) := by
  intro ψ
  rw [SchwartzMap.inner_toL2_toL2_eq ψ.val (SchwartzMap.derivCLM ℂ ℂ φ) volume,
    SchwartzMap.inner_toL2_toL2_eq (SchwartzMap.derivCLM ℂ ℂ ψ.val) φ volume]
  let B : ℂ →L[ℝ] ℂ →L[ℝ] ℂ :=
    (ContinuousLinearMap.mul ℝ ℂ).comp Complex.conjCLE.toContinuousLinearMap
  have h := SchwartzMap.integral_bilinear_deriv_right_eq_neg_left ψ.val φ B
  change (∫ x : ℝ, (starRingEnd ℂ) (ψ.val x) * deriv φ x) =
    -(∫ x : ℝ, (starRingEnd ℂ) (deriv ψ.val x) * φ x) at h
  simpa only [RCLike.inner_apply', SchwartzMap.derivCLM_apply] using h

/-- Multiplication by x on the complex Schwartz core, as a real continuous map. -/
def positionSchwartz : SchwartzMap ℝ ℂ →L[ℝ] SchwartzMap ℝ ℂ :=
  SchwartzMap.smulLeftCLM ℂ (fun x : ℝ => x)

@[simp] theorem positionSchwartz_apply (φ : SchwartzMap ℝ ℂ) (x : ℝ) :
    positionSchwartz φ x = (x : ℂ) * φ x := by
  rw [positionSchwartz, SchwartzMap.smulLeftCLM_apply_apply (by fun_prop),
    RCLike.real_smul_eq_coe_mul]
  rfl

/-- Schwartz functions belong to the maximal position domain. -/
theorem schwartz_mem_position_domain (φ : SchwartzMap ℝ ℂ) :
    φ.toLp 2 volume ∈ position.domain := by
  rw [MathPhys.L2.realMultiplier_domain]
  have hp : MemLp (fun x : ℝ => (x : ℂ) • φ x) 2 (volume : Measure ℝ) := by
    convert (positionSchwartz φ).memLp 2 volume using 1
    funext x
    simp only [positionSchwartz_apply, smul_eq_mul]
  apply (memLp_congr_ae ?_).mp hp
  filter_upwards [φ.coeFn_toLp 2 volume] with x hx
  rw [hx]

/-- The position operator agrees with pointwise multiplication on Schwartz functions. -/
theorem position_schwartz_graph (φ : SchwartzMap ℝ ℂ) :
    (φ.toLp 2 volume, (positionSchwartz φ).toLp 2 volume) ∈ position.graph := by
  let u : position.domain := ⟨φ.toLp 2 volume, schwartz_mem_position_domain φ⟩
  apply position.mem_graph_iff.mpr
  refine ⟨u, rfl, ?_⟩
  apply Lp.ext
  filter_upwards [MathPhys.L2.realMultiplier_ae (fun x : ℝ => x) u,
    φ.coeFn_toLp 2 volume, (positionSchwartz φ).coeFn_toLp 2 volume] with x hu hφ hx
  rw [← hu, hx]
  change (x : ℂ) • (φ.toLp 2 volume x) = positionSchwartz φ x
  rw [hφ, positionSchwartz_apply, smul_eq_mul]

end StrongCoupling.Oscillator
