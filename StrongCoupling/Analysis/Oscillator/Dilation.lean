module

public import Mathlib.Analysis.Calculus.Deriv.CompMul
public import StrongCoupling.Analysis.Oscillator.Ladders
public import StrongCoupling.Analysis.Oscillator.SchwartzDilation

/-!
# The action of spatial dilation on the oscillator graph
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory
noncomputable section

namespace StrongCoupling.Oscillator

/-- Chain rule for normalized Schwartz dilation. -/
theorem deriv_schwartzDilation (a : ℝ) (ha : 0 < a) (φ : SchwartzMap ℝ ℂ) :
    SchwartzMap.derivCLM ℂ ℂ (schwartzDilation a ha φ) =
      a⁻¹ • schwartzDilation a ha (SchwartzMap.derivCLM ℂ ℂ φ) := by
  ext x
  simp only [SchwartzMap.derivCLM_apply, smul_apply, schwartzDilation_apply]
  have hf : (schwartzDilation a ha φ : ℝ → ℂ) =
      (fun y : ℝ => (MathPhys.L2.dilationAmplitude ℝ a : ℂ) • φ (a⁻¹ * y)) := by
    funext y
    exact schwartzDilation_apply a ha φ y
  rw [hf]
  change deriv ((MathPhys.L2.dilationAmplitude ℝ a : ℂ) • (fun y : ℝ => φ (a⁻¹ * y))) x = _
  rw [deriv_const_smul _ (by fun_prop), deriv_comp_mul_left]
  simp only [smul_eq_mul, RCLike.real_smul_eq_coe_mul]
  ring

end StrongCoupling.Oscillator

namespace StrongCoupling.Oscillator

/-- The spatial convention is Dₜ f(x) = √t f(tx). -/
abbrev spatialDilation (t : ℝ) (ht : 0 < t) : State ≃ₗᵢ[ℂ] State :=
  (MathPhys.L2.dilation (V := ℝ) (H := ℂ) t ht).symm

private theorem toLp_real_smul (r : ℝ) (φ : SchwartzMap ℝ ℂ) :
    (r • φ).toLp 2 volume = (r : ℂ) • φ.toLp 2 volume := by
  have he := (SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure ℝ)).map_smul r φ
  change (r • φ).toLp 2 volume = r • φ.toLp 2 volume at he
  rw [he, RCLike.real_smul_eq_coe_smul (K := ℂ)]
  rfl

/-- A change of variables gives the weak derivative of a dilated state. -/
theorem HasWeakDerivative.spatialDilation {f g : State}
    (h : HasWeakDerivative f g) (t : ℝ) (ht : 0 < t) :
    HasWeakDerivative (StrongCoupling.Oscillator.spatialDilation t ht f)
      ((t : ℂ) • StrongCoupling.Oscillator.spatialDilation t ht g) := by
  intro φ
  let U := MathPhys.L2.dilation (V := ℝ) (H := ℂ) t ht
  rw [inner_smul_right, ← U.inner_map_eq_flip]
  rw [dilation_schwartz,
    h.test_schwartz (schwartzDilation t ht φ.val),
    deriv_schwartzDilation, toLp_real_smul, inner_smul_left,
    Complex.conj_ofReal]
  rw [← dilation_schwartz, U.inner_map_eq_flip]
  have hn : (t : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt ht
  push_cast
  field_simp
  rfl

/-- Dilation scales the position component by the inverse spatial factor. -/
theorem position_graph_spatialDilation {f h : State} (hp : (f, h) ∈ position.graph)
    (t : ℝ) (ht : 0 < t) :
    (StrongCoupling.Oscillator.spatialDilation t ht f,
      ((t⁻¹ : ℝ) : ℂ) • spatialDilation t ht h) ∈ position.graph := by
  obtain ⟨u, rfl, rfl⟩ := position.mem_graph_iff.mp hp
  let v : State := ((t⁻¹ : ℝ) : ℂ) • spatialDilation t ht (position u)
  have hq := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) (ne_of_gt ht)
  have hprod : (fun x : ℝ => (x : ℂ) •
      (spatialDilation t ht (u : State)) x) =ᵐ[volume] v := by
    filter_upwards [dilation_symm_ae t ht (u : State),
      dilation_symm_ae t ht (position u),
      Lp.coeFn_smul (((t⁻¹ : ℝ) : ℂ)) (spatialDilation t ht (position u)),
      hq.ae (MathPhys.L2.realMultiplier_ae (fun x : ℝ => x) u)] with x hf hg hv hx
    change (x : ℂ) • (spatialDilation t ht (u : State)) x =
      (((t⁻¹ : ℝ) : ℂ) • spatialDilation t ht (position u) : State) x
    change (((t * x : ℝ) : ℂ)) • (u : State) (t * x) =
      (position u : State) (t * x) at hx
    rw [hv, Pi.smul_apply, hf, hg, ← hx]
    simp only [smul_eq_mul]
    push_cast
    have hn : (t : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt ht
    field_simp
  have hd : spatialDilation t ht (u : State) ∈ position.domain := by
    rw [MathPhys.L2.realMultiplier_domain]
    exact (memLp_congr_ae hprod).mpr (Lp.memLp v)
  let w : position.domain := ⟨spatialDilation t ht (u : State), hd⟩
  apply position.mem_graph_iff.mpr
  refine ⟨w, rfl, ?_⟩
  apply Lp.ext
  exact (MathPhys.L2.realMultiplier_ae (fun x : ℝ => x) w).symm.trans hprod

/-- Simultaneous dilation of the state, derivative and position components. -/
def spatialGraphDilation (t : ℝ) (ht : 0 < t) : graph →ₗ[ℂ] graph where
  toFun u := ⟨WithLp.toLp 2 ![
      spatialDilation t ht (u.val 0),
      (t : ℂ) • spatialDilation t ht (u.val 1),
      ((t⁻¹ : ℝ) : ℂ) • spatialDilation t ht (u.val 2)], by
    have hu := (mem_graph u.val).mp u.property
    exact ⟨hu.1.spatialDilation t ht, position_graph_spatialDilation hu.2 t ht⟩⟩
  map_add' u v := by
    apply graph_state_injective
    change spatialDilation t ht (u.val 0 + v.val 0) =
      spatialDilation t ht (u.val 0) +
        spatialDilation t ht (v.val 0)
    exact (spatialDilation t ht).map_add _ _
  map_smul' a u := by
    apply graph_state_injective
    change spatialDilation t ht (a • u.val 0) =
      a • spatialDilation t ht (u.val 0)
    exact (spatialDilation t ht).map_smul _ _

@[simp] theorem spatialGraphDilation_state (t : ℝ) (ht : 0 < t) (u : graph) :
    (spatialGraphDilation t ht u).val 0 = spatialDilation t ht (u.val 0) := rfl

@[simp] theorem spatialGraphDilation_derivative (t : ℝ) (ht : 0 < t) (u : graph) :
    (spatialGraphDilation t ht u).val 1 = (t : ℂ) •
      spatialDilation t ht (u.val 1) := rfl

@[simp] theorem spatialGraphDilation_position (t : ℝ) (ht : 0 < t) (u : graph) :
    (spatialGraphDilation t ht u).val 2 = ((t⁻¹ : ℝ) : ℂ) •
      spatialDilation t ht (u.val 2) := rfl

theorem spatialDilation_inv_apply (t : ℝ) (ht : 0 < t) (f : State) :
    StrongCoupling.Oscillator.spatialDilation t⁻¹ (inv_pos.mpr ht)
      (spatialDilation t ht f) = f := by
  have he : spatialDilation t ht =
      MathPhys.L2.dilation (V := ℝ) (H := ℂ) t⁻¹ (inv_pos.mpr ht) := by
    apply LinearIsometryEquiv.ext
    intro g
    exact dilation_symm_apply t ht g
  change (MathPhys.L2.dilation (V := ℝ) (H := ℂ) t⁻¹ (inv_pos.mpr ht)).symm
    (StrongCoupling.Oscillator.spatialDilation t ht f) = f
  rw [he, LinearIsometryEquiv.symm_apply_apply]

/-- Dilation is invertible on the entire oscillator graph. -/
def spatialGraphDilationEquiv (t : ℝ) (ht : 0 < t) : graph ≃ₗ[ℂ] graph where
  __ := spatialGraphDilation t ht
  invFun := spatialGraphDilation t⁻¹ (inv_pos.mpr ht)
  left_inv u := by
    apply graph_state_injective
    change spatialDilation t⁻¹ (inv_pos.mpr ht)
      (spatialDilation t ht (u.val 0)) = u.val 0
    exact spatialDilation_inv_apply t ht (u.val 0)
  right_inv u := by
    apply graph_state_injective
    change spatialDilation t ht
      (spatialDilation t⁻¹ (inv_pos.mpr ht) (u.val 0)) = u.val 0
    simpa only [inv_inv] using spatialDilation_inv_apply t⁻¹ (inv_pos.mpr ht) (u.val 0)

/-- Dilation multiplies the squared derivative norm by t². -/
theorem spatialGraphDilation_derivative_norm_sq (t : ℝ) (ht : 0 < t) (u : graph) :
    ‖(spatialGraphDilation t ht u).val 1‖ ^ 2 = t ^ 2 * ‖u.val 1‖ ^ 2 := by
  rw [spatialGraphDilation_derivative, norm_smul, LinearIsometryEquiv.norm_map,
    Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

theorem spatialGraphDilation_position_norm_sq (t : ℝ) (ht : 0 < t) (u : graph) :
    ‖(spatialGraphDilation t ht u).val 2‖ ^ 2 = (t⁻¹) ^ 2 * ‖u.val 2‖ ^ 2 := by
  rw [spatialGraphDilation_position, norm_smul, LinearIsometryEquiv.norm_map,
    Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

/-- A common bound for the squared graph norm of dilation and inverse dilation. -/
def dilationGraphBound (t : ℝ) : ℝ := max 1 (max (t ^ 2) ((t⁻¹) ^ 2))

theorem spatialGraphDilation_norm_sq (t : ℝ) (ht : 0 < t) (u : graph) :
    ‖spatialGraphDilation t ht u‖ ^ 2 = ‖u.val 0‖ ^ 2 +
      t ^ 2 * ‖u.val 1‖ ^ 2 + (t⁻¹) ^ 2 * ‖u.val 2‖ ^ 2 := by
  rw [graph_norm_sq, spatialGraphDilation_state,
    spatialGraphDilation_derivative_norm_sq, spatialGraphDilation_position_norm_sq,
    LinearIsometryEquiv.norm_map]

theorem spatialGraphDilation_norm_sq_le (t : ℝ) (ht : 0 < t) (u : graph) :
    ‖spatialGraphDilation t ht u‖ ^ 2 ≤ dilationGraphBound t * ‖u‖ ^ 2 := by
  rw [spatialGraphDilation_norm_sq, graph_norm_sq]
  have h₀ : 1 ≤ dilationGraphBound t := le_max_left _ _
  have h₁ : t ^ 2 ≤ dilationGraphBound t := (le_max_left _ _).trans (le_max_right _ _)
  have h₂ : (t⁻¹) ^ 2 ≤ dilationGraphBound t := (le_max_right _ _).trans (le_max_right _ _)
  calc
    _ = 1 * ‖u.val 0‖ ^ 2 + t ^ 2 * ‖u.val 1‖ ^ 2 + (t⁻¹) ^ 2 * ‖u.val 2‖ ^ 2 := by ring
    _ ≤ dilationGraphBound t * ‖u.val 0‖ ^ 2 + dilationGraphBound t * ‖u.val 1‖ ^ 2 +
        dilationGraphBound t * ‖u.val 2‖ ^ 2 := by gcongr
    _ = _ := by ring

@[simp] theorem dilationGraphBound_inv (t : ℝ) : dilationGraphBound t⁻¹ = dilationGraphBound t := by
  simp only [dilationGraphBound, inv_inv, max_comm (t ^ 2) ((t⁻¹) ^ 2)]

theorem spatialGraphDilation_inverse_norm_sq_le (t : ℝ) (ht : 0 < t) (u : graph) :
    ‖spatialGraphDilation t⁻¹ (inv_pos.mpr ht) u‖ ^ 2 ≤ dilationGraphBound t * ‖u‖ ^ 2 := by
  simpa only [dilationGraphBound_inv] using spatialGraphDilation_norm_sq_le t⁻¹ (inv_pos.mpr ht) u

/-- Both directions preserve the maximal state domain. -/
theorem spatialDilation_mem_domain_iff (t : ℝ) (ht : 0 < t) (f : State) :
    StrongCoupling.Oscillator.spatialDilation t ht f ∈ domain ↔ f ∈ domain := by
  constructor
  · intro hf
    obtain ⟨u, hu⟩ := (mem_domain _).mp hf
    refine (mem_domain _).mpr ⟨spatialGraphDilation t⁻¹ (inv_pos.mpr ht) u, ?_⟩
    rw [spatialGraphDilation_state, hu, spatialDilation_inv_apply]
  · intro hf
    obtain ⟨u, rfl⟩ := (mem_domain _).mp hf
    exact (mem_domain _).mpr ⟨spatialGraphDilation t ht u, rfl⟩

end StrongCoupling.Oscillator
