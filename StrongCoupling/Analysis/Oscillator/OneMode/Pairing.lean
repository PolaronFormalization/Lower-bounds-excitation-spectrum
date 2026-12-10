module

public import MathPhys.Analysis.Forms.Basic
public import StrongCoupling.Analysis.Oscillator.OneMode.Dilation

/-!
# Mixed matrix elements of the squeezed oscillator
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
open MeasureTheory
open scoped InnerProductSpace

namespace StrongCoupling.Oscillator

/-- Inner product of the selected components of two oscillator graph vectors. -/
def componentPairing (i : Fin 3) : MathPhys.Form graph :=
  ((innerₛₗ ℂ).comp ((PiLp.projₗ 2 _ i).comp graph.subtype)).compl₂
    ((PiLp.projₗ 2 _ i).comp graph.subtype)

theorem componentPairing_apply (i : Fin 3) (u v : graph) :
    componentPairing i u v = inner ℂ (u.val i) (v.val i) := rfl

/-- The mixed one-mode form in derivative, position and state components. -/
def oneModeGraphPairing (κ : ℝ) : MathPhys.Form graph :=
  (1 / 2 : ℂ) • (componentPairing 1 + (((1 - κ : ℝ) : ℂ)) • componentPairing 2 - componentPairing 0)

theorem oneModeGraphPairing_apply (κ : ℝ) (u v : graph) :
    oneModeGraphPairing κ u v = (1 / 2 : ℂ) *
      (inner ℂ (u.val 1) (v.val 1) + (((1 - κ : ℝ) : ℂ)) *
        inner ℂ (u.val 2) (v.val 2) - inner ℂ (u.val 0) (v.val 0)) := by
  simp [oneModeGraphPairing, componentPairing_apply]

private theorem state_inner_self (x : State) :
    inner ℂ x x = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
  rfl

/-- The diagonal pairing recovers the quadratic energy. -/
theorem oneModeGraphPairing_self (κ : ℝ) (u : graph) :
    oneModeGraphPairing κ u u = (oneModeQuadraticEnergy κ u : ℂ) := by
  rw [oneModeGraphPairing_apply, oneModeQuadraticEnergy_eq,
    state_inner_self, state_inner_self, state_inner_self]
  push_cast
  ring

private theorem graph_inner_components (u v : graph) :
    inner ℂ u v = inner ℂ (u.val 0) (v.val 0) +
      inner ℂ (u.val 1) (v.val 1) + inner ℂ (u.val 2) (v.val 2) := by
  change inner ℂ u.val v.val = _
  rw [PiLp.inner_apply]
  simp [Fin.sum_univ_succ, add_assoc]

private theorem oneModeGraphPairing_zero (u v : graph) :
    oneModeGraphPairing 0 u v = (1 / 2 : ℂ) *
      (inner ℂ u v - 2 * inner ℂ (u.val 0) (v.val 0)) := by
  rw [oneModeGraphPairing_apply, graph_inner_components]
  norm_num
  ring

/-- Matrix elements of the unperturbed number form in the Hermite basis. -/
theorem oneModeGraphPairing_hermite (n : ℕ) (u : graph) :
    oneModeGraphPairing 0 (schwartzGraph (complexHermiteFunction n)) u =
      (n : ℂ) * inner ℂ (hermiteL2 n) (u.val 0) := by
  rw [oneModeGraphPairing_zero, graph_pairing_hermite, schwartzGraph_state]
  change (1 / 2 : ℂ) *
    ((((2 * n + 2 : ℝ) : ℂ)) * inner ℂ (hermiteL2 n) (u.val 0) -
      2 * inner ℂ (hermiteL2 n) (u.val 0)) = _
  push_cast
  ring

/-- The component scalings give the squeezed mixed form for arbitrary graph vectors. -/
theorem oneModeGraphPairing_dilation (κ : ℝ) (hκ : κ < 1) (u v : graph) :
    oneModeGraphPairing κ
      (spatialGraphDilation (Real.sqrt (Real.sqrt (1 - κ)))
        (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (sub_pos.mpr hκ))) u)
      (spatialGraphDilation (Real.sqrt (Real.sqrt (1 - κ)))
        (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (sub_pos.mpr hκ))) v) =
      ((Real.sqrt (1 - κ) : ℝ) : ℂ) * oneModeGraphPairing 0 u v +
        (((Real.sqrt (1 - κ) - 1) / 2 : ℝ) : ℂ) * inner ℂ (u.val 0) (v.val 0) := by
  let ν := Real.sqrt (1 - κ)
  let t := Real.sqrt ν
  have hνpos : 0 < ν := Real.sqrt_pos.mpr (sub_pos.mpr hκ)
  have htpos : 0 < t := Real.sqrt_pos.mpr hνpos
  have hν : ν ^ 2 = 1 - κ := Real.sq_sqrt (sub_pos.mpr hκ).le
  have ht : t ^ 2 = ν := Real.sq_sqrt hνpos.le
  have hD : (t : ℂ) * (t : ℂ) = (ν : ℂ) := by exact_mod_cast (show t * t = ν by nlinarith [ht])
  have hp : (1 - κ) * (t⁻¹ * t⁻¹) = ν := by
    rw [← hν, ← pow_two, inv_pow, ht]
    field_simp [ne_of_gt hνpos]
  have hP : (((1 - κ : ℝ) : ℂ)) * ((((t⁻¹ : ℝ) : ℂ)) * (((t⁻¹ : ℝ) : ℂ))) = (ν : ℂ) := by
    exact_mod_cast hp
  change oneModeGraphPairing κ (spatialGraphDilation t htpos u) (spatialGraphDilation t htpos v) =
    (ν : ℂ) * oneModeGraphPairing 0 u v + (((ν - 1) / 2 : ℝ) : ℂ) * inner ℂ (u.val 0) (v.val 0)
  rw [oneModeGraphPairing_apply, oneModeGraphPairing_apply]
  simp only [spatialGraphDilation_state, spatialGraphDilation_derivative,
    spatialGraphDilation_position, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, LinearIsometryEquiv.inner_map_map]
  calc
    _ = (1 / 2 : ℂ) * (((t : ℂ) * (t : ℂ)) * inner ℂ (u.val 1) (v.val 1) +
        ((((1 - κ : ℝ) : ℂ)) * ((((t⁻¹ : ℝ) : ℂ)) * (((t⁻¹ : ℝ) : ℂ)))) *
          inner ℂ (u.val 2) (v.val 2) - inner ℂ (u.val 0) (v.val 0)) := by ring
    _ = _ := by rw [hD, hP]; push_cast; ring

/-- Matrix elements of the squeezed form between Hermite vectors. -/
theorem oneModeGraphPairing_dilated_hermite (κ : ℝ) (hκ : κ < 1) (n m : ℕ) :
    oneModeGraphPairing κ
      (spatialGraphDilation (Real.sqrt (Real.sqrt (1 - κ)))
        (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (sub_pos.mpr hκ)))
          (schwartzGraph (complexHermiteFunction n)))
      (spatialGraphDilation (Real.sqrt (Real.sqrt (1 - κ)))
        (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (sub_pos.mpr hκ)))
          (schwartzGraph (complexHermiteFunction m))) =
      (((Real.sqrt (1 - κ) * n + (Real.sqrt (1 - κ) - 1) / 2 : ℝ) : ℂ)) *
        inner ℂ (hermiteL2 n) (hermiteL2 m) := by
  rw [oneModeGraphPairing_dilation κ hκ
    (schwartzGraph (complexHermiteFunction n))
    (schwartzGraph (complexHermiteFunction m)),
    oneModeGraphPairing_hermite, schwartzGraph_state]
  change _ * ((n : ℂ) * inner ℂ (hermiteL2 n) (hermiteL2 m)) +
    _ * inner ℂ (hermiteL2 n) (hermiteL2 m) = _
  push_cast
  ring

end StrongCoupling.Oscillator
