module

public import MathPhys.Analysis.Operators.Shift
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Tactic.Abel

/-!
# Resolvents of unbounded operators

The resolvent at `z` is an everywhere-defined bounded two-sided inverse of
`A - z`. Its image must lie in the actual operator domain. We use explicit
inverse identities so that no composition of unbounded operators is implicit.
The first resolvent identity, commutation, and the adjoint relation then follow
from these exact inverse conditions.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace LinearPMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A bounded, everywhere-defined two-sided inverse of `A - z`. -/
structure IsResolvent (A : H →ₗ.[ℂ] H) (z : ℂ) (R : H →L[ℂ] H) : Prop where
  mem_domain : ∀ f, R f ∈ A.domain
  left_inv : ∀ f, A.shift z ⟨R f, mem_domain f⟩ = f
  right_inv : ∀ u : A.domain, R (A.shift z u) = (u : H)

namespace IsResolvent

variable {A : H →ₗ.[ℂ] H} {z : ℂ} {R S : H →L[ℂ] H}

/-- The resolvent, viewed as taking values in the operator domain. -/
def input (h : A.IsResolvent z R) (f : H) : A.domain :=
  ⟨R f, h.mem_domain f⟩

@[simp] theorem input_coe (h : A.IsResolvent z R) (f : H) :
    (h.input f : H) = R f := rfl

@[simp] theorem shift_input (h : A.IsResolvent z R) (f : H) :
    A.shift z (h.input f) = f := h.left_inv f

/-- The bounded inverse of the shifted operator is unique. -/
theorem unique (hR : A.IsResolvent z R) (hS : A.IsResolvent z S) : R = S := by
  ext f
  have h := hR.right_inv (hS.input f)
  rw [hS.shift_input, input_coe] at h
  exact h

end IsResolvent

/-- The first resolvent identity, for two bounded inverses of the same operator. -/
lemma IsResolvent.sub_eq {T : H →ₗ.[ℂ] H} {z w : ℂ} {Rz Rw : H →L[ℂ] H}
    (hz : IsResolvent T z Rz) (hw : IsResolvent T w Rw) :
    Rz - Rw = (z-w) • (Rz.comp Rw) := by
  ext f
  have hA : shift T z (hw.input f) = f + (w-z) • Rw f := by
    have he := hw.shift_input f
    change T (hw.input f)-w • Rw f = f at he
    change T (hw.input f)-z • Rw f = f + (w-z) • Rw f
    calc
      T (hw.input f)-z • Rw f = (T (hw.input f)-w • Rw f)+(w-z) • Rw f := by module
      _ = f+(w-z) • Rw f := congrArg (fun v : H => v+(w-z) • Rw f) he
  have he := (hz.right_inv (hw.input f)).symm.trans (congrArg Rz hA)
  rw [Rz.map_add, Rz.map_smul] at he
  change Rz f - Rw f = (z-w) • Rz (Rw f)
  change Rw f = Rz f+(w-z) • Rz (Rw f) at he
  conv_lhs => rw [he]
  module

/-- Two resolvents of the same operator commute. -/
lemma IsResolvent.comp_comm {T : H →ₗ.[ℂ] H} {z w : ℂ} {Rz Rw : H →L[ℂ] H}
    (hz : IsResolvent T z Rz) (hw : IsResolvent T w Rw) : Rz.comp Rw = Rw.comp Rz := by
  by_cases hzw : z = w
  · have he : Rz = Rw := IsResolvent.unique (hzw ▸ hz) hw
    rw [he]
  · ext f
    change Rz (Rw f) = Rw (Rz f)
    have h1 := congrArg (fun L : H →L[ℂ] H => L f) (IsResolvent.sub_eq hz hw)
    have h2 := congrArg (fun L : H →L[ℂ] H => L f) (IsResolvent.sub_eq hw hz)
    change Rz f-Rw f = (z-w) • Rz (Rw f) at h1
    change Rw f-Rz f = (w-z) • Rw (Rz f) at h2
    have he : (z-w) • Rz (Rw f) = (z-w) • Rw (Rz f) := by
      calc
        (z-w) • Rz (Rw f) = Rz f-Rw f := h1.symm
        _ = -(Rw f-Rz f) := by abel
        _ = -((w-z) • Rw (Rz f)) := congrArg Neg.neg h2
        _ = (z-w) • Rw (Rz f) := by module
    have hh := congrArg (fun v : H => (z-w)⁻¹ • v) he
    simpa only [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hzw), one_smul] using hh

section Adjoint
variable [CompleteSpace H]
/-- For a symmetric operator, resolvents at conjugate parameters are adjoints. -/
lemma IsResolvent.adjoint_eq {T : H →ₗ.[ℂ] H} (hs : T.IsFormalAdjoint T) {z : ℂ}
    {Rz Rc : H →L[ℂ] H} (hz : IsResolvent T z Rz) (hc : IsResolvent T ((starRingEnd ℂ) z) Rc) :
    Rz.adjoint = Rc := by
  apply Eq.symm
  apply (ContinuousLinearMap.eq_adjoint_iff Rc Rz).mpr
  intro f g
  have hx := hc.shift_input f
  have hy := hz.shift_input g
  have hsym := hs (hc.input f) (hz.input g)
  change ⟪T (hc.input f), Rz g⟫_ℂ = ⟪Rc f, T (hz.input g)⟫_ℂ at hsym
  change T (hc.input f)-(starRingEnd ℂ) z • Rc f = f at hx
  change T (hz.input g)-z • Rz g = g at hy
  change ⟪Rc f, g⟫_ℂ = ⟪f,Rz g⟫_ℂ
  calc
    ⟪Rc f, g⟫_ℂ = ⟪Rc f, T (hz.input g)-z • Rz g⟫_ℂ :=
      congrArg (fun v : H => ⟪Rc f,v⟫_ℂ) hy.symm
    _ = ⟪T (hc.input f)-(starRingEnd ℂ) z • Rc f,Rz g⟫_ℂ := by
      simp only [inner_sub_right, inner_smul_right, inner_sub_left, inner_smul_left,
        starRingEnd_apply, star_star]
      exact congrArg (fun a : ℂ => a-z * ⟪Rc f,Rz g⟫_ℂ) hsym.symm
    _ = ⟪f,Rz g⟫_ℂ := congrArg (fun v : H => ⟪v,Rz g⟫_ℂ) hx

end Adjoint


end LinearPMap
