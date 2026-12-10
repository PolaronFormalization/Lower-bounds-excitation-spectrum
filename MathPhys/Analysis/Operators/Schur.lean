module

public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Module

/-!
# Bounded block operators and Schur elimination

For the block operator with entries `A, C; B, D`, an inverse of `D`
reduces inversion and kernel equations to the Schur complement
`A - C D⁻¹ B`. Both inverse identities and the triangular factorization
are proved on the complete product space.
-/

@[expose] public section

noncomputable section

namespace MathPhys.Block

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

def operator (A : E →L[ℂ] E) (C : F →L[ℂ] E)
    (B : E →L[ℂ] F) (D : F →L[ℂ] F) : (E × F) →L[ℂ] (E × F) :=
  ((A.comp (.fst ℂ E F)) + C.comp (.snd ℂ E F)).prod
    ((B.comp (.fst ℂ E F)) + D.comp (.snd ℂ E F))

def schurComplement (A : E →L[ℂ] E) (C : F →L[ℂ] E)
    (B : E →L[ℂ] F) (Di : F →L[ℂ] F) : E →L[ℂ] E :=
  A - C.comp (Di.comp B)

def solveFirst (C : F →L[ℂ] E) (Di : F →L[ℂ] F) (Si : E →L[ℂ] E) :
    (E × F) →L[ℂ] E :=
  Si.comp ((.fst ℂ E F) - C.comp (Di.comp (.snd ℂ E F)))

def inverse (C : F →L[ℂ] E) (B : E →L[ℂ] F)
    (Di : F →L[ℂ] F) (Si : E →L[ℂ] E) : (E × F) →L[ℂ] (E × F) :=
  (solveFirst C Di Si).prod
    (Di.comp ((.snd ℂ E F) - B.comp (solveFirst C Di Si)))

@[simp] theorem operator_apply (A : E →L[ℂ] E) (C : F →L[ℂ] E)
    (B : E →L[ℂ] F) (D : F →L[ℂ] F) (u : E × F) :
    operator A C B D u = (A u.1 + C u.2, B u.1 + D u.2) := rfl

@[simp] theorem schurComplement_apply (A : E →L[ℂ] E) (C : F →L[ℂ] E)
    (B : E →L[ℂ] F) (Di : F →L[ℂ] F) (u : E) :
    schurComplement A C B Di u = A u - C (Di (B u)) := rfl

theorem comp_inverse (A : E →L[ℂ] E) (C : F →L[ℂ] E)
    (B : E →L[ℂ] F) (D Di : F →L[ℂ] F) (Si : E →L[ℂ] E)
    (hD : ∀ y, D (Di y) = y)
    (hS : ∀ x, schurComplement A C B Di (Si x) = x) :
    (operator A C B D).comp (inverse C B Di Si) = .id ℂ (E × F) := by
  apply ContinuousLinearMap.ext
  intro f
  apply Prod.ext
  · let x := Si (f.1 - C (Di f.2))
    have hx := hS (f.1 - C (Di f.2))
    change A x - C (Di (B x)) = f.1 - C (Di f.2) at hx
    change A x + C (Di (f.2 - B x)) = f.1
    rw [map_sub, map_sub]
    calc
      A x + (C (Di f.2) - C (Di (B x))) =
          (A x - C (Di (B x))) + C (Di f.2) := by module
      _ = f.1 := by rw [hx]; module
  · change B (Si (f.1 - C (Di f.2))) +
      D (Di (f.2 - B (Si (f.1 - C (Di f.2))))) = f.2
    rw [hD]
    module

theorem inverse_comp (A : E →L[ℂ] E) (C : F →L[ℂ] E)
    (B : E →L[ℂ] F) (D Di : F →L[ℂ] F) (Si : E →L[ℂ] E)
    (hD : ∀ y, Di (D y) = y)
    (hS : ∀ x, Si (schurComplement A C B Di x) = x) :
    (inverse C B Di Si).comp (operator A C B D) = .id ℂ (E × F) := by
  apply ContinuousLinearMap.ext
  intro f
  have he : A f.1 + C f.2 - C (Di (B f.1 + D f.2)) =
      schurComplement A C B Di f.1 := by
    rw [map_add, hD, map_add, schurComplement_apply]
    module
  have hx : Si (A f.1 + C f.2 - C (Di (B f.1 + D f.2))) = f.1 := by
    rw [he, hS]
  apply Prod.ext
  · exact hx
  · change Di (B f.1 + D f.2 - B (Si (A f.1 + C f.2 - C (Di (B f.1 + D f.2))))) = f.2
    rw [hx]
    have hy : B f.1 + D f.2 - B f.1 = D f.2 := by module
    rw [hy, hD]

theorem factorization (A : E →L[ℂ] E) (C : F →L[ℂ] E)
    (B : E →L[ℂ] F) (D Di : F →L[ℂ] F)
    (hD : ∀ y, D (Di y) = y) (hDi : ∀ y, Di (D y) = y) :
    operator A C B D =
      (operator (.id ℂ E) (C.comp Di) 0 (.id ℂ F)).comp
        ((operator (schurComplement A C B Di) 0 0 D).comp
          (operator (.id ℂ E) 0 (Di.comp B) (.id ℂ F))) := by
  apply ContinuousLinearMap.ext
  intro u
  apply Prod.ext <;>
    simp only [ContinuousLinearMap.comp_apply, operator_apply,
      ContinuousLinearMap.id_apply, zero_apply,
      zero_add, add_zero, map_add, hD, hDi, schurComplement_apply]; module

theorem kernel_iff (A : E →L[ℂ] E) (C : F →L[ℂ] E)
    (B : E →L[ℂ] F) (D Di : F →L[ℂ] F)
    (hD : ∀ y, D (Di y) = y) (hDi : ∀ y, Di (D y) = y) (u : E × F) :
    operator A C B D u = 0 ↔
      schurComplement A C B Di u.1 = 0 ∧ u.2 = -Di (B u.1) := by
  constructor
  · intro h
    have h₀ : A u.1 + C u.2 = 0 := congrArg Prod.fst h
    have h₁ : B u.1 + D u.2 = 0 := congrArg Prod.snd h
    have hd : D u.2 = -B u.1 :=
      (eq_neg_iff_add_eq_zero).mpr (by simpa only [add_comm] using h₁)
    have hy : u.2 = -Di (B u.1) := by
      rw [← hDi u.2, hd, map_neg]
    refine ⟨?_, hy⟩
    simpa only [hy, map_neg, sub_eq_add_neg, schurComplement_apply] using h₀
  · rintro ⟨hs, hy⟩
    apply Prod.ext
    · change A u.1 + C u.2 = 0
      simpa only [schurComplement_apply, hy, map_neg, sub_eq_add_neg] using hs
    · change B u.1 + D u.2 = 0
      rw [hy, map_neg, hD]
      exact add_neg_cancel _


end MathPhys.Block
