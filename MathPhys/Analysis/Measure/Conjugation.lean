module

public import MathPhys.Analysis.Measure.L2
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-!
# Complex conjugation on scalar L²

Pointwise scalar conjugation descends to an involutive semilinear
isometric equivalence of the actual L² classes. It conjugates the inner
product and respects the almost-everywhere representatives.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace MathPhys.L2

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

def conjugationMap : Lp ℂ 2 μ →ₗ⋆[ℂ] Lp ℂ 2 μ where
  toFun := Complex.conjCLE.toContinuousLinearMap.compLp
  map_add' u v := (Complex.conjCLE.toContinuousLinearMap.compLpL 2 μ).map_add u v
  map_smul' c u := by
    apply Lp.ext
    filter_upwards [Complex.conjCLE.toContinuousLinearMap.coeFn_compLp (c • u),
      Complex.conjCLE.toContinuousLinearMap.coeFn_compLp u, Lp.coeFn_smul c u,
      Lp.coeFn_smul ((starRingEnd ℂ) c) (Complex.conjCLE.toContinuousLinearMap.compLp u)]
      with x hc hu hs ht
    change Complex.conjCLE.toContinuousLinearMap.compLp (c • u) x =
      (starRingEnd ℂ) ((c • u) x) at hc
    change Complex.conjCLE.toContinuousLinearMap.compLp u x = (starRingEnd ℂ) (u x) at hu
    simp only [Pi.smul_apply, smul_eq_mul] at hs ht
    rw [hc, hs, map_mul, ht, hu]

theorem conjugationMap_ae (u : Lp ℂ 2 μ) :
    conjugationMap μ u =ᵐ[μ] fun x => (starRingEnd ℂ) (u x) :=
  Complex.conjCLE.toContinuousLinearMap.coeFn_compLp u

theorem conjugationMap_norm (u : Lp ℂ 2 μ) : ‖conjugationMap μ u‖ = ‖u‖ := by
  have hn := (conjugationMap_ae μ u).mono (fun x hx => by
    have h : ‖conjugationMap μ u x‖ = ‖u x‖ := by rw [hx, RCLike.norm_conj]
    exact h)
  exact le_antisymm (Lp.norm_le_norm_of_ae_le (hn.mono (fun _ h => h.le)))
    (Lp.norm_le_norm_of_ae_le (hn.mono (fun _ h => h.ge)))

theorem conjugationMap_involution (u : Lp ℂ 2 μ) : conjugationMap μ (conjugationMap μ u) = u := by
  apply Lp.ext
  filter_upwards [conjugationMap_ae μ (conjugationMap μ u), conjugationMap_ae μ u] with x hc hu
  rw [hc, hu, starRingEnd_self_apply]

/-- Actual scalar L² conjugation, as an antiunitary involution. -/
def conjugation : Lp ℂ 2 μ ≃ₗᵢ⋆[ℂ] Lp ℂ 2 μ where
  toLinearEquiv := { conjugationMap μ with
    invFun := conjugationMap μ
    left_inv := conjugationMap_involution μ
    right_inv := conjugationMap_involution μ }
  norm_map' := conjugationMap_norm μ

theorem conjugation_ae (u : Lp ℂ 2 μ) :
    conjugation μ u =ᵐ[μ] fun x => (starRingEnd ℂ) (u x) := conjugationMap_ae μ u

@[simp] theorem conjugation_involution (u : Lp ℂ 2 μ) : conjugation μ (conjugation μ u) = u :=
  conjugationMap_involution μ u

theorem conjugation_inner (u v : Lp ℂ 2 μ) :
    ⟪conjugation μ u, conjugation μ v⟫_ℂ = (starRingEnd ℂ) ⟪u, v⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def, ← integral_conj]
  apply integral_congr_ae
  filter_upwards [conjugation_ae μ u, conjugation_ae μ v] with x hu hv
  rw [hu, hv]
  simp only [RCLike.inner_apply, map_mul, starRingEnd_self_apply]

end MathPhys.L2
