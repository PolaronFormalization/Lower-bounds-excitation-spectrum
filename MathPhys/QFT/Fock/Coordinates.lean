module

public import MathPhys.QFT.Fock.Sectors
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-!
# Scalar vacuum and coordinate splitting

The scalar vacuum sector embeds isometrically as constant functions on the
empty configuration space. All sectors therefore admit a uniform inclusion
into their ambient L² space. Splitting off one momentum coordinate preserves
the product measure and identifies the remaining coordinates in their fixed order.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace Fock

theorem sectorMeasure_zero : sectorMeasure 0 = Measure.dirac (fun i => Fin.elim0 i) :=
  Measure.pi_of_empty _ _

instance : IsProbabilityMeasure (sectorMeasure 0) where
  measure_univ := Measure.pi_empty_univ _

/-- The scalar vacuum as a constant L² function on the empty product. -/
def vacuumEmbedding : ℂ →ₗᵢ[ℂ] AmbientSector 0 where
  toLinearMap := Lp.constₗ 2 (sectorMeasure 0) ℂ
  norm_map' c := by
    change ‖Lp.const 2 (sectorMeasure 0) c‖ = ‖c‖
    have h := Lp.norm_const' (p := (2 : ℝ≥0∞)) (μ := sectorMeasure 0) (c := c)
      (by norm_num) (by norm_num)
    simpa [measureReal_def] using h

theorem vacuumEmbedding_ae (c : ℂ) :
    vacuumEmbedding c =ᵐ[sectorMeasure 0] (fun _ => c) := Lp.coeFn_const _ _ _

/-- Inclusion of each bosonic sector, including the scalar vacuum, into L². -/
def sectorEmbedding : (n : ℕ) → Sector n →ₗᵢ[ℂ] AmbientSector n
  | 0 => vacuumEmbedding
  | n + 1 => (symmetricSector (n + 1)).toSubmodule.subtypeₗᵢ

theorem sectorEmbedding_mem (n : ℕ) (u : Sector n) :
    sectorEmbedding n u ∈ symmetricSector n := by
  cases n with
  | zero =>
    intro τ
    have hτ : τ = 1 := Subsingleton.elim _ _
    rw [hτ, permutation_one]
  | succ n => exact u.property

/-- Split a distinguished coordinate from the remaining ordered configuration. -/
def splitCoordinates (n : ℕ) (j : Fin (n + 1)) :
    Configuration (n + 1) ≃ᵐ Momentum × Configuration n :=
  MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Momentum) j

theorem splitCoordinates_apply (n : ℕ) (j : Fin (n + 1)) (k : Configuration (n + 1)) :
    splitCoordinates n j k = (k j, fun i => k (j.succAbove i)) := rfl

/-- Coordinate splitting preserves Lebesgue product measure. -/
theorem splitCoordinates_preserving (n : ℕ) (j : Fin (n + 1)) :
    MeasurePreserving (splitCoordinates n j) (sectorMeasure (n + 1))
      ((volume : Measure Momentum).prod (sectorMeasure n)) :=
  measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => (volume : Measure Momentum)) j

end Fock
