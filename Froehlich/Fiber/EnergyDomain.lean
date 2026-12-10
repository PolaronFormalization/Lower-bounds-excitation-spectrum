module

public import Froehlich.Fiber.Energy

/-!
# The physical fiber form domain

The image of the energy embedding is exactly the joint maximal weighted
domain: the weighted sector representatives must be the coordinates of
one square-summable Fock vector. This includes global summability, not
just separate integrability in each sector. The adjoint of the embedding
has the same reciprocal coefficient in normalized coordinates.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped InnerProductSpace

namespace Froehlich.Fiber

/-- The free form domain as a submodule of physical Fock space. -/
def energyDomain (P : Fock.Momentum) : Submodule ℂ Fock.Space := (energyEmbedding P).range

theorem energyEmbedding_weighted_ae (P : Fock.Momentum) (u : EnergySpace P) (n : ℕ) :
    (fun k => (energyWeight P n k : ℂ) • Fock.sectorEmbedding n (energyEmbedding P u n) k)
      =ᵐ[Fock.sectorMeasure n] Fock.sectorEmbedding n (energyCoordinates P u n) :=
  sectorEnergyEmbedding_weighted_ae P n (energyCoordinates P u n)

/-- A single Fock-space output encodes both sector integrability and square summability. -/
theorem energyDomain_iff (P : Fock.Momentum) (u : Fock.Space) : u ∈ energyDomain P ↔
    ∃ v : Fock.Space, ∀ n,
      (fun k => (energyWeight P n k : ℂ) • Fock.sectorEmbedding n (u n) k)
        =ᵐ[Fock.sectorMeasure n] Fock.sectorEmbedding n (v n) := by
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨energyCoordinates P x, energyEmbedding_weighted_ae P x⟩
  · rintro ⟨v, hv⟩
    refine ⟨(energyCoordinates P).symm v, ?_⟩
    apply lp.ext
    funext n
    change sectorEnergyEmbedding P n (v n) = u n
    apply (Fock.sectorEmbedding n).injective
    apply Lp.ext
    filter_upwards [sectorEnergyEmbedding_ae P n (v n), hv n] with k hj hw
    rw [← hj, ← hw, smul_smul]
    have hn : energyWeight P n k ≠ 0 := ne_of_gt (zero_lt_one.trans_le (one_le_energyWeight P n k))
    simp [reciprocalWeight, hn]

theorem energyEmbedding_pairing (P : Fock.Momentum) (u v : EnergySpace P) :
    ⟪energyEmbedding P u, energyCoordinates P v⟫_ℂ =
      ⟪energyCoordinates P u, energyEmbedding P v⟫_ℂ := by
  apply lp.diagonalMap_symmetric (sectorEnergyEmbedding P) zero_le_one
    (sectorEnergyEmbedding_norm P)
  intro n x y
  exact Fock.sectorMultiplier_symmetric n _ _ _ (reciprocalWeight_bound P n)
    (fun k => by simp [reciprocalWeight]) x y

/-- In normalized coordinates the adjoint has the same reciprocal weight. -/
theorem energyEmbedding_adjoint (P : Fock.Momentum) (f : Fock.Space) :
    (energyEmbedding P).adjoint f =
      (energyCoordinates P).symm (energyEmbedding P ((energyCoordinates P).symm f)) := by
  apply ext_inner_left ℂ
  intro u
  rw [ContinuousLinearMap.adjoint_inner_right]
  have h := energyEmbedding_pairing P u ((energyCoordinates P).symm f)
  rw [LinearIsometryEquiv.apply_symm_apply] at h
  refine h.trans ?_
  have hi := (energyCoordinates P).inner_map_map u
    ((energyCoordinates P).symm (energyEmbedding P ((energyCoordinates P).symm f)))
  simpa only [LinearIsometryEquiv.apply_symm_apply] using hi

theorem energyEmbedding_adjoint_ae (P : Fock.Momentum) (f : Fock.Space) (n : ℕ) :
    (fun k => reciprocalWeight P n k • Fock.sectorEmbedding n (f n) k)
      =ᵐ[Fock.sectorMeasure n]
        Fock.sectorEmbedding n (energyCoordinates P ((energyEmbedding P).adjoint f) n) := by
  rw [energyEmbedding_adjoint, LinearIsometryEquiv.apply_symm_apply, energyEmbedding_apply,
    LinearIsometryEquiv.apply_symm_apply]
  exact sectorEnergyEmbedding_ae P n (f n)

end Froehlich.Fiber
