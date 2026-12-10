module

public import MathPhys.QFT.ParticleField.LLP
public import MathPhys.Analysis.Fourier.Map
public import MathPhys.Analysis.Measure.OperatorField

/-!
# Bounded coefficient maps under the LLP transformation

A fixed bounded Fock-space map that commutes with field translations
commutes with LLP. More generally, if conjugation by the position gauge
turns a bounded operator field into a constant map, LLP intertwines its
L² action with that constant map. Fourier naturality supplies the second
step. These identities apply to normalized number-domain field operators.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace ParticleField

/-- A bounded map commuting with field translations commutes with the position gauge. -/
theorem gauge_map (T : Fock.Space →L[ℂ] Fock.Space)
    (hT : ∀ x v, Fock.translation x (T v) = T (Fock.translation x v)) (u : Space) :
    gauge (T.compLp u) = T.compLp (gauge u) := by
  apply Lp.ext
  filter_upwards [gauge_ae (T.compLp u), T.coeFn_compLp u,
    T.coeFn_compLp (gauge u), gauge_ae u] with x hg ht htg hgu
  rw [hg, ht, htg, hgu, hT]

/-- The same fixed bounded map commutes with the actual LLP unitary. -/
theorem llp_map (T : Fock.Space →L[ℂ] Fock.Space)
    (hT : ∀ x v, Fock.translation x (T v) = T (Fock.translation x v)) (u : Space) :
    llp (T.compLp u) = T.compLp (llp u) := by
  rw [llp_apply, gauge_map T hT, MathPhys.L2.physicalFourier_map, llp_apply]

/-- A pointwise gauge identity lifts to the full Bochner L² action. -/
theorem gauge_operatorField
    (M : MathPhys.OperatorField (volume : Measure Fock.Momentum) Fock.Space Fock.Space)
    (T : Fock.Space →L[ℂ] Fock.Space)
    (h : ∀ᵐ x ∂volume, ∀ v, Fock.translation x (M x v) = T (Fock.translation x v))
    (u : Space) : gauge (M.toL2 u) = T.compLp (gauge u) := by
  apply Lp.ext
  filter_upwards [gauge_ae (M.toL2 u), M.toL2_apply u,
    T.coeFn_compLp (gauge u), gauge_ae u, h] with x hg hm ht hgu hx
  rw [hg, hm, ht, hgu, hx]

/-- LLP removes a position-dependent coefficient when its gauge conjugate is constant. -/
theorem llp_operatorField
    (M : MathPhys.OperatorField (volume : Measure Fock.Momentum) Fock.Space Fock.Space)
    (T : Fock.Space →L[ℂ] Fock.Space)
    (h : ∀ᵐ x ∂volume, ∀ v, Fock.translation x (M x v) = T (Fock.translation x v))
    (u : Space) : llp (M.toL2 u) = T.compLp (llp u) := by
  rw [llp_apply, gauge_operatorField M T h, MathPhys.L2.physicalFourier_map, llp_apply]

end ParticleField
