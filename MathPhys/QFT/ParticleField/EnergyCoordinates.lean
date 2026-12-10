module

public import MathPhys.QFT.ParticleField.JointCoordinates
public import MathPhys.QFT.ParticleField.Energy

/-!
# Free energy in joint momentum coordinates

The independently constructed physical free-energy embedding acts in
joint momentum coordinates by the literal reciprocal weight
`(1 + ‖p‖² + n)^(-1/2)`. The statement is on the full product measure,
so it can be transported through measure-preserving momentum shears.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace ParticleField

/-- The normalized physical free embedding has its literal joint momentum coefficient. -/
theorem jointSector_reciprocal (n : ℕ) (u : Space) :
    jointSector n (reciprocalField.toL2 u) =ᵐ[volume.prod (Fock.sectorMeasure n)]
      fun p => (reciprocalWeight p.1 n : ℂ) * jointSector n u p := by
  have hm : Measurable (fun p : Fock.Momentum × Fock.Configuration n =>
      (reciprocalWeight p.1 n : ℂ)) := by
    unfold reciprocalWeight energyWeight
    fun_prop
  apply (Measure.ae_prod_iff_ae_ae
    ((Lp.stronglyMeasurable _).measurableSet_eq_fun
      (hm.stronglyMeasurable.mul (Lp.stronglyMeasurable (jointSector n u))))).mpr
  filter_upwards [jointSector_ae n (reciprocalField.toL2 u), jointSector_ae n u,
    reciprocalField.toL2_apply u] with p hJ hU hR
  filter_upwards [hJ, hU,
    Lp.coeFn_smul (reciprocalWeight p n : ℂ) (Fock.sectorEmbedding n (u p n))]
    with k hJ hU hs
  change jointSector n (reciprocalField.toL2 u) (p, k) =
    (reciprocalWeight p n : ℂ) * jointSector n u (p, k)
  rw [hJ, hR]
  change Fock.sectorEmbedding n (reciprocalMap p (u p) n) k = _
  rw [reciprocalMap_apply, map_smul, hs, Pi.smul_apply, hU]
  rfl

end ParticleField
