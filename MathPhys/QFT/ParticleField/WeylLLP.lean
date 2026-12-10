module

public import MathPhys.QFT.ParticleField.Weyl
public import MathPhys.QFT.Fock.WeylTranslation
public import MathPhys.QFT.ParticleField.LLPMap

/-!
# LLP transformation of position-dependent displacement

The position-dependent Weyl unitary becomes the constant Fock Weyl
unitary under the actual LLP transform. The gauge removes the negative
plane-wave smearing, and physical Fourier naturality handles the remaining
constant bounded operator. The identity holds on the full Hilbert space.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace ParticleField

/-- The gauge removes the position dependence of the Weyl displacement. -/
theorem gauge_weyl (f : Fock.OneParticleSpace) (u : Space) :
    gauge (weyl f u) = (Fock.weyl f : Fock.Space →L[ℂ] Fock.Space).compLp (gauge u) := by
  apply Lp.ext
  filter_upwards [gauge_ae (weyl f u),weyl_ae f u,gauge_ae u,
    (Fock.weyl f : Fock.Space →L[ℂ] Fock.Space).coeFn_compLp (gauge u)]
    with x hg hw hgu ht
  rw [hg,hw,ht,hgu,Fock.translation_weyl]
  have he : Fock.modulate x (smearing f x) = f := by
    change Fock.modulate x (Fock.modulate (-x) f) = f
    rw [← Fock.modulate_add,add_neg_cancel,Fock.modulate_zero]
  rw [he]
  rfl

/-- The full position unitary is exactly the LLP transport of constant Fock displacement. -/
theorem llp_weyl (f : Fock.OneParticleSpace) (u : Space) :
    llp (weyl f u) = (Fock.weyl f : Fock.Space →L[ℂ] Fock.Space).compLp (llp u) := by
  rw [llp_apply,gauge_weyl,MathPhys.L2.physicalFourier_map,llp_apply]

end ParticleField
