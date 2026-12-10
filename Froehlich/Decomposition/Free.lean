module

public import Froehlich.DirectIntegral.Free
public import MathPhys.Analysis.Forms.Equivalence

public import Froehlich.DirectIntegral.Energy
public import MathPhys.QFT.ParticleField.EnergyCoordinates
public import MathPhys.QFT.ParticleField.MomentumShift

/-!
# The free-energy LLP equivalence

The physical free energy space was defined independently using particle
momentum and the weight `√(1+‖p‖²+n)`. The integrated fiber energy uses
`√(1+‖P-Σkᵢ‖²+n)`. The actual LLP momentum shear identifies these weights
and gives a unitary between their complete normalized energy coordinates.

The embedding identity proves exact transport of the entire free form
domain, and the coordinate isometry proves equality of the free forms.
No kinetic intertwining or domain equality is assumed as input.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace Froehlich.Decomposition

theorem reciprocalWeight_shift (P : Fock.Momentum) (n : ℕ) (k : Fock.Configuration n) :
    (ParticleField.reciprocalWeight (P - Fock.sectorMomentum n k) n : ℂ) =
      Fiber.reciprocalWeight P n k := by
  have he : ParticleField.energyWeight (P - Fock.sectorMomentum n k) n =
      Fiber.energyWeight P n k := by
    unfold ParticleField.energyWeight Fiber.energyWeight Fiber.freeSymbol
    rw [norm_sub_rev (Fock.sectorMomentum n k) P]
    congr 1
    ring
  simp only [ParticleField.reciprocalWeight, Fiber.reciprocalWeight, he]

/-- The global fiber embedding has its literal reciprocal coefficient in joint coordinates. -/
theorem jointSector_fiberEmbedding (n : ℕ) (u : ParticleField.Space) :
    ParticleField.jointSector n (DirectIntegral.embedding u) =ᵐ[volume.prod (Fock.sectorMeasure n)]
      fun p => Fiber.reciprocalWeight p.1 n p.2 * ParticleField.jointSector n u p := by
  have hm : Measurable (fun p : Fock.Momentum × Fock.Configuration n =>
      Fiber.reciprocalWeight p.1 n p.2) := by
    unfold Fiber.reciprocalWeight Fiber.energyWeight Fiber.freeSymbol Fock.sectorMomentum
    fun_prop
  apply (Measure.ae_prod_iff_ae_ae
    ((Lp.stronglyMeasurable _).measurableSet_eq_fun
      (hm.stronglyMeasurable.mul (Lp.stronglyMeasurable (ParticleField.jointSector n u))))).mpr
  filter_upwards [ParticleField.jointSector_ae n (DirectIntegral.embedding u),
    ParticleField.jointSector_ae n u, DirectIntegral.embedding_ae u] with P hJ hU hE
  filter_upwards [hJ, hU, Fiber.sectorEnergyEmbedding_ae P n (u P n)] with k hJ hU hs
  change ParticleField.jointSector n (DirectIntegral.embedding u) (P, k) =
    Fiber.reciprocalWeight P n k * ParticleField.jointSector n u (P, k)
  rw [hE] at hJ
  change ParticleField.jointSector n (DirectIntegral.embedding u) (P, k) =
    Fock.sectorEmbedding n (Fiber.sectorEnergyEmbedding P n (u P n)) k at hJ
  rw [hJ, ← hs, hU]
  rfl

/-- The literal momentum shear intertwines the two independently defined reciprocal weights. -/
theorem momentumShift_reciprocal (u : ParticleField.Space) :
    ParticleField.momentumShift (ParticleField.reciprocalField.toL2 u) =
      DirectIntegral.embedding (ParticleField.momentumShift u) := by
  apply ParticleField.jointSector_ext
  intro n
  apply Lp.ext
  filter_upwards [ParticleField.momentumShift_ae n (ParticleField.reciprocalField.toL2 u),
    jointSector_fiberEmbedding n (ParticleField.momentumShift u),
    (MathPhys.L2.shear_preserving (Fock.sectorMeasure n) (Fock.sectorMomentum n)
      (Fock.sectorMomentum_measurable n)).quasiMeasurePreserving.ae
        (ParticleField.jointSector_reciprocal n u), ParticleField.momentumShift_ae n u]
    with p hS hE hR hu
  simp only [MathPhys.L2.shearCoordinates_apply] at hR
  rw [hS, hR, hE, hu, reciprocalWeight_shift]

/-- The unitary from physical free-energy coordinates to global fiber-energy coordinates. -/
def energyLLP : ParticleField.EnergySpace ≃ₗᵢ[ℂ] ParticleField.Space :=
  ParticleField.energyCoordinates.trans ParticleField.momentumShift

/-- Exact intertwining of the independent physical and integrated fiber energy embeddings. -/
theorem energyLLP_embedding (u : ParticleField.EnergySpace) :
    DirectIntegral.embedding (energyLLP u) = ParticleField.llp (ParticleField.energyEmbedding u) := by
  change DirectIntegral.embedding (ParticleField.momentumShift (ParticleField.energyCoordinates u)) =
    ParticleField.llp ((MathPhys.L2.physicalFourier Fock.Momentum Fock.Space).symm
      (ParticleField.reciprocalField.toL2 (ParticleField.energyCoordinates u)))
  rw [ParticleField.llp_fourier_symm]
  exact (momentumShift_reciprocal (ParticleField.energyCoordinates u)).symm

/-- Equality of the complete free forms, including all form-domain vectors. -/
theorem energyLLP_freeForm (u v : ParticleField.EnergySpace) :
    DirectIntegral.freeForm (energyLLP u) (energyLLP v) = ParticleField.freeForm u v := by
  rw [DirectIntegral.freeForm_apply, ParticleField.freeForm_apply, energyLLP.inner_map_map,
    energyLLP_embedding, energyLLP_embedding, ParticleField.llp.inner_map_map]

/-- LLP maps the entire physical free form domain onto the entire integrated fiber form domain. -/
theorem energyLLP_domain :
    Set.range DirectIntegral.embedding = ParticleField.llp '' Set.range ParticleField.energyEmbedding := by
  ext v
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨ParticleField.energyEmbedding (energyLLP.symm u), ⟨energyLLP.symm u, rfl⟩, ?_⟩
    rw [← energyLLP_embedding, energyLLP.apply_symm_apply]
  · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
    exact ⟨energyLLP u, energyLLP_embedding u⟩

/-- LLP identifies the independently constructed physical and integrated free operators. -/
theorem llp_freeHamiltonian : ParticleField.freeHamiltonian.unitaryConj ParticleField.llp =
    DirectIntegral.freeHamiltonian := by
  apply MathPhys.CoerciveForm.associatedOperator_unitaryConj_eq
    ParticleField.freeEnergyForm.toCoerciveForm DirectIntegral.energyForm.toCoerciveForm
    energyLLP.toLinearEquiv ParticleField.llp
  · exact energyLLP_embedding
  · exact energyLLP_freeForm

end Froehlich.Decomposition
