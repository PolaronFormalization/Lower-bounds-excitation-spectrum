module

public import MathPhys.QFT.ParticleField.Coordinates
public import MathPhys.QFT.ParticleField.Gauge
public import MathPhys.Analysis.Fourier.Shear

/-!
# Joint particle and boson momentum coordinates

Each full-space sector has a scalar L² realization on the product of the
particle variable and the boson configuration. The realization is the
Fubini unitary after bounded sector evaluation. It is faithful across all
sectors, commutes with the particle Fourier transform, and turns the
position gauge into its literal joint multiplication coefficient.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace ParticleField

/-- The scalar realization of a sector in the joint particle and boson variables. -/
def jointSector (n : ℕ) : Space →L[ℂ]
    Lp ℂ 2 ((volume : Measure Fock.Momentum).prod (Fock.sectorMeasure n)) :=
  (MathPhys.L2.product volume (Fock.sectorMeasure n)).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (ambientCoordinate n)

theorem jointSector_ae (n : ℕ) (u : Space) :
    ∀ᵐ x ∂volume, (fun k => jointSector n u (x, k)) =ᵐ[Fock.sectorMeasure n]
      Fock.sectorEmbedding n (u x n) := by
  filter_upwards [MathPhys.L2.product_ae volume (Fock.sectorMeasure n) (ambientCoordinate n u),
    ambientCoordinate_ae n u] with x hp hx
  change (fun k => MathPhys.L2.product volume (Fock.sectorMeasure n) (ambientCoordinate n u) (x, k))
    =ᵐ[Fock.sectorMeasure n] _
  rw [← hx]
  exact hp

/-- Equality in every joint sector implies equality of full Hilbert-space vectors. -/
theorem jointSector_ext {u v : Space} (h : ∀ n, jointSector n u = jointSector n v) : u = v := by
  apply ambientCoordinate_ext
  intro n
  exact (MathPhys.L2.product volume (Fock.sectorMeasure n)).injective (h n)

theorem jointSector_fourier (n : ℕ) (u : Space) :
    jointSector n (MathPhys.L2.physicalFourier Fock.Momentum Fock.Space u) =
      MathPhys.L2.partialFourier (Fock.sectorMeasure n) (jointSector n u) := by
  change MathPhys.L2.product volume (Fock.sectorMeasure n)
    (ambientCoordinate n (MathPhys.L2.physicalFourier Fock.Momentum Fock.Space u)) =
      MathPhys.L2.partialFourier (Fock.sectorMeasure n)
        (MathPhys.L2.product volume (Fock.sectorMeasure n) (ambientCoordinate n u))
  rw [ambientCoordinate_fourier, MathPhys.L2.partialFourier_product]

theorem gauge_phase (x : Fock.Momentum) (n : ℕ) (k : Fock.Configuration n) :
    MathPhys.L2.fourierPhase (-Fock.sectorMomentum n k) x = Fock.translationPhase x n k := by
  simp [MathPhys.L2.fourierPhase, Fock.translationPhase, inner_neg_right]

/-- The position gauge is the joint scalar multiplier with boson momentum as its symbol. -/
theorem jointSector_gauge (n : ℕ) (u : Space) :
    jointSector n (gauge u) = MathPhys.L2.modulationProduct (Fock.sectorMeasure n)
      (Fock.sectorMomentum n) (Fock.sectorMomentum_measurable n) (jointSector n u) := by
  apply Lp.ext
  apply (Measure.ae_prod_iff_ae_ae
    ((Lp.stronglyMeasurable _).measurableSet_eq_fun (Lp.stronglyMeasurable _))).mpr
  filter_upwards [jointSector_ae n (gauge u), jointSector_ae n u, gauge_sector_ae u,
    Measure.ae_ae_of_ae_prod (MathPhys.L2.modulationProduct_ae (Fock.sectorMeasure n)
      (Fock.sectorMomentum n) (Fock.sectorMomentum_measurable n) (jointSector n u))]
    with x hG hU hg hm
  filter_upwards [hG, hU, hg n, hm] with k hG hU hg hm
  rw [hG, hg, hm, hU, gauge_phase]
  rfl

end ParticleField
