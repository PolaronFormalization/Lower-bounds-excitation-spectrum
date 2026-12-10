module

public import MathPhys.Analysis.Fourier.Physical
public import StrongCoupling.Analysis.Sobolev
public import StrongCoupling.Analysis.Sobolev.Weights

/-!
# Equivalence of the graph norm and weighted Fourier norm

Plancherel identifies each derivative norm with a weighted L² moment.
Summation gives quantitative bounds in both directions.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open MeasureTheory Finset Filter
open scoped Topology
namespace StrongCoupling.Analysis.Sobolev

lemma memLp_weightedFourier_of_graph {m : ℕ} (g : WeakSpace m) :
    MemLp (weightedFourier m (g.val (MultiIndex.zero m))) 2 volume :=
  (exists_weakSpace_iff_weightedFourier m
    (g.val (MultiIndex.zero m))).mp ⟨g, rfl⟩

/-- The weighted `L²` class on the physical Fourier space. -/
def weightedFourierClass {m : ℕ} (g : WeakSpace m) : L²₃ :=
  (memLp_weightedFourier_of_graph g).toLp
    (weightedFourier m (g.val (MultiIndex.zero m)))

lemma weightedFourierClass_ae {m : ℕ} (g : WeakSpace m) :
    weightedFourierClass g =ᵐ[volume]
      weightedFourier m (g.val (MultiIndex.zero m)) :=
  (memLp_weightedFourier_of_graph g).coeFn_toLp

lemma weightedFourierClass_norm_sq {m : ℕ} (g : WeakSpace m) :
    ‖weightedFourierClass g‖ ^ 2 =
      ∫ k, ‖weightedFourier m (g.val (MultiIndex.zero m)) k‖ ^ 2 ∂volume := by
  rw [MathPhys.L2.norm_sq (𝕜 := ℂ)]
  apply integral_congr_ae
  filter_upwards [weightedFourierClass_ae g] with k hk
  rw [hk]

lemma integrable_sq_weightedFourier {m : ℕ} (g : WeakSpace m) :
    Integrable (fun k => ‖weightedFourier m
      (g.val (MultiIndex.zero m)) k‖ ^ 2) volume :=
  (memLp_two_iff_integrable_sq_norm
    (aestronglyMeasurable_weightedFourier m _)).mp
      (memLp_weightedFourier_of_graph g)

lemma memLp_coordinateMoment_of_graph {m : ℕ} (g : WeakSpace m)
    (β : MultiIndex m) :
    MemLp (fun k => (coordinateMonomial β k : ℂ) *
      (physicalFourier ℝ³ ℂ) (g.val (MultiIndex.zero m)) k) 2 volume :=
  (memLp_weightedFourier_iff m _).mp (memLp_weightedFourier_of_graph g) β

lemma integrable_sq_coordinateMoment {m : ℕ} (g : WeakSpace m)
    (β : MultiIndex m) :
    Integrable (fun k => ‖(coordinateMonomial β k : ℂ) *
      (physicalFourier ℝ³ ℂ) (g.val (MultiIndex.zero m)) k‖ ^ 2) volume :=
  (memLp_two_iff_integrable_sq_norm
    (aestronglyMeasurable_coordinateMoment β _)).mp
      (memLp_coordinateMoment_of_graph g β)

/-- The phase-free coordinate moment has the squared norm of its weak derivative. -/
lemma integral_sq_coordinateMoment {m : ℕ} (g : WeakSpace m)
    (β : MultiIndex m) :
    (∫ k, ‖(coordinateMonomial β k : ℂ) *
      (physicalFourier ℝ³ ℂ) (g.val (MultiIndex.zero m)) k‖ ^ 2 ∂volume) =
        ‖g.val β‖ ^ 2 := by
  calc
    _ = ∫ k, ‖(physicalFourier ℝ³ ℂ) (g.val β) k‖ ^ 2 ∂volume := by
      apply integral_congr_ae
      filter_upwards [weakSpace_fourier_ae g β] with k hk
      rw [hk, norm_mul, norm_mul, norm_fourierMonomial]
    _ = ‖(physicalFourier ℝ³ ℂ) (g.val β)‖ ^ 2 := (MathPhys.L2.norm_sq (𝕜 := ℂ) _).symm
    _ = _ := by rw [LinearIsometryEquiv.norm_map]

lemma integrable_coordinateMomentSum {m : ℕ} (g : WeakSpace m) :
    Integrable (fun k => ∑ β : MultiIndex m,
      ‖(coordinateMonomial β k : ℂ) *
        (physicalFourier ℝ³ ℂ) (g.val (MultiIndex.zero m)) k‖ ^ 2) volume :=
  integrable_finsetSum Finset.univ (fun β _ => integrable_sq_coordinateMoment g β)

/-- Integrating the finite moment sum gives precisely the Hilbert graph norm. -/
lemma integral_coordinateMomentSum {m : ℕ} (g : WeakSpace m) :
    (∫ k, ∑ β : MultiIndex m,
      ‖(coordinateMonomial β k : ℂ) *
        (physicalFourier ℝ³ ℂ) (g.val (MultiIndex.zero m)) k‖ ^ 2 ∂volume) =
      ‖g‖ ^ 2 := by
  rw [integral_finsetSum Finset.univ (fun β _ => integrable_sq_coordinateMoment g β)]
  simp_rw [integral_sq_coordinateMoment]
  exact (weakSpace_norm_sq m g).symm

/-- The weighted Fourier norm controls the Sobolev graph norm. -/
theorem sobolev_norm_sq_le_weightedFourierClass {m : ℕ} (g : WeakSpace m) :
    ‖g‖ ^ 2 ≤ (Fintype.card (MultiIndex m) : ℝ) *
      ‖weightedFourierClass g‖ ^ 2 := by
  rw [← integral_coordinateMomentSum g, weightedFourierClass_norm_sq,
    ← integral_const_mul]
  apply integral_mono (integrable_coordinateMomentSum g)
    ((integrable_sq_weightedFourier g).const_mul _)
  intro k
  calc
    _ ≤ ∑ _β : MultiIndex m,
        ‖weightedFourier m (g.val (MultiIndex.zero m)) k‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro β _
      exact pow_le_pow_left₀ (norm_nonneg _)
        (coordinateMoment_norm_le_weighted β _ k) 2
    _ = _ := by simp

/-- The reverse comparison has the explicit constant `4^m`, including order zero. -/
theorem weightedFourierClass_norm_sq_le_sobolev {m : ℕ} (g : WeakSpace m) :
    ‖weightedFourierClass g‖ ^ 2 ≤ (4 : ℝ) ^ m * ‖g‖ ^ 2 := by
  rw [weightedFourierClass_norm_sq, ← integral_coordinateMomentSum g,
    ← integral_const_mul]
  exact integral_mono (integrable_sq_weightedFourier g)
    ((integrable_coordinateMomentSum g).const_mul _)
    (weightedFourier_norm_sq_le_sum m _)

end StrongCoupling.Analysis.Sobolev

end
