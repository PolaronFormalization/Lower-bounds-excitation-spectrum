import StrongCoupling.Spatial.Coordinates.Fourier
import StrongCoupling.Analysis.Sobolev.Embedding
import StrongCoupling.Analysis.Sobolev.FirstOrder
import StrongCoupling.Analysis.Sobolev.FourierCoordinates
import StrongCoupling.Analysis.Sobolev.WeakGraph
import StrongCoupling.Analysis.Sobolev.Weights
import StrongCoupling.Spatial.Analysis.ClosedSubmoduleIntegration
import StrongCoupling.Spatial.Energy.MultiplierSymmetry
import StrongCoupling.Spatial.Fourier.KineticComponents

/-!
# Inverse Norm Cutoff Divergence
-/

section

/-! Smeared momentum commutators on actual maximal domains. -/
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace ENNReal
namespace SpatialInteraction
open Spatial Spatial.Analysis Spatial.Bosons Spatial.Forms

theorem closedGraph_integral {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (T : Spatial.Bosons.BosonicFockSpace →ₗ.[ℂ] Spatial.Bosons.BosonicFockSpace) (hT : T.IsClosed)
    (u v : X → Spatial.Bosons.BosonicFockSpace) (hu : Integrable u μ) (hv : Integrable v μ)
    (hgraph : ∀ᵐ x ∂μ, (u x,v x) ∈ T.graph) :
    ((∫ x, u x ∂μ),(∫ x, v x ∂μ)) ∈ T.graph := by
  have h := Spatial.Analysis.closedSubmodule_integral_mem μ T.graph hT (fun x => (u x,v x)) (hu.prodMk hv) hgraph
  have he : (∫ x, (u x,v x) ∂μ) = ((∫ x, u x ∂μ),(∫ x, v x ∂μ)) := integral_pair hu hv
  exact Eq.mp (congrArg (fun z => z ∈ T.graph) he) h

def momentumSmearingCoefficient (a : Fin 3) (S : ℕ) (k : Spatial.EuclideanSpace3) : ℂ := by
  classical
  exact if ‖k‖ ≤ (S : ℝ) then (k a : ℂ) else 0

theorem momentumSmearingCoefficient_measurable (a : Fin 3) (S : ℕ) :
    Measurable (momentumSmearingCoefficient a S) := by
  classical
  apply Measurable.ite (measurableSet_le measurable_norm measurable_const)
  · exact Complex.continuous_ofReal.measurable.comp
      (PiLp.continuous_apply (p := 2) (β := fun _ : Fin 3 => ℝ) a).measurable
  · exact measurable_const

theorem momentumSmearingCoefficient_bound (a : Fin 3) (S : ℕ) (k : Spatial.EuclideanSpace3) :
    ‖momentumSmearingCoefficient a S k‖ ≤ (S : ℝ) := by
  classical
  unfold momentumSmearingCoefficient
  split_ifs with hk
  · simpa only [Complex.norm_real,Real.norm_eq_abs] using (PiLp.norm_apply_le k a).trans hk
  · simpa only [norm_zero] using (Nat.cast_nonneg S : (0 : ℝ) ≤ S)

def momentumSmearing (a : Fin 3) (S : ℕ) (f : Spatial.OnePhonon) : Spatial.OnePhonon :=
  Spatial.Analysis.boundedMultiplier (momentumSmearingCoefficient a S)
    (momentumSmearingCoefficient_measurable a S)
    (Eventually.of_forall (momentumSmearingCoefficient_bound a S)) f

theorem momentumSmearing_ae (a : Fin 3) (S : ℕ) (f : Spatial.OnePhonon)
    (hf : ∀ᵐ k ∂(volume : Measure Spatial.EuclideanSpace3), (S : ℝ) < ‖k‖ → f k = 0) :
    momentumSmearing a S f =ᵐ[volume] (fun k => (k a : ℂ) * f k) := by
  classical
  have h := Spatial.Analysis.boundedMultiplier_ae (momentumSmearingCoefficient a S)
    (momentumSmearingCoefficient_measurable a S)
    (Eventually.of_forall (momentumSmearingCoefficient_bound a S)) f
  filter_upwards [h,hf] with k hk hzero
  have he : momentumSmearing a S f k = momentumSmearingCoefficient a S k • f k := hk.symm
  rw [he]
  change momentumSmearingCoefficient a S k * f k = _
  unfold momentumSmearingCoefficient
  by_cases hnorm : ‖k‖ ≤ (S : ℝ)
  · rw [ite_eq_left hnorm]
  · rw [ite_eq_right hnorm,hzero (lt_of_not_ge hnorm),mul_zero,mul_zero]

def coreAnnihilationAction (f : Spatial.OnePhonon) (u : boundedMomentumCore) : boundedMomentumCore :=
  ⟨annihilationRestriction f (coreNumberLift u),annihilationRestriction_preserves_core f u⟩

theorem annihilation_momentum_graph (a : Fin 3) (S : ℕ) (f : Spatial.OnePhonon)
    (hf : ∀ᵐ k ∂(volume : Measure Spatial.EuclideanSpace3), (S : ℝ) < ‖k‖ → f k = 0)
    (u : boundedMomentumCore) :
    (annihilationRestriction f (coreNumberLift u),
      annihilationRestriction f (coreNumberLift (coreMomentumAction a u)) -
        annihilationRestriction (momentumSmearing a S f) (coreNumberLift u)) ∈
      (fockRealMultiplier (fun n K => totalMomentum n K a)).graph := by
  let T := fockRealMultiplier (fun n K => totalMomentum n K a)
  have hT : T.IsClosed := fockRealMultiplier_closed _ (fun n =>
    (PiLp.continuous_apply (p := 2) (β := fun _ : Fin 3 => ℝ) a).measurable.comp (totalMomentum_measurable n))
  let A := annihilationField (coreNumberLift u)
  let B := annihilationField (coreNumberLift (coreMomentumAction a u))
  let mf := momentumSmearing a S f
  have hiA := annihilationRestriction_integrable f (coreNumberLift u)
  have hiB := annihilationRestriction_integrable f (coreNumberLift (coreMomentumAction a u))
  have hiM := annihilationRestriction_integrable mf (coreNumberLift u)
  have hpair : ∀ᵐ k ∂(volume : Measure Spatial.EuclideanSpace3),
      ((starRingEnd ℂ) (f k) • A k,
        (starRingEnd ℂ) (f k) • B k - (starRingEnd ℂ) (mf k) • A k) ∈ T.graph := by
    filter_upwards [annihilationField_momentum_graph a u,momentumSmearing_ae a S f hf] with k hk hmf
    have hsm := T.graph.smul_mem ((starRingEnd ℂ) (f k)) hk
    have he : (starRingEnd ℂ) (f k) • (B k - (k a : ℂ) • A k) =
        (starRingEnd ℂ) (f k) • B k - (starRingEnd ℂ) (mf k) • A k := by
      have hstar : (starRingEnd ℂ) (mf k) = (k a : ℂ) * (starRingEnd ℂ) (f k) := by
        dsimp [mf]
        rw [hmf,map_mul,Complex.conj_ofReal]
      have hscalar : (starRingEnd ℂ) (f k) • ((k a : ℂ) • (A k : Spatial.Bosons.BosonicFockSpace)) =
          (starRingEnd ℂ) (mf k) • A k :=
        (smul_smul ((starRingEnd ℂ) (f k)) (k a : ℂ) (A k)).trans
          (congrArg (fun c : ℂ => c • (A k : Spatial.Bosons.BosonicFockSpace))
            ((mul_comm ((starRingEnd ℂ) (f k)) (k a : ℂ)).trans hstar.symm))
      exact (smul_sub ((starRingEnd ℂ) (f k)) (B k) ((k a : ℂ) • A k)).trans
        (congrArg (fun z : Spatial.Bosons.BosonicFockSpace => (starRingEnd ℂ) (f k) • B k - z) hscalar)
    change ((starRingEnd ℂ) (f k) • A k,
      (starRingEnd ℂ) (f k) • (B k - (k a : ℂ) • A k)) ∈ T.graph at hsm
    rwa [he] at hsm
  have hi := closedGraph_integral volume T hT _ _ hiA (hiB.sub hiM) hpair
  change ((∫ k, (starRingEnd ℂ) (f k) • annihilationField (coreNumberLift u) k),
    (∫ k, (starRingEnd ℂ) (f k) • annihilationField (coreNumberLift (coreMomentumAction a u)) k -
      (starRingEnd ℂ) (mf k) • annihilationField (coreNumberLift u) k)) ∈ T.graph at hi
  rw [integral_sub hiB hiM] at hi
  change ((∫ k, (starRingEnd ℂ) (f k) • annihilationField (coreNumberLift u) k),
    (∫ k, (starRingEnd ℂ) (f k) • annihilationField (coreNumberLift (coreMomentumAction a u)) k) -
      (∫ k, (starRingEnd ℂ) (momentumSmearing a S f k) • annihilationField (coreNumberLift u) k)) ∈ T.graph at hi
  rw [← annihilationRestriction_integral,← annihilationRestriction_integral,← annihilationRestriction_integral] at hi
  exact hi

theorem annihilation_momentum_action (a : Fin 3) (S : ℕ) (f : Spatial.OnePhonon)
    (hf : ∀ᵐ k ∂(volume : Measure Spatial.EuclideanSpace3), (S : ℝ) < ‖k‖ → f k = 0)
    (u : boundedMomentumCore) :
    (coreMomentumAction a (coreAnnihilationAction f u) : Spatial.Bosons.BosonicFockSpace) =
      annihilationRestriction f (coreNumberLift (coreMomentumAction a u)) -
        annihilationRestriction (momentumSmearing a S f) (coreNumberLift u) :=
  (fockRealMultiplier _).mem_graph_snd_inj
    (coreMomentumAction_graph a (coreAnnihilationAction f u))
    (annihilation_momentum_graph a S f hf u) rfl

theorem annihilation_momentum_commutator (a : Fin 3) (S : ℕ) (f : Spatial.OnePhonon)
    (hf : ∀ᵐ k ∂(volume : Measure Spatial.EuclideanSpace3), (S : ℝ) < ‖k‖ → f k = 0)
    (u : boundedMomentumCore) :
    (coreMomentumAction a (coreAnnihilationAction f u) : Spatial.Bosons.BosonicFockSpace) -
      annihilationRestriction f (coreNumberLift (coreMomentumAction a u)) =
        -annihilationRestriction (momentumSmearing a S f) (coreNumberLift u) := by
  rw [annihilation_momentum_action a S f hf u]
  abel

end SpatialInteraction

end
end

section

/-! The exact high-cutoff form factor is the sum of its three momentum
components. The real coupling keeps its sign throughout. -/
noncomputable section
open MeasureTheory Filter
open scoped ENNReal
namespace SpatialInteraction
open Spatial Spatial.Analysis Spatial.Bosons Spatial.Forms

theorem lyVectorL2_support_nat (g L Λ : ℝ) (hL : 0 < L) (S : ℕ)
    (hS : max 1 Λ ≤ (S : ℝ)) (j : Fin 3) :
    ∀ᵐ k ∂(volume : Measure Spatial.EuclideanSpace3), (S : ℝ) < ‖k‖ → lyVectorL2 g L Λ hL j k = 0 := by
  filter_upwards [lyVectorL2_bounded_support g L Λ hL j] with k hk
  intro hout
  have hΛS : Λ ≤ (S : ℝ) := (le_max_right 1 Λ).trans hS
  exact hk (hΛS.trans_lt hout)

theorem lyVector_momentum_sum (g L Λ : ℝ) (hL : 0 < L) (hLΛ : L ≤ Λ) (k : Spatial.EuclideanSpace3) :
    (∑ j : Fin 3, (k j : ℂ) * lyVectorFunction g L Λ j k) =
      (cutoffFormFactor g Λ k : ℂ) - (cutoffFormFactor g L k : ℂ) := by
  by_cases hlo : ‖k‖ ≤ L
  · have hhi : ‖k‖ ≤ Λ := hlo.trans hLΛ
    simp only [lyVectorFunction, show ¬(L < ‖k‖ ∧ ‖k‖ ≤ Λ) from fun h => (not_lt.mpr hlo) h.1,
      ite_false,mul_zero,Finset.sum_const_zero,cutoffFormFactor,ite_eq_left hlo,ite_eq_left hhi,sub_self]
  · by_cases hhi : ‖k‖ ≤ Λ
    · have hin : L < ‖k‖ ∧ ‖k‖ ≤ Λ := ⟨lt_of_not_ge hlo,hhi⟩
      have hnorm : ‖k‖ ≠ 0 := ne_of_gt (hL.trans hin.1)
      have halgebra : (∑ j : Fin 3, k j * (g * k j / ‖k‖^3)) = g / ‖k‖ := by
        calc
          _ = (g / ‖k‖^3) * ∑ j : Fin 3, (k j)^2 := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro j _
            ring
          _ = (g / ‖k‖^3) * ‖k‖^2 := by rw [← EuclideanSpace.real_norm_sq_eq]
          _ = _ := by field_simp [hnorm]
      simp only [lyVectorFunction,ite_eq_left hin,cutoffFormFactor,ite_eq_left hhi,ite_eq_right hlo,
        Complex.ofReal_zero,sub_zero,fiberFormFactor,← Complex.ofReal_mul,← Complex.ofReal_sum]
      exact congrArg (fun x : ℝ => (x : ℂ)) halgebra
    · have hin : ¬(L < ‖k‖ ∧ ‖k‖ ≤ Λ) := fun h => hhi h.2
      simp only [lyVectorFunction,ite_eq_right hin,mul_zero,Finset.sum_const_zero,
        cutoffFormFactor,ite_eq_right hhi,ite_eq_right hlo,Complex.ofReal_zero,sub_self]

theorem lyVector_momentumSmearing_sum (g L Λ : ℝ) (hL : 0 < L) (hLΛ : L ≤ Λ)
    (S : ℕ) (hS : max 1 Λ ≤ (S : ℝ)) :
    (∑ j : Fin 3, momentumSmearing j S (lyVectorL2 g L Λ hL j)) =
      cutoffFormFactorL2 g Λ (hL.trans_le hLΛ) - cutoffFormFactorL2 g L hL := by
  apply Lp.ext
  have hsum := Spatial.Bosons.finite_lp_sum_ae (volume : Measure Spatial.EuclideanSpace3) Finset.univ
    (fun j : Fin 3 => momentumSmearing j S (lyVectorL2 g L Λ hL j))
  have hsmear (j : Fin 3) := momentumSmearing_ae j S (lyVectorL2 g L Λ hL j)
    (lyVectorL2_support_nat g L Λ hL S hS j)
  filter_upwards [hsum,ae_all_iff.mpr hsmear,ae_all_iff.mpr (lyVectorL2_ae g L Λ hL),
    Lp.coeFn_sub (cutoffFormFactorL2 g Λ (hL.trans_le hLΛ)) (cutoffFormFactorL2 g L hL),
    cutoffFormFactorL2_ae g Λ (hL.trans_le hLΛ),cutoffFormFactorL2_ae g L hL]
    with k hsum hsmear hvec hsub hΛ hLo
  simp only [Pi.sub_apply] at hsub
  rw [hsum,hsub,hΛ,hLo]
  calc
    _ = ∑ j : Fin 3, (k j : ℂ) * lyVectorFunction g L Λ j k := by
      apply Finset.sum_congr rfl
      intro j _
      rw [hsmear j,hvec j]
    _ = _ := lyVector_momentum_sum g L Λ hL hLΛ k

end SpatialInteraction

end
end

section

/-! Finite-cutoff divergence fields for the inverse-norm Fourier kernel.
The coefficient c is the Fourier coefficient, not the coupling alpha. The
source phase -i is retained, and H1 membership is asserted only at finite M. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace ENNReal Classical
namespace Spatial.Analysis

def inverseNormCutoffDivergenceField (c L M : ℝ) (hL : 0 < L) (j : Fin 3) : Spatial.OnePhonon :=
  physicalFourierUnitary.symm ((-Complex.I) • SpatialInteraction.lyVectorL2 c L M hL j)

@[simp] theorem inverseNormCutoffDivergenceField_fourier (c L M : ℝ) (hL : 0 < L) (j : Fin 3) :
    physicalFourierUnitary (inverseNormCutoffDivergenceField c L M hL j) =
      (-Complex.I) • SpatialInteraction.lyVectorL2 c L M hL j := physicalFourierUnitary.apply_symm_apply _

theorem inverseNormCutoffDivergenceField_norm (c L M : ℝ) (hL : 0 < L) (j : Fin 3) :
    ‖inverseNormCutoffDivergenceField c L M hL j‖ = ‖SpatialInteraction.lyVectorL2 c L M hL j‖ := by
  rw [inverseNormCutoffDivergenceField,LinearIsometryEquiv.norm_map,norm_smul,norm_neg,Complex.norm_I,one_mul]

/-- Existing radial tail control is reused without another radial integral. -/
theorem inverseNormCutoffDivergenceField_norm_sq (c L M : ℝ) (hL : 0 < L) (j : Fin 3) :
    ‖inverseNormCutoffDivergenceField c L M hL j‖^2 ≤ 14 * unitBallVolume * c^2 / L := by
  rw [inverseNormCutoffDivergenceField_norm]
  exact SpatialInteraction.lyVectorL2_norm_sq c L M hL j

private theorem cutoff_physicalFourier_eq : Spatial.Analysis.physicalFourierUnitary (H := ℂ) =
    MathPhys.L2.physicalFourier (EuclideanSpace ℝ (Fin 3)) ℂ :=
  Spatial.Coordinates.physicalFourier_eq

set_option maxHeartbeats 600000 in
theorem exists_inverseNormCutoffDivergenceSobolev (c L M : ℝ) (hL : 0 < L) (j : Fin 3) :
    ∃ γ : StrongCoupling.Analysis.Sobolev.WeakSpace 1, γ.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1) = inverseNormCutoffDivergenceField c L M hL j := by
  let u := inverseNormCutoffDivergenceField c L M hL j
  apply (StrongCoupling.Analysis.Sobolev.exists_weakSpace_iff_weightedFourier 1 u).mpr
  rw [← cutoff_physicalFourier_eq]
  have hs : ∀ᵐ k ∂(volume : Measure Spatial.EuclideanSpace3), M < ‖k‖ → physicalFourierUnitary u k = 0 := by
    have he := inverseNormCutoffDivergenceField_fourier c L M hL j
    change physicalFourierUnitary u = _ at he
    rw [he]
    filter_upwards [Lp.coeFn_smul (-Complex.I) (SpatialInteraction.lyVectorL2 c L M hL j),
      SpatialInteraction.lyVectorL2_bounded_support c L M hL j] with k hk hsup
    intro hhigh
    simp only [Pi.smul_apply] at hk
    rw [hk,hsup hhigh,smul_zero]
  have hm : AEStronglyMeasurable (fun k : Spatial.EuclideanSpace3 =>
      (StrongCoupling.Analysis.Sobolev.polynomialWeight 1 k : ℂ) * physicalFourierUnitary u k) volume :=
    (Complex.continuous_ofReal.comp (StrongCoupling.Analysis.Sobolev.continuous_polynomialWeight 1)).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable (physicalFourierUnitary u))
  apply (Lp.memLp (physicalFourierUnitary u)).of_le_mul (c := Real.sqrt (1+M^2)) hm
  filter_upwards [hs] with k hsup
  by_cases hk : ‖k‖ ≤ M
  · rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (StrongCoupling.Analysis.Sobolev.polynomialWeight_nonneg 1 k)]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg (physicalFourierUnitary u k))
    have hsq := pow_le_pow_left₀ (norm_nonneg k) hk 2
    change (1+‖k‖^2)^((1 : ℝ)/2) ≤ Real.sqrt (1+M^2)
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
  · rw [hsup (lt_of_not_ge hk),mul_zero,norm_zero]
    simp

/-- The H1 field is constructed from the verified moment criterion. -/
def inverseNormCutoffDivergenceSobolev (c L M : ℝ) (hL : 0 < L) (j : Fin 3) : StrongCoupling.Analysis.Sobolev.WeakSpace 1 :=
  Classical.choose (exists_inverseNormCutoffDivergenceSobolev c L M hL j)

@[simp] theorem inverseNormCutoffDivergenceSobolev_zeroth (c L M : ℝ) (hL : 0 < L) (j : Fin 3) :
    (inverseNormCutoffDivergenceSobolev c L M hL j).val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1) =
      inverseNormCutoffDivergenceField c L M hL j :=
  Classical.choose_spec (exists_inverseNormCutoffDivergenceSobolev c L M hL j)

private theorem sobolevFourierMonomial_firstIndex (i : Fin 3) (k : Spatial.EuclideanSpace3) :
    StrongCoupling.Analysis.Sobolev.fourierMonomial (StrongCoupling.Analysis.Sobolev.firstIndex i) k = Complex.I * (k i : ℂ) := by
  classical
  simp [StrongCoupling.Analysis.Sobolev.fourierMonomial,StrongCoupling.Analysis.Sobolev.firstIndex_apply]

/-- The physical derivative multiplies by +ik_i, cancelling the source
-i in the divergence field's Fourier transform. -/
theorem inverseNormCutoffDivergenceSobolev_derivative_fourier (c L M : ℝ) (hL : 0 < L) (i j : Fin 3) :
    physicalFourierUnitary ((inverseNormCutoffDivergenceSobolev c L M hL j).val (StrongCoupling.Analysis.Sobolev.firstIndex i)) =ᵐ[volume]
      (fun k => (k i : ℂ) * SpatialInteraction.lyVectorFunction c L M j k) := by
  have hd := StrongCoupling.Analysis.Sobolev.weakSpace_fourier_ae (inverseNormCutoffDivergenceSobolev c L M hL j) (StrongCoupling.Analysis.Sobolev.firstIndex i)
  rw [← cutoff_physicalFourier_eq, inverseNormCutoffDivergenceSobolev_zeroth,
    inverseNormCutoffDivergenceField_fourier] at hd
  filter_upwards [hd,Lp.coeFn_smul (-Complex.I) (SpatialInteraction.lyVectorL2 c L M hL j),
    SpatialInteraction.lyVectorL2_ae c L M hL j] with k hd hsm hv
  simp only [Pi.smul_apply,smul_eq_mul] at hsm
  rw [sobolevFourierMonomial_firstIndex,hsm,hv] at hd
  refine hd.trans ?_
  calc
    (Complex.I * (k i : ℂ)) * (-Complex.I * SpatialInteraction.lyVectorFunction c L M j k) =
        (-(Complex.I*Complex.I)) * ((k i : ℂ)*SpatialInteraction.lyVectorFunction c L M j k) := by ring
    _ = _ := by rw [Complex.I_mul_I,neg_neg,one_mul]

/-- Exact finite-cutoff divergence, in the original physical L² carrier.
The right side is the inverse Fourier transform of the genuine cutoff
form-factor difference, rather than an uncut singular one-particle vector. -/
theorem inverseNormCutoffDivergenceSobolev_divergence (c L M : ℝ) (hL : 0 < L) (hLM : L ≤ M) :
    (∑ j : Fin 3, (inverseNormCutoffDivergenceSobolev c L M hL j).val (StrongCoupling.Analysis.Sobolev.firstIndex j)) =
      physicalFourierUnitary.symm
        (SpatialInteraction.cutoffFormFactorL2 c M (hL.trans_le hLM)-SpatialInteraction.cutoffFormFactorL2 c L hL) := by
  apply physicalFourierUnitary.injective
  rw [map_sum,LinearIsometryEquiv.apply_symm_apply]
  apply Lp.ext
  filter_upwards [Spatial.Bosons.finite_lp_sum_ae (volume : Measure Spatial.EuclideanSpace3) Finset.univ
      (fun j : Fin 3 => physicalFourierUnitary
        ((inverseNormCutoffDivergenceSobolev c L M hL j).val (StrongCoupling.Analysis.Sobolev.firstIndex j))),
    ae_all_iff.mpr (fun j => inverseNormCutoffDivergenceSobolev_derivative_fourier c L M hL j j),
    Lp.coeFn_sub (SpatialInteraction.cutoffFormFactorL2 c M (hL.trans_le hLM)) (SpatialInteraction.cutoffFormFactorL2 c L hL),
    SpatialInteraction.cutoffFormFactorL2_ae c M (hL.trans_le hLM),SpatialInteraction.cutoffFormFactorL2_ae c L hL]
    with k hsum hd hsub hM hLo
  simp only [Pi.sub_apply] at hsub
  rw [hsum,hsub,hM,hLo]
  calc
    _ = ∑ j : Fin 3, (k j : ℂ) * SpatialInteraction.lyVectorFunction c L M j k :=
      Finset.sum_congr rfl (fun j _ => hd j)
    _ = _ := SpatialInteraction.lyVector_momentum_sum c L M hL hLM k

theorem inverseNormCutoffDivergenceSobolev_sum_norm_sq (c L M : ℝ) (hL : 0 < L) :
    (∑ j : Fin 3, ‖(inverseNormCutoffDivergenceSobolev c L M hL j).val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)‖^2) ≤
      42 * unitBallVolume * c^2 / L := by
  simp only [inverseNormCutoffDivergenceSobolev_zeroth,inverseNormCutoffDivergenceField_norm]
  exact SpatialInteraction.lyVectorL2_sum_norm_sq c L M hL

/-- Uniform in the finite upper cutoff M; no H1 infinite-tail field is used. -/
theorem inverseNormCutoffDivergenceSobolev_sum_sqrt_bound (c L M : ℝ) (hL : 0 < L) :
    Real.sqrt (∑ j : Fin 3, ‖(inverseNormCutoffDivergenceSobolev c L M hL j).val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)‖^2) ≤
      Real.sqrt (42*unitBallVolume) * |c| / Real.sqrt L := by
  have hc : 0 ≤ 42*unitBallVolume := mul_nonneg (by norm_num) unitBallVolume_pos.le
  have h := Real.sqrt_le_sqrt (inverseNormCutoffDivergenceSobolev_sum_norm_sq c L M hL)
  simpa only [Real.sqrt_div (mul_nonneg hc (sq_nonneg c)),Real.sqrt_mul hc,Real.sqrt_sq_eq_abs] using h

end Spatial.Analysis

end
end
