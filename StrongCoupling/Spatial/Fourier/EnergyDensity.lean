import StrongCoupling.Spatial.Fourier.FieldInvariance
import StrongCoupling.Spatial.Fourier.Multipliers

/-!
# Energy Density
-/

section

/-! The polynomial multipliers on the bounded-momentum core, with the
retained number and free operators as their actual actions. -/
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace ENNReal
namespace SpatialInteraction
open Spatial Spatial.Bosons Spatial.Forms

theorem totalMomentum_bound_on_configuration (M R n : ℕ) (hn : n ≤ M)
    (k : Spatial.Bosons.Coordinates n) (hk : k ∈ configurationBall n (R : ℝ)) :
    ‖totalMomentum n k‖ ≤ (M : ℝ) * R := by
  calc
    ‖totalMomentum n k‖ ≤ ∑ i : Fin n, ‖k i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin n, (R : ℝ) := Finset.sum_le_sum (fun i _ => hk i)
    _ = (n : ℝ) * R := by simp
    _ ≤ (M : ℝ) * R := mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (Nat.cast_nonneg R)

theorem freeSymbol_bound_on_configuration (P : Spatial.EuclideanSpace3) (M R n : ℕ) (hn : n ≤ M)
    (k : Spatial.Bosons.Coordinates n) (hk : k ∈ configurationBall n (R : ℝ)) :
    freeSymbol P n k ≤ ((M : ℝ) * R + ‖P‖)^2 + M := by
  have htriangle : ‖totalMomentum n k - P‖ ≤ ‖totalMomentum n k‖ + ‖P‖ :=
    norm_sub_le (totalMomentum n k) P
  have hadd : ‖totalMomentum n k‖ + ‖P‖ ≤ (M : ℝ) * R + ‖P‖ :=
    add_le_add (totalMomentum_bound_on_configuration M R n hn k hk) (le_refl ‖P‖)
  have hnorm : ‖totalMomentum n k - P‖ ≤ (M : ℝ) * R + ‖P‖ := htriangle.trans hadd
  have hsq := sq_le_sq₀ (norm_nonneg (totalMomentum n k - P)) (by positivity : 0 ≤ (M : ℝ) * R + ‖P‖)
  have hn' : (n : ℝ) ≤ M := by exact_mod_cast hn
  exact add_le_add (hsq.mpr hnorm) hn'

theorem core_free_multiplier_graph (P : Spatial.EuclideanSpace3) (u : boundedMomentumCore) :
    ∃ v : Spatial.Bosons.BosonicFockSpace, v ∈ boundedMomentumCore ∧
      ((u : Spatial.Bosons.BosonicFockSpace),v) ∈ (freeFiberOperator P).graph := by
  rw [freeFiberOperator_eq_fockRealMultiplier]
  apply core_multiplier_graph_exists (freeSymbol P) (freeSymbol_measurable P) (freeSymbol_permutation P)
  intro M R
  refine ⟨((M : ℝ) * R + ‖P‖)^2 + M, by positivity, ?_⟩
  intro n hn k hk
  rw [abs_of_nonneg (freeSymbol_nonneg P n k)]
  exact freeSymbol_bound_on_configuration P M R n hn k hk

theorem core_mem_freeFiberOperator_domain (P : Spatial.EuclideanSpace3) :
    boundedMomentumCore ≤ (freeFiberOperator P).domain := by
  intro u hu
  obtain ⟨v,hv,hg⟩ := core_free_multiplier_graph P ⟨u,hu⟩
  exact (freeFiberOperator P).mem_domain_of_mem_graph hg

theorem freeFiberOperator_preserves_core (P : Spatial.EuclideanSpace3) (u : (freeFiberOperator P).domain)
    (hu : (u : Spatial.Bosons.BosonicFockSpace) ∈ boundedMomentumCore) :
    freeFiberOperator P u ∈ boundedMomentumCore := by
  apply multiplier_graph_preserves_core (freeSymbol P) ⟨u,hu⟩
  rw [← freeFiberOperator_eq_fockRealMultiplier]
  exact (freeFiberOperator P).mem_graph u

theorem core_mem_energyEmbedding_range (P : Spatial.EuclideanSpace3) (u : boundedMomentumCore) :
    (u : Spatial.Bosons.BosonicFockSpace) ∈ Set.range (energyEmbedding P) := by
  obtain ⟨v,hv,hg⟩ := core_free_multiplier_graph P u
  exact ⟨(energyEmbedding P).adjoint (v + (u : Spatial.Bosons.BosonicFockSpace)),
    freeFiberOperator_graph_energyLift P _ _ hg⟩

theorem core_mem_energyWeightOperator_domain (P : Spatial.EuclideanSpace3) :
    boundedMomentumCore ≤ (energyWeightOperator P).domain := by
  intro u hu
  have h := core_mem_energyEmbedding_range P ⟨u,hu⟩
  rwa [energyEmbedding_range] at h

theorem core_energyWeight_multiplier_graph (P : Spatial.EuclideanSpace3) (u : boundedMomentumCore) :
    ∃ v : Spatial.Bosons.BosonicFockSpace, v ∈ boundedMomentumCore ∧
      ((u : Spatial.Bosons.BosonicFockSpace),v) ∈ (fockRealMultiplier (energyWeight P)).graph := by
  apply core_multiplier_graph_exists (energyWeight P) (energyWeight_measurable P) (energyWeight_permutation P)
  intro M R
  let C : ℝ := ((M : ℝ) * R + ‖P‖)^2 + M
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨1+C, by positivity, ?_⟩
  intro n hn k hk
  rw [abs_of_nonneg ((zero_lt_one.trans_le (energyWeight_ge_one P n k)).le)]
  change Real.sqrt (1 + freeSymbol P n k) ≤ 1+C
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  have hF : freeSymbol P n k ≤ C := freeSymbol_bound_on_configuration P M R n hn k hk
  nlinarith [sq_nonneg C]

theorem core_momentum_component_graph (a : Fin 3) (u : boundedMomentumCore) :
    ∃ v : Spatial.Bosons.BosonicFockSpace, v ∈ boundedMomentumCore ∧
      ((u : Spatial.Bosons.BosonicFockSpace),v) ∈ (fockRealMultiplier (fun n k => totalMomentum n k a)).graph := by
  apply core_multiplier_graph_exists (fun n k => totalMomentum n k a)
  · intro n
    exact (PiLp.continuous_apply (p := 2) (β := fun _ : Fin 3 => ℝ) a).measurable.comp (totalMomentum_measurable n)
  · intro n τ k
    rw [totalMomentum_permutation]
  · intro M R
    refine ⟨(M : ℝ) * R, by positivity, ?_⟩
    intro n hn k hk
    exact (PiLp.norm_apply_le (totalMomentum n k) a).trans
      (totalMomentum_bound_on_configuration M R n hn k hk)

theorem core_mem_numberOperator_domain : boundedMomentumCore ≤ Spatial.Bosons.numberOperator.domain := by
  intro u hu
  exact Spatial.Bosons.finiteSectorDomain_le Spatial.Bosons.Sector (fun n => (n : ℝ))
    (boundedMomentumCore_le_finiteSector hu)

theorem retainedNumber_graph_is_multiplier (u : Spatial.Bosons.numberOperator.domain) :
    ((u : Spatial.Bosons.BosonicFockSpace),Spatial.Bosons.numberOperator u) ∈
      (fockRealMultiplier (fun n _ => (n : ℝ))).graph := by
  apply (fockRealMultiplier_graph_ae_iff _ _ _).mpr
  intro n
  rw [Spatial.Bosons.numberDiagonal_apply, map_smul]
  exact (Lp.coeFn_smul (n : ℂ) (physicalSector n ((u : Spatial.Bosons.BosonicFockSpace) n))).symm

theorem numberOperator_preserves_core (u : Spatial.Bosons.numberOperator.domain)
    (hu : (u : Spatial.Bosons.BosonicFockSpace) ∈ boundedMomentumCore) :
    Spatial.Bosons.numberOperator u ∈ boundedMomentumCore :=
  multiplier_graph_preserves_core (fun n _ => (n : ℝ)) ⟨u,hu⟩ _ (retainedNumber_graph_is_multiplier u)

end SpatialInteraction

end
end

section

/-! Actual number and momentum commutations on the bounded-coordinate core. -/
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace ENNReal
namespace SpatialInteraction
open Spatial Spatial.Analysis Spatial.Bosons Spatial.Forms

def coreNumberInput (u : boundedMomentumCore) : Spatial.Bosons.numberOperator.domain :=
  ⟨u,core_mem_numberOperator_domain u.property⟩

def coreNumberAction (u : boundedMomentumCore) : boundedMomentumCore :=
  ⟨Spatial.Bosons.numberOperator (coreNumberInput u),numberOperator_preserves_core _ u.property⟩

theorem coreNumberAction_apply (u : boundedMomentumCore) (n : ℕ) :
    (coreNumberAction u : Spatial.Bosons.BosonicFockSpace) n = (n : ℂ) • (u : Spatial.Bosons.BosonicFockSpace) n :=
  Spatial.Bosons.numberDiagonal_apply Spatial.Bosons.Sector (coreNumberInput u) n

/-- Retained number pullthrough is available on each genuine core input. -/
def coreThreeHalfInput (u : boundedMomentumCore) :
    (Spatial.Bosons.shiftedNumberPower Spatial.Bosons.Sector (3/2)).domain :=
  ⟨u,Spatial.Bosons.finiteSectorDomain_le Spatial.Bosons.Sector (fun n => ((n : ℝ)+1)^(3/2 : ℝ))
    (boundedMomentumCore_le_finiteSector u.property)⟩

theorem core_retained_number_pullthrough (f : Spatial.OnePhonon) (u : boundedMomentumCore) :
    Spatial.Bosons.ordinaryAnnihilation f (Spatial.Bosons.pullthroughAnnihilationNumberInput f (coreThreeHalfInput u)) =
      Spatial.Bosons.numberOperator (Spatial.Bosons.pullthroughShiftedNumberInput
        (Spatial.Bosons.pullthroughAnnihilationOutput f (coreThreeHalfInput u))) +
        (Spatial.Bosons.pullthroughAnnihilationOutput f (coreThreeHalfInput u)).val :=
  Spatial.Bosons.ordinary_annihilation_number_pullthrough_plus f (coreThreeHalfInput u)

theorem annihilationField_number_components (u : boundedMomentumCore) :
    ∀ᵐ k ∂(volume : Measure Spatial.EuclideanSpace3), ∀ n,
      (annihilationField (coreNumberLift (coreNumberAction u)) k) n =
        ((n+1 : ℕ) : ℂ) • (annihilationField (coreNumberLift u) k) n := by
  have hlinear (n : ℕ) :
      sectorCurrying n ((coreNumberAction u : Spatial.Bosons.BosonicFockSpace) (n+1)) =
        ((n+1 : ℕ) : ℂ) • sectorCurrying n ((u : Spatial.Bosons.BosonicFockSpace) (n+1)) := by
    rw [coreNumberAction_apply, map_smul]
  have hcoe (n : ℕ) := Lp.coeFn_smul ((n+1 : ℕ) : ℂ)
    (sectorCurrying n ((u : Spatial.Bosons.BosonicFockSpace) (n+1)))
  have hN := annihilationField_scaled_common_ae (coreNumberLift (coreNumberAction u))
  have hU := annihilationField_scaled_common_ae (coreNumberLift u)
  rw [coreNumberLift_embedding] at hN hU
  filter_upwards [hN,hU,ae_all_iff.mpr hcoe] with k hkN hkU hkcoe
  intro n
  rw [hkN n,hkU n,hlinear n,hkcoe n]
  simp only [Pi.smul_apply]
  exact smul_comm _ _ _

/-- A N u = (N+1) A u, expressed as membership in the actual retained
number graph; the vector-valued difference is itself an L² field. -/
theorem annihilationField_number_graph (u : boundedMomentumCore) :
    ∀ᵐ k ∂(volume : Measure Spatial.EuclideanSpace3),
      (annihilationField (coreNumberLift u) k,
        annihilationField (coreNumberLift (coreNumberAction u)) k -
          annihilationField (coreNumberLift u) k) ∈ Spatial.Bosons.numberOperator.graph := by
  filter_upwards [annihilationField_number_components u] with k hk
  apply (Spatial.Bosons.scalarDiagonal_graph_iff Spatial.Bosons.Sector (fun n => (n : ℝ)) _).mpr
  intro n
  change (annihilationField (coreNumberLift (coreNumberAction u)) k) n -
      (annihilationField (coreNumberLift u) k) n = (n : ℂ) • (annihilationField (coreNumberLift u) k) n
  rw [hk n]
  simp only [Nat.cast_add, Nat.cast_one, add_smul, one_smul, add_sub_cancel_right]

end SpatialInteraction

end
end

section

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace SpatialInteraction
open Spatial Spatial.Bosons Spatial.Forms

theorem annihilationField_finite_bound_ae (x : NumberFormSpace) (M : ℕ)
    (hx : ∀ n, M < n → numberFormEmbedding x n = 0) :
    ∀ᵐ k ∂(volume : Measure Spatial.EuclideanSpace3), ∀ n, M < n → (annihilationField x k) n = 0 := by
  have hz (n : ℕ) : ∀ᵐ k ∂(volume : Measure Spatial.EuclideanSpace3),
      M < n → sectorCurrying n (numberFormEmbedding x (n+1)) k = 0 := by
    by_cases hn : M < n
    · have hu := hx (n+1) (by omega)
      rw [hu, map_zero]
      filter_upwards [Lp.coeFn_zero (E := Spatial.Bosons.Sector n) (p := 2)
        (μ := (volume : Measure Spatial.EuclideanSpace3))] with k hk
      intro _
      simpa only [Pi.zero_apply] using hk
    · exact Eventually.of_forall (fun _ h => (hn h).elim)
  filter_upwards [annihilationField_scaled_common_ae x, ae_all_iff.mpr hz] with k hk hz
  intro n hn
  rw [hk n, hz n hn, smul_zero]

theorem annihilationField_finiteSectorDomain_ae (x : NumberFormSpace) (M : ℕ)
    (hx : ∀ n, M < n → numberFormEmbedding x n = 0) :
    ∀ᵐ k ∂(volume : Measure Spatial.EuclideanSpace3),
      annihilationField x k ∈ Spatial.Bosons.finiteSectorDomain Spatial.Bosons.Sector := by
  filter_upwards [annihilationField_finite_bound_ae x M hx] with k hk
  exact (Spatial.Bosons.finiteSectorDomain_iff Spatial.Bosons.Sector _).mpr ⟨M,hk⟩

theorem annihilationField_core_ae (u : boundedMomentumCore) :
    ∀ᵐ k ∂(volume : Measure Spatial.EuclideanSpace3),
      annihilationField (coreNumberLift u) k ∈ boundedMomentumCore := by
  obtain ⟨M,R,hM,hR,hfinite,hsupport⟩ := boundedMomentumCore_support u
  have hfin : ∀ n, M < n → numberFormEmbedding (coreNumberLift u) n = 0 := by
    simpa only [coreNumberLift_embedding] using hfinite
  have hs (n : ℕ) := sectorCurrying_bounded_support n ((u : Spatial.Bosons.BosonicFockSpace) (n+1))
    (R : ℝ) (hsupport (n+1))
  have ha := annihilationField_scaled_common_ae (coreNumberLift u)
  rw [coreNumberLift_embedding] at ha
  filter_upwards [annihilationField_finite_bound_ae (coreNumberLift u) M hfin,
    ha, ae_all_iff.mpr hs] with k hf ha hs
  apply boundedMomentumCore_mem_of_support M R hM hR _ hf
  intro n
  rw [ha n, map_smul]
  filter_upwards [hs n, Lp.coeFn_smul (Real.sqrt (n+1 : ℕ) : ℂ)
    (physicalSector n (sectorCurrying n ((u : Spatial.Bosons.BosonicFockSpace) (n+1)) k))] with K hK hsmul
  intro hout
  simp only [Pi.smul_apply] at hsmul
  rw [hsmul, hK hout, smul_zero]

end SpatialInteraction

end
end

section

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace ENNReal Topology
namespace SpatialInteraction
open Spatial Spatial.Bosons Spatial.Forms

theorem boundedMomentumProjection_ae (M R n : ℕ) (u : Spatial.Bosons.BosonicFockSpace) :
    physicalSector n (boundedMomentumProjection M R u n) =ᵐ[Spatial.Bosons.sectorMeasure n]
      (fun k => (if n ≤ M then configurationIndicator n (R : ℝ) k else 0) *
        physicalSector n (u n) k) := by
  rw [boundedMomentumProjection_apply]
  by_cases hn : n ≤ M
  · rw [ite_eq_left hn]
    filter_upwards [sectorMomentumCutoff_ae (R : ℝ) n (u n)] with k hk
    simpa only [ite_eq_left hn, smul_eq_mul] using hk.symm
  · rw [ite_eq_right hn, map_zero]
    filter_upwards [Lp.coeFn_zero (E := ℂ) (p := 2) (μ := Spatial.Bosons.sectorMeasure n)] with k hk
    simp only [Pi.zero_apply] at hk
    simp only [ite_eq_right hn, zero_mul, hk]

/-- A bounded coordinate cutoff commutes with every actual weighted embedding
whose multiplication identity is supplied. No unbounded multiplier is applied
to a vector outside its domain. -/
theorem weightedEmbedding_boundedMomentumProjection
    (j : Spatial.Bosons.BosonicFockSpace →L[ℂ] Spatial.Bosons.BosonicFockSpace)
    (w : ∀ n, Spatial.Bosons.Coordinates n → ℝ) (hw : ∀ n k, 0 < w n k)
    (hj : ∀ x n, (fun k => (w n k : ℂ) * physicalSector n (j x n) k)
      =ᵐ[Spatial.Bosons.sectorMeasure n] physicalSector n (x n))
    (M R : ℕ) (x : Spatial.Bosons.BosonicFockSpace) :
    j (boundedMomentumProjection M R x) = boundedMomentumProjection M R (j x) := by
  apply lp.ext
  funext n
  apply (physicalSector n).injective
  apply Lp.ext
  filter_upwards [hj (boundedMomentumProjection M R x) n, hj x n,
    boundedMomentumProjection_ae M R n x,
    boundedMomentumProjection_ae M R n (j x)] with k h1 h2 h3 h4
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (ne_of_gt (hw n k)))
  rw [h1, h3, h4, ← h2]
  ring

theorem weightedEmbedding_core_dense
    (j : Spatial.Bosons.BosonicFockSpace →L[ℂ] Spatial.Bosons.BosonicFockSpace)
    (w : ∀ n, Spatial.Bosons.Coordinates n → ℝ) (hw : ∀ n k, 0 < w n k)
    (hj : ∀ x n, (fun k => (w n k : ℂ) * physicalSector n (j x n) k)
      =ᵐ[Spatial.Bosons.sectorMeasure n] physicalSector n (x n)) :
    Dense {x : Spatial.Bosons.BosonicFockSpace | j x ∈ boundedMomentumCore} := by
  intro x
  apply mem_closure_of_tendsto (boundedMomentumProjection_tendsto x)
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with R hR
  change j (boundedMomentumProjection R R x) ∈ boundedMomentumCore
  rw [weightedEmbedding_boundedMomentumProjection j w hw hj]
  exact ⟨R,R,hR,hR,boundedMomentumProjection_idempotent R R (j x)⟩

end SpatialInteraction

end
end

section

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace ENNReal Topology
namespace SpatialInteraction
open Spatial Spatial.Bosons Spatial.Forms

theorem energyCore_dense (P : Spatial.EuclideanSpace3) :
    Dense {x : EnergySpace P | energyEmbedding P x ∈ boundedMomentumCore} := by
  let j : Spatial.Bosons.BosonicFockSpace →L[ℂ] Spatial.Bosons.BosonicFockSpace :=
    (energyEmbedding P).comp (energyCoordinates P).symm.toLinearIsometry.toContinuousLinearMap
  have hj : ∀ x n, (fun k => (energyWeight P n k : ℂ) * physicalSector n (j x n) k)
      =ᵐ[Spatial.Bosons.sectorMeasure n] physicalSector n (x n) := by
    intro x n
    simpa only [j, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
      LinearIsometryEquiv.apply_symm_apply, smul_eq_mul] using
      energyEmbedding_weighted_ae P ((energyCoordinates P).symm x) n
  have hd := weightedEmbedding_core_dense j (energyWeight P)
    (fun n k => zero_lt_one.trans_le (energyWeight_ge_one P n k)) hj
  have hp := hd.preimage (energyCoordinates P).toHomeomorph.isOpenMap
  simpa only [LinearIsometryEquiv.coe_toHomeomorph, Set.preimage_ofPred_eq, j, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.symm_apply_apply] using hp

theorem freeOperatorCore_dense (P : Spatial.EuclideanSpace3) :
    Dense {x : OperatorGraphSpace P | graphEmbedding P x ∈ boundedMomentumCore} := by
  let j : Spatial.Bosons.BosonicFockSpace →L[ℂ] Spatial.Bosons.BosonicFockSpace :=
    (graphEmbedding P).comp (graphCoordinates P).symm.toLinearIsometry.toContinuousLinearMap
  have hj : ∀ x n, (fun k => (operatorGraphWeight P n k : ℂ) * physicalSector n (j x n) k)
      =ᵐ[Spatial.Bosons.sectorMeasure n] physicalSector n (x n) := by
    intro x n
    simpa only [j, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
      LinearIsometryEquiv.apply_symm_apply, smul_eq_mul] using
      graphEmbedding_weighted_ae P ((graphCoordinates P).symm x) n
  have hd := weightedEmbedding_core_dense j (operatorGraphWeight P)
    (fun n k => zero_lt_one.trans_le (operatorGraphWeight_ge_one P n k)) hj
  have hp := hd.preimage (graphCoordinates P).toHomeomorph.isOpenMap
  simpa only [LinearIsometryEquiv.coe_toHomeomorph, Set.preimage_ofPred_eq, j, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.symm_apply_apply] using hp

end SpatialInteraction

end
end
