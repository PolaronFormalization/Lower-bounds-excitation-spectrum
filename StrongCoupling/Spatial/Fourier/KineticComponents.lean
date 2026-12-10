import StrongCoupling.Spatial.Analysis.SmoothTestDensity
import StrongCoupling.Spatial.Fourier.BoundedMomentum
import StrongCoupling.Spatial.Fourier.EnergyDensity
import StrongCoupling.Spatial.Fourier.FieldInvariance
import StrongCoupling.Spatial.Fourier.OneParticle

/-!
# Kinetic Components
-/

section

/-! MovingEnergy: the exact moving energy weight for distinguished-coordinate
annihilation. All stronger field-energy conclusions use free operator inputs. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace SpatialInteraction
open Spatial Spatial.Bosons Spatial.Forms

theorem totalMomentum_insert_zero (n : ℕ) (k : Spatial.EuclideanSpace3) (K : Spatial.Bosons.Coordinates n) :
    totalMomentum (n+1) ((Spatial.Bosons.splitCoordinates n 0).symm (k,K)) =
      k + totalMomentum n K := by
  unfold totalMomentum
  rw [Fin.sum_univ_succ]
  simp only [Spatial.Bosons.insertCoordinate_same]
  rfl

theorem movingEnergyWeight_exact (P k : Spatial.EuclideanSpace3) (n : ℕ) (K : Spatial.Bosons.Coordinates n) :
    energyWeight (P-k) n K ^ 2 =
      freeSymbol P (n+1) ((Spatial.Bosons.splitCoordinates n 0).symm (k,K)) := by
  rw [energyWeight_sq]
  unfold freeSymbol
  rw [totalMomentum_insert_zero]
  have he : totalMomentum n K - (P-k) = k + totalMomentum n K - P := by module
  rw [he]
  push_cast
  ring

theorem movingEnergyWeight_numerical (P k : Spatial.EuclideanSpace3) (n : ℕ) (K : Spatial.Bosons.Coordinates n) :
    (n+1 : ℝ) * energyWeight (P-k) n K ^ 2 ≤
      freeSymbol P (n+1) ((Spatial.Bosons.splitCoordinates n 0).symm (k,K)) ^ 2 := by
  rw [movingEnergyWeight_exact]
  have hn : (n+1 : ℝ) ≤
      freeSymbol P (n+1) ((Spatial.Bosons.splitCoordinates n 0).symm (k,K)) := by
    unfold freeSymbol
    push_cast
    linarith [sq_nonneg ‖totalMomentum (n+1)
      ((Spatial.Bosons.splitCoordinates n 0).symm (k,K)) - P‖]
  simpa only [pow_two] using
    mul_le_mul_of_nonneg_right hn (freeSymbol_nonneg P (n+1) _)

/-- The literal weighted representative to be assembled in Bochner L².
Its definition does not evaluate a class at a prescribed momentum as an
operator: the representative is used only under almost-everywhere statements. -/
def movingEnergySection (P : Spatial.EuclideanSpace3) (n : ℕ)
    (u : Spatial.Bosons.AmbientSector (n+1)) (p : Spatial.EuclideanSpace3 × Spatial.Bosons.Coordinates n) : ℂ :=
  (Real.sqrt (n+1 : ℕ) : ℂ) * (energyWeight (P-p.1) n p.2 : ℂ) *
    u ((Spatial.Bosons.splitCoordinates n 0).symm p)

theorem movingEnergySection_norm_sq (P : Spatial.EuclideanSpace3) (n : ℕ)
    (u : Spatial.Bosons.AmbientSector (n+1)) (p : Spatial.EuclideanSpace3 × Spatial.Bosons.Coordinates n) :
    ‖movingEnergySection P n u p‖ ^ 2 =
      (n+1 : ℝ) *
        freeSymbol P (n+1) ((Spatial.Bosons.splitCoordinates n 0).symm p) *
          ‖u ((Spatial.Bosons.splitCoordinates n 0).symm p)‖ ^ 2 := by
  unfold movingEnergySection
  rw [norm_mul, norm_mul, mul_pow, mul_pow]
  simp only [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.norm_of_nonneg (zero_le_one.trans (energyWeight_ge_one _ _ _)),
    movingEnergyWeight_exact]
  rw [Real.sq_sqrt (Nat.cast_nonneg (n+1))]
  simp only [Nat.cast_add, Nat.cast_one, Prod.mk.eta]

end SpatialInteraction

end
end

section

/-! The source total-momentum commutation on actual canonical core vectors. -/
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace ENNReal
namespace SpatialInteraction
open Spatial Spatial.Analysis Spatial.Bosons Spatial.Forms

def coreMomentumInput (a : Fin 3) (u : boundedMomentumCore) :
    (fockRealMultiplier (fun n k => totalMomentum n k a)).domain :=
  ⟨u,by
    obtain ⟨v,hv,hg⟩ := core_momentum_component_graph a u
    exact (fockRealMultiplier _).mem_domain_of_mem_graph hg⟩

def coreMomentumAction (a : Fin 3) (u : boundedMomentumCore) : boundedMomentumCore :=
  ⟨fockRealMultiplier (fun n k => totalMomentum n k a) (coreMomentumInput a u),
    multiplier_graph_preserves_core _ u _ ((fockRealMultiplier _).mem_graph (coreMomentumInput a u))⟩

theorem coreMomentumAction_graph (a : Fin 3) (u : boundedMomentumCore) :
    ((u : Spatial.Bosons.BosonicFockSpace),(coreMomentumAction a u : Spatial.Bosons.BosonicFockSpace)) ∈
      (fockRealMultiplier (fun n k => totalMomentum n k a)).graph :=
  (fockRealMultiplier _).mem_graph (coreMomentumInput a u)

theorem annihilationField_physical_sections (x : NumberFormSpace) (n : ℕ) :
    ∀ᵐ k ∂(volume : Measure Spatial.EuclideanSpace3),
      (physicalSector n ((annihilationField x k) n) : Spatial.Bosons.Coordinates n → ℂ) =ᵐ[Spatial.Bosons.sectorMeasure n]
        (fun K => (Real.sqrt (n+1 : ℕ) : ℂ) • Spatial.Bosons.sectorInclusion n
          (numberFormEmbedding x (n+1)) ((Spatial.Bosons.splitCoordinates n 0).symm (k,K))) := by
  filter_upwards [annihilationField_representative_common_ae x] with k hk
  have hkn := hk n
  rw [kernelRepresentative_physical] at hkn
  exact hkn

theorem annihilationField_momentum_sections (a : Fin 3) (u : boundedMomentumCore) (n : ℕ) :
    ∀ᵐ k ∂(volume : Measure Spatial.EuclideanSpace3), ∀ᵐ K ∂Spatial.Bosons.sectorMeasure n,
      physicalSector n ((annihilationField (coreNumberLift (coreMomentumAction a u)) k) n) K =
        ((totalMomentum n K a + k a : ℝ) : ℂ) •
          physicalSector n ((annihilationField (coreNumberLift u) k) n) K := by
  have hg := (fockRealMultiplier_graph_ae_iff _ _ _).mp (coreMomentumAction_graph a u) (n+1)
  have hp := Measure.ae_ae_of_ae_prod
    ((Spatial.Bosons.splitCoordinates_inverse_preserving n 0).quasiMeasurePreserving.ae hg)
  have hU := annihilationField_physical_sections (coreNumberLift u) n
  have hV := annihilationField_physical_sections (coreNumberLift (coreMomentumAction a u)) n
  rw [coreNumberLift_embedding] at hU hV
  filter_upwards [hp,hU,hV] with k hk hu hv
  filter_upwards [hk,hu,hv] with K hK hu hv
  rw [hu,hv]
  change (Real.sqrt (n+1 : ℕ) : ℂ) •
      physicalSector (n+1) ((coreMomentumAction a u : Spatial.Bosons.BosonicFockSpace) (n+1))
        ((Spatial.Bosons.splitCoordinates n 0).symm (k,K)) = _
  rw [← hK, totalMomentum_insert_zero]
  simp only [PiLp.add_apply]
  have hadd : k a + totalMomentum n K a = totalMomentum n K a + k a := add_comm _ _
  rw [hadd]
  exact smul_comm _ _ _

/-- The unbounded momentum action is asserted on its actual maximal graph.
No ambient pointwise momentum operator on all Fock vectors is introduced. -/
theorem annihilationField_momentum_graph (a : Fin 3) (u : boundedMomentumCore) :
    ∀ᵐ k ∂(volume : Measure Spatial.EuclideanSpace3),
      (annihilationField (coreNumberLift u) k,
        annihilationField (coreNumberLift (coreMomentumAction a u)) k -
          (k a : ℂ) • annihilationField (coreNumberLift u) k) ∈
        (fockRealMultiplier (fun n K => totalMomentum n K a)).graph := by
  filter_upwards [ae_all_iff.mpr (annihilationField_momentum_sections a u)] with k hk
  apply (fockRealMultiplier_graph_ae_iff _ _ _).mpr
  intro n
  have he : physicalSector n
      ((annihilationField (coreNumberLift (coreMomentumAction a u)) k -
        (k a : ℂ) • annihilationField (coreNumberLift u) k) n) =
      physicalSector n ((annihilationField (coreNumberLift (coreMomentumAction a u)) k) n) -
        (k a : ℂ) • physicalSector n ((annihilationField (coreNumberLift u) k) n) := by
    change physicalSector n (_ - (k a : ℂ) • _) = _
    rw [map_sub,map_smul]
  rw [he]
  filter_upwards [hk n,
    Lp.coeFn_sub
      (physicalSector n ((annihilationField (coreNumberLift (coreMomentumAction a u)) k) n))
      ((k a : ℂ) • physicalSector n ((annihilationField (coreNumberLift u) k) n)),
    Lp.coeFn_smul (k a : ℂ) (physicalSector n ((annihilationField (coreNumberLift u) k) n))]
      with K hK hsub hsmul
  simp only [Pi.sub_apply, Pi.smul_apply] at hsub hsmul
  rw [hsub,hsmul,hK,Complex.ofReal_add,add_smul,add_sub_cancel_right]

end SpatialInteraction

end
end

section

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace ENNReal
namespace SpatialInteraction
open Spatial Spatial.Bosons Spatial.Forms

theorem vacuum_mem_boundedMomentumCore : Spatial.Bosons.vacuum ∈ boundedMomentumCore := by
  refine ⟨1,1,le_rfl,le_rfl,?_⟩
  apply lp.ext
  funext n
  rw [boundedMomentumProjection_apply]
  cases n with
  | zero => rfl
  | succ n => simp [Spatial.Bosons.vacuum_succ]

theorem sectorProjection_preserves_core (m : ℕ) (u : boundedMomentumCore) :
    sectorProjection m u ∈ boundedMomentumCore := by
  obtain ⟨M,R,hM,hR,hfinite,hsupport⟩ := boundedMomentumCore_support u
  apply boundedMomentumCore_mem_of_support M R hM hR
  · intro n hn
    rw [sectorProjection_apply]
    by_cases hnm : n = m
    · subst n
      rw [lp.single_apply_self, hfinite m hn]
    · exact lp.single_apply_ne _ _ _ hnm
  · intro n
    rw [sectorProjection_apply]
    by_cases hnm : n = m
    · subst n
      rw [lp.single_apply_self]
      exact hsupport m
    · rw [lp.single_apply_ne _ _ _ hnm, map_zero]
      filter_upwards [Lp.coeFn_zero (E := ℂ) (p := 2) (μ := Spatial.Bosons.sectorMeasure n)] with k hk
      intro _
      simpa only [Pi.zero_apply] using hk

theorem lowSectorProjection_preserves_core (m : ℕ) (u : boundedMomentumCore) :
    lowSectorProjection m u ∈ boundedMomentumCore := by
  change Spatial.Bosons.cutoff Spatial.Bosons.Sector m (u : Spatial.Bosons.BosonicFockSpace) ∈ boundedMomentumCore
  rw [Spatial.Bosons.cutoff_sum]
  apply Submodule.sum_mem
  intro n hn
  exact sectorProjection_preserves_core n u

theorem highSectorProjection_preserves_core (m : ℕ) (u : boundedMomentumCore) :
    highSectorProjection m u ∈ boundedMomentumCore := by
  cases m with
  | zero => exact u.property
  | succ m =>
    change (u : Spatial.Bosons.BosonicFockSpace) - lowSectorProjection m u ∈ boundedMomentumCore
    exact boundedMomentumCore.sub_mem u.property (lowSectorProjection_preserves_core m u)

end SpatialInteraction

end
end

section

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace ENNReal Topology
namespace SpatialInteraction
open Spatial Spatial.Bosons Spatial.Forms

def coreEnergyLift (P : Spatial.EuclideanSpace3) : boundedMomentumCore →ₗ[ℂ] EnergySpace P :=
  (energyWeightedGraph P).product.comp
    (Submodule.inclusion (core_mem_energyWeightOperator_domain P))

theorem coreEnergyLift_embedding (P : Spatial.EuclideanSpace3) (u : boundedMomentumCore) :
    energyEmbedding P (coreEnergyLift P u) = (u : Spatial.Bosons.BosonicFockSpace) :=
  (energyWeightedGraph P).embedding_product _

theorem coreEnergyLift_range (P : Spatial.EuclideanSpace3) : Set.range (coreEnergyLift P) =
    {x : EnergySpace P | energyEmbedding P x ∈ boundedMomentumCore} := by
  ext x
  constructor
  · rintro ⟨u,rfl⟩
    simpa only [Set.mem_ofPred_eq, coreEnergyLift_embedding] using u.property
  · intro hx
    refine ⟨⟨energyEmbedding P x,hx⟩,?_⟩
    apply energyEmbedding_injective P
    exact coreEnergyLift_embedding P _

theorem coreEnergyLift_denseRange (P : Spatial.EuclideanSpace3) : DenseRange (coreEnergyLift P) := by
  change Dense (Set.range (coreEnergyLift P))
  rw [coreEnergyLift_range]
  exact energyCore_dense P

def coreFreeGraphLift (P : Spatial.EuclideanSpace3) : boundedMomentumCore →ₗ[ℂ] OperatorGraphSpace P :=
  (graphCoordinates P).symm.toLinearMap.comp
    ((graphWeightOperator P).toFun.comp
      (Submodule.inclusion (core_mem_freeFiberOperator_domain P)))

theorem coreFreeGraphLift_embedding (P : Spatial.EuclideanSpace3) (u : boundedMomentumCore) :
    graphEmbedding P (coreFreeGraphLift P u) = (u : Spatial.Bosons.BosonicFockSpace) :=
  graphEmbedding_product P _

theorem coreFreeGraphLift_range (P : Spatial.EuclideanSpace3) : Set.range (coreFreeGraphLift P) =
    {x : OperatorGraphSpace P | graphEmbedding P x ∈ boundedMomentumCore} := by
  ext x
  constructor
  · rintro ⟨u,rfl⟩
    simpa only [Set.mem_ofPred_eq, coreFreeGraphLift_embedding] using u.property
  · intro hx
    refine ⟨⟨graphEmbedding P x,hx⟩,?_⟩
    apply graphEmbedding_injective P
    exact coreFreeGraphLift_embedding P _

theorem coreFreeGraphLift_denseRange (P : Spatial.EuclideanSpace3) : DenseRange (coreFreeGraphLift P) := by
  change Dense (Set.range (coreFreeGraphLift P))
  rw [coreFreeGraphLift_range]
  exact freeOperatorCore_dense P

end SpatialInteraction

end
end

section

/-! Actual shifted momentum components on the core and their free-energy
control, used in the finite-cutoff Lieb--Yamazaki calculation. -/
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace ENNReal
namespace SpatialInteraction
open Spatial Spatial.Analysis Spatial.Bosons Spatial.Forms

theorem fockRealMultiplier_sector_norm_sq
    (m : ∀ n, Spatial.Bosons.Coordinates n → ℝ) (u v : Spatial.Bosons.BosonicFockSpace)
    (hg : (u,v) ∈ (fockRealMultiplier m).graph) (n : ℕ) :
    Integrable (fun K => m n K ^ 2 * ‖physicalSector n (u n) K‖^2) (Spatial.Bosons.sectorMeasure n) ∧
      ‖v n‖^2 = ∫ K, m n K ^ 2 * ‖physicalSector n (u n) K‖^2 ∂Spatial.Bosons.sectorMeasure n := by
  have ha := (fockRealMultiplier_graph_ae_iff m u v).mp hg n
  have he : (fun K => ‖physicalSector n (v n) K‖^2) =ᵐ[Spatial.Bosons.sectorMeasure n]
      (fun K => m n K ^ 2 * ‖physicalSector n (u n) K‖^2) := by
    filter_upwards [ha] with K hk
    rw [← hk, norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  refine ⟨((Lp.memLp (physicalSector n (v n))).integrable_norm_pow (p := 2) (by norm_num)).congr he, ?_⟩
  rw [← (physicalSector n).norm_map (v n), Spatial.Analysis.l2_norm_sq (𝕜 := ℂ)]
  exact integral_congr_ae he

theorem fockRealMultiplier_shift_graph
    (m : ∀ n, Spatial.Bosons.Coordinates n → ℝ) (c : ℝ) (u v : Spatial.Bosons.BosonicFockSpace)
    (hg : (u,v) ∈ (fockRealMultiplier m).graph) :
    (u,v-(c : ℂ) • u) ∈ (fockRealMultiplier (fun n K => m n K-c)).graph := by
  apply (fockRealMultiplier_graph_ae_iff _ _ _).mpr
  intro n
  have ha := (fockRealMultiplier_graph_ae_iff m u v).mp hg n
  have he : physicalSector n ((v-(c : ℂ) • u) n) =
      physicalSector n (v n) - (c : ℂ) • physicalSector n (u n) := by
    change physicalSector n (v n - (c : ℂ) • u n) = _
    rw [map_sub,map_smul]
  rw [he]
  filter_upwards [ha, Lp.coeFn_sub (physicalSector n (v n)) ((c : ℂ) • physicalSector n (u n)),
    Lp.coeFn_smul (c : ℂ) (physicalSector n (u n))] with K hk hsub hsmul
  simp only [Pi.sub_apply, Pi.smul_apply] at hsub hsmul
  rw [hsub,hsmul,← hk]
  simp only [smul_eq_mul, Complex.ofReal_sub]
  ring

def coreKineticComponent (P : Spatial.EuclideanSpace3) (a : Fin 3) (u : boundedMomentumCore) : Spatial.Bosons.BosonicFockSpace :=
  (coreMomentumAction a u : Spatial.Bosons.BosonicFockSpace) - (P a : ℂ) • (u : Spatial.Bosons.BosonicFockSpace)

theorem coreKineticComponent_graph (P : Spatial.EuclideanSpace3) (a : Fin 3) (u : boundedMomentumCore) :
    ((u : Spatial.Bosons.BosonicFockSpace),coreKineticComponent P a u) ∈
      (fockRealMultiplier (fun n K => totalMomentum n K a-P a)).graph :=
  fockRealMultiplier_shift_graph (fun n K => totalMomentum n K a) (P a)
    (u : Spatial.Bosons.BosonicFockSpace) (coreMomentumAction a u) (coreMomentumAction_graph a u)

theorem coreKineticComponent_sector_bound (P : Spatial.EuclideanSpace3) (u : boundedMomentumCore) (n : ℕ) :
    (∑ a : Fin 3, ‖coreKineticComponent P a u n‖^2) ≤
      freeSectorEnergy P n ((u : Spatial.Bosons.BosonicFockSpace) n) := by
  have hi (a : Fin 3) := fockRealMultiplier_sector_norm_sq
    (fun n K => totalMomentum n K a-P a) (u : Spatial.Bosons.BosonicFockSpace)
    (coreKineticComponent P a u) (coreKineticComponent_graph P a u) n
  have hfree := freeSectorEnergy_integrable P (coreEnergyLift P u) n
  rw [coreEnergyLift_embedding] at hfree
  calc
    _ = ∑ a : Fin 3, ∫ K, (totalMomentum n K a-P a)^2 *
        ‖physicalSector n ((u : Spatial.Bosons.BosonicFockSpace) n) K‖^2 ∂Spatial.Bosons.sectorMeasure n :=
      Finset.sum_congr rfl (fun a _ => (hi a).2)
    _ = ∫ K, ∑ a : Fin 3, (totalMomentum n K a-P a)^2 *
        ‖physicalSector n ((u : Spatial.Bosons.BosonicFockSpace) n) K‖^2 ∂Spatial.Bosons.sectorMeasure n :=
      (integral_finsetSum Finset.univ (fun a _ => (hi a).1)).symm
    _ ≤ _ := by
      apply integral_mono (integrable_finsetSum Finset.univ (fun a _ => (hi a).1)) hfree
      intro K
      change (∑ a : Fin 3, (totalMomentum n K a-P a)^2 *
        ‖physicalSector n ((u : Spatial.Bosons.BosonicFockSpace) n) K‖^2) ≤
          freeSymbol P n K * ‖physicalSector n ((u : Spatial.Bosons.BosonicFockSpace) n) K‖^2
      rw [← Finset.sum_mul]
      have he : (∑ a : Fin 3, (totalMomentum n K a-P a)^2) = ‖totalMomentum n K-P‖^2 := by
        simpa using (EuclideanSpace.real_norm_sq_eq (totalMomentum n K-P)).symm
      rw [he]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Nat.cast_nonneg n))
        (sq_nonneg ‖physicalSector n ((u : Spatial.Bosons.BosonicFockSpace) n) K‖)

theorem coreKineticComponent_bound (P : Spatial.EuclideanSpace3) (u : boundedMomentumCore) :
    (∑ a : Fin 3, ‖coreKineticComponent P a u‖^2) ≤ freeEnergy P (u : Spatial.Bosons.BosonicFockSpace) := by
  have hf := freeSectorEnergy_summable P (coreEnergyLift P u)
  rw [coreEnergyLift_embedding] at hf
  have hs : Summable (fun n => ∑ a : Fin 3, ‖coreKineticComponent P a u n‖^2) :=
    Summable.of_nonneg_of_le (fun n => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
      (coreKineticComponent_sector_bound P u) hf
  have hn (a : Fin 3) : Summable (fun n => ‖coreKineticComponent P a u n‖^2) :=
    (Spatial.Analysis.memℓp_two_iff_sq _).mp (coreKineticComponent P a u).property
  have he : (∑' n, ∑ a : Fin 3, ‖coreKineticComponent P a u n‖^2) =
      ∑ a : Fin 3, ‖coreKineticComponent P a u‖^2 := by
    rw [Summable.tsum_finsetSum (fun a _ => hn a)]
    simp_rw [← Spatial.Bosons.carrier_norm_sq]
  rw [← he]
  exact Summable.tsum_le_tsum (coreKineticComponent_sector_bound P u) hs hf

end SpatialInteraction

end
end
