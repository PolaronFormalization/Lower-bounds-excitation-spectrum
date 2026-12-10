import StrongCoupling.Spatial.Fock.Amplification
import StrongCoupling.Spatial.Fock.Pullthrough
import StrongCoupling.Spatial.Fourier.BoundedMomentum
import StrongCoupling.Spatial.Fourier.OperatorFamilies

/-!
# Multipliers
-/

section

/-! ResidualUniqueness: dense constant tests and scalar L² tests determine one vector residual.
No separability or countable dense test family is assumed. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace ENNReal

namespace Spatial.Analysis
open Spatial.Analysis
section Residual
variable {X V : Type*} [MeasurableSpace X] (μ : Measure X)
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

theorem residual_test_eq_contraction_inner (r : Lp V 2 μ) (w : V) (χ : Lp ℂ 2 μ) :
    (∫ k, (starRingEnd ℂ) (χ k) * ⟪w,r k⟫_ℂ ∂μ) =
      ⟪w,Spatial.Bosons.contraction μ χ r⟫_ℂ := by
  change (∫ k, (starRingEnd ℂ) (χ k) * ⟪w,r k⟫_ℂ ∂μ) =
    ⟪w,∫ k, (starRingEnd ℂ) (χ k) • r k ∂μ⟫_ℂ
  simpa only [inner_smul_right] using
    integral_inner (𝕜 := ℂ) (Spatial.Bosons.contraction_integrable μ χ r) w

theorem residual_dense_tests_extend (r : Lp V 2 μ) (D : Submodule ℂ V)
    (hD : Dense (D : Set V))
    (h : ∀ w ∈ D, ∀ χ : Lp ℂ 2 μ,
      (∫ k, (starRingEnd ℂ) (χ k) * ⟪w,r k⟫_ℂ ∂μ) = 0) :
    ∀ w : V, ∀ χ : Lp ℂ 2 μ, ⟪w,Spatial.Bosons.contraction μ χ r⟫_ℂ = 0 := by
  intro w χ
  have hc : IsClosed {v : V | ⟪v,Spatial.Bosons.contraction μ χ r⟫_ℂ = 0} :=
    isClosed_eq (continuous_id.inner continuous_const) continuous_const
  have hs : (D : Set V) ⊆ {v : V | ⟪v,Spatial.Bosons.contraction μ χ r⟫_ℂ = 0} := by
    intro v hv
    change ⟪v,Spatial.Bosons.contraction μ χ r⟫_ℂ = 0
    rw [← residual_test_eq_contraction_inner]
    exact h v hv χ
  exact closure_minimal hs hc (hD w)

/-- The proof also works for arbitrary μ: the pinned Lp induction uses only
finite-measure indicator sets. In particular finite and zero measures are included. -/
theorem residual_zero_of_dense_scalar_tests (r : Lp V 2 μ) (D : Submodule ℂ V)
    (hD : Dense (D : Set V))
    (h : ∀ w ∈ D, ∀ χ : Lp ℂ 2 μ,
      (∫ k, (starRingEnd ℂ) (χ k) * ⟪w,r k⟫_ℂ ∂μ) = 0) : r = 0 := by
  have he := residual_dense_tests_extend μ r D hD h
  have ht (w : V) (χ : Lp ℂ 2 μ) : ⟪Spatial.Bosons.tensorEmbedding μ χ w,r⟫_ℂ = 0 :=
    (Spatial.Bosons.contraction_pairing μ χ w r).symm.trans (he w χ)
  have hall (s : Lp V 2 μ) : ⟪s,r⟫_ℂ = 0 := by
    apply Lp.induction (p := 2) (μ := μ) (by norm_num) (fun s => ⟪s,r⟫_ℂ = 0)
      ?_ ?_ ?_ s
    · intro w A hA hAf
      change ⟪indicatorConstLp 2 hA hAf.ne w,r⟫_ℂ = 0
      have hz := ht w (indicatorConstLp 2 hA hAf.ne (1 : ℂ))
      change ⟪(ContinuousLinearMap.toSpanSingleton ℂ w).compLp
        (indicatorConstLp 2 hA hAf.ne (1 : ℂ)),r⟫_ℂ = 0 at hz
      rw [Spatial.Bosons.simpleTensor_indicatorConst] at hz
      exact hz
    · intro f g hf hg _ hfr hgr
      rw [inner_add_left, hfr, hgr, add_zero]
    · exact isClosed_eq (continuous_id.inner continuous_const) continuous_const
  exact (inner_self_eq_zero (𝕜 := ℂ)).mp (hall r)

theorem residual_zero_common_ae (r : Lp V 2 μ) (D : Submodule ℂ V)
    (hD : Dense (D : Set V))
    (h : ∀ w ∈ D, ∀ χ : Lp ℂ 2 μ,
      (∫ k, (starRingEnd ℂ) (χ k) * ⟪w,r k⟫_ℂ ∂μ) = 0) :
    ∀ᵐ k ∂μ, r k = 0 :=
  Lp.eq_zero_iff_ae_eq_zero.mp (residual_zero_of_dense_scalar_tests μ r D hD h)

theorem residual_all_tests_common_ae (r : Lp V 2 μ) (D : Submodule ℂ V)
    (hD : Dense (D : Set V))
    (h : ∀ w ∈ D, ∀ χ : Lp ℂ 2 μ,
      (∫ k, (starRingEnd ℂ) (χ k) * ⟪w,r k⟫_ℂ ∂μ) = 0) :
    ∀ᵐ k ∂μ, ∀ w : V, ⟪w,r k⟫_ℂ = 0 := by
  filter_upwards [residual_zero_common_ae μ r D hD h] with k hk
  intro w
  rw [hk, inner_zero_right]

end Residual
end Spatial.Analysis

end
end

section

/-! FiniteCommutations: finite-sector field commutations, using the retained maximal CCR. -/
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace ENNReal
namespace SpatialInteraction
open Spatial Spatial.Analysis Spatial.Bosons Spatial.Forms

theorem fockField_ext_of_contractions
    (u v : Lp Spatial.Bosons.BosonicFockSpace 2 (volume : Measure Spatial.EuclideanSpace3))
    (h : ∀ f : Spatial.OnePhonon, Spatial.Bosons.contraction volume f u = Spatial.Bosons.contraction volume f v) : u = v := by
  apply sub_eq_zero.mp
  apply residual_zero_of_dense_scalar_tests volume (u-v) ⊤
  · simpa using (dense_univ : Dense (Set.univ : Set Spatial.Bosons.BosonicFockSpace))
  · intro w _ f
    rw [residual_test_eq_contraction_inner, map_sub, h f, sub_self, inner_zero_right]

def finiteNumberLift : Spatial.Bosons.finiteSectorDomain Spatial.Bosons.Sector →ₗ[ℂ] NumberFormSpace :=
  numberFormGraph.product.comp (Submodule.inclusion
    (Spatial.Bosons.finiteSectorDomain_le Spatial.Bosons.Sector (fun n => ((n : ℝ)+1)^(1/2 : ℝ))))

theorem finiteNumberLift_embedding (u : Spatial.Bosons.finiteSectorDomain Spatial.Bosons.Sector) :
    numberFormEmbedding (finiteNumberLift u) = (u : Spatial.Bosons.BosonicFockSpace) :=
  numberFormGraph.embedding_product _

def finiteRootSector (M : ℕ) (n : ℕ) : Spatial.Bosons.Sector n →L[ℂ] Spatial.Bosons.Sector n :=
  if n ≤ M then (Real.sqrt ((n : ℝ)+1) : ℂ) • ContinuousLinearMap.id ℂ (Spatial.Bosons.Sector n) else 0

theorem finiteRootSector_norm (M n : ℕ) : ‖finiteRootSector M n‖ ≤ Real.sqrt ((M : ℝ)+1) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro u
  unfold finiteRootSector
  by_cases hn : n ≤ M
  · rw [ite_eq_left hn]
    change ‖(Real.sqrt ((n : ℝ)+1) : ℂ) • u‖ ≤ _
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply Real.sqrt_le_sqrt
    have hcast : (n : ℝ) ≤ (M : ℝ) := by exact_mod_cast hn
    exact add_le_add hcast (le_refl (1 : ℝ))
  · simp only [ite_eq_right hn, zero_apply, norm_zero]
    positivity

/-- Bounded lift of the actual particle cutoff to number coordinates. -/
def finiteRootLift (M : ℕ) : Spatial.Bosons.BosonicFockSpace →L[ℂ] NumberFormSpace :=
  Spatial.HilbertSpace.diagonalMap (finiteRootSector M) (Real.sqrt_nonneg _) (finiteRootSector_norm M)

theorem finiteRootLift_embedding (M : ℕ) (u : Spatial.Bosons.BosonicFockSpace) :
    numberFormEmbedding (finiteRootLift M u) = lowSectorProjection M u := by
  apply lp.ext
  funext n
  rw [numberFormEmbedding_sqrt_apply]
  change (((Real.sqrt ((n : ℝ)+1))⁻¹ : ℝ) : ℂ) • finiteRootSector M n (u n) = _
  change (((Real.sqrt ((n : ℝ)+1))⁻¹ : ℝ) : ℂ) • finiteRootSector M n (u n) =
    Spatial.Bosons.cutoff Spatial.Bosons.Sector M u n
  rw [Spatial.Bosons.cutoff_apply]
  unfold finiteRootSector
  by_cases hn : n ≤ M
  · rw [ite_eq_left hn, ite_eq_left hn]
    change (((Real.sqrt ((n : ℝ)+1))⁻¹ : ℝ) : ℂ) •
      ((Real.sqrt ((n : ℝ)+1) : ℂ) • u n) = u n
    rw [smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr (by positivity))),
      Complex.ofReal_one, one_smul]
  · rw [ite_eq_right hn, ite_eq_right hn]
    simp only [zero_apply, smul_zero]

def finiteCreationMap (M : ℕ) (f : Spatial.OnePhonon) : Spatial.Bosons.BosonicFockSpace →L[ℂ] Spatial.Bosons.BosonicFockSpace :=
  (creationRestriction f).comp (finiteRootLift M)

def finiteAnnihilationMap (M : ℕ) (f : Spatial.OnePhonon) : Spatial.Bosons.BosonicFockSpace →L[ℂ] Spatial.Bosons.BosonicFockSpace :=
  (annihilationRestriction f).comp (finiteRootLift M)

end SpatialInteraction

end
end

section

/-! The retained maximal CCR lifted to actual L² momentum fields. -/
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace ENNReal
namespace SpatialInteraction
open Spatial Spatial.Analysis Spatial.Bosons Spatial.Forms

theorem finiteCreationMap_graph (M : ℕ) (f : Spatial.OnePhonon) (u : Spatial.Bosons.BosonicFockSpace) :
    (lowSectorProjection M u,finiteCreationMap M f u) ∈ (Spatial.Bosons.ordinaryCreation f).graph := by
  have h := (Spatial.Bosons.ordinaryCreation f).mem_graph
    (Spatial.Bosons.ordinaryCreationRootInput f (numberFormRootInput (finiteRootLift M u)))
  change (numberFormEmbedding (finiteRootLift M u),finiteCreationMap M f u) ∈ _ at h
  rwa [finiteRootLift_embedding] at h

theorem finiteAnnihilationMap_graph (M : ℕ) (f : Spatial.OnePhonon) (u : Spatial.Bosons.BosonicFockSpace) :
    (lowSectorProjection M u,finiteAnnihilationMap M f u) ∈ (Spatial.Bosons.ordinaryAnnihilation f).graph := by
  have h := (Spatial.Bosons.ordinaryAnnihilation f).mem_graph
    (Spatial.Bosons.ordinaryAnnihilationRootInput f (numberFormRootInput (finiteRootLift M u)))
  change (numberFormEmbedding (finiteRootLift M u),finiteAnnihilationMap M f u) ∈ _ at h
  rwa [finiteRootLift_embedding] at h

theorem finiteCreationMap_succ (M n : ℕ) (f : Spatial.OnePhonon) (u : Spatial.Bosons.BosonicFockSpace) :
    finiteCreationMap M f u (n+1) =
      Spatial.Bosons.sectorCreation Spatial.Bosons.ordinarySectorKernel (Spatial.Bosons.ordinaryKernel f) n
        (lowSectorProjection M u n) := by
  change creationRestriction f (finiteRootLift M u) (n+1) = _
  rw [creationRestriction_apply, Spatial.Bosons.ordinaryCreation_succ]
  change Spatial.Bosons.sectorCreation Spatial.Bosons.ordinarySectorKernel (Spatial.Bosons.ordinaryKernel f) n
    (numberFormEmbedding (finiteRootLift M u) n) = _
  rw [finiteRootLift_embedding]

theorem finiteAnnihilationMap_apply (M n : ℕ) (f : Spatial.OnePhonon) (u : Spatial.Bosons.BosonicFockSpace) :
    finiteAnnihilationMap M f u n =
      Spatial.Bosons.sectorAnnihilation Spatial.Bosons.ordinarySectorKernel (Spatial.Bosons.ordinaryKernel f) n
        (lowSectorProjection M u (n+1)) := by
  change annihilationRestriction f (finiteRootLift M u) n = _
  rw [annihilationRestriction_apply, Spatial.Bosons.ordinaryAnnihilation_apply]
  change Spatial.Bosons.sectorAnnihilation Spatial.Bosons.ordinarySectorKernel (Spatial.Bosons.ordinaryKernel f) n
    (numberFormEmbedding (finiteRootLift M u) (n+1)) = _
  rw [finiteRootLift_embedding]

theorem finiteCreationMap_cutoff (M : ℕ) (f : Spatial.OnePhonon) (u : Spatial.Bosons.BosonicFockSpace) :
    lowSectorProjection (M+1) (finiteCreationMap M f u) = finiteCreationMap M f u := by
  apply lp.ext
  funext n
  change Spatial.Bosons.cutoff Spatial.Bosons.Sector (M+1) (finiteCreationMap M f u) n = _
  rw [Spatial.Bosons.cutoff_apply]
  by_cases hn : n ≤ M+1
  · rw [ite_eq_left hn]
  · rw [ite_eq_right hn]
    cases n with
    | zero => omega
    | succ n =>
      rw [finiteCreationMap_succ]
      change 0 = Spatial.Bosons.sectorCreation Spatial.Bosons.ordinarySectorKernel (Spatial.Bosons.ordinaryKernel f) n
        (Spatial.Bosons.cutoff Spatial.Bosons.Sector M u n)
      rw [Spatial.Bosons.cutoff_apply, ite_eq_right (by omega), map_zero]

theorem finiteAnnihilationMap_cutoff (M : ℕ) (f : Spatial.OnePhonon) (u : Spatial.Bosons.BosonicFockSpace) :
    lowSectorProjection M (finiteAnnihilationMap M f u) = finiteAnnihilationMap M f u := by
  apply lp.ext
  funext n
  change Spatial.Bosons.cutoff Spatial.Bosons.Sector M (finiteAnnihilationMap M f u) n = _
  rw [Spatial.Bosons.cutoff_apply]
  by_cases hn : n ≤ M
  · rw [ite_eq_left hn]
  · rw [ite_eq_right hn, finiteAnnihilationMap_apply]
    change 0 = Spatial.Bosons.sectorAnnihilation Spatial.Bosons.ordinarySectorKernel (Spatial.Bosons.ordinaryKernel f) n
      (Spatial.Bosons.cutoff Spatial.Bosons.Sector M u (n+1))
    rw [Spatial.Bosons.cutoff_apply, ite_eq_right (by omega), map_zero]

theorem finite_maps_mixed_CCR (M : ℕ) (f g : Spatial.OnePhonon) (u : Spatial.Bosons.BosonicFockSpace) :
    finiteAnnihilationMap (M+1) g (finiteCreationMap M f u) =
      finiteCreationMap M f (finiteAnnihilationMap M g u) + ⟪g,f⟫_ℂ • lowSectorProjection M u := by
  let x : Spatial.Bosons.numberOperator.domain :=
    ⟨lowSectorProjection M u,Spatial.Bosons.scalarDiagonal_cutoff_mem Spatial.Bosons.Sector (fun n => (n : ℝ)) M u⟩
  obtain ⟨c,a,ac,ca,hc,ha,hac,hca,he⟩ := Spatial.Bosons.ordinaryCCR_mixed_graphs g f x
  have hc' := (Spatial.Bosons.ordinaryCreation f).mem_graph_snd_inj hc (finiteCreationMap_graph M f u) rfl
  have ha' := (Spatial.Bosons.ordinaryAnnihilation g).mem_graph_snd_inj ha (finiteAnnihilationMap_graph M g u) rfl
  subst c
  subst a
  have hac' := (Spatial.Bosons.ordinaryAnnihilation g).mem_graph_snd_inj hac
    (finiteAnnihilationMap_graph (M+1) g (finiteCreationMap M f u))
    (finiteCreationMap_cutoff M f u).symm
  have hca' := (Spatial.Bosons.ordinaryCreation f).mem_graph_snd_inj hca
    (finiteCreationMap_graph M f (finiteAnnihilationMap M g u))
    (finiteAnnihilationMap_cutoff M g u).symm
  rw [hac', hca'] at he
  have hresult : finiteAnnihilationMap (M+1) g (finiteCreationMap M f u) =
      ⟪g,f⟫_ℂ • lowSectorProjection M u + finiteCreationMap M f (finiteAnnihilationMap M g u) :=
    sub_eq_iff_eq_add.mp he
  exact hresult.trans (add_comm _ _)

theorem finite_maps_annihilation_CCR (M : ℕ) (f g : Spatial.OnePhonon) (u : Spatial.Bosons.BosonicFockSpace) :
    finiteAnnihilationMap M g (finiteAnnihilationMap M f u) =
      finiteAnnihilationMap M f (finiteAnnihilationMap M g u) := by
  let x : Spatial.Bosons.numberOperator.domain :=
    ⟨lowSectorProjection M u,Spatial.Bosons.scalarDiagonal_cutoff_mem Spatial.Bosons.Sector (fun n => (n : ℝ)) M u⟩
  obtain ⟨a,b,ab,ba,ha,hb,hab,hba,he⟩ := Spatial.Bosons.ordinaryCCR_annihilation_graphs g f x
  have ha' := (Spatial.Bosons.ordinaryAnnihilation f).mem_graph_snd_inj ha (finiteAnnihilationMap_graph M f u) rfl
  have hb' := (Spatial.Bosons.ordinaryAnnihilation g).mem_graph_snd_inj hb (finiteAnnihilationMap_graph M g u) rfl
  subst a
  subst b
  have hab' := (Spatial.Bosons.ordinaryAnnihilation g).mem_graph_snd_inj hab
    (finiteAnnihilationMap_graph M g (finiteAnnihilationMap M f u))
    (finiteAnnihilationMap_cutoff M f u).symm
  have hba' := (Spatial.Bosons.ordinaryAnnihilation f).mem_graph_snd_inj hba
    (finiteAnnihilationMap_graph M f (finiteAnnihilationMap M g u))
    (finiteAnnihilationMap_cutoff M g u).symm
  exact hab'.symm.trans (he.trans hba')

theorem finite_field_creation_CCR (M : ℕ) (f : Spatial.OnePhonon) (u : Spatial.Bosons.BosonicFockSpace) :
    annihilationField (finiteRootLift (M+1) (finiteCreationMap M f u)) =
      Spatial.Bosons.amplify volume (finiteCreationMap M f) (annihilationField (finiteRootLift M u)) +
        Spatial.Bosons.tensorEmbedding volume f (lowSectorProjection M u) := by
  apply fockField_ext_of_contractions
  intro g
  rw [map_add, ← contraction_natural, contraction_tensor]
  rw [← annihilationRestriction_eq_contraction, ← annihilationRestriction_eq_contraction]
  exact finite_maps_mixed_CCR M f g u

theorem finite_field_annihilation_CCR (M : ℕ) (f : Spatial.OnePhonon) (u : Spatial.Bosons.BosonicFockSpace) :
    annihilationField (finiteRootLift M (finiteAnnihilationMap M f u)) =
      Spatial.Bosons.amplify volume (finiteAnnihilationMap M f) (annihilationField (finiteRootLift M u)) := by
  apply fockField_ext_of_contractions
  intro g
  rw [← contraction_natural, ← annihilationRestriction_eq_contraction,
    ← annihilationRestriction_eq_contraction]
  exact finite_maps_annihilation_CCR M f g u

end SpatialInteraction

end
end

section

/-! Polynomial multiplication on the actual bounded momentum core. -/
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace ENNReal
namespace SpatialInteraction
open Spatial Spatial.Bosons Spatial.Forms

section BoundedSymbols
variable (m : ∀ n, Spatial.Bosons.Coordinates n → ℝ)
  (hm : ∀ n, Measurable (m n)) (C : ℝ) (hC : 0 ≤ C)
  (hb : ∀ n k, |m n k| ≤ C)
  (hp : ∀ n (τ : Equiv.Perm (Fin n)) k, m n (fun i => k (τ i)) = m n k)

def boundedFockSector : ∀ n, Spatial.Bosons.Sector n →L[ℂ] Spatial.Bosons.Sector n
  | 0 => (m 0 0 : ℂ) • ContinuousLinearMap.id ℂ ℂ
  | n+1 => boundedSymmetricMultiplier (n+1) (fun k => (m (n+1) k : ℂ))
      (Complex.continuous_ofReal.measurable.comp (hm (n+1)))
      (fun k => by simpa only [Complex.norm_real, Real.norm_eq_abs] using hb (n+1) k)
      (fun τ k => congrArg (fun x : ℝ => (x : ℂ)) (hp (n+1) τ k))

include hC in
theorem boundedFockSector_norm (n : ℕ) : ‖boundedFockSector m hm C hb hp n‖ ≤ C := by
  cases n with
  | zero =>
    apply ContinuousLinearMap.opNorm_le_bound _ hC
    intro z
    change ‖(m 0 0 : ℂ) • z‖ ≤ C * ‖z‖
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hb 0 0) (norm_nonneg z)
  | succ n =>
    exact boundedSymmetricMultiplier_norm (n+1) (fun k => (m (n+1) k : ℂ))
      (Complex.continuous_ofReal.measurable.comp (hm (n+1))) hC
      (fun k => by simpa only [Complex.norm_real, Real.norm_eq_abs] using hb (n+1) k)
      (fun τ k => congrArg (fun x : ℝ => (x : ℂ)) (hp (n+1) τ k))

def boundedFockAction : Spatial.Bosons.BosonicFockSpace →L[ℂ] Spatial.Bosons.BosonicFockSpace :=
  Spatial.HilbertSpace.diagonalMap (boundedFockSector m hm C hb hp) hC
    (boundedFockSector_norm m hm C hC hb hp)

theorem boundedFockSector_ae (n : ℕ) (u : Spatial.Bosons.Sector n) :
    (fun k => (m n k : ℂ) • physicalSector n u k) =ᵐ[Spatial.Bosons.sectorMeasure n]
      physicalSector n (boundedFockSector m hm C hb hp n u) := by
  cases n with
  | zero =>
    filter_upwards [Spatial.Bosons.vacuumAdapter_ae u,
      Spatial.Bosons.vacuumAdapter_ae (boundedFockSector m hm C hb hp 0 u)] with k hu hv
    change (m 0 k : ℂ) • Spatial.Bosons.vacuumAdapterIsometry u k =
      Spatial.Bosons.vacuumAdapterIsometry (boundedFockSector m hm C hb hp 0 u) k
    rw [hu,hv,show k = 0 from Subsingleton.elim _ _]
    rfl
  | succ n =>
    exact boundedSymmetricMultiplier_ae (n+1) (fun k => (m (n+1) k : ℂ))
      (Complex.continuous_ofReal.measurable.comp (hm (n+1)))
      (C := C) (fun k => by
        simpa only [Complex.norm_real, Real.norm_eq_abs] using hb (n+1) k)
      (fun τ k => congrArg (fun x : ℝ => (x : ℂ)) (hp (n+1) τ k)) u

theorem boundedFockAction_ae (u : Spatial.Bosons.BosonicFockSpace) (n : ℕ) :
    (fun k => (m n k : ℂ) • physicalSector n (u n) k) =ᵐ[Spatial.Bosons.sectorMeasure n]
      physicalSector n (boundedFockAction m hm C hC hb hp u n) := by
  exact boundedFockSector_ae m hm C hb hp n (u n)

theorem boundedFockAction_graph (u : Spatial.Bosons.BosonicFockSpace) :
    (u,boundedFockAction m hm C hC hb hp u) ∈ (fockRealMultiplier m).graph :=
  (fockRealMultiplier_graph_ae_iff _ _ _).mpr (boundedFockAction_ae m hm C hC hb hp u)

end BoundedSymbols

def coreCutoffSymbol (m : ∀ n, Spatial.Bosons.Coordinates n → ℝ) (M R : ℕ)
    (n : ℕ) (k : Spatial.Bosons.Coordinates n) : ℝ := by
  classical
  exact if n ≤ M then if k ∈ configurationBall n (R : ℝ) then m n k else 0 else 0

theorem coreCutoffSymbol_measurable (m : ∀ n, Spatial.Bosons.Coordinates n → ℝ)
    (hm : ∀ n, Measurable (m n)) (M R n : ℕ) : Measurable (coreCutoffSymbol m M R n) := by
  classical
  unfold coreCutoffSymbol
  split_ifs with hn
  · exact Measurable.ite (configurationBall_measurable n (R : ℝ)) (hm n) measurable_const
  · exact measurable_const

theorem coreCutoffSymbol_permutation (m : ∀ n, Spatial.Bosons.Coordinates n → ℝ)
    (hp : ∀ n (τ : Equiv.Perm (Fin n)) k, m n (fun i => k (τ i)) = m n k)
    (M R n : ℕ) (τ : Equiv.Perm (Fin n)) (k : Spatial.Bosons.Coordinates n) :
    coreCutoffSymbol m M R n (fun i => k (τ i)) = coreCutoffSymbol m M R n k := by
  classical
  simp only [coreCutoffSymbol, configurationBall_permutation, hp]

theorem coreCutoffSymbol_bound (m : ∀ n, Spatial.Bosons.Coordinates n → ℝ) (M R : ℕ)
    (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ n, n ≤ M → ∀ k ∈ configurationBall n (R : ℝ), |m n k| ≤ C) :
    ∀ n k, |coreCutoffSymbol m M R n k| ≤ C := by
  classical
  intro n k
  unfold coreCutoffSymbol
  split_ifs with hn hk
  · exact hb n hn k hk
  · simpa only [abs_zero] using hC
  · simpa only [abs_zero] using hC

theorem multiplier_graph_preserves_core (m : ∀ n, Spatial.Bosons.Coordinates n → ℝ)
    (u : boundedMomentumCore) (v : Spatial.Bosons.BosonicFockSpace)
    (hg : ((u : Spatial.Bosons.BosonicFockSpace),v) ∈ (fockRealMultiplier m).graph) : v ∈ boundedMomentumCore := by
  obtain ⟨M,R,hM,hR,hfinite,hsupport⟩ := boundedMomentumCore_support u
  have ha := (fockRealMultiplier_graph_ae_iff m _ _).mp hg
  apply boundedMomentumCore_mem_of_support M R hM hR
  · intro n hn
    apply (physicalSector n).injective
    rw [map_zero]
    apply Lp.ext
    have hz : physicalSector n ((u : Spatial.Bosons.BosonicFockSpace) n) = 0 := by rw [hfinite n hn, map_zero]
    have h := ha n
    rw [hz] at h
    filter_upwards [h, Lp.coeFn_zero (E := ℂ) (p := 2) (μ := Spatial.Bosons.sectorMeasure n)] with k hk hzero
    simp only [Pi.zero_apply] at hzero
    rw [hzero, smul_zero] at hk
    simpa only [Pi.zero_apply] using hk.symm.trans hzero.symm
  · intro n
    filter_upwards [ha n, hsupport n] with k hk hs
    intro hout
    rw [← hk, hs hout, smul_zero]

theorem core_multiplier_graph_exists (m : ∀ n, Spatial.Bosons.Coordinates n → ℝ)
    (hm : ∀ n, Measurable (m n))
    (hp : ∀ n (τ : Equiv.Perm (Fin n)) k, m n (fun i => k (τ i)) = m n k)
    (hloc : ∀ M R : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ n, n ≤ M → ∀ k ∈ configurationBall n (R : ℝ), |m n k| ≤ C)
    (u : boundedMomentumCore) :
    ∃ v : Spatial.Bosons.BosonicFockSpace, v ∈ boundedMomentumCore ∧
      ((u : Spatial.Bosons.BosonicFockSpace),v) ∈ (fockRealMultiplier m).graph := by
  classical
  obtain ⟨M,R,hM,hR,hfinite,hsupport⟩ := boundedMomentumCore_support u
  obtain ⟨C,hC,hbound⟩ := hloc M R
  let mc := coreCutoffSymbol m M R
  have hmc := coreCutoffSymbol_measurable m hm M R
  have hbc := coreCutoffSymbol_bound m M R C hC hbound
  have hpc := coreCutoffSymbol_permutation m hp M R
  let v := boundedFockAction mc hmc C hC hbc hpc (u : Spatial.Bosons.BosonicFockSpace)
  have hg : ((u : Spatial.Bosons.BosonicFockSpace),v) ∈ (fockRealMultiplier m).graph := by
    apply (fockRealMultiplier_graph_ae_iff m _ _).mpr
    intro n
    have ha := boundedFockAction_ae mc hmc C hC hbc hpc (u : Spatial.Bosons.BosonicFockSpace) n
    by_cases hn : n ≤ M
    · filter_upwards [ha, hsupport n] with k hk hs
      rw [← hk]
      by_cases hball : k ∈ configurationBall n (R : ℝ)
      · simp only [mc, coreCutoffSymbol, ite_eq_left hn, ite_eq_left hball]
      · rw [hs hball, smul_zero, smul_zero]
    · have hz : physicalSector n ((u : Spatial.Bosons.BosonicFockSpace) n) = 0 := by
        rw [hfinite n (lt_of_not_ge hn), map_zero]
      rw [hz] at ha ⊢
      filter_upwards [ha, Lp.coeFn_zero (E := ℂ) (p := 2) (μ := Spatial.Bosons.sectorMeasure n)] with k hk hzero
      simp only [Pi.zero_apply] at hzero
      rw [hzero, smul_zero] at hk ⊢
      exact hk
  exact ⟨v,multiplier_graph_preserves_core m u v hg,hg⟩

end SpatialInteraction

end
end
