import StrongCoupling.Spatial.Analysis.SmoothTestDensity
import StrongCoupling.Spatial.Fock.NumberCore
import StrongCoupling.Spatial.Fourier.KineticComponents
import StrongCoupling.Spatial.Fourier.PhononMomentum

/-!
# Momentum Number Core
-/

section

/-! Literal Fourier-integral descriptions of the original total-momentum
maximal graph. Products remain in the existing symmetric sectors. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace ENNReal Classical
namespace Spatial.Bosons
variable {J : Type*}

/-- The graph gives the sector momentum integral. -/
theorem phononMomentum_sector_integral (b : HilbertBasis J ℂ OneBoson) (j : Fin 3)
    (u : (phononMomentum b j).domain) (n : ℕ) :
    Integrable (fun K => SpatialInteraction.totalMomentum n K j ^ 2 *
      ‖fourierSectorMap b n u.val K‖ ^ 2) (sectorMeasure n) ∧
    ‖fockPhysicalFourier b (phononMomentum b j u) n‖ ^ 2 =
      ∫ K, SpatialInteraction.totalMomentum n K j ^ 2 * ‖fourierSectorMap b n u.val K‖ ^ 2 ∂sectorMeasure n := by
  apply SpatialInteraction.fockRealMultiplier_sector_norm_sq
  exact (Spatial.Operators.unitaryTransport_graph_iff (fockPhysicalFourier b)
    (SpatialInteraction.fockRealMultiplier (fun n K => SpatialInteraction.totalMomentum n K j))
    (u.val,phononMomentum b j u)).mp ((phononMomentum b j).mem_graph u)

/-- Parseval on the actual dependent Hilbert sum, with no sector restriction. -/
theorem phononMomentum_norm_integral (b : HilbertBasis J ℂ OneBoson) (j : Fin 3)
    (u : (phononMomentum b j).domain) :
    ‖phononMomentum b j u‖ ^ 2 = ∑' n,
      ∫ K, SpatialInteraction.totalMomentum n K j ^ 2 * ‖fourierSectorMap b n u.val K‖ ^ 2 ∂sectorMeasure n := by
  rw [← (fockPhysicalFourier b).norm_map (phononMomentum b j u), Spatial.Analysis.lp_norm_sq]
  exact tsum_congr (fun n => (phononMomentum_sector_integral b j u n).2)

/-- A square-integrable momentum product is still an original symmetric
sector vector, including the scalar vacuum. -/
theorem sectorMomentumProduct_exists (n : ℕ) (j : Fin 3) (u : Sector n)
    (h : MemLp (fun K => (SpatialInteraction.totalMomentum n K j : ℂ) •
      SpatialInteraction.physicalSector n u K) 2 (sectorMeasure n)) :
    ∃ v : Sector n, (fun K => (SpatialInteraction.totalMomentum n K j : ℂ) •
      SpatialInteraction.physicalSector n u K) =ᵐ[sectorMeasure n] SpatialInteraction.physicalSector n v := by
  cases n with
  | zero =>
    refine ⟨0,?_⟩
    have hz := Lp.coeFn_zero (E := ℂ) (p := 2) (μ := sectorMeasure 0)
    rw [map_zero]
    filter_upwards [hz] with K hK
    have hm0 : SpatialInteraction.totalMomentum 0 K = 0 := by simp [SpatialInteraction.totalMomentum]
    rw [hm0]
    simp only [PiLp.zero_apply,Complex.ofReal_zero,zero_smul]
    exact hK.symm
  | succ n =>
    let v := h.toLp _
    have hv : v =ᵐ[sectorMeasure (n+1)] (fun K => (SpatialInteraction.totalMomentum (n+1) K j : ℂ) •
        SpatialInteraction.physicalSector (n+1) u K) := h.coeFn_toLp
    have hs : v ∈ symmetricSector (n+1) := by
      apply (symmetricSector_mem_iff _ _).mpr
      intro τ
      have hu := (symmetricSector_mem_iff _ _).mp u.property τ
      have hshift := (coordinatePermutation_preserving (n+1) τ).quasiMeasurePreserving.ae hv
      filter_upwards [hv,hshift,hu] with K hK hτ hu
      simp only [coordinatePermutation_eq] at hτ
      rw [hτ,hK,SpatialInteraction.totalMomentum_permutation]
      change (SpatialInteraction.totalMomentum (n+1) K j : ℂ) •
        (u.val : AmbientSector (n+1)) (fun i => K (τ i)) =
        (SpatialInteraction.totalMomentum (n+1) K j : ℂ) • (u.val : AmbientSector (n+1)) K
      rw [hu]
    exact ⟨⟨v,hs⟩,hv.symm⟩

/-- The literal scalar component integral criterion, including the global
summability condition; no family of merely sectorwise products is substituted. -/
theorem phononMomentum_domain_integral_iff (b : HilbertBasis J ℂ OneBoson) (j : Fin 3)
    (u : BosonicFockSpace) :
    u ∈ (phononMomentum b j).domain ↔
      (∀ n, Integrable (fun K => SpatialInteraction.totalMomentum n K j ^ 2 *
        ‖fourierSectorMap b n u K‖ ^ 2) (sectorMeasure n)) ∧
      Summable (fun n => ∫ K, SpatialInteraction.totalMomentum n K j ^ 2 *
        ‖fourierSectorMap b n u K‖ ^ 2 ∂sectorMeasure n) := by
  constructor
  · intro hu
    let v : (phononMomentum b j).domain := ⟨u,hu⟩
    refine ⟨fun n => (phononMomentum_sector_integral b j v n).1,?_⟩
    have hs := (Spatial.Analysis.memℓp_two_iff_sq _).mp
      (fockPhysicalFourier b (phononMomentum b j v)).property
    exact hs.congr (fun n => (phononMomentum_sector_integral b j v n).2)
  · rintro ⟨hi,hs⟩
    have hm (n : ℕ) : MemLp (fun K => (SpatialInteraction.totalMomentum n K j : ℂ) •
        fourierSectorMap b n u K) 2 (sectorMeasure n) := by
      apply (memLp_two_iff_integrable_sq_norm _).mpr
      · simpa only [norm_smul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs] using hi n
      · exact (((EuclideanSpace.proj j).continuous.measurable.comp
          (SpatialInteraction.totalMomentum_measurable n)).complex_ofReal.aestronglyMeasurable).smul
          (Lp.aestronglyMeasurable (fourierSectorMap b n u))
    let v (n : ℕ) : Sector n := (sectorMomentumProduct_exists n j
      (fockPhysicalFourier b u n) (hm n)).choose
    have hv (n : ℕ) := (sectorMomentumProduct_exists n j
      (fockPhysicalFourier b u n) (hm n)).choose_spec
    have hn (n : ℕ) : ‖v n‖ ^ 2 = ∫ K, SpatialInteraction.totalMomentum n K j ^ 2 *
        ‖fourierSectorMap b n u K‖ ^ 2 ∂sectorMeasure n := by
      rw [← (SpatialInteraction.physicalSector n).norm_map (v n),Spatial.Analysis.l2_norm_sq (𝕜 := ℂ)]
      apply integral_congr_ae
      filter_upwards [hv n] with K hK
      rw [← hK,norm_smul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
      rfl
    let w : BosonicFockSpace := ⟨v,(Spatial.Analysis.memℓp_two_iff_sq v).mpr
      (hs.congr (fun n => (hn n).symm))⟩
    apply (phononMomentum b j).mem_domain_of_mem_graph
      (y := (fockPhysicalFourier b).symm w)
    apply (phononMomentum_graph_ae_iff b j _ _).mpr
    intro n
    rw [(fockPhysicalFourier b).apply_symm_apply]
    exact hv n

private theorem momentum_density_sum (n : ℕ) (K : Coordinates n) (z : ℂ) :
    ‖SpatialInteraction.totalMomentum n K‖ ^ 2 * ‖z‖ ^ 2 =
      ∑ j : Fin 3, SpatialInteraction.totalMomentum n K j ^ 2 * ‖z‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq,Finset.sum_mul]

/-- The literal domain: finite total |K_n|² mass over all
original Fourier sectors, expressed with Bochner integrability and summability. -/
theorem jointPhononMomentum_domain_integral_iff (b : HilbertBasis J ℂ OneBoson)
    (u : BosonicFockSpace) :
    u ∈ (jointPhononMomentum b).domain ↔
      (∀ n, Integrable (fun K => ‖SpatialInteraction.totalMomentum n K‖ ^ 2 *
        ‖fourierSectorMap b n u K‖ ^ 2) (sectorMeasure n)) ∧
      Summable (fun n => ∫ K, ‖SpatialInteraction.totalMomentum n K‖ ^ 2 *
        ‖fourierSectorMap b n u K‖ ^ 2 ∂sectorMeasure n) := by
  constructor
  · intro hu
    have hj (j : Fin 3) := (phononMomentum_domain_integral_iff b j u).mp
      ((Submodule.mem_iInf (fun j => (phononMomentum b j).domain)).mp hu j)
    have he (n : ℕ) : (∫ K, ‖SpatialInteraction.totalMomentum n K‖ ^ 2 *
        ‖fourierSectorMap b n u K‖ ^ 2 ∂sectorMeasure n) =
        ∑ j : Fin 3, ∫ K, SpatialInteraction.totalMomentum n K j ^ 2 *
          ‖fourierSectorMap b n u K‖ ^ 2 ∂sectorMeasure n := by
      simp_rw [momentum_density_sum]
      exact integral_finsetSum _ (fun j _ => (hj j).1 n)
    constructor
    · intro n
      simp_rw [momentum_density_sum]
      exact integrable_finsetSum _ (fun j _ => (hj j).1 n)
    · have hs : Summable (fun n => ∑ j : Fin 3, ∫ K, SpatialInteraction.totalMomentum n K j ^ 2 *
          ‖fourierSectorMap b n u K‖ ^ 2 ∂sectorMeasure n) :=
        summable_sum (fun j _ => (hj j).2)
      exact hs.congr (fun n => (he n).symm)
  · rintro ⟨hi,hs⟩
    have hpoint (n : ℕ) (K : Coordinates n) (j : Fin 3) :
        SpatialInteraction.totalMomentum n K j ^ 2 * ‖fourierSectorMap b n u K‖ ^ 2 ≤
        ‖SpatialInteraction.totalMomentum n K‖ ^ 2 * ‖fourierSectorMap b n u K‖ ^ 2 := by
      rw [momentum_density_sum]
      exact Finset.single_le_sum (fun i _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ j)
    have hic (j : Fin 3) (n : ℕ) : Integrable
        (fun K => SpatialInteraction.totalMomentum n K j ^ 2 * ‖fourierSectorMap b n u K‖ ^ 2) (sectorMeasure n) := by
      apply (hi n).mono'
      · exact (((EuclideanSpace.proj j).continuous.measurable.comp
          (SpatialInteraction.totalMomentum_measurable n)).pow_const 2).aestronglyMeasurable.mul
          ((Lp.aestronglyMeasurable (fourierSectorMap b n u)).norm.pow 2)
      · exact Eventually.of_forall (fun K => by
          simpa only [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (sq_nonneg (SpatialInteraction.totalMomentum n K j))
            (sq_nonneg (‖fourierSectorMap b n u K‖)))] using hpoint n K j)
    apply (Submodule.mem_iInf (fun j => (phononMomentum b j).domain)).mpr
    intro j
    apply (phononMomentum_domain_integral_iff b j u).mpr
    refine ⟨hic j,?_⟩
    apply Summable.of_nonneg_of_le
      (fun n => integral_nonneg (fun K => mul_nonneg (sq_nonneg _) (sq_nonneg _)))
      (fun n => integral_mono (hic j n) (hi n) (fun K => hpoint n K j)) hs

/-- The norm of the three simultaneous momentum actions is exactly the
total Fourier momentum integral, on its actual common domain. -/
theorem jointPhononMomentum_norm_integral (b : HilbertBasis J ℂ OneBoson)
    (u : (jointPhononMomentum b).domain) :
    ‖jointPhononMomentum b u‖ ^ 2 = ∑' n,
      ∫ K, ‖SpatialInteraction.totalMomentum n K‖ ^ 2 * ‖fourierSectorMap b n u.val K‖ ^ 2 ∂sectorMeasure n := by
  let uj (j : Fin 3) : (phononMomentum b j).domain :=
    ⟨u.val,(Submodule.mem_iInf (fun j => (phononMomentum b j).domain)).mp u.property j⟩
  have hj (j : Fin 3) := (phononMomentum_domain_integral_iff b j u.val).mp (uj j).property
  have he (n : ℕ) : (∫ K, ‖SpatialInteraction.totalMomentum n K‖ ^ 2 *
      ‖fourierSectorMap b n u.val K‖ ^ 2 ∂sectorMeasure n) =
      ∑ j : Fin 3, ∫ K, SpatialInteraction.totalMomentum n K j ^ 2 *
        ‖fourierSectorMap b n u.val K‖ ^ 2 ∂sectorMeasure n := by
    simp_rw [momentum_density_sum]
    exact integral_finsetSum _ (fun j _ => (hj j).1 n)
  calc
    _ = ∑ j : Fin 3, ‖phononMomentum b j (uj j)‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      rfl
    _ = ∑ j : Fin 3, ∑' n, ∫ K, SpatialInteraction.totalMomentum n K j ^ 2 *
        ‖fourierSectorMap b n u.val K‖ ^ 2 ∂sectorMeasure n := by
      apply Finset.sum_congr rfl
      intro j _
      exact phononMomentum_norm_integral b j (uj j)
    _ = ∑' n, ∑ j : Fin 3, ∫ K, SpatialInteraction.totalMomentum n K j ^ 2 *
        ‖fourierSectorMap b n u.val K‖ ^ 2 ∂sectorMeasure n :=
      (Summable.tsum_finsetSum (fun j _ => (hj j).2)).symm
    _ = _ := tsum_congr (fun n => (he n).symm)

end Spatial.Bosons

end
end

section

/-! The common original momentum/number domain and the finite-sector step
in the common smooth form core. No individual-coordinate
regularity is attributed to the total-momentum graph. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace ENNReal Classical
namespace Spatial.Bosons
variable {J : Type*}

def momentumNumberComponent (b : HilbertBasis J ℂ OneBoson) :
    Fin 3 ⊕ Unit → (BosonicFockSpace →ₗ.[ℂ] BosonicFockSpace)
  | .inl j => phononMomentum b j
  | .inr _ => phononNumberPower (1/2)

theorem momentumNumberComponent_closed (b : HilbertBasis J ℂ OneBoson)
    (i : Fin 3 ⊕ Unit) : (momentumNumberComponent b i).IsClosed := by
  cases i with
  | inl j => exact phononMomentum_closed b j
  | inr k => exact scalarDiagonal_closed Sector (numberPowerCoefficient (1/2))

def jointMomentumNumber (b : HilbertBasis J ℂ OneBoson) :
    BosonicFockSpace →ₗ.[ℂ] PiLp 2 (fun _ : Fin 3 ⊕ Unit => BosonicFockSpace) :=
  Spatial.Operators.jointOperator (momentumNumberComponent b)

/-- Stable projection interface for the existing joint operator. -/
theorem jointMomentumNumber_apply (b : HilbertBasis J ℂ OneBoson)
    (u : (jointMomentumNumber b).domain) (i : Fin 3 ⊕ Unit) :
    jointMomentumNumber b u i = momentumNumberComponent b i
      (Submodule.inclusion (iInf_le (fun k => (momentumNumberComponent b k).domain) i) u) :=
  Spatial.Operators.jointOperator_apply _ _ _

theorem jointMomentumNumber_closed (b : HilbertBasis J ℂ OneBoson) :
    (jointMomentumNumber b).IsClosed :=
  Spatial.Operators.jointOperator_closed _ (momentumNumberComponent_closed b)

abbrev MomentumNumberGraph (b : HilbertBasis J ℂ OneBoson) :=
  Spatial.Operators.GraphDomain (jointMomentumNumber b) (jointMomentumNumber_closed b)

theorem momentumNumberGraph_complete (b : HilbertBasis J ℂ OneBoson) :
    CompleteSpace (MomentumNumberGraph b) := inferInstance

theorem jointMomentumNumber_domain (b : HilbertBasis J ℂ OneBoson) (u : BosonicFockSpace) :
    u ∈ (jointMomentumNumber b).domain ↔
      u ∈ (jointPhononMomentum b).domain ∧ u ∈ (phononNumberPower (1/2)).domain := by
  change u ∈ (⨅ i : Fin 3 ⊕ Unit, (momentumNumberComponent b i).domain) ↔ _
  rw [Submodule.mem_iInf]
  constructor
  · intro h
    exact ⟨(Submodule.mem_iInf _).mpr (fun j => h (.inl j)),h (.inr ())⟩
  · rintro ⟨hP,hN⟩ i
    cases i with
    | inl j => exact (Submodule.mem_iInf _).mp hP j
    | inr k => exact hN

/-- Finite-sector projections commute with the actual Fourier transform. -/
theorem fockPhysicalFourier_cutoff (b : HilbertBasis J ℂ OneBoson) (m : ℕ)
    (u : BosonicFockSpace) :
    fockPhysicalFourier b (cutoff Sector m u) = cutoff Sector m (fockPhysicalFourier b u) := by
  apply lp.ext
  funext n
  simp only [fockPhysicalFourier,secondQuantization_sector,cutoff_apply]
  split_ifs <;> simp only [map_zero]

/-- The cutoff preserves the original momentum graph and its exact action. -/
theorem phononMomentum_cutoff_graph (b : HilbertBasis J ℂ OneBoson) (j : Fin 3)
    (m : ℕ) (u : (phononMomentum b j).domain) :
    (cutoff Sector m u.val,cutoff Sector m (phononMomentum b j u)) ∈ (phononMomentum b j).graph := by
  apply (phononMomentum_graph_ae_iff b j _ _).mpr
  intro n
  rw [fockPhysicalFourier_cutoff,fockPhysicalFourier_cutoff,cutoff_apply,cutoff_apply]
  by_cases hn : n ≤ m
  · simp only [ite_eq_left hn]
    exact (phononMomentum_graph_ae_iff b j _ _).mp ((phononMomentum b j).mem_graph u) n
  · simp only [ite_eq_right hn,map_zero]
    have hz := Lp.coeFn_zero (E := ℂ) (p := 2) (μ := sectorMeasure n)
    filter_upwards [hz] with K hK
    simp only [Pi.zero_apply] at hK
    rw [hK,smul_zero]

/-- Strong convergence in both physical momentum graph coordinates. -/
theorem phononMomentum_cutoff_tendsto (b : HilbertBasis J ℂ OneBoson) (j : Fin 3)
    (u : (phononMomentum b j).domain) :
    Tendsto (fun m => (cutoff Sector m u.val,cutoff Sector m (phononMomentum b j u)))
      atTop (𝓝 (u.val,phononMomentum b j u)) :=
  (cutoff_tendsto Sector u.val).prodMk_nhds (cutoff_tendsto Sector (phononMomentum b j u))

/-- Finite-sector truncation stays in the exact common domain. -/
theorem jointMomentumNumber_cutoff_mem (b : HilbertBasis J ℂ OneBoson) (m : ℕ)
    (u : (jointMomentumNumber b).domain) : cutoff Sector m u.val ∈ (jointMomentumNumber b).domain := by
  apply (jointMomentumNumber_domain b _).mpr
  have hu := (jointMomentumNumber_domain b u.val).mp u.property
  constructor
  · apply (Submodule.mem_iInf _).mpr
    intro j
    exact (phononMomentum b j).mem_domain_of_mem_graph
      (phononMomentum_cutoff_graph b j m ⟨u.val,(Submodule.mem_iInf _).mp hu.1 j⟩)
  · exact scalarDiagonal_cutoff_mem Sector (numberPowerCoefficient (1/2)) m u.val

/-- The actual graph error of finite-sector truncation tends to zero in
every alpha norm, using only total momentum components. -/
theorem momentumNumber_cutoff_error_tendsto (b : HilbertBasis J ℂ OneBoson)
    (u : (phononNumberPower (1/2)).domain)
    (huP : ∀ j, u.val ∈ (phononMomentum b j).domain) (α : ℝ) :
    Tendsto (fun m => ‖cutoff Sector m u.val - u.val‖ ^ 2 +
      (∑ j : Fin 3, ‖cutoff Sector m (phononMomentum b j ⟨u.val,huP j⟩) -
        phononMomentum b j ⟨u.val,huP j⟩‖ ^ 2) +
      α⁻¹ ^ 2 * ‖cutoff Sector m (phononNumberPower (1/2) u) - phononNumberPower (1/2) u‖ ^ 2)
      atTop (𝓝 0) := by
  have ht (v : BosonicFockSpace) : Tendsto (fun m => ‖cutoff Sector m v - v‖ ^ 2)
      atTop (𝓝 (0 : ℝ)) := by
    have hc : Tendsto (fun _ : ℕ => v) atTop (𝓝 v) := tendsto_const_nhds
    simpa only [sub_self,norm_zero,zero_pow,OfNat.ofNat_ne_zero,ne_eq,not_false_eq_true] using
      ((cutoff_tendsto Sector v).sub hc).norm.pow 2
  have hsum := tendsto_finsetSum Finset.univ
    (fun j _ => ht (phononMomentum b j ⟨u.val,huP j⟩))
  have h := ((ht u.val).add hsum).add ((ht (phononNumberPower (1/2) u)).const_mul (α⁻¹ ^ 2))
  simpa only [Finset.sum_const_zero,zero_add,mul_zero] using h

/-- The number-half action carrying exactly the alpha inverse weight of
the manuscript graph, defined as an existing maximal scalar diagonal. -/
def alphaNumberHalf (α : ℝ) : BosonicFockSpace →ₗ.[ℂ] BosonicFockSpace :=
  scalarDiagonal Sector (fun n => α⁻¹ * numberPowerCoefficient (1/2) n)

theorem alphaNumberHalf_domain (α : ℝ) (hα : α ≠ 0) (u : BosonicFockSpace) :
    u ∈ (alphaNumberHalf α).domain ↔ u ∈ (phononNumberPower (1/2)).domain := by
  change Memℓp (fun n => ((α⁻¹ * numberPowerCoefficient (1/2) n : ℝ) : ℂ) • u n) 2 ↔
    Memℓp (fun n => (numberPowerCoefficient (1/2) n : ℂ) • u n) 2
  simp only [Complex.ofReal_mul,mul_smul]
  constructor
  · intro h
    have h' := h.const_smul (α : ℂ)
    change Memℓp (fun n => (α : ℂ) • (((α⁻¹ : ℝ) : ℂ) •
      ((numberPowerCoefficient (1/2) n : ℂ) • u n))) 2 at h'
    simpa only [smul_smul,← Complex.ofReal_mul,← mul_assoc,mul_inv_cancel₀ hα,
      one_mul] using h'
  · intro h
    exact h.const_smul ((α⁻¹ : ℝ) : ℂ)

theorem alphaNumberHalf_action (α : ℝ) (hα : α ≠ 0) (u : (alphaNumberHalf α).domain) :
    alphaNumberHalf α u = ((α⁻¹ : ℝ) : ℂ) • phononNumberPower (1/2)
      ⟨u.val,(alphaNumberHalf_domain α hα u.val).mp u.property⟩ := by
  apply lp.ext
  funext n
  change ((α⁻¹ * numberPowerCoefficient (1/2) n : ℝ) : ℂ) • u.val n =
    ((α⁻¹ : ℝ) : ℂ) • ((numberPowerCoefficient (1/2) n : ℂ) • u.val n)
  rw [Complex.ofReal_mul,mul_smul]

def alphaMomentumNumberComponent (b : HilbertBasis J ℂ OneBoson) (α : ℝ) :
    Fin 3 ⊕ Unit → (BosonicFockSpace →ₗ.[ℂ] BosonicFockSpace)
  | .inl j => phononMomentum b j
  | .inr _ => alphaNumberHalf α

theorem alphaMomentumNumberComponent_closed (b : HilbertBasis J ℂ OneBoson) (α : ℝ)
    (i : Fin 3 ⊕ Unit) : (alphaMomentumNumberComponent b α i).IsClosed := by
  cases i with
  | inl j => exact phononMomentum_closed b j
  | inr k => exact scalarDiagonal_closed Sector _

def alphaJointMomentumNumber (b : HilbertBasis J ℂ OneBoson) (α : ℝ) :
    BosonicFockSpace →ₗ.[ℂ] PiLp 2 (fun _ : Fin 3 ⊕ Unit => BosonicFockSpace) :=
  Spatial.Operators.jointOperator (alphaMomentumNumberComponent b α)

theorem alphaJointMomentumNumber_apply (b : HilbertBasis J ℂ OneBoson) (α : ℝ)
    (u : (alphaJointMomentumNumber b α).domain) (i : Fin 3 ⊕ Unit) :
    alphaJointMomentumNumber b α u i = alphaMomentumNumberComponent b α i
      (Submodule.inclusion (iInf_le (fun k => (alphaMomentumNumberComponent b α k).domain) i) u) :=
  Spatial.Operators.jointOperator_apply _ _ _

theorem alphaJointMomentumNumber_closed (b : HilbertBasis J ℂ OneBoson) (α : ℝ) :
    (alphaJointMomentumNumber b α).IsClosed :=
  Spatial.Operators.jointOperator_closed _ (alphaMomentumNumberComponent_closed b α)

abbrev AlphaMomentumNumberGraph (b : HilbertBasis J ℂ OneBoson) (α : ℝ) :=
  Spatial.Operators.GraphDomain (alphaJointMomentumNumber b α) (alphaJointMomentumNumber_closed b α)

theorem alphaMomentumNumberGraph_complete (b : HilbertBasis J ℂ OneBoson) (α : ℝ) :
    CompleteSpace (AlphaMomentumNumberGraph b α) := inferInstance

/-- At fixed positive alpha the complete graph has exactly the original
common physical domain, rather than a new completion of the Fock carrier. -/
theorem alphaJointMomentumNumber_domain (b : HilbertBasis J ℂ OneBoson) (α : ℝ)
    (hα : α ≠ 0) (u : BosonicFockSpace) :
    u ∈ (alphaJointMomentumNumber b α).domain ↔ u ∈ (jointMomentumNumber b).domain := by
  change u ∈ (⨅ i : Fin 3 ⊕ Unit, (alphaMomentumNumberComponent b α i).domain) ↔ _
  rw [Submodule.mem_iInf,jointMomentumNumber_domain]
  constructor
  · intro h
    exact ⟨(Submodule.mem_iInf _).mpr (fun j => h (.inl j)),
      (alphaNumberHalf_domain α hα u).mp (h (.inr ()))⟩
  · rintro ⟨hP,hN⟩ i
    cases i with
    | inl j => exact (Submodule.mem_iInf _).mp hP j
    | inr k => exact (alphaNumberHalf_domain α hα u).mpr hN

def alphaMomentumNumberInput (b : HilbertBasis J ℂ OneBoson) (α : ℝ) (hα : α ≠ 0)
    (u : (jointMomentumNumber b).domain) : (alphaJointMomentumNumber b α).domain :=
  ⟨u.val,(alphaJointMomentumNumber_domain b α hα u.val).mpr u.property⟩

/-- The complete alpha graph has exactly the manuscript's physical norm. -/
theorem alphaMomentumNumberGraph_norm_sq (b : HilbertBasis J ℂ OneBoson) (α : ℝ)
    (hα : α ≠ 0) (u : (jointMomentumNumber b).domain) :
    ‖Spatial.Operators.graphLift (alphaJointMomentumNumber b α)
      (alphaJointMomentumNumber_closed b α) (alphaMomentumNumberInput b α hα u)‖ ^ 2 =
    ‖u.val‖ ^ 2 + (∑ j : Fin 3, ‖jointMomentumNumber b u (.inl j)‖ ^ 2) +
      α⁻¹ ^ 2 * ‖jointMomentumNumber b u (.inr ())‖ ^ 2 := by
  rw [Spatial.Operators.graphDomain_norm_sq,
    Spatial.Operators.graphInclusion_lift,Spatial.Operators.graphAction_lift,
    PiLp.norm_sq_eq_of_L2,Fintype.sum_sum_type]
  have hN : ∑ i : Unit, ‖alphaJointMomentumNumber b α
      (alphaMomentumNumberInput b α hα u) (.inr i)‖ ^ 2 =
      α⁻¹ ^ 2 * ‖jointMomentumNumber b u (.inr ())‖ ^ 2 := by
    rw [Fintype.sum_unique]
    change ‖alphaNumberHalf α ⟨u.val,_⟩‖ ^ 2 = _
    rw [alphaNumberHalf_action α hα,norm_smul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    rfl
  rw [hN]
  change ‖u.val‖ ^ 2 + ((∑ j : Fin 3, ‖jointMomentumNumber b u (.inl j)‖ ^ 2) + _) = _
  ring

def momentumNumberCutoffInput (b : HilbertBasis J ℂ OneBoson) (m : ℕ)
    (u : (jointMomentumNumber b).domain) : (jointMomentumNumber b).domain :=
  ⟨cutoff Sector m u.val,jointMomentumNumber_cutoff_mem b m u⟩

theorem jointMomentumNumber_cutoff_action (b : HilbertBasis J ℂ OneBoson) (m : ℕ)
    (u : (jointMomentumNumber b).domain) (i : Fin 3 ⊕ Unit) :
    jointMomentumNumber b (momentumNumberCutoffInput b m u) i =
      cutoff Sector m (jointMomentumNumber b u i) := by
  rw [jointMomentumNumber_apply,jointMomentumNumber_apply]
  cases i with
  | inl j =>
    let uj : (phononMomentum b j).domain :=
      ⟨u.val,(Submodule.mem_iInf _).mp ((jointMomentumNumber_domain b u.val).mp u.property).1 j⟩
    obtain ⟨v,hv,ha⟩ := (phononMomentum b j).mem_graph_iff.mp (phononMomentum_cutoff_graph b j m uj)
    change (v : BosonicFockSpace) = cutoff Sector m u.val at hv
    have he : v = Submodule.inclusion
        (iInf_le (fun k => (momentumNumberComponent b k).domain) (.inl j))
        (momentumNumberCutoffInput b m u) := Subtype.ext hv
    rw [he] at ha
    exact ha
  | inr k =>
    let un : (phononNumberPower (1/2)).domain :=
      ⟨u.val,((jointMomentumNumber_domain b u.val).mp u.property).2⟩
    exact scalarDiagonal_cutoff_apply Sector (numberPowerCoefficient (1/2)) m un

end Spatial.Bosons

end
end
