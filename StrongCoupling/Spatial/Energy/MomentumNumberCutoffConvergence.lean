import StrongCoupling.Analysis.Sobolev.Mollifier
import StrongCoupling.Analysis.Sobolev.Scale
import StrongCoupling.Spatial.Energy.ConfigurationConvolution
import StrongCoupling.Spatial.Energy.ConfigurationCutoffs
import StrongCoupling.Spatial.Fourier.MomentumNumberCore

/-!
# Momentum Number Cutoff Convergence
-/

section

/-! Product of the original fixed unit-mass mollifier on each configuration
coordinate. In the scalar vacuum, the empty product has mass one. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ENNReal ContDiff Classical
namespace Spatial.Bosons

def configurationMollifier (n : ℕ) (ε : ℝ) (Y : Coordinates n) : ℝ :=
  ∏ i : Fin n, StrongCoupling.Analysis.Sobolev.spatialMollifier ε (Y i)

theorem configurationMollifier_nonneg (n : ℕ) (ε : ℝ) (hε : 0 < ε) (Y : Coordinates n) :
    0 ≤ configurationMollifier n ε Y :=
  Finset.prod_nonneg (fun i _ => StrongCoupling.Analysis.Sobolev.spatialMollifier_nonneg hε (Y i))

theorem configurationMollifier_contDiff (n : ℕ) (ε : ℝ) :
    ContDiff ℝ ∞ (configurationMollifier n ε) := by
  apply contDiff_prod
  intro i _
  exact (StrongCoupling.Analysis.Sobolev.spatialMollifier_contDiff ε).comp
    (contDiff_apply ℝ (fun _ : Fin n => Spatial.EuclideanSpace3) i)

theorem configurationMollifier_permutation (n : ℕ) (ε : ℝ)
    (τ : Equiv.Perm (Fin n)) (Y : Coordinates n) :
    configurationMollifier n ε (fun i => Y (τ i)) = configurationMollifier n ε Y :=
  Equiv.prod_comp τ (fun i => StrongCoupling.Analysis.Sobolev.spatialMollifier ε (Y i))

theorem configurationMollifier_support (n : ℕ) (ε : ℝ) (hε : 0 < ε) :
    tsupport (configurationMollifier n ε) ⊆ Metric.closedBall (0 : Coordinates n) ε := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro Y hY
  change (∏ i : Fin n, StrongCoupling.Analysis.Sobolev.spatialMollifier ε (Y i)) ≠ 0 at hY
  rw [Metric.mem_closedBall,dist_zero_right]
  apply (pi_norm_le_iff_of_nonneg hε.le).mpr
  intro i
  have hi := StrongCoupling.Analysis.Sobolev.spatialMollifier_support hε
    (subset_tsupport _ ((Finset.prod_ne_zero_iff.mp hY) i (Finset.mem_univ i)))
  simpa only [Metric.mem_closedBall,dist_zero_right] using hi

theorem configurationMollifier_hasCompactSupport (n : ℕ) (ε : ℝ) (hε : 0 < ε) :
    HasCompactSupport (configurationMollifier n ε) :=
  (isCompact_closedBall (0 : Coordinates n) ε).of_isClosed_subset
    (isClosed_tsupport _) (configurationMollifier_support n ε hε)

theorem configurationMollifier_integral (n : ℕ) (ε : ℝ) (hε : 0 < ε) :
    (∫ Y, configurationMollifier n ε Y ∂sectorMeasure n) = 1 := by
  change (∫ Y : Coordinates n, ∏ i : Fin n, StrongCoupling.Analysis.Sobolev.spatialMollifier ε (Y i)
    ∂sectorMeasure n) = 1
  calc
    _ = ∏ _ : Fin n, ∫ x : Spatial.EuclideanSpace3, StrongCoupling.Analysis.Sobolev.spatialMollifier ε x :=
      integral_fintype_prod_eq_prod (μ := fun _ : Fin n => (volume : Measure Spatial.EuclideanSpace3))
        (fun _ : Fin n => StrongCoupling.Analysis.Sobolev.spatialMollifier ε)
    _ = 1 := by simp only [StrongCoupling.Analysis.Sobolev.spatialMollifier_integral hε,Finset.prod_const_one]

theorem configurationMollifier_complex_integrable (n : ℕ) (ε : ℝ) (hε : 0 < ε) :
    Integrable (fun Y => (configurationMollifier n ε Y : ℂ)) (sectorMeasure n) := by
  let : IsLocallyFiniteMeasure (sectorMeasure n) := by
    change IsLocallyFiniteMeasure (volume : Measure (Coordinates n))
    infer_instance
  apply (Complex.continuous_ofReal.comp (configurationMollifier_contDiff n ε).continuous).integrable_of_hasCompactSupport
  exact (configurationMollifier_hasCompactSupport n ε hε).comp_left rfl

def configurationMollifierLp (n : ℕ) (ε : ℝ) (hε : 0 < ε) : Lp ℂ 1 (sectorMeasure n) :=
  ((memLp_one_iff_integrable).mpr (configurationMollifier_complex_integrable n ε hε)).toLp
    (fun Y => (configurationMollifier n ε Y : ℂ))

theorem configurationMollifierLp_ae (n : ℕ) (ε : ℝ) (hε : 0 < ε) :
    configurationMollifierLp n ε hε =ᵐ[sectorMeasure n] fun Y => (configurationMollifier n ε Y : ℂ) :=
  MemLp.coeFn_toLp _

theorem configurationMollifierLp_norm (n : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ‖configurationMollifierLp n ε hε‖ = 1 := by
  rw [L1.norm_eq_integral_norm]
  calc
    _ = ∫ Y, configurationMollifier n ε Y ∂sectorMeasure n := by
      apply integral_congr_ae
      filter_upwards [configurationMollifierLp_ae n ε hε] with Y hY
      rw [hY,Complex.norm_real,Real.norm_of_nonneg (configurationMollifier_nonneg n ε hε Y)]
    _ = 1 := configurationMollifier_integral n ε hε

theorem configurationMollifierLp_integral (n : ℕ) (ε : ℝ) (hε : 0 < ε) :
    (∫ Y, configurationMollifierLp n ε hε Y ∂sectorMeasure n) = 1 := by
  rw [integral_congr_ae (configurationMollifierLp_ae n ε hε),integral_complex_ofReal,
    configurationMollifier_integral n ε hε,Complex.ofReal_one]

theorem configurationMollifierLp_permutation (n : ℕ) (ε : ℝ) (hε : 0 < ε)
    (τ : Equiv.Perm (Fin n)) :
    (fun Y => configurationMollifierLp n ε hε (coordinatePermutation n τ Y)) =ᵐ[sectorMeasure n]
      configurationMollifierLp n ε hε := by
  have ht := (coordinatePermutation_preserving n τ).quasiMeasurePreserving.ae
    (configurationMollifierLp_ae n ε hε)
  filter_upwards [configurationMollifierLp_ae n ε hε,ht] with Y hY hτ
  rw [hτ,hY,coordinatePermutation_eq,configurationMollifier_permutation]

end Spatial.Bosons

end
end

section

/-! Compact configuration mollification as a bounded operator on the original
ambient and symmetric sectors, with strong identity approximation. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ENNReal Classical
namespace Spatial.Bosons

def configurationMollification (n : ℕ) (ε : ℝ) (hε : 0 < ε) : AmbientSector n →L[ℂ] AmbientSector n :=
  configurationConvolution n (configurationMollifierLp n ε hε)

theorem configurationMollification_norm (n : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ‖configurationMollification n ε hε‖ ≤ 1 :=
  (configurationConvolution_norm n _).trans_eq (configurationMollifierLp_norm n ε hε)

theorem configurationMollification_sub_eq_integral (n : ℕ) (ε : ℝ) (hε : 0 < ε)
    (u : AmbientSector n) :
    configurationMollification n ε hε u-u =
      ∫ a, configurationMollifierLp n ε hε a • (configurationProductTranslation n a u-u) ∂sectorMeasure n := by
  have hi := configurationConvolution_integrable n (configurationMollifierLp n ε hε) u
  have hc := (L1.integrable_coeFn (configurationMollifierLp n ε hε)).smul_const u
  have hmass : (∫ a, configurationMollifierLp n ε hε a • u ∂sectorMeasure n) = u := by
    rw [integral_smul_const,configurationMollifierLp_integral,one_smul]
  calc
    _ = (∫ a, configurationMollifierLp n ε hε a • configurationProductTranslation n a u ∂sectorMeasure n) -
        (∫ a, configurationMollifierLp n ε hε a • u ∂sectorMeasure n) := by rw [hmass]; rfl
    _ = ∫ a, (configurationMollifierLp n ε hε a • configurationProductTranslation n a u -
        configurationMollifierLp n ε hε a • u) ∂sectorMeasure n := (integral_sub hi hc).symm
    _ = _ := by simp only [smul_sub]

theorem configurationMollification_sub_norm_le (n : ℕ) (ε : ℝ) (hε : 0 < ε)
    (u : AmbientSector n) (δ : ℝ)
    (hb : ∀ a : Coordinates n, ‖a‖ ≤ ε → ‖configurationProductTranslation n a u-u‖ ≤ δ) :
    ‖configurationMollification n ε hε u-u‖ ≤ δ := by
  have hi : Integrable (configurationMollifier n ε) (sectorMeasure n) := by
    have h := (configurationMollifier_complex_integrable n ε hε).re
    change Integrable (fun Y => (Complex.ofReal (configurationMollifier n ε Y)).re) (sectorMeasure n) at h
    simpa only [Complex.ofReal_re] using h
  rw [configurationMollification_sub_eq_integral]
  calc
    _ ≤ ∫ a, configurationMollifier n ε a * δ ∂sectorMeasure n := by
      apply norm_integral_le_of_norm_le (hi.mul_const δ)
      filter_upwards [configurationMollifierLp_ae n ε hε] with a ha
      rw [norm_smul,ha,Complex.norm_real,Real.norm_of_nonneg (configurationMollifier_nonneg n ε hε a)]
      by_cases hz : configurationMollifier n ε a = 0
      · simp only [hz,zero_mul,le_refl]
      · have hs := configurationMollifier_support n ε hε (subset_tsupport _ hz)
        have hn : ‖a‖ ≤ ε := by simpa only [Metric.mem_closedBall,dist_zero_right] using hs
        exact mul_le_mul_of_nonneg_left (hb a hn) (configurationMollifier_nonneg n ε hε a)
    _ = δ := by rw [integral_mul_const,configurationMollifier_integral n ε hε,one_mul]

theorem configurationMollification_approximates (n : ℕ) (u : AmbientSector n) :
    ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧ ∀ ε : ℝ, ∀ hε : 0 < ε,
      ε ≤ η → ‖configurationMollification n ε hε u-u‖ ≤ δ := by
  intro δ hδ
  have hc : ContinuousAt (fun a : Coordinates n => configurationProductTranslation n a u) 0 :=
    (configurationProductTranslation_continuous n u).continuousAt
  obtain ⟨η,hη,hb⟩ := Metric.continuousAt_iff.mp hc δ hδ
  refine ⟨η/2,half_pos hη,?_⟩
  intro ε hε hεη
  apply configurationMollification_sub_norm_le
  intro a ha
  have hsmall : dist a (0 : Coordinates n) < η := by
    rw [dist_zero_right]
    exact (ha.trans hεη).trans_lt (half_lt_self hη)
  have h := hb hsmall
  simpa only [configurationProductTranslation_zero,dist_eq_norm] using h.le

theorem configurationMollification_tendsto (n : ℕ) (u : AmbientSector n) :
    Tendsto (fun l : ℕ => configurationMollification n ((l : ℝ)+1)⁻¹ (by positivity) u)
      atTop (𝓝 u) := by
  have hscale : Tendsto (fun l : ℕ => ((l : ℝ)+1)⁻¹) atTop (𝓝 (0 : ℝ)) := by
    simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  obtain ⟨η,hη,hb⟩ := configurationMollification_approximates n u (δ/2) (half_pos hδ)
  filter_upwards [hscale.eventually (gt_mem_nhds hη)] with l hl
  have h := (hb ((l : ℝ)+1)⁻¹ (by positivity) hl.le).trans_lt (half_lt_self hδ)
  simpa only [Real.dist_eq,sub_zero,abs_norm] using h

def sectorConfigurationMollification (n : ℕ) (ε : ℝ) (hε : 0 < ε) : Sector n →L[ℂ] Sector n :=
  sectorConfigurationConvolution n (configurationMollifierLp n ε hε)
    (configurationMollifierLp_permutation n ε hε)

theorem sectorConfigurationMollification_norm (n : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ‖sectorConfigurationMollification n ε hε‖ ≤ 1 :=
  (sectorConfigurationConvolution_norm n _ _).trans_eq (configurationMollifierLp_norm n ε hε)

theorem sectorConfigurationMollification_tendsto (n : ℕ) (u : Sector n) :
    Tendsto (fun l : ℕ => sectorConfigurationMollification n ((l : ℝ)+1)⁻¹ (by positivity) u)
      atTop (𝓝 u) := by
  apply (ordinarySectorKernel n).isometry.tendsto_nhds_iff.mpr
  apply tendsto_subtype_rng.mpr
  change Tendsto (fun l : ℕ =>
    (ordinarySectorKernel n (sectorConfigurationConvolution n
      (configurationMollifierLp n ((l : ℝ)+1)⁻¹ (by positivity))
      (configurationMollifierLp_permutation n ((l : ℝ)+1)⁻¹ (by positivity)) u) : AmbientSector n))
    atTop (𝓝 (ordinarySectorKernel n u : AmbientSector n))
  simp_rw [sectorConfigurationConvolution_kernel]
  exact configurationMollification_tendsto n _

theorem sectorConfigurationMollification_translation (n : ℕ) (ε : ℝ) (hε : 0 < ε)
    (a : Spatial.EuclideanSpace3) (u : Sector n) :
    sectorConfigurationMollification n ε hε (sectorTranslation n a u) =
      sectorTranslation n a (sectorConfigurationMollification n ε hε u) := by
  apply (ordinarySectorKernel n).injective
  apply Subtype.ext
  change (ordinarySectorKernel n (sectorConfigurationConvolution n _ _ (sectorTranslation n a u)) : AmbientSector n) = _
  rw [sectorConfigurationConvolution_kernel,sectorTranslation_kernel,sectorTranslation_kernel]
  change configurationConvolution n (configurationMollifierLp n ε hε)
      (configurationTranslation n a (ordinarySectorKernel n u : AmbientSector n)) =
    configurationTranslation n a (ordinarySectorKernel n (sectorConfigurationConvolution n _ _ u) : AmbientSector n)
  rw [sectorConfigurationConvolution_kernel]
  exact (configurationProductTranslation_diagonal n a _ ▸
    configurationConvolution_translation n (configurationMollifierLp n ε hε)
      (fun _ => a) (ordinarySectorKernel n u : AmbientSector n))

/-- The actual configuration mollifier on the original dependent Fock sum. -/
def fockConfigurationMollification (l : ℕ) : BosonicFockSpace →L[ℂ] BosonicFockSpace :=
  Spatial.HilbertSpace.diagonalMap
    (fun n => sectorConfigurationMollification n ((l : ℝ)+1)⁻¹ (by positivity)) zero_le_one
    (fun n => sectorConfigurationMollification_norm n _ _)

@[simp] theorem fockConfigurationMollification_sector (l : ℕ) (u : BosonicFockSpace) (n : ℕ) :
    fockConfigurationMollification l u n =
      sectorConfigurationMollification n ((l : ℝ)+1)⁻¹ (by positivity) (u n) := rfl

theorem fockConfigurationMollification_norm (l : ℕ) : ‖fockConfigurationMollification l‖ ≤ 1 :=
  Spatial.HilbertSpace.diagonalMap_opNorm _ _ _

theorem fockConfigurationMollification_tendsto (u : BosonicFockSpace) :
    Tendsto (fun l => fockConfigurationMollification l u) atTop (𝓝 u) :=
  Spatial.HilbertSpace.diagonalMap_tendsto
    (fun l n => sectorConfigurationMollification n ((l : ℝ)+1)⁻¹ (by positivity))
    (fun l n => sectorConfigurationMollification_norm n _ _)
    sectorConfigurationMollification_tendsto u

theorem fockConfigurationMollification_translation {J : Type*} (b : HilbertBasis J ℂ OneBoson)
    (l : ℕ) (a : Spatial.EuclideanSpace3) (u : BosonicFockSpace) :
    fockConfigurationMollification l (fockTranslation b a u) =
      fockTranslation b a (fockConfigurationMollification l u) := by
  apply lp.ext
  funext n
  simp only [fockConfigurationMollification_sector,fockTranslation_sector]
  exact sectorConfigurationMollification_translation n _ _ a (u n)

end Spatial.Bosons

end
end

section

/-! Finite-sector truncation directly on the existing complete graph.
Constructing the graph pair avoids comparisons of nested domain adapters. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace ENNReal Classical
namespace Spatial.Bosons
variable {J : Type*}

/-- All four truncated physical coordinates belong to the same actual graph. -/
theorem alphaJointMomentumNumber_cutoff_graph (b : HilbertBasis J ℂ OneBoson) (α : ℝ)
    (m : ℕ) (u : AlphaMomentumNumberGraph b α) :
    (cutoff Sector m (Spatial.Operators.graphInclusion (alphaJointMomentumNumber b α)
        (alphaJointMomentumNumber_closed b α) u),
      WithLp.toLp 2 (fun i : Fin 3 ⊕ Unit => cutoff Sector m
        (Spatial.Operators.graphAction (alphaJointMomentumNumber b α)
          (alphaJointMomentumNumber_closed b α) u i))) ∈ (alphaJointMomentumNumber b α).graph := by
  let x := Spatial.Operators.graphInclusion (alphaJointMomentumNumber b α)
    (alphaJointMomentumNumber_closed b α) u
  let v := Spatial.Operators.graphAction (alphaJointMomentumNumber b α)
    (alphaJointMomentumNumber_closed b α) u
  have hg : (x,v) ∈ (alphaJointMomentumNumber b α).graph := u.property
  have hi := (Spatial.Operators.mem_jointOperator_graph_iff (alphaMomentumNumberComponent b α)).mp hg
  apply (Spatial.Operators.mem_jointOperator_graph_iff (alphaMomentumNumberComponent b α)).mpr
  intro i
  cases i with
  | inl j =>
    have hj : (x,v (.inl j)) ∈ (phononMomentum b j).graph := hi (.inl j)
    obtain ⟨uj,hx,hv⟩ := (phononMomentum b j).mem_graph_iff.mp hj
    change (uj : BosonicFockSpace) = x at hx
    have hc := phononMomentum_cutoff_graph b j m uj
    rw [hx,hv] at hc
    exact hc
  | inr k =>
    have hk : (x,v (.inr k)) ∈
        (scalarDiagonal Sector (fun n => α⁻¹ * numberPowerCoefficient (1/2) n)).graph := hi (.inr k)
    have hn := (scalarDiagonal_graph_iff Sector _ _).mp hk
    apply (scalarDiagonal_graph_iff Sector _ _).mpr
    intro n
    change cutoff Sector m (v (.inr k)) n =
      ((α⁻¹ * numberPowerCoefficient (1/2) n : ℝ) : ℂ) • cutoff Sector m x n
    rw [cutoff_apply,cutoff_apply]
    by_cases hnm : n ≤ m
    · rw [ite_eq_left hnm,ite_eq_left hnm]
      exact hn n
    · rw [ite_eq_right hnm,ite_eq_right hnm,smul_zero]

def alphaMomentumNumberGraphCutoff (b : HilbertBasis J ℂ OneBoson) (α : ℝ)
    (m : ℕ) (u : AlphaMomentumNumberGraph b α) : AlphaMomentumNumberGraph b α :=
  ⟨WithLp.toLp 2
    (cutoff Sector m (Spatial.Operators.graphInclusion (alphaJointMomentumNumber b α)
        (alphaJointMomentumNumber_closed b α) u),
      WithLp.toLp 2 (fun i : Fin 3 ⊕ Unit => cutoff Sector m
        (Spatial.Operators.graphAction (alphaJointMomentumNumber b α)
          (alphaJointMomentumNumber_closed b α) u i))),
    alphaJointMomentumNumber_cutoff_graph b α m u⟩

@[simp] theorem alphaMomentumNumberGraphCutoff_inclusion (b : HilbertBasis J ℂ OneBoson)
    (α : ℝ) (m : ℕ) (u : AlphaMomentumNumberGraph b α) :
    Spatial.Operators.graphInclusion (alphaJointMomentumNumber b α) (alphaJointMomentumNumber_closed b α)
      (alphaMomentumNumberGraphCutoff b α m u) =
      cutoff Sector m (Spatial.Operators.graphInclusion (alphaJointMomentumNumber b α)
        (alphaJointMomentumNumber_closed b α) u) := rfl

@[simp] theorem alphaMomentumNumberGraphCutoff_action (b : HilbertBasis J ℂ OneBoson)
    (α : ℝ) (m : ℕ) (u : AlphaMomentumNumberGraph b α) (i : Fin 3 ⊕ Unit) :
    Spatial.Operators.graphAction (alphaJointMomentumNumber b α) (alphaJointMomentumNumber_closed b α)
      (alphaMomentumNumberGraphCutoff b α m u) i =
      cutoff Sector m (Spatial.Operators.graphAction (alphaJointMomentumNumber b α)
        (alphaJointMomentumNumber_closed b α) u i) := rfl

/-- Strong convergence on the entire existing complete alpha graph. -/
theorem alphaMomentumNumber_cutoff_tendsto (b : HilbertBasis J ℂ OneBoson) (α : ℝ)
    (u : AlphaMomentumNumberGraph b α) :
    Tendsto (fun m => alphaMomentumNumberGraphCutoff b α m u) atTop (𝓝 u) := by
  let x := Spatial.Operators.graphInclusion (alphaJointMomentumNumber b α)
    (alphaJointMomentumNumber_closed b α) u
  let v := Spatial.Operators.graphAction (alphaJointMomentumNumber b α)
    (alphaJointMomentumNumber_closed b α) u
  have ha : Tendsto (fun m => WithLp.toLp 2 (fun i : Fin 3 ⊕ Unit => cutoff Sector m (v i)))
      atTop (𝓝 v) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 3 ⊕ Unit => BosonicFockSpace)).continuousAt.tendsto.comp
      (tendsto_pi_nhds.mpr (fun i => cutoff_tendsto Sector (v i)))
  apply tendsto_subtype_rng.mpr
  exact (WithLp.prodContinuousLinearEquiv 2 ℂ BosonicFockSpace
    (PiLp 2 (fun _ : Fin 3 ⊕ Unit => BosonicFockSpace))).symm.continuous.continuousAt.tendsto.comp
    ((cutoff_tendsto Sector x).prodMk_nhds ha)

end Spatial.Bosons

end
end
