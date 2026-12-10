import StrongCoupling.Analysis.Sobolev.FiniteMeasure
import StrongCoupling.Spatial.Energy.MomentumNumberCutoffConvergence

/-!
# Smooth Sector Approximation
-/

section

/-! Compact mollification on the actual complete momentum/number graph.
Only the simultaneous momentum derivatives are required of the input. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace ENNReal Classical
namespace Spatial.Bosons
variable {J : Type*}

/-- The genuine bounded mollifier commutes with all actual weighted graph
actions; the momentum case uses the verified ambient-Fock generator theorem. -/
theorem alphaJointMomentumNumber_mollified_graph (b : HilbertBasis J ℂ OneBoson) (α : ℝ)
    (l : ℕ) (u : AlphaMomentumNumberGraph b α) :
    (fockConfigurationMollification l
      (Spatial.Operators.graphInclusion (alphaJointMomentumNumber b α) (alphaJointMomentumNumber_closed b α) u),
      WithLp.toLp 2 (fun i : Fin 3 ⊕ Unit => fockConfigurationMollification l
        (Spatial.Operators.graphAction (alphaJointMomentumNumber b α) (alphaJointMomentumNumber_closed b α) u i))) ∈
      (alphaJointMomentumNumber b α).graph := by
  let x := Spatial.Operators.graphInclusion (alphaJointMomentumNumber b α) (alphaJointMomentumNumber_closed b α) u
  let v := Spatial.Operators.graphAction (alphaJointMomentumNumber b α) (alphaJointMomentumNumber_closed b α) u
  have hg : (x,v) ∈ (alphaJointMomentumNumber b α).graph := u.property
  have hi := (Spatial.Operators.mem_jointOperator_graph_iff (alphaMomentumNumberComponent b α)).mp hg
  apply (Spatial.Operators.mem_jointOperator_graph_iff (alphaMomentumNumberComponent b α)).mpr
  intro i
  cases i with
  | inl j =>
    have hj : (x,v (.inl j)) ∈ (phononMomentum b j).graph := hi (.inl j)
    obtain ⟨uj,hx,hv⟩ := (phononMomentum b j).mem_graph_iff.mp hj
    change (uj : BosonicFockSpace) = x at hx
    obtain ⟨hu,ha⟩ := phononMomentum_commuting_map b j (fockConfigurationMollification l)
      (fockConfigurationMollification_translation b l) uj
    have h : (fockConfigurationMollification l uj.val,
        fockConfigurationMollification l (phononMomentum b j uj)) ∈ (phononMomentum b j).graph :=
      (phononMomentum b j).mem_graph_iff.mpr ⟨⟨_,hu⟩,rfl,ha⟩
    rw [hx,hv] at h
    exact h
  | inr k =>
    have hk : (x,v (.inr k)) ∈
        (scalarDiagonal Sector (fun n => α⁻¹ * numberPowerCoefficient (1/2) n)).graph := hi (.inr k)
    have hn := (scalarDiagonal_graph_iff Sector _ _).mp hk
    apply (scalarDiagonal_graph_iff Sector _ _).mpr
    intro n
    change fockConfigurationMollification l (v (.inr k)) n =
      ((α⁻¹ * numberPowerCoefficient (1/2) n : ℝ) : ℂ) • fockConfigurationMollification l x n
    rw [fockConfigurationMollification_sector,fockConfigurationMollification_sector,hn n,map_smul]

def mollifiedMomentumNumberGraph (b : HilbertBasis J ℂ OneBoson) (α : ℝ)
    (l : ℕ) (u : AlphaMomentumNumberGraph b α) : AlphaMomentumNumberGraph b α :=
  ⟨WithLp.toLp 2
    (fockConfigurationMollification l
      (Spatial.Operators.graphInclusion (alphaJointMomentumNumber b α) (alphaJointMomentumNumber_closed b α) u),
      WithLp.toLp 2 (fun i : Fin 3 ⊕ Unit => fockConfigurationMollification l
        (Spatial.Operators.graphAction (alphaJointMomentumNumber b α) (alphaJointMomentumNumber_closed b α) u i))),
    alphaJointMomentumNumber_mollified_graph b α l u⟩

@[simp] theorem mollifiedMomentumNumberGraph_inclusion (b : HilbertBasis J ℂ OneBoson)
    (α : ℝ) (l : ℕ) (u : AlphaMomentumNumberGraph b α) :
    Spatial.Operators.graphInclusion (alphaJointMomentumNumber b α) (alphaJointMomentumNumber_closed b α)
      (mollifiedMomentumNumberGraph b α l u) = fockConfigurationMollification l
        (Spatial.Operators.graphInclusion (alphaJointMomentumNumber b α) (alphaJointMomentumNumber_closed b α) u) := rfl

@[simp] theorem mollifiedMomentumNumberGraph_action (b : HilbertBasis J ℂ OneBoson)
    (α : ℝ) (l : ℕ) (u : AlphaMomentumNumberGraph b α) (i : Fin 3 ⊕ Unit) :
    Spatial.Operators.graphAction (alphaJointMomentumNumber b α) (alphaJointMomentumNumber_closed b α)
      (mollifiedMomentumNumberGraph b α l u) i = fockConfigurationMollification l
        (Spatial.Operators.graphAction (alphaJointMomentumNumber b α) (alphaJointMomentumNumber_closed b α) u i) := rfl

theorem mollifiedMomentumNumberGraph_tendsto (b : HilbertBasis J ℂ OneBoson) (α : ℝ)
    (u : AlphaMomentumNumberGraph b α) :
    Tendsto (fun l => mollifiedMomentumNumberGraph b α l u) atTop (𝓝 u) := by
  let x := Spatial.Operators.graphInclusion (alphaJointMomentumNumber b α) (alphaJointMomentumNumber_closed b α) u
  let v := Spatial.Operators.graphAction (alphaJointMomentumNumber b α) (alphaJointMomentumNumber_closed b α) u
  have ha : Tendsto (fun l => WithLp.toLp 2 (fun i : Fin 3 ⊕ Unit => fockConfigurationMollification l (v i)))
      atTop (𝓝 v) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 3 ⊕ Unit => BosonicFockSpace)).continuousAt.tendsto.comp
      (tendsto_pi_nhds.mpr (fun i => fockConfigurationMollification_tendsto (v i)))
  apply tendsto_subtype_rng.mpr
  exact (WithLp.prodContinuousLinearEquiv 2 ℂ BosonicFockSpace
    (PiLp 2 (fun _ : Fin 3 ⊕ Unit => BosonicFockSpace))).symm.continuous.continuousAt.tendsto.comp
    ((fockConfigurationMollification_tendsto x).prodMk_nhds ha)

/-- The mollifiers are contractions for the exact physical alpha graph norm. -/
theorem mollifiedMomentumNumberGraph_norm (b : HilbertBasis J ℂ OneBoson) (α : ℝ)
    (l : ℕ) (u : AlphaMomentumNumberGraph b α) : ‖mollifiedMomentumNumberGraph b α l u‖ ≤ ‖u‖ := by
  have hb (z : BosonicFockSpace) : ‖fockConfigurationMollification l z‖ ≤ ‖z‖ :=
    ((fockConfigurationMollification l).le_opNorm z).trans
      (by
        have h := mul_le_mul_of_nonneg_right (fockConfigurationMollification_norm l) (norm_nonneg z)
        simpa only [one_mul] using h)
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [Spatial.Operators.graphDomain_norm_sq,Spatial.Operators.graphDomain_norm_sq]
  simp only [mollifiedMomentumNumberGraph_inclusion,PiLp.norm_sq_eq_of_L2,mollifiedMomentumNumberGraph_action]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (hb _) 2)
    (Finset.sum_le_sum (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hb _) 2))

end Spatial.Bosons

end
end

section

/-! Actual representatives for configuration convolution. The finite-set
integral argument reuses the verified BochnerConvolution proof, on precisely
the original configuration measure; no L² point evaluation is used. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ENNReal Convolution Classical ContDiff
namespace Spatial.Bosons

private def configurationConvolutionIntegrand (n : ℕ) (k : Lp ℂ 1 (sectorMeasure n))
    (u : AmbientSector n) (z : Coordinates n × Coordinates n) : ℂ := k z.1 * u (z.2-z.1)

private theorem configurationConvolutionIntegrand_strong (n : ℕ) (k : Lp ℂ 1 (sectorMeasure n))
    (u : AmbientSector n) : StronglyMeasurable (configurationConvolutionIntegrand n k u) :=
  ((Lp.stronglyMeasurable k).comp_measurable measurable_fst).mul
    ((Lp.stronglyMeasurable u).comp_measurable (measurable_snd.sub measurable_fst))

private theorem configurationConvolution_slice_ae (n : ℕ) (k : Lp ℂ 1 (sectorMeasure n))
    (u : AmbientSector n) (a : Coordinates n) :
    (k a • configurationProductTranslation n a u : AmbientSector n) =ᵐ[sectorMeasure n]
      fun Y => configurationConvolutionIntegrand n k u (a,Y) := by
  filter_upwards [Lp.coeFn_smul (k a) (configurationProductTranslation n a u),
    configurationProductTranslation_ae n a u] with Y hs ht
  simpa only [configurationConvolutionIntegrand,Pi.smul_apply,smul_eq_mul,ht] using hs

section FiniteSet
variable (n : ℕ) (k : Lp ℂ 1 (sectorMeasure n)) (u : AmbientSector n)
  (s : Set (Coordinates n)) [IsFiniteMeasure ((sectorMeasure n).restrict s)]

private theorem configurationConvolution_slice_integrable (a : Coordinates n) :
    Integrable (fun Y => configurationConvolutionIntegrand n k u (a,Y)) ((sectorMeasure n).restrict s) :=
  (Lp.integrableOn_of_finiteMeasureRestriction (sectorMeasure n) 2 (by norm_num) s
    (k a • configurationProductTranslation n a u)).congr
      (ae_restrict_of_ae (configurationConvolution_slice_ae n k u a))

private theorem configurationConvolution_slice_norm (a : Coordinates n) :
    (∫ Y in s, ‖configurationConvolutionIntegrand n k u (a,Y)‖ ∂sectorMeasure n) ≤
      (‖Lp.restrictToL1OfFiniteMeasure (sectorMeasure n) 2 (by norm_num) s‖*‖u‖)*‖k a‖ := by
  calc
    _ = ∫ Y in s, ‖(k a • configurationProductTranslation n a u : AmbientSector n) Y‖ ∂sectorMeasure n := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae (configurationConvolution_slice_ae n k u a)] with Y hY
      exact congrArg norm hY.symm
    _ ≤ ‖Lp.restrictToL1OfFiniteMeasure (sectorMeasure n) 2 (by norm_num) s‖ *
        ‖k a • configurationProductTranslation n a u‖ :=
      Lp.integral_norm_le_restrictToL1_bound (sectorMeasure n) 2 (by norm_num) s _
    _ = _ := by rw [norm_smul,(configurationProductTranslation n a).norm_map]; ring

private theorem configurationConvolution_integrand_integrable :
    Integrable (configurationConvolutionIntegrand n k u)
      ((sectorMeasure n).prod ((sectorMeasure n).restrict s)) := by
  apply (integrable_prod_iff (configurationConvolutionIntegrand_strong n k u).aestronglyMeasurable).mpr
  constructor
  · exact Eventually.of_forall (configurationConvolution_slice_integrable n k u s)
  · apply ((L1.integrable_coeFn k).norm.const_mul
      (‖Lp.restrictToL1OfFiniteMeasure (sectorMeasure n) 2 (by norm_num) s‖*‖u‖)).mono'
      ((configurationConvolutionIntegrand_strong n k u).norm.integral_prod_right').aestronglyMeasurable
    apply Eventually.of_forall
    intro a
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun Y => norm_nonneg _))]
    exact configurationConvolution_slice_norm n k u s a

private theorem configurationConvolution_ordinary_integrable :
    IntegrableOn (fun Y => ∫ a, k a * u (Y-a) ∂sectorMeasure n) s (sectorMeasure n) :=
  (configurationConvolution_integrand_integrable n k u s).integral_prod_right

private theorem configurationConvolution_setIntegral :
    (∫ Y in s, configurationConvolution n k u Y ∂sectorMeasure n) =
      ∫ Y in s, (∫ a, k a * u (Y-a) ∂sectorMeasure n) ∂sectorMeasure n := by
  let L := Lp.setIntegralOfFiniteMeasure (sectorMeasure n) 2 (by norm_num) s
  calc
    _ = L (configurationConvolution n k u) :=
      (Lp.setIntegralOfFiniteMeasure_apply (sectorMeasure n) 2 (by norm_num) s _).symm
    _ = ∫ a, L (k a • configurationProductTranslation n a u) ∂sectorMeasure n :=
      (L.integral_comp_comm (configurationConvolution_integrable n k u)).symm
    _ = ∫ a, ∫ Y in s, k a * u (Y-a) ∂sectorMeasure n ∂sectorMeasure n := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro a
      dsimp only [L]
      rw [Lp.setIntegralOfFiniteMeasure_apply]
      exact integral_congr_ae (ae_restrict_of_ae (configurationConvolution_slice_ae n k u a))
    _ = _ := integral_integral_swap (configurationConvolution_integrand_integrable n k u s)
end FiniteSet

/-- Ordinary configuration convolution represents the actual L² vector integral. -/
theorem configurationConvolution_ae (n : ℕ) (k : Lp ℂ 1 (sectorMeasure n)) (u : AmbientSector n) :
    configurationConvolution n k u =ᵐ[sectorMeasure n]
      fun Y => ∫ a, k a * u (Y-a) ∂sectorMeasure n := by
  apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
  · intro s hs hfinite
    let : IsFiniteMeasure ((sectorMeasure n).restrict s) :=
      ⟨by simpa only [Measure.restrict_apply_univ] using hfinite⟩
    exact Lp.integrableOn_of_finiteMeasureRestriction (sectorMeasure n) 2 (by norm_num) s _
  · intro s hs hfinite
    let : IsFiniteMeasure ((sectorMeasure n).restrict s) :=
      ⟨by simpa only [Measure.restrict_apply_univ] using hfinite⟩
    exact configurationConvolution_ordinary_integrable n k u s
  · intro s hs hfinite
    let : IsFiniteMeasure ((sectorMeasure n).restrict s) :=
      ⟨by simpa only [Measure.restrict_apply_univ] using hfinite⟩
    exact configurationConvolution_setIntegral n k u s

end Spatial.Bosons

end
end

section

/-! Actual smooth representatives for the original configuration mollifier.
Haar interfaces are supplied by the verified coordinate maps, rather than
requiring typeclass inference on an aliased product measure. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ENNReal Convolution Classical ContDiff
namespace Spatial.Bosons

private theorem configurationMollifier_convolution_contDiff (n : ℕ) (ε : ℝ) (hε : 0 < ε)
    (u : AmbientSector n) :
    ContDiff ℝ ∞ (fun Y : Coordinates n => ∫ a : Coordinates n, (configurationMollifier n ε a : ℂ) * u (Y-a) ∂sectorMeasure n) := by
  let : IsLocallyFiniteMeasure (sectorMeasure n) := by
    change IsLocallyFiniteMeasure (volume : Measure (Coordinates n))
    infer_instance
  let : (sectorMeasure n).IsAddLeftInvariant := ⟨fun a => by
    have hp := configurationShiftBy_preserving n (-a)
    have he : configurationShiftBy n (-a) = (fun Y : Coordinates n => a+Y) := by
      funext Y
      dsimp [configurationShiftBy]
      abel
    rw [he] at hp
    exact hp.map_eq⟩
  let : (sectorMeasure n).IsNegInvariant := ⟨by
    change Measure.map (Neg.neg : Coordinates n → Coordinates n) (sectorMeasure n) = sectorMeasure n
    have hneg : MeasurePreserving (Neg.neg : Coordinates n → Coordinates n) (sectorMeasure n) (sectorMeasure n) :=
      measurePreserving_pi (fun _ : Fin n => (volume : Measure Spatial.EuclideanSpace3))
        (fun _ : Fin n => (volume : Measure Spatial.EuclideanSpace3))
        (fun _ => Measure.measurePreserving_neg (volume : Measure Spatial.EuclideanSpace3))
    exact hneg.map_eq⟩
  let ρ : Coordinates n → ℂ := fun a => (configurationMollifier n ε a : ℂ)
  have hρ : HasCompactSupport ρ := by
    change HasCompactSupport (Complex.ofReal ∘ configurationMollifier n ε)
    exact (configurationMollifier_hasCompactSupport n ε hε).comp_left (g := Complex.ofReal) rfl
  have hρs : ContDiff ℝ ∞ ρ := by
    change ContDiff ℝ ∞ (Complex.ofRealCLM ∘ configurationMollifier n ε)
    exact Complex.ofRealCLM.contDiff.comp (configurationMollifier_contDiff n ε)
  have hu : LocallyIntegrable (u : Coordinates n → ℂ) (sectorMeasure n) :=
    (Lp.memLp u).locallyIntegrable (by norm_num)
  change ContDiff ℝ ∞ (ρ ⋆[ContinuousLinearMap.mul ℝ ℂ,sectorMeasure n] (u : Coordinates n → ℂ))
  exact hρ.contDiff_convolution_left (𝕜 := ℝ) (μ := sectorMeasure n) (n := (⊤ : ℕ∞))
    (ContinuousLinearMap.mul ℝ ℂ) hρs hu

/-- Smoothness is DERIVED for an actual representative of the mollified
class, from the existing compact-kernel convolution theorem. -/
theorem configurationMollification_smooth_representative (n : ℕ) (ε : ℝ) (hε : 0 < ε)
    (u : AmbientSector n) :
    ∃ g : Coordinates n → ℂ, ContDiff ℝ ∞ g ∧
      configurationMollification n ε hε u =ᵐ[sectorMeasure n] g := by
  let g : Coordinates n → ℂ := fun Y => ∫ a, (configurationMollifier n ε a : ℂ) * u (Y-a) ∂sectorMeasure n
  have he : (fun Y => ∫ a, configurationMollifierLp n ε hε a * u (Y-a) ∂sectorMeasure n) = g := by
    funext Y
    apply integral_congr_ae
    filter_upwards [configurationMollifierLp_ae n ε hε] with a ha
    rw [ha]
  refine ⟨g,configurationMollifier_convolution_contDiff n ε hε u,?_⟩
  have h := configurationConvolution_ae n (configurationMollifierLp n ε hε) u
  rw [he] at h
  exact h

end Spatial.Bosons

end
end

section

/-! Smooth compact approximation inside the original symmetric sectors.
Symmetry belongs to the original sector carrier, and the assertions refer
to actual representatives of its original L² kernel. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ENNReal Classical ContDiff
namespace Spatial.Bosons

def HasSmoothCompactSectorRepresentative (n : ℕ) (u : Sector n) : Prop :=
  ∃ g : Coordinates n → ℂ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
    (ordinarySectorKernel n u : AmbientSector n) =ᵐ[sectorMeasure n] g

theorem sectorConfigurationMollification_smooth_representative (n : ℕ) (ε : ℝ) (hε : 0 < ε)
    (u : Sector n) : ∃ g : Coordinates n → ℂ, ContDiff ℝ ∞ g ∧
      (ordinarySectorKernel n (sectorConfigurationMollification n ε hε u) : AmbientSector n) =ᵐ[sectorMeasure n] g := by
  obtain ⟨g,hg,he⟩ := configurationMollification_smooth_representative n ε hε
    (ordinarySectorKernel n u : AmbientSector n)
  refine ⟨g,hg,?_⟩
  change (ordinarySectorKernel n (sectorConfigurationConvolution n _ _ u) : AmbientSector n) =ᵐ[sectorMeasure n] g
  rw [sectorConfigurationConvolution_kernel]
  exact he

/-- Applying the actual compact cutoff to the actual mollified sector gives
an original sector vector with a smooth compactly supported representative. -/
theorem configurationCutoff_mollification_smooth_compact (n : ℕ) (R : ℝ) (hR : 0 < R)
    (ε : ℝ) (hε : 0 < ε) (u : Sector n) :
    HasSmoothCompactSectorRepresentative n
      (configurationCutoffSectorMap R n (sectorConfigurationMollification n ε hε u)) := by
  obtain ⟨g,hg,he⟩ := sectorConfigurationMollification_smooth_representative n ε hε u
  let ρ : Coordinates n → ℂ := fun Y => (configurationCutoff n R Y : ℂ)
  have hρ : HasCompactSupport ρ := by
    change HasCompactSupport (Complex.ofReal ∘ configurationCutoff n R)
    exact (configurationCutoff_hasCompactSupport n R hR).comp_left (g := Complex.ofReal) rfl
  have hs : ContDiff ℝ ∞ ρ := by
    change ContDiff ℝ ∞ (Complex.ofRealCLM ∘ configurationCutoff n R)
    exact Complex.ofRealCLM.contDiff.comp (configurationCutoff_contDiff n R)
  refine ⟨fun Y => ρ Y*g Y,hs.mul hg,?_,?_⟩
  · exact hρ.mul_right (f' := g)
  · simp only [ordinarySectorKernel_physicalSector] at he ⊢
    filter_upwards [configurationCutoffSectorMap_ae R n (sectorConfigurationMollification n ε hε u),he]
      with Y hc hm
    rw [← hc,hm]
    rfl

/-- Actual L² approximation by smooth compact representatives in each
original symmetric sector, with no momentum assumption on the input. -/
theorem exists_smoothCompactSector_approximation (n : ℕ) (u : Sector n) (δ : ℝ) (hδ : 0 < δ) :
    ∃ v : Sector n, HasSmoothCompactSectorRepresentative n v ∧ dist v u < δ := by
  obtain ⟨l,hl⟩ := (Metric.tendsto_nhds.mp (sectorConfigurationMollification_tendsto n u)
    (δ/2) (half_pos hδ)).exists
  let w := sectorConfigurationMollification n ((l : ℝ)+1)⁻¹ (by positivity) u
  obtain ⟨k,hk⟩ := (Metric.tendsto_nhds.mp (configurationCutoffSectorMap_tendsto n w)
    (δ/2) (half_pos hδ)).exists
  refine ⟨configurationCutoffSectorMap ((k : ℝ)+1) n w,
    configurationCutoff_mollification_smooth_compact n _ (by positivity) _ (by positivity) u,?_⟩
  exact (dist_triangle _ w u).trans_lt (by linarith)

/-- This density is in the inherited physical sector norm. Graph-density
claims are established separately with the actual momentum product rule. -/
theorem dense_smoothCompactSector (n : ℕ) :
    Dense {u : Sector n | HasSmoothCompactSectorRepresentative n u} := by
  intro u
  rw [Metric.mem_closure_iff]
  intro δ hδ
  obtain ⟨v,hv,hd⟩ := exists_smoothCompactSector_approximation n u δ hδ
  exact ⟨v,hv,by simpa only [dist_comm] using hd⟩

end Spatial.Bosons

end
end
