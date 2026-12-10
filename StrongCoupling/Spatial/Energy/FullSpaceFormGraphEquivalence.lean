import StrongCoupling.Spatial.Analysis.SmoothTestDensity
import StrongCoupling.Spatial.Energy.SmoothCompactProductCore

/-!
# Full Space Form Graph Equivalence
-/

section

/-! The exact alpha-weighted full-space form graph on the original
Bochner-Fock carrier. Number is the original unscaled number operator. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace ENNReal Classical
namespace Spatial.Bosons

def alphaFullNumberHalf (α : ℝ) : ElectronPhononSpace →ₗ.[ℂ] ElectronPhononSpace :=
  bochnerDiagonal volume Sector (fun n => α⁻¹ * Real.sqrt (n : ℝ))

theorem alphaFullNumberHalf_closed (α : ℝ) : (alphaFullNumberHalf α).IsClosed := by
  unfold alphaFullNumberHalf
  rw [← physicalSectorMultiplier_constant]
  exact Spatial.Operators.selfadjoint_closed _
    (physicalSectorMultiplier_selfadjoint (fun _ => measurable_const))

theorem alphaFullNumberHalf_domain (α : ℝ) (hα : α ≠ 0) (u : ElectronPhononSpace) :
    u ∈ (alphaFullNumberHalf α).domain ↔ u ∈ freeRootNumber.domain := by
  unfold alphaFullNumberHalf freeRootNumber
  rw [physicalSectorMultiplier_constant]
  change Memℓp (fun n : ℕ => ((α⁻¹ * Real.sqrt (n : ℝ) : ℝ) : ℂ) •
      ((bochnerUnitary volume Sector).symm u n)) 2 ↔
    Memℓp (fun n : ℕ => (Real.sqrt (n : ℝ) : ℂ) • ((bochnerUnitary volume Sector).symm u n)) 2
  simp only [Complex.ofReal_mul,mul_smul]
  constructor
  · intro h
    have h' := h.const_smul (α : ℂ)
    change Memℓp (fun n : ℕ => (α : ℂ) • (((α⁻¹ : ℝ) : ℂ) •
      ((Real.sqrt (n : ℝ) : ℂ) • ((bochnerUnitary volume Sector).symm u n)))) 2 at h'
    simpa only [smul_smul,← Complex.ofReal_mul,← mul_assoc,mul_inv_cancel₀ hα,one_mul] using h'
  · intro h
    exact h.const_smul ((α⁻¹ : ℝ) : ℂ)

theorem alphaFullNumberHalf_action (α : ℝ) (hα : α ≠ 0) (u : (alphaFullNumberHalf α).domain) :
    alphaFullNumberHalf α u = ((α⁻¹ : ℝ) : ℂ) • freeRootNumber
      ⟨u.val,(alphaFullNumberHalf_domain α hα u.val).mp u.property⟩ := by
  let v : freeRootNumber.domain := ⟨u.val,(alphaFullNumberHalf_domain α hα u.val).mp u.property⟩
  have hv : u.val ∈ (bochnerDiagonal volume Sector (fun n => Real.sqrt (n : ℝ))).domain := by
    simpa only [freeRootNumber,physicalSectorMultiplier_constant] using v.property
  have he : freeRootNumber v = bochnerDiagonal volume Sector (fun n => Real.sqrt (n : ℝ)) ⟨u.val,hv⟩ := by
    have hg : (u.val,freeRootNumber v) ∈ freeRootNumber.graph := freeRootNumber.mem_graph v
    have hge : freeRootNumber.graph =
        (bochnerDiagonal volume Sector (fun n => Real.sqrt (n : ℝ))).graph :=
      congrArg (fun A : ElectronPhononSpace →ₗ.[ℂ] ElectronPhononSpace => A.graph)
        (show freeRootNumber = bochnerDiagonal volume Sector (fun n => Real.sqrt (n : ℝ)) from
          physicalSectorMultiplier_constant _)
    rw [hge] at hg
    exact (bochnerDiagonal volume Sector (fun n => Real.sqrt (n : ℝ))).mem_graph_snd_inj hg
      ((bochnerDiagonal volume Sector (fun n => Real.sqrt (n : ℝ))).mem_graph ⟨u.val,hv⟩) rfl
  rw [he]
  apply Lp.ext
  filter_upwards [bochnerDiagonal_coordinates volume Sector (fun n => α⁻¹ * Real.sqrt (n : ℝ)) u,
    bochnerDiagonal_coordinates volume Sector (fun n => Real.sqrt (n : ℝ)) ⟨u.val,hv⟩,
    Lp.coeFn_smul ((α⁻¹ : ℝ) : ℂ) (bochnerDiagonal volume Sector (fun n => Real.sqrt (n : ℝ)) ⟨u.val,hv⟩)]
    with x hx hy hz
  rw [hz]
  apply lp.ext
  funext n
  change (alphaFullNumberHalf α u x) n = ((α⁻¹ : ℝ) : ℂ) •
    (bochnerDiagonal volume Sector (fun n => Real.sqrt (n : ℝ)) ⟨u.val,hv⟩ x n)
  calc
    _ = ((α⁻¹ * Real.sqrt (n : ℝ) : ℝ) : ℂ) • u.val x n := hx n
    _ = _ := by rw [hy n,Complex.ofReal_mul,mul_smul]

def alphaFullFormComponent (α : ℝ) : Fin 2 → (ElectronPhononSpace →ₗ.[ℂ] ElectronPhononSpace)
  | 0 => freeMomentumModulus
  | _ => alphaFullNumberHalf α

theorem alphaFullFormComponent_closed (α : ℝ) (i : Fin 2) : (alphaFullFormComponent α i).IsClosed := by
  fin_cases i
  · exact Spatial.Operators.selfadjoint_closed _ (physicalSectorMultiplier_selfadjoint
      (fun _ => continuous_norm.measurable))
  · exact alphaFullNumberHalf_closed α

def alphaFullFormOperator (α : ℝ) :
    ElectronPhononSpace →ₗ.[ℂ] PiLp 2 (fun _ : Fin 2 => ElectronPhononSpace) :=
  Spatial.Operators.jointOperator (alphaFullFormComponent α)

theorem alphaFullFormOperator_closed (α : ℝ) : (alphaFullFormOperator α).IsClosed :=
  Spatial.Operators.jointOperator_closed _ (alphaFullFormComponent_closed α)

abbrev AlphaFullFormDomain (α : ℝ) :=
  Spatial.Operators.GraphDomain (alphaFullFormOperator α) (alphaFullFormOperator_closed α)

theorem alphaFullFormDomain_complete (α : ℝ) : CompleteSpace (AlphaFullFormDomain α) := inferInstance

theorem alphaFullFormOperator_domain (α : ℝ) (hα : α ≠ 0) :
    (alphaFullFormOperator α).domain = freeFormOperator.domain := by
  rw [freeForm_domain_intersection,← freeRootNumber_eq]
  ext u
  change (u ∈ ⨅ i : Fin 2, (alphaFullFormComponent α i).domain) ↔ _
  rw [Submodule.mem_iInf]
  simp only [Fin.forall_fin_two,alphaFullFormComponent,Submodule.mem_inf,
    alphaFullNumberHalf_domain α hα]

end Spatial.Bosons

end
end

section

/-! Literal smooth compact representatives in all electron and phonon
variables for the refined full-space product generators. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ENNReal Classical ContDiff
namespace Spatial.Bosons

/-- Actual product kernels, with AE equality on the original Bochner-Fock
and physical sector carriers, have joint smooth compact representatives. -/
theorem smoothCompactProduct_representative (φ : Spatial.Analysis.SmoothScalarTest)
    (v : BosonicFockSpace) (hv : HasSmoothCompactFiniteSectors v) (n : ℕ) :
    ∃ g : Spatial.EuclideanSpace3 × Coordinates n → ℂ,
      ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      ∀ᵐ x ∂(volume : Measure Spatial.EuclideanSpace3),
        (fun Y => SpatialInteraction.physicalSector n
          (((ContinuousLinearMap.toSpanSingleton ℂ v).compLp φ.toL2) x n) Y) =ᵐ[sectorMeasure n]
          (fun Y => g (x,Y)) := by
  obtain ⟨M,hM,hs⟩ := hv
  obtain ⟨f,hf,hfc,he⟩ := hs n
  refine ⟨fun z => φ.value z.1 * f z.2,
    (φ.smooth.comp contDiff_fst).mul (hf.comp contDiff_snd),?_,?_⟩
  · have hK : IsCompact (tsupport φ.value ×ˢ tsupport f) := φ.compact.prod hfc
    apply hK.of_isClosed_subset isClosed_closure
    apply closure_minimal _ hK.isClosed
    intro z hz
    have hz' : φ.value z.1 * f z.2 ≠ 0 := hz
    exact ⟨subset_tsupport _ (mul_ne_zero_iff.mp hz').1,
      subset_tsupport _ (mul_ne_zero_iff.mp hz').2⟩
  · filter_upwards [(ContinuousLinearMap.toSpanSingleton ℂ v).coeFn_compLp φ.toL2,
      φ.toL2_ae] with x hx hφ
    have hx' : ((ContinuousLinearMap.toSpanSingleton ℂ v).compLp φ.toL2) x = φ.value x • v := by
      rw [hx,hφ]
      rfl
    rw [hx']
    change (fun Y => SpatialInteraction.physicalSector n (φ.value x • v n) Y) =ᵐ[sectorMeasure n] _
    rw [map_smul]
    simp only [ordinarySectorKernel_physicalSector] at he
    filter_upwards [Lp.coeFn_smul (φ.value x) (SpatialInteraction.physicalSector n (v n)),he] with Y hsm hfY
    simp only [Pi.smul_apply] at hsm
    rw [hsm,hfY]
    rfl

/-- The same original Bochner representative has finite sector support. -/
theorem smoothCompactProduct_finiteSupport (φ : Spatial.Analysis.SmoothScalarTest)
    (v : BosonicFockSpace) (hv : HasSmoothCompactFiniteSectors v) :
    ∃ M : ℕ, ∀ᵐ x ∂(volume : Measure Spatial.EuclideanSpace3),
      ∀ n, M < n → ((ContinuousLinearMap.toSpanSingleton ℂ v).compLp φ.toL2) x n = 0 := by
  obtain ⟨M,hM,hs⟩ := hv
  refine ⟨M,?_⟩
  filter_upwards [(ContinuousLinearMap.toSpanSingleton ℂ v).coeFn_compLp φ.toL2] with x hx
  intro n hn
  rw [hx]
  change φ.toL2 x • v n = 0
  rw [hM n hn,smul_zero]

/-- Smooth compact finite-sector kernels of an original full-space vector.
The iterated AE identities use precisely its original electron and sector
measures, and keep the intrinsic original sector symmetry. -/
def HasSmoothCompactFullSectors (u : ElectronPhononSpace) : Prop :=
  (∃ M : ℕ, ∀ᵐ x ∂(volume : Measure Spatial.EuclideanSpace3), ∀ n, M < n → u x n = 0) ∧
  ∀ n, ∃ g : Spatial.EuclideanSpace3 × Coordinates n → ℂ,
    ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      ∀ᵐ x ∂(volume : Measure Spatial.EuclideanSpace3),
        (fun Y => SpatialInteraction.physicalSector n (u x n) Y) =ᵐ[sectorMeasure n] (fun Y => g (x,Y))

theorem smoothCompactProduct_fullSectors (φ : Spatial.Analysis.SmoothScalarTest)
    (v : BosonicFockSpace) (hv : HasSmoothCompactFiniteSectors v) :
    HasSmoothCompactFullSectors ((ContinuousLinearMap.toSpanSingleton ℂ v).compLp φ.toL2) :=
  ⟨smoothCompactProduct_finiteSupport φ v hv,fun n => smoothCompactProduct_representative φ v hv n⟩

private theorem smoothCompactFullSectors_zero : HasSmoothCompactFullSectors 0 := by
  constructor
  · refine ⟨0,?_⟩
    filter_upwards [Lp.coeFn_zero BosonicFockSpace 2 (volume : Measure Spatial.EuclideanSpace3)] with x hx
    intro n hn
    rw [hx]
    rfl
  · intro n
    refine ⟨0,contDiff_const,HasCompactSupport.zero,?_⟩
    filter_upwards [Lp.coeFn_zero BosonicFockSpace 2 (volume : Measure Spatial.EuclideanSpace3)] with x hx
    rw [hx]
    change (fun Y => SpatialInteraction.physicalSector n (0 : Sector n) Y) =ᵐ[sectorMeasure n] _
    rw [map_zero]
    exact Lp.coeFn_zero ℂ 2 (sectorMeasure n)

private theorem smoothCompactFullSectors_add {u v : ElectronPhononSpace}
    (hu : HasSmoothCompactFullSectors u) (hv : HasSmoothCompactFullSectors v) :
    HasSmoothCompactFullSectors (u+v) := by
  obtain ⟨⟨M,hM⟩,hs⟩ := hu
  obtain ⟨⟨N,hN⟩,ht⟩ := hv
  constructor
  · refine ⟨max M N,?_⟩
    filter_upwards [hM,hN,Lp.coeFn_add u v] with x hx hy ha
    intro n hn
    rw [ha]
    change u x n+v x n = 0
    rw [hx n ((le_max_left M N).trans_lt hn),hy n ((le_max_right M N).trans_lt hn),add_zero]
  · intro n
    obtain ⟨f,hf,hfc,he⟩ := hs n
    obtain ⟨g,hg,hgc,hgE⟩ := ht n
    refine ⟨f+g,hf.add hg,hfc.add hgc,?_⟩
    filter_upwards [he,hgE,Lp.coeFn_add u v] with x hx hy ha
    rw [ha]
    change (fun Y => SpatialInteraction.physicalSector n (u x n+v x n) Y) =ᵐ[sectorMeasure n] _
    rw [map_add]
    filter_upwards [hx,hy,Lp.coeFn_add (SpatialInteraction.physicalSector n (u x n))
      (SpatialInteraction.physicalSector n (v x n))] with Y hfY hgY hsum
    simp only [Pi.add_apply] at hsum ⊢
    rw [hsum,hfY,hgY]

private theorem smoothCompactFullSectors_smul (c : ℂ) {u : ElectronPhononSpace}
    (hu : HasSmoothCompactFullSectors u) : HasSmoothCompactFullSectors (c • u) := by
  obtain ⟨⟨M,hM⟩,hs⟩ := hu
  constructor
  · refine ⟨M,?_⟩
    filter_upwards [hM,Lp.coeFn_smul c u] with x hx ha
    rw [ha]
    intro n hn
    change c • u x n = 0
    rw [hx n hn,smul_zero]
  · intro n
    obtain ⟨f,hf,hfc,he⟩ := hs n
    refine ⟨fun z => c * f z,contDiff_const.mul hf,hfc.mul_left,?_⟩
    filter_upwards [he,Lp.coeFn_smul c u] with x hx ha
    rw [ha]
    change (fun Y => SpatialInteraction.physicalSector n (c • u x n) Y) =ᵐ[sectorMeasure n] _
    rw [map_smul]
    filter_upwards [hx,Lp.coeFn_smul c (SpatialInteraction.physicalSector n (u x n))] with Y hfY hsm
    simp only [Pi.smul_apply] at hsm
    rw [hsm,hfY]
    rfl

/-- Every vector in the dense refined graph core has the required actual
smooth compact full-space sector representatives, including finite sums. -/
theorem smoothCompactProductGraphCore_fullSectors (u : FreeGraphDomain)
    (hu : u ∈ smoothCompactProductGraphCore) : HasSmoothCompactFullSectors (freeGraphDomainInclusion u) := by
  induction hu using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨φ,v,hv,hs,rfl⟩ := hz
    rw [smoothProductSmoothInput_ambient]
    exact smoothCompactProduct_fullSectors φ v hs
  | zero => simpa only [map_zero] using smoothCompactFullSectors_zero
  | add z w hz hw hzi hwi =>
    simpa only [map_add] using smoothCompactFullSectors_add hzi hwi
  | smul c z hz hzi =>
    simpa only [map_smul] using smoothCompactFullSectors_smul c hzi

theorem smoothCompactProductFormCore_fullSectors (u : FreeFormDomain)
    (hu : u ∈ smoothCompactProductFormCore) : HasSmoothCompactFullSectors (freeFormDomainInclusion u) := by
  obtain ⟨v,hv,rfl⟩ := hu
  change HasSmoothCompactFullSectors (freeFormDomainInclusion (smoothProductGraphToFormMap v))
  rw [smoothProductGraphToForm_inclusion]
  exact smoothCompactProductGraphCore_fullSectors v hv

end Spatial.Bosons

end
end

section

/-! Transfer of the actual smooth compact full-space core to the exact
alpha-weighted complete form graph, without changing its ambient carrier. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ENNReal Classical
namespace Spatial.Bosons

def alphaFullFormInput (α : ℝ) (hα : α ≠ 0) (u : FreeFormDomain) : (alphaFullFormOperator α).domain :=
  ⟨(show freeFormOperator.domain from u).val,
    (alphaFullFormOperator_domain α hα).symm ▸ (show freeFormOperator.domain from u).property⟩

def alphaFullFormGraphInput (α : ℝ) (hα : α ≠ 0) (u : FreeFormDomain) : AlphaFullFormDomain α :=
  Spatial.Operators.graphLift (alphaFullFormOperator α) (alphaFullFormOperator_closed α) (alphaFullFormInput α hα u)

/-- Exactly the source norm, including the original number-half action. -/
theorem alphaFullFormGraphInput_norm_sq (α : ℝ) (hα : α ≠ 0) (u : FreeFormDomain) :
    let v : freeFormOperator.domain := u
    ‖alphaFullFormGraphInput α hα u‖^2 = ‖v.val‖^2+
      ‖freeMomentumModulus ⟨v.val,freeForm_momentum_mem v⟩‖^2+
      α⁻¹^2 * ‖freeRootNumber ⟨v.val,freeForm_rootNumber_mem v⟩‖^2 := by
  rw [alphaFullFormGraphInput,Spatial.Operators.graphDomain_norm_sq,
    Spatial.Operators.graphInclusion_lift,Spatial.Operators.graphAction_lift,
    PiLp.norm_sq_eq_of_L2,Fin.sum_univ_two]
  have hN : ‖alphaFullFormOperator α (alphaFullFormInput α hα u) 1‖^2 =
      α⁻¹^2 * ‖freeRootNumber ⟨(show freeFormOperator.domain from u).val,
        freeForm_rootNumber_mem (show freeFormOperator.domain from u)⟩‖^2 := by
    change ‖alphaFullNumberHalf α ⟨_,_⟩‖^2 = _
    rw [alphaFullNumberHalf_action α hα,norm_smul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    rfl
  have hP : alphaFullFormOperator α (alphaFullFormInput α hα u) 0 =
      freeMomentumModulus ⟨(show freeFormOperator.domain from u).val,
        freeForm_momentum_mem (show freeFormOperator.domain from u)⟩ := rfl
  rw [hN,hP]
  change ‖(show freeFormOperator.domain from u).val‖^2+(_+_) = _
  exact (add_assoc _ _ _).symm

theorem alphaFullFormGraphInput_bound (α : ℝ) (hα : α ≠ 0) (u : FreeFormDomain) :
    ‖alphaFullFormGraphInput α hα u‖ ≤ max 1 |α⁻¹| * ‖u‖ := by
  let C := max 1 |α⁻¹|
  have hC : 0 ≤ C := zero_le_one.trans (le_max_left _ _)
  have hC1 : 1 ≤ C^2 := by
    have h := le_max_left (1 : ℝ) |α⁻¹|
    dsimp [C]
    nlinarith
  have hCi : α⁻¹^2 ≤ C^2 := by
    have h := pow_le_pow_left₀ (abs_nonneg α⁻¹) (le_max_right (1 : ℝ) |α⁻¹|) 2
    simpa only [sq_abs] using h
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg u))).mp
  rw [mul_pow,alphaFullFormGraphInput_norm_sq,freeForm_norm_identity]
  nlinarith [mul_nonneg (sub_nonneg.mpr hC1)
      (add_nonneg (sq_nonneg ‖(show freeFormOperator.domain from u).val‖)
        (sq_nonneg ‖freeMomentumModulus ⟨_,freeForm_momentum_mem (show freeFormOperator.domain from u)⟩‖)),
    mul_nonneg (sub_nonneg.mpr hCi)
      (sq_nonneg ‖freeRootNumber ⟨_,freeForm_rootNumber_mem (show freeFormOperator.domain from u)⟩‖)]

def alphaFullFormInputLinear (α : ℝ) (hα : α ≠ 0) : FreeFormDomain →ₗ[ℂ] (alphaFullFormOperator α).domain where
  toFun := alphaFullFormInput α hα
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

def alphaFullFormGraphLinear (α : ℝ) (hα : α ≠ 0) : FreeFormDomain →ₗ[ℂ] AlphaFullFormDomain α :=
  (Spatial.Operators.graphLift (alphaFullFormOperator α) (alphaFullFormOperator_closed α)).comp
    (alphaFullFormInputLinear α hα)

def alphaFullFormGraphMap (α : ℝ) (hα : α ≠ 0) : FreeFormDomain →L[ℂ] AlphaFullFormDomain α :=
  (alphaFullFormGraphLinear α hα).mkContinuous (max 1 |α⁻¹|) (alphaFullFormGraphInput_bound α hα)

theorem alphaFullFormGraphMap_surjective (α : ℝ) (hα : α ≠ 0) :
    Function.Surjective (alphaFullFormGraphMap α hα) := by
  intro u
  obtain ⟨v,hv⟩ := (Spatial.Operators.graphLift_bijective (alphaFullFormOperator α)
    (alphaFullFormOperator_closed α)).2 u
  have hv' : v.val ∈ freeFormOperator.domain := (alphaFullFormOperator_domain α hα) ▸ v.property
  let w : FreeFormDomain := (⟨v.val,hv'⟩ : freeFormOperator.domain)
  refine ⟨w,?_⟩
  have he : alphaFullFormInput α hα w = v := Subtype.ext rfl
  change Spatial.Operators.graphLift _ _ (alphaFullFormInput α hα w) = u
  rw [he]
  exact hv

theorem alphaFullFormGraphMap_inclusion (α : ℝ) (hα : α ≠ 0) (u : FreeFormDomain) :
    Spatial.Operators.graphInclusion (alphaFullFormOperator α) (alphaFullFormOperator_closed α)
      (alphaFullFormGraphMap α hα u) = freeFormDomainInclusion u :=
  (freeFormDomainInclusion_apply u).symm

theorem alphaFullFormGraphMap_injective (α : ℝ) (hα : α ≠ 0) :
    Function.Injective (alphaFullFormGraphMap α hα) := by
  intro u v h
  have he := congrArg
    (Spatial.Operators.graphInclusion (alphaFullFormOperator α) (alphaFullFormOperator_closed α)) h
  change (show freeFormOperator.domain from u).val = (show freeFormOperator.domain from v).val at he
  exact Subtype.ext he

/-- Changing positive alpha gives an equivalent norm on the same original
form domain, as required in the manuscript. -/
def alphaFullFormGraphEquiv (α : ℝ) (hα : α ≠ 0) : FreeFormDomain ≃L[ℂ] AlphaFullFormDomain α :=
  ContinuousLinearEquiv.ofBijective (alphaFullFormGraphMap α hα)
    (LinearMap.ker_eq_bot.mpr (alphaFullFormGraphMap_injective α hα))
    (LinearMap.range_eq_top.mpr (alphaFullFormGraphMap_surjective α hα))

/-- The full-space part of CommonSmoothFormCore, in the exact complete
alpha norm. All witnesses have actual joint smooth compact kernels and
finite sector support, rather than merely arbitrary finite phonon factors. -/
theorem dense_smoothCompactFullForm (α : ℝ) (hα : α ≠ 0) :
    Dense {u : AlphaFullFormDomain α | HasSmoothCompactFullSectors
      (Spatial.Operators.graphInclusion (alphaFullFormOperator α) (alphaFullFormOperator_closed α) u)} := by
  intro u
  obtain ⟨v,rfl⟩ := alphaFullFormGraphMap_surjective α hα u
  obtain ⟨w,hw,ht⟩ := mem_closure_iff_seq_limit.mp (smoothCompactProductFormCore_dense v)
  apply mem_closure_of_tendsto ((alphaFullFormGraphMap α hα).continuous.continuousAt.tendsto.comp ht)
  apply Eventually.of_forall
  intro k
  change HasSmoothCompactFullSectors
    (Spatial.Operators.graphInclusion (alphaFullFormOperator α) (alphaFullFormOperator_closed α)
      (alphaFullFormGraphMap α hα (w k)))
  rw [alphaFullFormGraphMap_inclusion]
  exact smoothCompactProductFormCore_fullSectors (w k) (hw k)

end Spatial.Bosons

end
end
