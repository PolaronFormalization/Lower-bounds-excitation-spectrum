import StrongCoupling.Spatial.Analysis.SmoothTestDensity
import StrongCoupling.Spatial.Energy.ConfigurationConvolution
import StrongCoupling.Spatial.Energy.SmoothSectorApproximation
import StrongCoupling.Spatial.Fock.SmoothProductCore

/-!
# Smooth Compact Product Core
-/

section

/-! Compact spatial cutoffs in the original simultaneous momentum/number
graph. The differentiated multiplier has the physical negative-translation
sign; the unscaled number action remains sector diagonal. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace ENNReal Classical
namespace Spatial.Bosons
variable {J : Type*}

def finiteCutoffGraphAction (M : ℕ) (R : ℝ) (hR : 0 < R)
    (x : BosonicFockSpace) (v : PiLp 2 (fun _ : Fin 3 ⊕ Unit => BosonicFockSpace)) :
    PiLp 2 (fun _ : Fin 3 ⊕ Unit => BosonicFockSpace) :=
  WithLp.toLp 2 (fun i => match i with
    | .inl j => finiteConfigurationCutoffMap M R (v (.inl j))+
        Complex.I • finiteCutoffTranslationDerivativeMap M R hR j x
    | .inr k => finiteConfigurationCutoffMap M R (v (.inr k)))

theorem alphaJointMomentumNumber_spatialCutoff_graph (b : HilbertBasis J ℂ OneBoson)
    (α : ℝ) (M : ℕ) (R : ℝ) (hR : 0 < R) (u : AlphaMomentumNumberGraph b α) :
    (finiteConfigurationCutoffMap M R
      (Spatial.Operators.graphInclusion (alphaJointMomentumNumber b α) (alphaJointMomentumNumber_closed b α) u),
      finiteCutoffGraphAction M R hR
        (Spatial.Operators.graphInclusion (alphaJointMomentumNumber b α) (alphaJointMomentumNumber_closed b α) u)
        (Spatial.Operators.graphAction (alphaJointMomentumNumber b α) (alphaJointMomentumNumber_closed b α) u)) ∈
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
    obtain ⟨hu,ha⟩ := finiteConfigurationCutoffMap_momentum b M R hR j uj
    have h : (finiteConfigurationCutoffMap M R uj.val,
        finiteConfigurationCutoffMap M R (phononMomentum b j uj)+
          Complex.I • finiteCutoffTranslationDerivativeMap M R hR j uj.val) ∈ (phononMomentum b j).graph :=
      (phononMomentum b j).mem_graph_iff.mpr ⟨⟨_,hu⟩,rfl,ha⟩
    rw [hx,hv] at h
    exact h
  | inr k =>
    have hk : (x,v (.inr k)) ∈
        (scalarDiagonal Sector (fun n => α⁻¹ * numberPowerCoefficient (1/2) n)).graph := hi (.inr k)
    have hn := (scalarDiagonal_graph_iff Sector _ _).mp hk
    apply (scalarDiagonal_graph_iff Sector _ _).mpr
    intro n
    change sectorSpatialMultiplier (finiteCutoffCoefficient M R) _ _ _ n (v (.inr k) n) =
      ((α⁻¹ * numberPowerCoefficient (1/2) n : ℝ) : ℂ) •
        sectorSpatialMultiplier (finiteCutoffCoefficient M R) _ _ _ n (x n)
    rw [hn n,map_smul]

def spatialCutoffMomentumNumberGraph (b : HilbertBasis J ℂ OneBoson) (α : ℝ)
    (M : ℕ) (R : ℝ) (hR : 0 < R) (u : AlphaMomentumNumberGraph b α) : AlphaMomentumNumberGraph b α :=
  ⟨WithLp.toLp 2
    (finiteConfigurationCutoffMap M R
      (Spatial.Operators.graphInclusion (alphaJointMomentumNumber b α) (alphaJointMomentumNumber_closed b α) u),
      finiteCutoffGraphAction M R hR
        (Spatial.Operators.graphInclusion (alphaJointMomentumNumber b α) (alphaJointMomentumNumber_closed b α) u)
        (Spatial.Operators.graphAction (alphaJointMomentumNumber b α) (alphaJointMomentumNumber_closed b α) u)),
    alphaJointMomentumNumber_spatialCutoff_graph b α M R hR u⟩

/-- The finite spatial multiplier is precisely the sector truncation
of the spatial cutoff. This also fixes its vacuum interpretation. -/
theorem finiteConfigurationCutoffMap_eq (M : ℕ) (R : ℝ) (u : BosonicFockSpace) :
    finiteConfigurationCutoffMap M R u = cutoff Sector M (configurationCutoffMap R u) := by
  apply lp.ext
  funext n
  apply (SpatialInteraction.physicalSector n).injective
  rw [cutoff_apply]
  have hm := fockSpatialMultiplier_ae (finiteCutoffCoefficient M R)
    (finiteCutoffCoefficient_measurable M R) zero_le_one
    (finiteCutoffCoefficient_bound M R) (finiteCutoffCoefficient_permutation M R) u n
  by_cases hn : n ≤ M
  · rw [ite_eq_left hn]
    apply Lp.ext
    have hc := fockSpatialMultiplier_ae (configurationCutoffCoefficient R)
      (configurationCutoffCoefficient_measurable R) zero_le_one
      (configurationCutoffCoefficient_bound R) (configurationCutoffCoefficient_permutation R) u n
    simp only [finiteCutoffCoefficient,ite_eq_left hn] at hm
    exact hm.symm.trans hc
  · rw [ite_eq_right hn,map_zero]
    apply Lp.ext
    filter_upwards [hm,(Lp.coeFn_zero ℂ 2 (sectorMeasure n))] with Y hM h0
    simp only [finiteCutoffCoefficient,ite_eq_right hn,zero_smul] at hM
    exact hM.symm.trans h0.symm

theorem finiteConfigurationCutoffMap_tendsto (M : ℕ) (u : BosonicFockSpace) :
    Tendsto (fun l : ℕ => finiteConfigurationCutoffMap M ((l : ℝ)+1) u)
      atTop (𝓝 (cutoff Sector M u)) := by
  simpa only [finiteConfigurationCutoffMap_eq,Function.comp_def] using
    (cutoff Sector M).continuous.continuousAt.tendsto.comp (configurationCutoffMap_tendsto u)

/-- The explicit C_M/R error vanishes on every original Fock vector. -/
theorem finiteCutoffTranslationDerivativeMap_tendsto (M : ℕ) (j : Fin 3) (u : BosonicFockSpace) :
    Tendsto (fun l : ℕ => finiteCutoffTranslationDerivativeMap M ((l : ℝ)+1) (by positivity) j u)
      atTop (𝓝 0) := by
  have hscale : Tendsto (fun l : ℕ => ((l : ℝ)+1)⁻¹) atTop (𝓝 (0 : ℝ)) := by
    simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have h := (hscale.const_mul (finiteCutoffDerivativeConstant M)).mul_const ‖u‖
  simp only [mul_zero,zero_mul] at h
  apply squeeze_zero_norm _ h
  intro l
  exact ((finiteCutoffTranslationDerivativeMap M ((l : ℝ)+1) (by positivity) j).le_opNorm u).trans
    (mul_le_mul_of_nonneg_right (finiteCutoffTranslationDerivativeMap_norm M ((l : ℝ)+1) (by positivity) j)
      (norm_nonneg u))

/-- Spatial cutoff converges in the COMPLETE actual alpha graph to the
finite-sector truncation. No ambient L²-only convergence is substituted. -/
theorem spatialCutoffMomentumNumberGraph_tendsto (b : HilbertBasis J ℂ OneBoson)
    (α : ℝ) (M : ℕ) (u : AlphaMomentumNumberGraph b α) :
    Tendsto (fun l : ℕ => spatialCutoffMomentumNumberGraph b α M ((l : ℝ)+1) (by positivity) u)
      atTop (𝓝 (alphaMomentumNumberGraphCutoff b α M u)) := by
  let x := Spatial.Operators.graphInclusion (alphaJointMomentumNumber b α) (alphaJointMomentumNumber_closed b α) u
  let v := Spatial.Operators.graphAction (alphaJointMomentumNumber b α) (alphaJointMomentumNumber_closed b α) u
  have hi (i : Fin 3 ⊕ Unit) :
      Tendsto (fun l : ℕ => finiteCutoffGraphAction M ((l : ℝ)+1) (by positivity) x v i)
        atTop (𝓝 (cutoff Sector M (v i))) := by
    cases i with
    | inl j =>
      have h := (finiteConfigurationCutoffMap_tendsto M (v (.inl j))).add
        ((finiteCutoffTranslationDerivativeMap_tendsto M j x).const_smul Complex.I)
      simpa only [finiteCutoffGraphAction,PiLp.toLp_apply,smul_zero,add_zero] using h
    | inr k => exact finiteConfigurationCutoffMap_tendsto M (v (.inr k))
  have ha : Tendsto (fun l : ℕ => finiteCutoffGraphAction M ((l : ℝ)+1) (by positivity) x v)
      atTop (𝓝 (WithLp.toLp 2 (fun i => cutoff Sector M (v i)))) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 3 ⊕ Unit => BosonicFockSpace)).continuousAt.tendsto.comp
      (tendsto_pi_nhds.mpr hi)
  apply tendsto_subtype_rng.mpr
  exact (WithLp.prodContinuousLinearEquiv 2 ℂ BosonicFockSpace
    (PiLp 2 (fun _ : Fin 3 ⊕ Unit => BosonicFockSpace))).symm.continuous.continuousAt.tendsto.comp
      ((finiteConfigurationCutoffMap_tendsto M x).prodMk_nhds ha)

end Spatial.Bosons

end
end

section

/-! Smooth compact finite-sector density in the actual complete physical
momentum/number graph, assembled from the verified three approximation steps. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ENNReal Classical ContDiff
namespace Spatial.Bosons
variable {J : Type*}

/-- This is a property of the original Fock vector and its original
symmetric-sector kernels, not a replacement carrier. -/
def HasSmoothCompactFiniteSectors (u : BosonicFockSpace) : Prop :=
  ∃ M : ℕ, (∀ n, M < n → u n = 0) ∧
    ∀ n, HasSmoothCompactSectorRepresentative n (u n)

theorem finiteCutoff_mollified_smoothCompact (M : ℕ) (R : ℝ) (hR : 0 < R)
    (l : ℕ) (u : BosonicFockSpace) :
    HasSmoothCompactFiniteSectors (finiteConfigurationCutoffMap M R (fockConfigurationMollification l u)) := by
  rw [finiteConfigurationCutoffMap_eq]
  refine ⟨M,?_,?_⟩
  · intro n hn
    rw [cutoff_apply,ite_eq_right (Nat.not_le.mpr hn)]
  · intro n
    rw [cutoff_apply]
    by_cases hn : n ≤ M
    · rw [ite_eq_left hn]
      exact configurationCutoff_mollification_smooth_compact n R hR
        ((l : ℝ)+1)⁻¹ (by positivity) (u n)
    · rw [ite_eq_right hn]
      refine ⟨0,contDiff_const,HasCompactSupport.zero,?_⟩
      simp only [map_zero]
      exact Lp.coeFn_zero ℂ 2 (sectorMeasure n)

/-- The fiber part of CommonSmoothFormCore: approximation in the whole
complete alpha graph, hence simultaneously in ambient norm, total momentum
and the exact alpha-scaled original number-half norm. -/
theorem exists_smoothCompactMomentumNumber_approximation (b : HilbertBasis J ℂ OneBoson)
    (α : ℝ) (u : AlphaMomentumNumberGraph b α) (δ : ℝ) (hδ : 0 < δ) :
    ∃ v : AlphaMomentumNumberGraph b α,
      HasSmoothCompactFiniteSectors
        (Spatial.Operators.graphInclusion (alphaJointMomentumNumber b α) (alphaJointMomentumNumber_closed b α) v) ∧
      dist v u < δ := by
  have ht : 0 < δ/3 := by positivity
  obtain ⟨l,hl⟩ := (Metric.tendsto_nhds.mp (mollifiedMomentumNumberGraph_tendsto b α u) (δ/3) ht).exists
  let w := mollifiedMomentumNumberGraph b α l u
  obtain ⟨M,hM⟩ := (Metric.tendsto_nhds.mp (alphaMomentumNumber_cutoff_tendsto b α w) (δ/3) ht).exists
  obtain ⟨k,hk⟩ := (Metric.tendsto_nhds.mp (spatialCutoffMomentumNumberGraph_tendsto b α M w) (δ/3) ht).exists
  let v := spatialCutoffMomentumNumberGraph b α M ((k : ℝ)+1) (by positivity) w
  refine ⟨v,?_,?_⟩
  · exact finiteCutoff_mollified_smoothCompact M ((k : ℝ)+1) (by positivity) l
      (Spatial.Operators.graphInclusion (alphaJointMomentumNumber b α) (alphaJointMomentumNumber_closed b α) u)
  · have hd := dist_triangle v (alphaMomentumNumberGraphCutoff b α M w) u
    have hw := dist_triangle (alphaMomentumNumberGraphCutoff b α M w) w u
    change dist w u < δ/3 at hl
    change dist (alphaMomentumNumberGraphCutoff b α M w) w < δ/3 at hM
    change dist v (alphaMomentumNumberGraphCutoff b α M w) < δ/3 at hk
    linarith

theorem dense_smoothCompactMomentumNumber (b : HilbertBasis J ℂ OneBoson) (α : ℝ) :
    Dense {u : AlphaMomentumNumberGraph b α | HasSmoothCompactFiniteSectors
      (Spatial.Operators.graphInclusion (alphaJointMomentumNumber b α) (alphaJointMomentumNumber_closed b α) u)} := by
  intro u
  rw [Metric.mem_closure_iff]
  intro δ hδ
  obtain ⟨v,hv,hd⟩ := exists_smoothCompactMomentumNumber_approximation b α u δ hδ
  exact ⟨v,hv,by simpa only [dist_comm] using hd⟩

end Spatial.Bosons

end
end

section

/-! Refinement of the existing full-space smooth-product graph core by
smooth compact phonon-sector representatives. Existing electron derivative
and free-graph density proofs are reused. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ENNReal Classical ContDiff
namespace Spatial.Bosons

def smoothCompactProductGraphCore : Submodule ℂ FreeGraphDomain :=
  Submodule.span ℂ {z | ∃ (φ : Spatial.Analysis.SmoothScalarTest) (v : BosonicFockSpace)
    (hv : v ∈ finiteSectorDomain Sector), HasSmoothCompactFiniteSectors v ∧
    z = smoothProductSmoothInput φ v hv}

theorem smoothCompactProductGraphInput_mem (φ : Spatial.Analysis.SmoothScalarTest)
    (v : BosonicFockSpace) (hv : v ∈ finiteSectorDomain Sector) (hs : HasSmoothCompactFiniteSectors v) :
    smoothProductSmoothInput φ v hv ∈ smoothCompactProductGraphCore :=
  Submodule.subset_span ⟨φ,v,hv,hs,rfl⟩

private theorem smoothCompact_single (n : ℕ) (v : Sector n)
    (hv : HasSmoothCompactSectorRepresentative n v) : HasSmoothCompactFiniteSectors (lp.single 2 n v) := by
  refine ⟨n,?_,?_⟩
  · intro m hm
    exact lp.single_apply_ne 2 n v (ne_of_gt hm)
  · intro m
    by_cases hm : m = n
    · subst m
      rw [lp.single_apply_self]
      exact hv
    · rw [lp.single_apply_ne 2 n v hm]
      refine ⟨0,contDiff_const,HasCompactSupport.zero,?_⟩
      simp only [map_zero]
      exact Lp.coeFn_zero ℂ 2 (sectorMeasure m)

/-- Approximation in the electron graph, with compact
phonon representatives carried unchanged through the approximation. -/
private theorem smoothCompactProductGraphInput_mem_closure
    (γ : (Spatial.Analysis.absoluteMomentumPower (H := ℂ) 2).domain)
    (v : (shiftedNumberPower Sector 1).domain) (hv : v.val ∈ finiteSectorDomain Sector)
    (hs : HasSmoothCompactFiniteSectors v.val) :
    smoothProductGraphInput γ v ∈ smoothCompactProductGraphCore.topologicalClosure := by
  change smoothProductGraphInput γ v ∈ closure (smoothCompactProductGraphCore : Set FreeGraphDomain)
  rw [Metric.mem_closure_iff]
  intro ε hε
  let K : ℝ := ‖v.val‖+‖shiftedNumberPower Sector 1 v‖+1
  have hK : 0 < K := by dsimp [K]; positivity
  obtain ⟨φ,η,hη,herr⟩ := Spatial.Analysis.smoothCore_square_graph_dense γ (ε/K) (div_pos hε hK)
  have hy : smoothProductGraphInput η v = smoothProductSmoothInput φ v.val hv := by
    apply Subtype.ext
    exact congrArg (fun f : Spatial.OnePhonon => (ContinuousLinearMap.toSpanSingleton ℂ v.val).compLp f) hη
  refine ⟨smoothProductGraphInput η v,hy.symm ▸ smoothCompactProductGraphInput_mem φ v.val hv hs,?_⟩
  rw [dist_eq_norm]
  have hb := smoothProductGraphInput_distance γ η v
  rw [norm_sub_rev γ.val η.val,
    norm_sub_rev (Spatial.Analysis.absoluteMomentumPower 2 γ) (Spatial.Analysis.absoluteMomentumPower 2 η)] at hb
  have hsmall := mul_lt_mul_of_pos_right herr hK
  rw [div_mul_cancel₀ ε (ne_of_gt hK)] at hsmall
  dsimp [K] at hsmall
  nlinarith [norm_nonneg (η.val-γ.val),
    norm_nonneg (Spatial.Analysis.absoluteMomentumPower 2 η-Spatial.Analysis.absoluteMomentumPower 2 γ),
    mul_nonneg (norm_nonneg (η.val-γ.val)) (norm_nonneg v.val),
    mul_nonneg (norm_nonneg (Spatial.Analysis.absoluteMomentumPower 2 η-Spatial.Analysis.absoluteMomentumPower 2 γ))
      (norm_nonneg (shiftedNumberPower Sector 1 v))]

/-- Only a fixed-sector continuous map is needed to refine the product
core. The original weighted-domain isometry gives its continuity directly. -/
private theorem smoothProductReciprocalGraph_continuous (n : ℕ) (g : Spatial.OnePhonon) :
    Continuous (smoothProductReciprocalGraph n g) := by
  let T : Sector n →L[ℂ] Lp (Sector n) 2 (volume : Measure Spatial.EuclideanSpace3) :=
    (((ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] Sector n →L[ℂ] Sector n).flip.compLpL₂ 2 volume).flip g)
  let e := Spatial.HilbertSpace.weightedDomainIsometry freeGraphWeightedGraph
  have hc : Continuous (fun v : Sector n => e.symm (lp.single 2 n (T v))) :=
    e.symm.continuous.comp ((lp.singleContinuousLinearMap ℂ
      (fun n => Lp (Sector n) 2 (volume : Measure Spatial.EuclideanSpace3)) 2 n).continuous.comp T.continuous)
  have he : (fun v : Sector n => e.symm (lp.single 2 n (T v))) = smoothProductReciprocalGraph n g := by
    funext v
    exact smoothProduct_inverse_single n g v
  rw [he] at hc
  exact hc

/-- The refined core is dense even in the existing stronger free graph. -/
theorem smoothCompactProductGraphCore_closure : smoothCompactProductGraphCore.topologicalClosure = ⊤ := by
  apply smoothProduct_graph_closed_criterion _ smoothCompactProductGraphCore.isClosed_topologicalClosure
  intro n A hA hf v
  let g : Spatial.OnePhonon := indicatorConstLp 2 hA hf (1 : ℂ)
  have hi : (ContinuousLinearMap.toSpanSingleton ℂ v).compLp g = indicatorConstLp 2 hA hf v := by
    simpa only [g,ContinuousLinearMap.toSpanSingleton_apply,one_smul] using
      compLp_indicatorConst volume hA hf (ContinuousLinearMap.toSpanSingleton ℂ v) (1 : ℂ)
  rw [← hi,smoothProduct_inverse_single]
  have hclosed : IsClosed {w : Sector n | smoothProductReciprocalGraph n g w ∈
      smoothCompactProductGraphCore.topologicalClosure} :=
    smoothCompactProductGraphCore.isClosed_topologicalClosure.preimage
      (smoothProductReciprocalGraph_continuous n g)
  apply closure_minimal (t := {w : Sector n | smoothProductReciprocalGraph n g w ∈
    smoothCompactProductGraphCore.topologicalClosure}) ?_ hclosed (dense_smoothCompactSector n v)
  intro w hw
  exact smoothCompactProductGraphInput_mem_closure
    ⟨smoothProductReciprocalScalar n g,smoothProductReciprocalScalar_mem n g⟩
    ⟨lp.single 2 n w,(finiteSectorDomain_le Sector (fun n => ((n : ℝ)+1)^(1 : ℝ)))
      (smoothProduct_single_finite n w)⟩ (smoothProduct_single_finite n w) (smoothCompact_single n w hw)

theorem smoothCompactProductGraphCore_dense : Dense (smoothCompactProductGraphCore : Set FreeGraphDomain) := by
  intro u
  change u ∈ smoothCompactProductGraphCore.topologicalClosure
  rw [smoothCompactProductGraphCore_closure]
  trivial

def smoothCompactProductFormCore : Submodule ℂ FreeFormDomain :=
  smoothCompactProductGraphCore.map smoothProductGraphToFormMap.toLinearMap

/-- The exact original free FORM graph is approximated by these same
compact products. This reuses the form cutoffs and graph-to-form bound. -/
theorem smoothCompactProductFormCore_dense : Dense (smoothCompactProductFormCore : Set FreeFormDomain) := by
  intro u
  change u ∈ smoothCompactProductFormCore.topologicalClosure
  apply smoothCompactProductFormCore.isClosed_topologicalClosure.mem_of_tendsto (freeFormCutoff_tendsto u)
  apply Eventually.of_forall
  intro m
  obtain ⟨v,hv,ht⟩ := mem_closure_iff_seq_limit.mp
    (smoothCompactProductGraphCore_dense (smoothProductFormCutoffGraph m u))
  have hlim := smoothProductGraphToFormMap.continuous.continuousAt.tendsto.comp ht
  rw [smoothProductFormCutoffGraph_form] at hlim
  apply mem_closure_of_tendsto hlim
  apply Eventually.of_forall
  intro k
  exact ⟨v k,hv k,rfl⟩

end Spatial.Bosons

end
end
