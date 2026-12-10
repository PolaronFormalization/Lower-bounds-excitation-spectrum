import ExcitationLowerBound.Electron.Localization.ElectronLocalizationKineticCenterLimit
import StrongCoupling.Spatial.Analysis.SmoothTestDensity
import StrongCoupling.Spatial.Fourier.DistinguishedCoordinate

/-!
# Electron Localization Coordinates
-/

section

/-! The original electron localization, as an L² function of centers with
values in ElectronPhononSpace. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace Spatial.Analysis

private def centerMassJointValue (L : ℝ) (w : Spatial.Bosons.ElectronPhononSpace)
    (p : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3) :
    Spatial.Bosons.BosonicFockSpace :=
  (electronLocalizationCoefficient L p.1 p.2 : ℂ) • w p.2

private lemma centerMassJointValue_memLp (L : ℝ) (hL : 0 < L)
    (w : Spatial.Bosons.ElectronPhononSpace) :
    MemLp (centerMassJointValue L w) 2
      ((volume : Measure Spatial.EuclideanSpace3).prod volume) := by
  have hc : StronglyMeasurable (fun p : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3 =>
      (electronLocalizationCoefficient L p.1 p.2 : ℂ)) :=
    (Complex.continuous_ofReal.comp (electronLocalizationCoefficient_continuous L)).stronglyMeasurable
  have hw : StronglyMeasurable (fun p : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3 => w p.2) :=
    (Lp.stronglyMeasurable w).comp_measurable measurable_snd
  have hsm : AEStronglyMeasurable (centerMassJointValue L w)
      ((volume : Measure Spatial.EuclideanSpace3).prod volume) := (hc.smul hw).aestronglyMeasurable
  have hi : Integrable (fun p : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3 =>
      ‖centerMassJointValue L w p‖ ^ 2)
      ((volume : Measure Spatial.EuclideanSpace3).prod volume) := by
    convert electronLocalization_mass_integrable L hL w using 1
    funext p
    simp only [centerMassJointValue, norm_smul, Complex.norm_real,
      Real.norm_eq_abs, mul_pow, sq_abs]
  exact (memLp_two_iff_integrable_sq_norm hsm).mpr hi

/-- The actual original-space localized vector as a center-indexed L² class. -/
def electronLocalizationCenterMass (L : ℝ) (hL : 0 < L)
    (w : Spatial.Bosons.ElectronPhononSpace) :
    Lp Spatial.Bosons.ElectronPhononSpace 2 (volume : Measure Spatial.EuclideanSpace3) :=
  (Spatial.Bosons.productUnitary
    (E := Spatial.Bosons.BosonicFockSpace)
    (volume : Measure Spatial.EuclideanSpace3)
    (volume : Measure Spatial.EuclideanSpace3)).symm
      ((centerMassJointValue_memLp L hL w).toLp (centerMassJointValue L w))

/-- The center-L² class has precisely the existing localization CLM as its
a.e. fiber. -/
theorem electronLocalizationCenterMass_ae (L : ℝ) (hL : 0 < L)
    (w : Spatial.Bosons.ElectronPhononSpace) :
    ∀ᵐ y ∂(volume : Measure Spatial.EuclideanSpace3),
      electronLocalizationCenterMass L hL w y = electronLocalization L y w := by
  let d := electronLocalizationCenterMass L hL w
  have hsec := Spatial.Bosons.productUnitary_sections
    (E := Spatial.Bosons.BosonicFockSpace)
    (volume : Measure Spatial.EuclideanSpace3)
    (volume : Measure Spatial.EuclideanSpace3) d
  have hjoint := (centerMassJointValue_memLp L hL w).coeFn_toLp
  have hsections := Measure.ae_ae_of_ae_prod hjoint
  filter_upwards [hsec, hsections] with y hy hky
  have hp : Spatial.Bosons.productUnitary
      (E := Spatial.Bosons.BosonicFockSpace)
      (volume : Measure Spatial.EuclideanSpace3)
      (volume : Measure Spatial.EuclideanSpace3) d =
      (centerMassJointValue_memLp L hL w).toLp (centerMassJointValue L w) := by
    exact LinearIsometryEquiv.apply_symm_apply _ _
  apply Lp.ext
  filter_upwards [hy, hky, electronLocalization_ae L y w] with x h₁ h₂ h₃
  rw [hp] at h₁
  exact h₁.symm.trans (h₂.trans h₃.symm)

/-- Original mass resolution makes the center map an isometry in norm. -/
theorem electronLocalizationCenterMass_norm_sq (L : ℝ) (hL : 0 < L)
    (w : Spatial.Bosons.ElectronPhononSpace) :
    ‖electronLocalizationCenterMass L hL w‖ ^ 2 = ‖w‖ ^ 2 := by
  rw [l2_norm_sq (𝕜 := ℂ)]
  have heq := electronLocalizationCenterMass_ae L hL w
  rw [integral_congr_ae (heq.mono (fun y hy => congrArg (fun t : Spatial.Bosons.ElectronPhononSpace => ‖t‖ ^ 2) hy))]
  exact (electronLocalization_mass_resolution L hL w).2

/-- Localization is linear as an L² function of centers. -/
theorem electronLocalizationCenterMass_sub (L : ℝ) (hL : 0 < L)
    (u v : Spatial.Bosons.ElectronPhononSpace) :
    electronLocalizationCenterMass L hL (u-v) =
      electronLocalizationCenterMass L hL u - electronLocalizationCenterMass L hL v := by
  apply Lp.ext
  filter_upwards [electronLocalizationCenterMass_ae L hL (u-v),
    electronLocalizationCenterMass_ae L hL u,
    electronLocalizationCenterMass_ae L hL v,
    Lp.coeFn_sub (electronLocalizationCenterMass L hL u)
      (electronLocalizationCenterMass L hL v)] with y h₁ h₂ h₃ hsub
  rw [h₁, hsub, Pi.sub_apply, h₂, h₃]
  exact (electronLocalization L y).map_sub u v

/-- Norm isometry of the original center-localization map. -/
theorem electronLocalizationCenterMass_norm (L : ℝ) (hL : 0 < L)
    (w : Spatial.Bosons.ElectronPhononSpace) :
    ‖electronLocalizationCenterMass L hL w‖ = ‖w‖ := by
  have h := electronLocalizationCenterMass_norm_sq L hL w
  nlinarith [norm_nonneg (electronLocalizationCenterMass L hL w), norm_nonneg w]

/-- The original center-L² localization respects physical L² limits. -/
theorem electronLocalizationCenterMass_tendsto (L : ℝ) (hL : 0 < L)
    {v : ℕ → Spatial.Bosons.ElectronPhononSpace}
    {u : Spatial.Bosons.ElectronPhononSpace}
    (h : Tendsto v atTop (𝓝 u)) :
    Tendsto (fun n => electronLocalizationCenterMass L hL (v n)) atTop
      (𝓝 (electronLocalizationCenterMass L hL u)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have h₀ := tendsto_iff_norm_sub_tendsto_zero.mp h
  convert h₀ using 1
  funext n
  rw [← electronLocalizationCenterMass_sub, electronLocalizationCenterMass_norm]

end Spatial.Analysis

end
end

section

/-! The localized original electron–phonon vector lies in each actual momentum
graph at almost every center for every finite-energy form input. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace Spatial.Analysis
open Spatial.Bosons

/-- Closed-graph extension of the finite-form center derivative to the actual
free-form domain. This has no UV or interaction transport premise. -/
theorem electronLocalization_form_center_momentum_graph (L : ℝ) (hL : 0 < L)
    (j : Fin 3) (u : FreeFormDomain) :
    ∃ d : Lp ElectronPhononSpace 2 (volume : Measure Spatial.EuclideanSpace3),
      ∀ᵐ y ∂(volume : Measure Spatial.EuclideanSpace3),
        (electronLocalization L y u.val, (-Complex.I) • d y) ∈
          (momentumOperator (H := BosonicFockSpace) j).graph := by
  obtain ⟨v, hv, hlim⟩ := smoothFiniteFormCore_sequence u
  obtain ⟨d, hdlim⟩ := electronLocalizationFiniteFormCenterDerivative_limit L hL j v u hv hlim
  let dn : ℕ → Lp ElectronPhononSpace 2 (volume : Measure Spatial.EuclideanSpace3) :=
    fun n => electronLocalizationFiniteFormCenterDerivative L hL j (v n) (hv n)
  have hunder : Tendsto (fun n => (v n).val) atTop (𝓝 u.val) := by
    have ht := (freeFormDomainInclusion.continuous.tendsto u).comp hlim
    change Tendsto (fun n => freeFormDomainInclusion (v n)) atTop
      (𝓝 (freeFormDomainInclusion u)) at ht
    simpa only [freeFormDomainInclusion_apply] using ht
  have ha : Tendsto (fun n => electronLocalizationCenterMass L hL (v n).val) atTop
      (𝓝 (electronLocalizationCenterMass L hL u.val)) :=
    electronLocalizationCenterMass_tendsto L hL hunder
  have hb : Tendsto (fun n => (-Complex.I) • dn n) atTop (𝓝 ((-Complex.I) • d)) :=
    hdlim.const_smul (-Complex.I)
  have hg (n : ℕ) : ∀ᵐ y ∂(volume : Measure Spatial.EuclideanSpace3),
      (electronLocalizationCenterMass L hL (v n).val y,
        ((-Complex.I) • dn n) y) ∈
          (momentumOperator (H := BosonicFockSpace) j).graph := by
    filter_upwards [electronLocalizationCenterMass_ae L hL (v n).val,
      electronLocalizationFiniteFormCenterDerivative_graph_ae L hL j (v n) (hv n),
      Lp.coeFn_smul (-Complex.I) (dn n)] with y hm hgraph hs
    rw [hm, hs, Pi.smul_apply]
    exact hgraph
  have hclosed := electronLocalization_center_L2_graph_closed j ha hb hg
  refine ⟨d, ?_⟩
  filter_upwards [hclosed, electronLocalizationCenterMass_ae L hL u.val,
    Lp.coeFn_smul (-Complex.I) d] with y hgraph hm hs
  rw [hm, hs, Pi.smul_apply] at hgraph
  exact hgraph

end Spatial.Analysis

end
end

section

/-! Exact integrated coordinate kinetic IMS for every actual free-form-domain
state, with the center derivative constructed in original ElectronPhononSpace. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace Spatial.Analysis
open Spatial.Bosons

private def fullIMSMomentumInput (j : Fin 3) (u : FreeFormDomain) :
    (momentumOperator (H := BosonicFockSpace) j).domain :=
  ⟨u.val, (electronLocalization_form_momentum_domination j u).choose⟩

private lemma fullIMSMomentumInput_action_sub (j : Fin 3) (u v : FreeFormDomain) :
    momentumOperator (H := BosonicFockSpace) j (fullIMSMomentumInput j (u-v)) =
      momentumOperator (H := BosonicFockSpace) j (fullIMSMomentumInput j u) -
        momentumOperator (H := BosonicFockSpace) j (fullIMSMomentumInput j v) := by
  let A := momentumOperator (H := BosonicFockSpace) j
  have h : fullIMSMomentumInput j (u-v) =
      fullIMSMomentumInput j u - fullIMSMomentumInput j v := by
    apply Subtype.ext
    rfl
  rw [h]
  exact A.toFun.map_sub _ _

private lemma fullIMSMomentumInput_action_bound (j : Fin 3) (u : FreeFormDomain) :
    ‖momentumOperator (H := BosonicFockSpace) j (fullIMSMomentumInput j u)‖ ≤ ‖u‖ := by
  have h₁ := (electronLocalization_form_momentum_domination j u).choose_spec
  have h₂ := freeForm_norm_identity u
  have h₂' : ‖freeMomentumModulus
      ⟨u.val, freeForm_momentum_mem (show freeFormOperator.domain from u)⟩‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    dsimp only at h₂
    nlinarith [sq_nonneg ‖u.val‖,
      sq_nonneg ‖freeRootNumber
        ⟨u.val, freeForm_rootNumber_mem (show freeFormOperator.domain from u)⟩‖]
  have hnorm : ‖freeMomentumModulus
      ⟨u.val, freeForm_momentum_mem (show freeFormOperator.domain from u)⟩‖ ≤ ‖u‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h₂'
  exact h₁.trans hnorm

private lemma fullIMSMomentumInput_action_tendsto (j : Fin 3)
    {v : ℕ → FreeFormDomain} {u : FreeFormDomain}
    (h : Tendsto v atTop (𝓝 u)) :
    Tendsto (fun n => momentumOperator (H := BosonicFockSpace) j
      (fullIMSMomentumInput j (v n))) atTop
      (𝓝 (momentumOperator (H := BosonicFockSpace) j (fullIMSMomentumInput j u))) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hzero := tendsto_iff_norm_sub_tendsto_zero.mp h
  have hb (n : ℕ) :
      ‖momentumOperator (H := BosonicFockSpace) j (fullIMSMomentumInput j (v n)) -
        momentumOperator (H := BosonicFockSpace) j (fullIMSMomentumInput j u)‖ ≤ ‖v n-u‖ := by
    rw [← fullIMSMomentumInput_action_sub]
    exact fullIMSMomentumInput_action_bound j (v n-u)
  exact squeeze_zero (fun _ => norm_nonneg _) hb hzero

/-- The exact outer integrated coordinate kinetic IMS on the original
ElectronPhononSpace for every free-form-domain vector. -/
theorem electronLocalization_form_center_kinetic_IMS (L : ℝ) (hL : 0 < L)
    (j : Fin 3) (u : FreeFormDomain) :
    ∃ d : Lp ElectronPhononSpace 2 (volume : Measure Spatial.EuclideanSpace3),
      (∀ᵐ y ∂(volume : Measure Spatial.EuclideanSpace3),
        (electronLocalization L y u.val, (-Complex.I) • d y) ∈
          (momentumOperator (H := BosonicFockSpace) j).graph) ∧
      ‖d‖ ^ 2 =
        ‖momentumOperator (H := BosonicFockSpace) j (fullIMSMomentumInput j u)‖ ^ 2 +
        (L⁻¹ ^ 2 * ∫ z, electronLocalizationProfileDerivative j z ^ 2 ∂volume) * ‖u.val‖ ^ 2 := by
  obtain ⟨v, hv, hlim⟩ := smoothFiniteFormCore_sequence u
  obtain ⟨d, hdlim⟩ := electronLocalizationFiniteFormCenterDerivative_limit L hL j v u hv hlim
  let dn : ℕ → Lp ElectronPhononSpace 2 (volume : Measure Spatial.EuclideanSpace3) :=
    fun n => electronLocalizationFiniteFormCenterDerivative L hL j (v n) (hv n)
  have hunder : Tendsto (fun n => (v n).val) atTop (𝓝 u.val) := by
    have ht := (freeFormDomainInclusion.continuous.tendsto u).comp hlim
    change Tendsto (fun n => freeFormDomainInclusion (v n)) atTop
      (𝓝 (freeFormDomainInclusion u)) at ht
    simpa only [freeFormDomainInclusion_apply] using ht
  have ha : Tendsto (fun n => electronLocalizationCenterMass L hL (v n).val) atTop
      (𝓝 (electronLocalizationCenterMass L hL u.val)) :=
    electronLocalizationCenterMass_tendsto L hL hunder
  have hb : Tendsto (fun n => (-Complex.I) • dn n) atTop (𝓝 ((-Complex.I) • d)) :=
    hdlim.const_smul (-Complex.I)
  have hg (n : ℕ) : ∀ᵐ y ∂(volume : Measure Spatial.EuclideanSpace3),
      (electronLocalizationCenterMass L hL (v n).val y,
        ((-Complex.I) • dn n) y) ∈
          (momentumOperator (H := BosonicFockSpace) j).graph := by
    filter_upwards [electronLocalizationCenterMass_ae L hL (v n).val,
      electronLocalizationFiniteFormCenterDerivative_graph_ae L hL j (v n) (hv n),
      Lp.coeFn_smul (-Complex.I) (dn n)] with y hm hgraph hs
    rw [hm, hs, Pi.smul_apply]
    exact hgraph
  have hclosed := electronLocalization_center_L2_graph_closed j ha hb hg
  have hgraph : ∀ᵐ y ∂(volume : Measure Spatial.EuclideanSpace3),
      (electronLocalization L y u.val, (-Complex.I) • d y) ∈
        (momentumOperator (H := BosonicFockSpace) j).graph := by
    filter_upwards [hclosed, electronLocalizationCenterMass_ae L hL u.val,
      Lp.coeFn_smul (-Complex.I) d] with y hgr hm hs
    rw [hm, hs, Pi.smul_apply] at hgr
    exact hgr
  refine ⟨d, hgraph, ?_⟩
  have hMom := fullIMSMomentumInput_action_tendsto j hlim
  have hnormD : Tendsto (fun n => ‖dn n‖ ^ 2) atTop (𝓝 (‖d‖ ^ 2)) :=
    ((continuous_norm.pow 2).tendsto d).comp hdlim
  have hnormM : Tendsto (fun n => ‖momentumOperator (H := BosonicFockSpace) j
      (fullIMSMomentumInput j (v n))‖ ^ 2) atTop
      (𝓝 (‖momentumOperator (H := BosonicFockSpace) j
        (fullIMSMomentumInput j u)‖ ^ 2)) :=
    ((continuous_norm.pow 2).tendsto _).comp hMom
  have hnormU : Tendsto (fun n => ‖(v n).val‖ ^ 2) atTop (𝓝 (‖u.val‖ ^ 2)) :=
    ((continuous_norm.pow 2).tendsto _).comp hunder
  let C : ℝ := L⁻¹ ^ 2 * ∫ z, electronLocalizationProfileDerivative j z ^ 2 ∂volume
  have hR : Tendsto (fun n =>
      ‖momentumOperator (H := BosonicFockSpace) j (fullIMSMomentumInput j (v n))‖ ^ 2 +
        C * ‖(v n).val‖ ^ 2) atTop
      (𝓝 (‖momentumOperator (H := BosonicFockSpace) j
        (fullIMSMomentumInput j u)‖ ^ 2 + C * ‖u.val‖ ^ 2)) :=
    hnormM.add (hnormU.const_mul C)
  have heq (n : ℕ) : ‖dn n‖ ^ 2 =
      ‖momentumOperator (H := BosonicFockSpace) j
        (fullIMSMomentumInput j (v n))‖ ^ 2 + C * ‖(v n).val‖ ^ 2 :=
    electronLocalizationFiniteFormCenterDerivative_norm_sq_any L hL j (v n) (hv n)
      (fullIMSMomentumInput j (v n)).property
  exact tendsto_nhds_unique (hnormD.congr' (Eventually.of_forall heq)) hR

/-- The full-domain IMS identity with any actual coordinate momentum-domain
witness; its value is independent of that proof. -/
theorem electronLocalization_form_center_kinetic_IMS_any (L : ℝ) (hL : 0 < L)
    (j : Fin 3) (u : FreeFormDomain)
    (hj : u.val ∈ (momentumOperator (H := BosonicFockSpace) j).domain) :
    ∃ d : Lp ElectronPhononSpace 2 (volume : Measure Spatial.EuclideanSpace3),
      (∀ᵐ y ∂(volume : Measure Spatial.EuclideanSpace3),
        (electronLocalization L y u.val, (-Complex.I) • d y) ∈
          (momentumOperator (H := BosonicFockSpace) j).graph) ∧
      ‖d‖ ^ 2 =
        ‖momentumOperator (H := BosonicFockSpace) j ⟨u.val, hj⟩‖ ^ 2 +
        (L⁻¹ ^ 2 * ∫ z, electronLocalizationProfileDerivative j z ^ 2 ∂volume) * ‖u.val‖ ^ 2 := by
  obtain ⟨d, hgraph, hnorm⟩ := electronLocalization_form_center_kinetic_IMS L hL j u
  have heq := (momentumOperator (H := BosonicFockSpace) j).mem_graph_snd_inj
    ((momentumOperator (H := BosonicFockSpace) j).mem_graph (fullIMSMomentumInput j u))
    ((momentumOperator (H := BosonicFockSpace) j).mem_graph ⟨u.val, hj⟩) rfl
  refine ⟨d, hgraph, ?_⟩
  rw [heq] at hnorm
  exact hnorm

end Spatial.Analysis

end
end

section

/-! The three actual electron momentum-coordinate IMS identities, aggregated
with one common almost-everywhere set of localization centers. -/
noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

/-- The exact outer integrated three-coordinate kinetic IMS on the original
electron–phonon free-form domain. -/
theorem electronLocalization_form_center_kinetic_coordinates (L : ℝ) (hL : 0 < L)
    (u : FreeFormDomain) :
    ∃ d : Fin 3 → Lp ElectronPhononSpace 2 (volume : Measure Spatial.EuclideanSpace3),
      (∀ᵐ y ∂(volume : Measure Spatial.EuclideanSpace3),
        ∀ j : Fin 3,
          (electronLocalization L y u.val, (-Complex.I) • d j y) ∈
            (momentumOperator (H := BosonicFockSpace) j).graph) ∧
      (∑ j : Fin 3, ‖d j‖ ^ 2) =
        (∑ j : Fin 3,
          ‖momentumOperator (H := BosonicFockSpace) j
            ⟨u.val, (electronLocalization_form_momentum_domination j u).choose⟩‖ ^ 2) +
        (L⁻¹ ^ 2 * ∑ j : Fin 3,
          ∫ z, electronLocalizationProfileDerivative j z ^ 2 ∂volume) * ‖u.val‖ ^ 2 := by
  classical
  have h (j : Fin 3) := electronLocalization_form_center_kinetic_IMS_any L hL j u
    (electronLocalization_form_momentum_domination j u).choose
  choose d hgraph hnorm using h
  refine ⟨d, ae_all_iff.mpr hgraph, ?_⟩
  calc
    (∑ j : Fin 3, ‖d j‖ ^ 2) =
        ∑ j : Fin 3,
          (‖momentumOperator (H := BosonicFockSpace) j
            ⟨u.val, (electronLocalization_form_momentum_domination j u).choose⟩‖ ^ 2 +
           (L⁻¹ ^ 2 * ∫ z, electronLocalizationProfileDerivative j z ^ 2 ∂volume) * ‖u.val‖ ^ 2) := by
      apply Finset.sum_congr rfl
      intro j _
      exact hnorm j
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul]
      congr 1
      rw [← Finset.mul_sum]

end Spatial.Analysis

end
end
