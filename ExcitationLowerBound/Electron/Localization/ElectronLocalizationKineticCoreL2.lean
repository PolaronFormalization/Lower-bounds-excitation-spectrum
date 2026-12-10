import ExcitationLowerBound.Electron.Localization.ElectronLocalizationMomentumDomination
import StrongCoupling.Analysis.Sobolev.Limits
import StrongCoupling.Spatial.Analysis.SmoothTestDensity
import StrongCoupling.Spatial.Fourier.DistinguishedCoordinate
import StrongCoupling.Spatial.Operators.SelfAdjointCriterion

/-!
# Electron Localization Kinetic Core L2
-/

section

/-! The accepted finite-product form core converges in each original coordinate
momentum graph, by the exact radial-momentum domination. -/
noncomputable section
open Filter
open scoped Topology
namespace Spatial.Analysis
open Spatial.Bosons

private def electronFormMomentumInput (j : Fin 3) (u : FreeFormDomain) :
    (momentumOperator (H := BosonicFockSpace) j).domain :=
  ⟨u.val, (electronLocalization_form_momentum_domination j u).choose⟩

private lemma electronFormMomentumInput_val (j : Fin 3) (u : FreeFormDomain) :
    (electronFormMomentumInput j u).val = u.val := rfl

private lemma electronFormMomentumInput_action_sub (j : Fin 3) (u v : FreeFormDomain) :
    momentumOperator (H := BosonicFockSpace) j (electronFormMomentumInput j (u-v)) =
      momentumOperator (H := BosonicFockSpace) j (electronFormMomentumInput j u) -
        momentumOperator (H := BosonicFockSpace) j (electronFormMomentumInput j v) := by
  let A := momentumOperator (H := BosonicFockSpace) j
  have h : electronFormMomentumInput j (u-v) =
      electronFormMomentumInput j u - electronFormMomentumInput j v := by
    apply Subtype.ext
    rfl
  rw [h]
  exact A.toFun.map_sub _ _

private lemma electronFormMomentumInput_action_bound (j : Fin 3) (u : FreeFormDomain) :
    ‖momentumOperator (H := BosonicFockSpace) j (electronFormMomentumInput j u)‖ ≤ ‖u‖ := by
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

/-- Exact finite-product sequence from the accepted form core, converging in
all coordinate momentum graph actions of original ElectronPhononSpace. -/
theorem electronLocalization_finiteFormCore_momentum_sequence (u : FreeFormDomain) :
    ∃ v : ℕ → FreeFormDomain,
      (∀ n, v n ∈ smoothFiniteFormCore) ∧
      Tendsto v atTop (𝓝 u) ∧
      ∀ j : Fin 3,
        Tendsto (fun n => momentumOperator (H := BosonicFockSpace) j
          (electronFormMomentumInput j (v n))) atTop
          (𝓝 (momentumOperator (H := BosonicFockSpace) j (electronFormMomentumInput j u))) := by
  obtain ⟨v, hv, hlim⟩ := smoothFiniteFormCore_sequence u
  refine ⟨v, hv, hlim, ?_⟩
  intro j
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hzero : Tendsto (fun n => ‖v n-u‖) atTop (𝓝 0) :=
    (tendsto_iff_norm_sub_tendsto_zero.mp hlim)
  have hb (n : ℕ) :
      ‖momentumOperator (H := BosonicFockSpace) j (electronFormMomentumInput j (v n)) -
        momentumOperator (H := BosonicFockSpace) j (electronFormMomentumInput j u)‖ ≤ ‖v n-u‖ := by
    rw [← electronFormMomentumInput_action_sub]
    exact electronFormMomentumInput_action_bound j (v n-u)
  exact squeeze_zero (fun _ => norm_nonneg _) hb hzero

end Spatial.Analysis

end
end

section

/-! Every vector of the accepted finite-product core has one literal compact
C¹ Fock-valued representative. -/
noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

/-- The accepted finite-product core is contained in the Fock-valued compact
C¹ momentum core used by the exact kinetic IMS calculation. -/
theorem electronLocalization_finiteProductCore_representative
    (u : ElectronPhononSpace) (hu : u ∈ smoothFiniteProductCore) :
    ∃ f : Spatial.EuclideanSpace3 → BosonicFockSpace,
      ∃ hf : ContDiff ℝ 1 f, ∃ hs : HasCompactSupport f,
        u = compactFunctionL2 f hf.continuous hs := by
  induction hu using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨φ, v, hv, rfl⟩ := hw
    let f : Spatial.EuclideanSpace3 → BosonicFockSpace := fun x => φ.value x • v
    have hf : ContDiff ℝ 1 f := by
      exact (φ.smooth.of_le (by simp)).smul contDiff_const
    have hs : HasCompactSupport f := φ.compact.smul_right
    refine ⟨f, hf, hs, ?_⟩
    apply Lp.ext
    filter_upwards [(ContinuousLinearMap.toSpanSingleton ℂ v).coeFn_compLp φ.toL2,
      SmoothScalarTest.toL2_ae φ, compactFunctionL2_ae f hf.continuous hs] with x hx hφ hf₀
    rw [hx, hφ, hf₀]
    rfl
  | zero =>
    let f : Spatial.EuclideanSpace3 → BosonicFockSpace := fun _ => 0
    have hf : ContDiff ℝ 1 f := contDiff_const
    have hs : HasCompactSupport f := HasCompactSupport.zero
    refine ⟨f, hf, hs, ?_⟩
    apply Lp.ext
    filter_upwards [Lp.coeFn_zero BosonicFockSpace 2
      (volume : Measure Spatial.EuclideanSpace3),
      compactFunctionL2_ae f hf.continuous hs] with x hzero hx
    exact hzero.trans (by simpa only [f, Pi.zero_apply] using hx.symm)
  | add x y hx hy ihx ihy =>
    obtain ⟨f, hf, hs, hfx⟩ := ihx
    obtain ⟨g, hg, ht, hgy⟩ := ihy
    let k : Spatial.EuclideanSpace3 → BosonicFockSpace := fun z => f z + g z
    have hk : ContDiff ℝ 1 k := hf.add hg
    have hks : HasCompactSupport k := hs.add ht
    refine ⟨k, hk, hks, ?_⟩
    rw [hfx, hgy]
    apply Lp.ext
    filter_upwards [Lp.coeFn_add (compactFunctionL2 f hf.continuous hs)
      (compactFunctionL2 g hg.continuous ht),
      compactFunctionL2_ae f hf.continuous hs,
      compactFunctionL2_ae g hg.continuous ht,
      compactFunctionL2_ae k hk.continuous hks] with z hsum hf₀ hg₀ hk₀
    rw [hsum]
    change (compactFunctionL2 f hf.continuous hs) z +
      (compactFunctionL2 g hg.continuous ht) z =
      (compactFunctionL2 k hk.continuous hks) z
    rw [hf₀, hg₀, hk₀]
  | smul c x hx ih =>
    obtain ⟨f, hf, hs, hfx⟩ := ih
    let k : Spatial.EuclideanSpace3 → BosonicFockSpace := fun z => c • f z
    have hk : ContDiff ℝ 1 k := hf.const_smul c
    have hks : HasCompactSupport k := by
      apply hs.of_isClosed_subset (isClosed_tsupport _)
      apply closure_minimal _ (isClosed_tsupport f)
      intro z hz
      by_contra hn
      have hfz : f z = 0 := image_eq_zero_of_notMem_tsupport hn
      apply hz
      change c • f z = 0
      rw [hfz, smul_zero]
    refine ⟨k, hk, hks, ?_⟩
    rw [hfx]
    apply Lp.ext
    filter_upwards [Lp.coeFn_smul c (compactFunctionL2 f hf.continuous hs),
      compactFunctionL2_ae f hf.continuous hs,
      compactFunctionL2_ae k hk.continuous hks] with z hsmul hf₀ hk₀
    rw [hsmul, Pi.smul_apply, hf₀, hk₀]

end Spatial.Analysis

end
end

section

/-! The accepted finite-form core inherits the exact original-space compact
kinetic IMS and each localized momentum graph. -/
noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

/-- A finite-form core vector has one literal compact C¹ Fock representative. -/
theorem electronLocalization_finiteFormCore_representative
    (u : FreeFormDomain) (hu : u ∈ smoothFiniteFormCore) :
    ∃ f : Spatial.EuclideanSpace3 → BosonicFockSpace,
      ∃ hf : ContDiff ℝ 1 f, ∃ hs : HasCompactSupport f,
        u.val = compactFunctionL2 f hf.continuous hs := by
  have hcore : freeFormDomainInclusion u ∈ smoothFiniteProductCore := hu
  obtain ⟨f, hf, hs, he⟩ := electronLocalization_finiteProductCore_representative _ hcore
  exact ⟨f, hf, hs, (freeFormDomainInclusion_apply u).symm.trans he⟩

/-- For every center, localization of a finite-form core vector is in the
actual coordinate momentum graph. -/
theorem electronLocalization_finiteFormCore_momentum_graph (L : ℝ)
    (y : Spatial.EuclideanSpace3) (j : Fin 3)
    (u : FreeFormDomain) (hu : u ∈ smoothFiniteFormCore) :
    ∃ d : ElectronPhononSpace,
      (electronLocalization L y u.val, (-Complex.I) • d) ∈
        (momentumOperator (H := BosonicFockSpace) j).graph := by
  obtain ⟨f, hf, hs, he⟩ := electronLocalization_finiteFormCore_representative u hu
  rw [he]
  obtain ⟨d, _, hg⟩ := electronLocalization_compactCore_momentum_graph L y hf hs j
  exact ⟨d, hg⟩

end Spatial.Analysis

end
end

section

/-! Closedness of the original momentum graph after taking an L² limit in the
localization-center variable. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace Spatial.Analysis

/-- A center-indexed L² limit of actual coordinate momentum graph pairs remains
in the original momentum graph at almost every center. -/
theorem electronLocalization_center_L2_graph_closed (j : Fin 3)
    {a b : ℕ → Lp Spatial.Bosons.ElectronPhononSpace 2
      (volume : Measure Spatial.EuclideanSpace3)}
    {u v : Lp Spatial.Bosons.ElectronPhononSpace 2
      (volume : Measure Spatial.EuclideanSpace3)}
    (ha : Tendsto a atTop (𝓝 u)) (hb : Tendsto b atTop (𝓝 v))
    (hg : ∀ n, ∀ᵐ y ∂(volume : Measure Spatial.EuclideanSpace3),
      (a n y, b n y) ∈
        (momentumOperator (H := Spatial.Bosons.BosonicFockSpace) j).graph) :
    ∀ᵐ y ∂(volume : Measure Spatial.EuclideanSpace3),
      (u y, v y) ∈
        (momentumOperator (H := Spatial.Bosons.BosonicFockSpace) j).graph := by
  obtain ⟨σ, hσ, hlim⟩ :=
    StrongCoupling.Analysis.Sobolev.exists_strictMono_tendsto_ae_pair_of_tendsto_L2 ha hb
  have hgraphs : ∀ᵐ y ∂(volume : Measure Spatial.EuclideanSpace3),
      ∀ n, (a (σ n) y, b (σ n) y) ∈
        (momentumOperator (H := Spatial.Bosons.BosonicFockSpace) j).graph :=
    ae_all_iff.mpr (fun n => hg (σ n))
  have hclosed := Spatial.Operators.selfadjoint_closed
    (momentumOperator (H := Spatial.Bosons.BosonicFockSpace) j)
    (momentumOperator_selfadjoint (H := Spatial.Bosons.BosonicFockSpace) j)
  filter_upwards [hlim, hgraphs] with y hy hgy
  exact hclosed.mem_of_tendsto (hy.1.prodMk_nhds hy.2)
    (Eventually.of_forall hgy)

end Spatial.Analysis

end
end

section

/-! The exact compact-core derivative as one center-indexed L² vector,
constructed from the original joint product L² space. -/
noncomputable section
open MeasureTheory Filter
namespace Spatial.Analysis

private def kineticJointValue (L : ℝ) (j : Fin 3)
    (f : Spatial.EuclideanSpace3 → Spatial.Bosons.BosonicFockSpace)
    (p : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3) :
    Spatial.Bosons.BosonicFockSpace :=
  electronLocalizationCoefficient L p.1 p.2 • fderiv ℝ f p.2 (momentumAxis j) +
    electronLocalizationCoefficientDerivative L j p.1 p.2 • f p.2

private lemma kineticJointValue_continuous (L : ℝ) (j : Fin 3)
    {f : Spatial.EuclideanSpace3 → Spatial.Bosons.BosonicFockSpace}
    (hf : ContDiff ℝ 1 f) : Continuous (kineticJointValue L j f) := by
  have hdf : Continuous (fun x => fderiv ℝ f x (momentumAxis j)) :=
    (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hc : Continuous (fun p : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3 =>
      electronLocalizationCoefficient L p.1 p.2) := electronLocalizationCoefficient_continuous L
  have hd : Continuous (fun p : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3 =>
      electronLocalizationCoefficientDerivative L j p.1 p.2) := by
    unfold electronLocalizationCoefficientDerivative
    have harg : Continuous (fun p : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3 =>
        L⁻¹ • (p.2 - p.1)) := by fun_prop
    exact continuous_const.mul ((electronLocalizationProfileDerivative_continuous j).comp harg)
  exact (hc.smul (hdf.comp continuous_snd)).add
    (hd.smul (hf.continuous.comp continuous_snd))

private lemma kineticJointValue_integrable_sq (L : ℝ) (hL : 0 < L) (j : Fin 3)
    {f : Spatial.EuclideanSpace3 → Spatial.Bosons.BosonicFockSpace}
    (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f) :
    Integrable (fun p : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3 =>
      ‖kineticJointValue L j f p‖ ^ 2)
      ((volume : Measure Spatial.EuclideanSpace3).prod volume) := by
  have hdf : Continuous (fun x => fderiv ℝ f x (momentumAxis j)) :=
    (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hds : HasCompactSupport (fun x => fderiv ℝ f x (momentumAxis j)) :=
    hs.fderiv_apply ℝ (momentumAxis j)
  have hdi : Integrable (fun x => ‖fderiv ℝ f x (momentumAxis j)‖ ^ 2) volume :=
    (hdf.norm.pow 2).integrable_of_hasCompactSupport (by
      change HasCompactSupport (fun x => ‖fderiv ℝ f x (momentumAxis j)‖ ^ 2)
      exact hds.comp_left (g := fun v : Spatial.Bosons.BosonicFockSpace => ‖v‖ ^ 2) (by norm_num))
  have hfi : Integrable (fun x => ‖f x‖ ^ 2) volume :=
    (hf.continuous.norm.pow 2).integrable_of_hasCompactSupport (by
      change HasCompactSupport (fun x => ‖f x‖ ^ 2)
      exact hs.comp_left (g := fun v : Spatial.Bosons.BosonicFockSpace => ‖v‖ ^ 2) (by norm_num))
  let C : ℝ := L⁻¹ ^ 2 * ∫ z, electronLocalizationProfileDerivative j z ^ 2 ∂volume
  have hR : Integrable (fun x => ‖fderiv ℝ f x (momentumAxis j)‖ ^ 2 + C * ‖f x‖ ^ 2) volume :=
    hdi.add (hfi.const_mul C)
  have hm : Measurable (fun p : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3 =>
      ‖kineticJointValue L j f p‖ ^ 2) := ((kineticJointValue_continuous L j hf).norm.pow 2).measurable
  have hi (x : Spatial.EuclideanSpace3) :
      (∫⁻ y, ENNReal.ofReal (‖kineticJointValue L j f (y,x)‖ ^ 2) ∂volume) =
        ENNReal.ofReal (‖fderiv ℝ f x (momentumAxis j)‖ ^ 2 + C * ‖f x‖ ^ 2) := by
    obtain ⟨hint, heq⟩ := electronLocalization_kinetic_center_identity L hL j x
      (f x) (fderiv ℝ f x (momentumAxis j))
    change (∫⁻ y, ENNReal.ofReal (‖electronLocalizationCoefficient L y x •
      fderiv ℝ f x (momentumAxis j) + electronLocalizationCoefficientDerivative L j y x • f x‖ ^ 2) ∂volume) = _
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall (fun _ => sq_nonneg _)), heq]
  refine ⟨hm.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall (fun _ => sq_nonneg _))).mpr ?_⟩
  rw [lintegral_prod_symm _ hm.ennreal_ofReal.aemeasurable]
  simp_rw [hi]
  have hC : 0 ≤ C := mul_nonneg (sq_nonneg _)
    (integral_nonneg (fun z => sq_nonneg _))
  exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall (fun x =>
    add_nonneg (sq_nonneg _) (mul_nonneg hC (sq_nonneg _))))).mp hR.hasFiniteIntegral

private lemma kineticJointValue_memLp (L : ℝ) (hL : 0 < L) (j : Fin 3)
    {f : Spatial.EuclideanSpace3 → Spatial.Bosons.BosonicFockSpace}
    (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f) :
    MemLp (kineticJointValue L j f) 2
      ((volume : Measure Spatial.EuclideanSpace3).prod volume) :=
  (memLp_two_iff_integrable_sq_norm
    (kineticJointValue_continuous L j hf).aestronglyMeasurable).mpr
    (kineticJointValue_integrable_sq L hL j hf hs)

/-- The compact-core derivative as an actual L² function of the localization
center, with each fiber an original ElectronPhononSpace vector. -/
def electronLocalizationCoreCenterDerivative (L : ℝ) (hL : 0 < L) (j : Fin 3)
    {f : Spatial.EuclideanSpace3 → Spatial.Bosons.BosonicFockSpace}
    (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f) :
    Lp Spatial.Bosons.ElectronPhononSpace 2 (volume : Measure Spatial.EuclideanSpace3) :=
  (Spatial.Bosons.productUnitary
    (E := Spatial.Bosons.BosonicFockSpace)
    (volume : Measure Spatial.EuclideanSpace3)
    (volume : Measure Spatial.EuclideanSpace3)).symm
      ((kineticJointValue_memLp L hL j hf hs).toLp (kineticJointValue L j f))

/-- The center-indexed derivative is the actual original coordinate momentum
graph output at almost every localization center. -/
theorem electronLocalizationCoreCenterDerivative_graph_ae (L : ℝ) (hL : 0 < L) (j : Fin 3)
    {f : Spatial.EuclideanSpace3 → Spatial.Bosons.BosonicFockSpace}
    (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f) :
    ∀ᵐ y ∂(volume : Measure Spatial.EuclideanSpace3),
      (electronLocalization L y (compactFunctionL2 f hf.continuous hs),
        (-Complex.I) • electronLocalizationCoreCenterDerivative L hL j hf hs y) ∈
        (momentumOperator (H := Spatial.Bosons.BosonicFockSpace) j).graph := by
  let d := electronLocalizationCoreCenterDerivative L hL j hf hs
  have hsec := Spatial.Bosons.productUnitary_sections
    (E := Spatial.Bosons.BosonicFockSpace)
    (volume : Measure Spatial.EuclideanSpace3)
    (volume : Measure Spatial.EuclideanSpace3) d
  have hjoint := (kineticJointValue_memLp L hL j hf hs).coeFn_toLp
  have hsections := Measure.ae_ae_of_ae_prod hjoint
  filter_upwards [hsec, hsections] with y hy hky
  obtain ⟨e, he, hg⟩ := electronLocalization_compactCore_momentum_graph L y hf hs j
  have hp : Spatial.Bosons.productUnitary
      (E := Spatial.Bosons.BosonicFockSpace)
      (volume : Measure Spatial.EuclideanSpace3)
      (volume : Measure Spatial.EuclideanSpace3) d =
      (kineticJointValue_memLp L hL j hf hs).toLp (kineticJointValue L j f) := by
    exact LinearIsometryEquiv.apply_symm_apply _ _
  have hde : d y = e := by
    apply Lp.ext
    filter_upwards [hy, hky, he] with x h₁ h₂ h₃
    rw [hp] at h₁
    exact h₁.symm.trans (h₂.trans h₃.symm)
  rw [hde]
  exact hg

/-- Exact squared norm of the center-indexed compact derivative, in the
original iterated electron–phonon L² space. -/
theorem electronLocalizationCoreCenterDerivative_norm_sq (L : ℝ) (hL : 0 < L) (j : Fin 3)
    {f : Spatial.EuclideanSpace3 → Spatial.Bosons.BosonicFockSpace}
    (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f) :
    ‖electronLocalizationCoreCenterDerivative L hL j hf hs‖ ^ 2 =
      (∫ x, ‖fderiv ℝ f x (momentumAxis j)‖ ^ 2 ∂volume) +
      (L⁻¹ ^ 2 * ∫ z, electronLocalizationProfileDerivative j z ^ 2 ∂volume) *
        ‖compactFunctionL2 f hf.continuous hs‖ ^ 2 := by
  let U := Spatial.Bosons.productUnitary
    (E := Spatial.Bosons.BosonicFockSpace)
    (volume : Measure Spatial.EuclideanSpace3)
    (volume : Measure Spatial.EuclideanSpace3)
  let d := electronLocalizationCoreCenterDerivative L hL j hf hs
  let G := kineticJointValue L j f
  have hG := kineticJointValue_memLp L hL j hf hs
  have hGi := kineticJointValue_integrable_sq L hL j hf hs
  have hnorm : ‖d‖ ^ 2 = ∫ p, ‖G p‖ ^ 2 ∂((volume : Measure Spatial.EuclideanSpace3).prod volume) := by
    calc
      ‖d‖ ^ 2 = ‖U d‖ ^ 2 := by rw [U.norm_map]
      _ = ‖hG.toLp G‖ ^ 2 := by
        change ‖U (U.symm (hG.toLp G))‖ ^ 2 = _
        rw [U.apply_symm_apply]
      _ = _ := by
        rw [l2_norm_sq (𝕜 := ℂ)]
        apply integral_congr_ae
        filter_upwards [hG.coeFn_toLp] with p hp
        rw [hp]
  rw [hnorm]
  rw [integral_prod_symm _ hGi]
  have hcenter (x : Spatial.EuclideanSpace3) :=
    (electronLocalization_kinetic_center_identity L hL j x
      (f x) (fderiv ℝ f x (momentumAxis j))).2
  have houter :
      (∫ x, ∫ y, ‖G (y,x)‖ ^ 2 ∂volume ∂volume) =
      ∫ x, (‖fderiv ℝ f x (momentumAxis j)‖ ^ 2 +
        (L⁻¹ ^ 2 * ∫ z, electronLocalizationProfileDerivative j z ^ 2 ∂volume) * ‖f x‖ ^ 2) ∂volume := by
    apply integral_congr_ae
    exact Eventually.of_forall (fun x => by
      simpa only [G, kineticJointValue] using hcenter x)
  rw [houter]
  have hD : Continuous (fun x => fderiv ℝ f x (momentumAxis j)) :=
    (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hDs : HasCompactSupport (fun x => fderiv ℝ f x (momentumAxis j)) :=
    hs.fderiv_apply ℝ (momentumAxis j)
  have hDi : Integrable (fun x => ‖fderiv ℝ f x (momentumAxis j)‖ ^ 2) volume :=
    (hD.norm.pow 2).integrable_of_hasCompactSupport (by
      change HasCompactSupport (fun x => ‖fderiv ℝ f x (momentumAxis j)‖ ^ 2)
      exact hDs.comp_left (g := fun v : Spatial.Bosons.BosonicFockSpace => ‖v‖ ^ 2) (by norm_num))
  have hfi : Integrable (fun x => ‖f x‖ ^ 2) volume :=
    (hf.continuous.norm.pow 2).integrable_of_hasCompactSupport (by
      change HasCompactSupport (fun x => ‖f x‖ ^ 2)
      exact hs.comp_left (g := fun v : Spatial.Bosons.BosonicFockSpace => ‖v‖ ^ 2) (by norm_num))
  rw [integral_add hDi (hfi.const_mul _), integral_const_mul]
  have hnormF : ‖compactFunctionL2 f hf.continuous hs‖ ^ 2 =
      ∫ x, ‖f x‖ ^ 2 ∂volume := by
    rw [l2_norm_sq (𝕜 := ℂ)]
    apply integral_congr_ae
    filter_upwards [compactFunctionL2_ae f hf.continuous hs] with x hx
    rw [hx]
  rw [hnormF]

end Spatial.Analysis

end
end
