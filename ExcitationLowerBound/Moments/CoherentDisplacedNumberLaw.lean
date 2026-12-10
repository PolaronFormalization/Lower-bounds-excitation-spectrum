import ExcitationLowerBound.Coherent.Ordering.LocalizedEmpiricalCompression
import ExcitationLowerBound.Moments.CoherentEnergyBudget
import StrongCoupling.Analysis.Sobolev.WeakGraph
import StrongCoupling.Classical.Functional.Basic
import StrongCoupling.Classical.Functional.FieldEnergy
import StrongCoupling.Classical.Stability.Field
import StrongCoupling.Spatial.Basic

/-!
# Coherent Displaced Number Law
-/

section

/-! The original physical projected-energy constant is chosen BEFORE the
complement index type as well as before alpha/scales/state. This quantifier
strengthening is needed by the actual finite-mode basis extension; no fixed
complement index or uniformity premise is assumed. Original analytic estimates
are used here. -/
noncomputable section
open MeasureTheory Filter
open scoped BigOperators InnerProductSpace Topology
namespace Spatial.Analysis
open Spatial.Bosons Spatial.Operators SpatialInteraction.GrossTransform
private local instance : MeasurableSpace Spatial.OnePhonon := borel _
private local instance : BorelSpace Spatial.OnePhonon := ⟨rfl⟩
variable {K : Type*}

private theorem uniform_retained_budget_consequences (t E D A τ : ℝ)
    (ht : 0 ≤ t) (hE : 0 ≤ E) (hτ : 0 < τ)
    (hb : t+E ≤ A) (hs : τ*D ≤ E) : t ≤ A ∧ D ≤ A/τ := by
  constructor
  · linarith
  · apply (le_div_iff₀ hτ).mpr
    nlinarith only [ht,hb,hs]

private theorem uniform_budget_of_projected_source (t E q d ε err e : ℝ)
    (hv : t+E ≤ q+d) (hq : q ≤ e+ε+err) : t+(E-e) ≤ ε+err+d := by
  linarith only [hv,hq]

theorem uniformCoherentEnergyBudget (B : HilbertBasis K ℂ OneBoson) (C₀ : ℝ) (hC : 0 ≤ C₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ (J : Type), ∀ (α Λ h L ε : ℝ) (hα : 1 ≤ α) (hΛ : 1 ≤ Λ)
      (hh : 0 < h) (hhΛ : h ≤ Λ) (hL : 1 ≤ L) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
      (b : HilbertBasis (Fin (momentumCubeModeCount Λ h (lt_of_lt_of_le zero_lt_one hΛ)) ⊕ J) ℂ OneBoson),
      (∀ j, b (Sum.inl j) = momentumCubeFiniteModes Λ h (lt_of_lt_of_le zero_lt_one hΛ) j) →
      ∀ (N : ℕ), (N:ℝ) ≤ C₀*α^2 → ∀ (u : FreeFormDomain), ‖u.val‖ = 1 →
      (cutoff Sector N).compLp (u.val : ElectronPhononSpace) = u.val →
      (fullSpacePhysicalForm α hα (show freeFormOperator.domain from u)
        (show freeFormOperator.domain from u)).re ≤ StrongCoupling.Pekar.massEnergy 1+ε →
      ∃ G : ResidualElectronSobolevSpace BosonicFockSpace,
      ∃ U : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3),
        G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1) = (fullSpaceFockFourierFormInput B u).val ∧
        (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U = G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1) ∧
        let law := localizedCoherentFieldLaw b L α (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))
        let tQ := (α^2)⁻¹*(∫ y, localizedComplementNumberEnergy b L U y)
        let A := ε+C*(L⁻¹^2+1/Real.sqrt Λ+L*h*Real.sqrt Λ) +
          (momentumCubeModeCount Λ h (lt_of_lt_of_le zero_lt_one hΛ):ℝ)*(α^2)⁻¹
        IsProbabilityMeasure law ∧
        Integrable (localizedComplementNumberEnergy b L U) ∧
        Integrable (fun f : Spatial.OnePhonon => StrongCoupling.Pekar.fieldEnergy f-StrongCoupling.Pekar.massEnergy 1) law ∧
        Integrable (fun f : Spatial.OnePhonon => (StrongCoupling.Pekar.fieldOrbitDistance f)^2) law ∧
        tQ+(∫ f : Spatial.OnePhonon, StrongCoupling.Pekar.fieldEnergy f-StrongCoupling.Pekar.massEnergy 1 ∂law) ≤ A ∧
        tQ ≤ A ∧
        (∫ f : Spatial.OnePhonon, (StrongCoupling.Pekar.fieldOrbitDistance f)^2 ∂law) ≤ A/StrongCoupling.Pekar.fieldStabilityConstant ∧
        (∀ m : ℕ, 1 ≤ m → Integrable (fun f : Spatial.OnePhonon => ‖f‖^(2*m)) law ∧
          (∫ f : Spatial.OnePhonon, ‖f‖^(2*m) ∂law) ≤
            (C₀+((momentumCubeModeCount Λ h (lt_of_lt_of_le zero_lt_one hΛ):ℝ)+m)*(α^2)⁻¹)^m) := by
  obtain ⟨C,hCp,hsource⟩ := physicalProjectedEnergyAt_integral_le_of_numberWindow B (StrongCoupling.Pekar.massEnergy 1) C₀ hC
  refine ⟨C,hCp,?_⟩
  intro J α Λ h L ε hα hΛ hh hhΛ hL hε0 hε1 b hb N hN u hunit hcut henergy
  have ha : 0 < α := lt_of_lt_of_le zero_lt_one hα
  have hl : 0 < L := lt_of_lt_of_le zero_lt_one hL
  let : Countable J := countable_coherentComplementIndex b
  let e := coherentResidualHilbertBasis b
  let v := fullSpaceFockFourierFormInput B u
  have hvcut : (cutoff Sector N).compLp (v.val : ElectronPhononSpace) = v.val :=
    fullSpaceFockFourier_numberSupport B N u.val hcut
  have hvunit : ‖(v.val : ElectronPhononSpace)‖^2 = 1 := by
    change ‖fullSpaceFockFourier B u.val‖^2 = 1
    rw [(fullSpaceFockFourier B).norm_map,hunit,one_pow]
  obtain ⟨G,hG,hD⟩ := exists_freeForm_electronSobolevGraph v
  obtain ⟨U,hU⟩ := exists_electronNumberGraph_lift v.val (uniformRootInput v).property
  have hUG := hU.trans hG.symm
  have hGcut : (cutoff Sector N).compLp (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) = G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1) := by
    rw [hG]; exact hvcut
  have hUcut : (cutoff Sector N).compLpL 2 volume
      ((numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U) =
      (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U := by rw [hU]; exact hvcut
  have hGunit : ‖G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)‖^2 = 1 := by rw [hG]; exact hvunit
  have hq := hsource α Λ h L ε hα hΛ hh hhΛ hL hε0 hε1 u hunit
    (physicalSectorWindow_of_cutoff (C₀*α^2) N hN u.val hcut) henergy
  let law := localizedCoherentFieldLaw b L α (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))
  let : IsProbabilityMeasure law := localizedCoherentFieldLaw_isProbability b L α hl ha N G hGcut hGunit
  have hiQ := localizedComplementNumberEnergy_integrable b L hl N U hUcut
  have hiE := localizedCoherentFieldLaw_pekarEnergy_integrable b L α hl ha N G hGcut
  have hiEx : Integrable (fun f : Spatial.OnePhonon => StrongCoupling.Pekar.fieldEnergy f-StrongCoupling.Pekar.massEnergy 1) law :=
    hiE.sub (integrable_const _)
  have hs := localizedCoherentFieldLaw_orbital_stability b L α hl ha N G hGcut hGunit
  have hvar := coherent_physical_projected_energy_variational B Λ h L α _ hh hl ha b hb e N u G U hUG hG hGcut hq.1
  rw [hGunit,mul_one] at hvar
  have hEx : (∫ f : Spatial.OnePhonon, StrongCoupling.Pekar.fieldEnergy f-StrongCoupling.Pekar.massEnergy 1 ∂law) =
      (∫ f : Spatial.OnePhonon, StrongCoupling.Pekar.fieldEnergy f ∂law)-StrongCoupling.Pekar.massEnergy 1 := by
    rw [integral_sub hiE (integrable_const _),integral_const,probReal_univ,one_smul]
  have ht : 0 ≤ (α^2)⁻¹*(∫ y, localizedComplementNumberEnergy b L U y) :=
    mul_nonneg (inv_nonneg.mpr (sq_nonneg _))
      (integral_nonneg (localizedComplementNumberEnergy_nonneg b L N U hUcut))
  have hτ := StrongCoupling.Pekar.global_field_stability.1
  have hEn : 0 ≤ ∫ f : Spatial.OnePhonon, StrongCoupling.Pekar.fieldEnergy f-StrongCoupling.Pekar.massEnergy 1 ∂law := by
    apply integral_nonneg
    intro f
    exact (mul_nonneg hτ.le (sq_nonneg _)).trans (StrongCoupling.Pekar.global_field_stability.2 f)
  have hbudget : (α^2)⁻¹*(∫ y, localizedComplementNumberEnergy b L U y) +
      (∫ f : Spatial.OnePhonon, StrongCoupling.Pekar.fieldEnergy f-StrongCoupling.Pekar.massEnergy 1 ∂law) ≤
        ε+C*(L⁻¹^2+1/Real.sqrt Λ+L*h*Real.sqrt Λ) +
          (momentumCubeModeCount Λ h (lt_of_lt_of_le zero_lt_one hΛ):ℝ)*(α^2)⁻¹ := by
    rw [hEx]
    exact uniform_budget_of_projected_source _ _ _ _ _ _ _ hvar hq.2
  obtain ⟨hQ,hprox⟩ := uniform_retained_budget_consequences _ _ _ _ _ ht hEn hτ hbudget hs.2
  refine ⟨G,U,hG,hUG,inferInstance,hiQ,hiEx,hs.1,hbudget,hQ,hprox,?_⟩
  intro m hm
  exact localizedCoherentFieldLaw_moment_bound b L α C₀ hl ha m N hN G hGcut hGunit

end Spatial.Analysis

end
end

section

/-! The same-law displaced-number comparison, integrated over the original
localization. The original phonon Fourier representation is kept explicit. -/
noncomputable section
open MeasureTheory Filter
open scoped BigOperators InnerProductSpace Topology
namespace Spatial.Analysis
open Spatial.Bosons Spatial.Operators SpatialInteraction.GrossTransform
private local instance : MeasurableSpace Spatial.OnePhonon := borel _
private local instance : BorelSpace Spatial.OnePhonon := ⟨rfl⟩
variable {J : Type*} {d : ℕ}

/-- The full comparison in the existing Fourier-side coherent representation. -/
theorem coherentDisplacedNumberComparison_fourier
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (L α : ℝ) (hL : 0 < L) (hα : 0 < α) (N : ℕ)
    (G : ResidualElectronSobolevSpace BosonicFockSpace)
    (hG : (cutoff Sector N).compLp (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) = G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))
    (hunit : ‖G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)‖^2 = 1)
    (U : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3))
    (hUG : (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U = G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))
    (h : OneBoson) :
    let tQ := (α^2)⁻¹ * ∫ y : Spatial.EuclideanSpace3, localizedComplementNumberEnergy b L U y
    |(α^2)⁻¹ * ‖numberHalfMap.compLpL 2 volume
        ((weylWeightedMap (1/2) (by norm_num) (by norm_num)
          ((-α:ℂ) • physicalFourierUnitary (H := ℂ) h)).compLpL 2 volume U)‖^2 -
      (∫ f : OneBoson, ‖f-h‖^2 ∂localizedCoherentFieldLaw b L α (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)))| ≤
      tQ+2*‖h‖*Real.sqrt tQ+(d:ℝ)*(α^2)⁻¹ := by
  let Y := G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)
  have hunitY : ‖Y‖^2 = 1 := hunit
  let f := (-α:ℂ) • physicalFourierUnitary (H := ℂ) h
  let Q := localizedComplementNumberEnergy b L U
  let tQ := (α^2)⁻¹ * ∫ y : Spatial.EuclideanSpace3, Q y
  let A (y : Spatial.EuclideanSpace3) := (α^2)⁻¹ * ‖numberHalfMap.compLpL 2 volume
    ((weylWeightedMap (1/2) (by norm_num) (by norm_num) ((oneBosonModulation y).symm f)).compLpL 2 volume
      (inverseFrameLocalizedElectronNumberGraph b L U y))‖^2
  let B (y : Spatial.EuclideanSpace3) := (α^2/Real.pi)^d *
    (∫ z : Fin d → ℂ, ‖coherentClassicalField b (y,z)-h‖^2 *
      ‖unshiftedLocalizedCoherentSection b L α Y y z‖^2)
  let R (y : Spatial.EuclideanSpace3) := ‖electronLocalization L y Y‖ * Real.sqrt ((α^2)⁻¹*Q y)
  let D (y : Spatial.EuclideanSpace3) := (α^2)⁻¹*Q y + 2*‖h‖*R y +
    ((d:ℝ)*(α^2)⁻¹)*‖electronLocalization L y Y‖^2
  have hU : (cutoff Sector N).compLpL 2 volume
      ((numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U) =
      (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U := by
    rw [hUG]
    exact hG
  have hunitU : ‖(numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U‖^2 = 1 := by
    rw [hUG]
    exact hunit
  have hw := inverseFrameLocalizedElectronNumberGraph_weyl_resolution b L hL f U
  have hl := localizedCoherentFieldLaw_shifted_norm_integral b L α hL hα N G hG h
  have hc := localizedComplementNumberEnergy_cauchy b L α hL N U hU hunitU
  rw [hUG] at hc
  have hq := localizedComplementNumberEnergy_integrable b L hL N U hU
  have hm := electronLocalization_mass_resolution L hL Y
  have hAi : Integrable A := hw.1.const_mul _
  have hBi : Integrable B := hl.2.1
  have hRi : Integrable R := hc.1
  have hDi : Integrable D := ((hq.const_mul _).add (hRi.const_mul (2*‖h‖))).add (hm.1.const_mul _)
  have hp (y : Spatial.EuclideanSpace3) : |A y-B y| ≤ D y := by
    have hy := unshiftedLocalizedCoherentSection_displaced_number_bound b L α hα N U hU y h
    rw [hUG] at hy
    simpa only [A,B,D,R,Q,Y,f,mul_assoc] using hy
  have hAI : (∫ y : Spatial.EuclideanSpace3, A y) = (α^2)⁻¹ *
      ‖numberHalfMap.compLpL 2 volume
        ((weylWeightedMap (1/2) (by norm_num) (by norm_num) f).compLpL 2 volume U)‖^2 := by
    dsimp only [A]
    rw [integral_const_mul,hw.2]
  have hBI : (∫ y : Spatial.EuclideanSpace3, B y) =
      ∫ g : OneBoson, ‖g-h‖^2 ∂localizedCoherentFieldLaw b L α Y := hl.2.2.symm
  have hbound : |(∫ y : Spatial.EuclideanSpace3, A y)-(∫ y : Spatial.EuclideanSpace3, B y)| ≤
      ∫ y : Spatial.EuclideanSpace3, D y := by
    calc
      _ = |∫ y : Spatial.EuclideanSpace3, A y-B y| := by rw [integral_sub hAi hBi]
      _ ≤ ∫ y : Spatial.EuclideanSpace3, |A y-B y| := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun y : Spatial.EuclideanSpace3 => A y-B y)
      _ ≤ _ := integral_mono_ae ((hAi.sub hBi).norm) hDi (Eventually.of_forall hp)
  have hDint : (∫ y : Spatial.EuclideanSpace3, D y) =
      tQ+2*‖h‖*(∫ y : Spatial.EuclideanSpace3, R y)+(d:ℝ)*(α^2)⁻¹ := by
    calc
      _ = (∫ y : Spatial.EuclideanSpace3, (α^2)⁻¹*Q y+2*‖h‖*R y) +
          ∫ y : Spatial.EuclideanSpace3, ((d:ℝ)*(α^2)⁻¹)*‖electronLocalization L y Y‖^2 :=
        integral_add ((hq.const_mul _).add (hRi.const_mul _)) (hm.1.const_mul _)
      _ = ((∫ y : Spatial.EuclideanSpace3, (α^2)⁻¹*Q y)+
          ∫ y : Spatial.EuclideanSpace3, 2*‖h‖*R y) +
          ∫ y : Spatial.EuclideanSpace3, ((d:ℝ)*(α^2)⁻¹)*‖electronLocalization L y Y‖^2 :=
        congrArg (fun r : ℝ => r + ∫ y : Spatial.EuclideanSpace3,
          ((d:ℝ)*(α^2)⁻¹)*‖electronLocalization L y Y‖^2)
          (integral_add (hq.const_mul _) (hRi.const_mul _))
      _ = _ := by rw [integral_const_mul,integral_const_mul,integral_const_mul,hm.2,hunitY,mul_one]
  have hRbound : (∫ y : Spatial.EuclideanSpace3, R y) ≤ Real.sqrt tQ := hc.2
  have hlast : (∫ y : Spatial.EuclideanSpace3, D y) ≤ tQ+2*‖h‖*Real.sqrt tQ+(d:ℝ)*(α^2)⁻¹ := by
    rw [hDint]
    have hmul := mul_le_mul_of_nonneg_left hRbound (by positivity : 0 ≤ 2*‖h‖)
    linarith only [hmul]
  rw [hAI,hBI] at hbound
  exact hbound.trans hlast

/-- Physical phonon Fourier conjugates the original fiberwise Weyl unitary. -/
theorem fullSpaceFockFourier_weyl_const {K : Type*}
    (B : HilbertBasis K ℂ OneBoson) (f : OneBoson) (u : ElectronPhononSpace) :
    fullSpaceFockFourier B (fiberWeylUnitary (fun _ => f) stronglyMeasurable_const u) =
      fiberWeylUnitary (fun _ => physicalFourierUnitary (H := ℂ) f) stronglyMeasurable_const
        (fullSpaceFockFourier B u) := by
  apply Lp.ext
  filter_upwards [fullSpaceFockFourier_ae B
      (fiberWeylUnitary (fun _ => f) stronglyMeasurable_const u),
    fiberWeylUnitary_ae (fun _ => f) stronglyMeasurable_const u,
    fiberWeylUnitary_ae (fun _ => physicalFourierUnitary (H := ℂ) f) stronglyMeasurable_const
      (fullSpaceFockFourier B u),fullSpaceFockFourier_ae B u] with x hF hW hV hu
  rw [hF,hW,hV,hu]
  exact secondQuantization_weyl B (physicalFourierUnitary (H := ℂ)) f (u x)

/-- Exact original physical Nhalf energy of the Weyl state, through the
existing physical Fourier-domain theorem rather than a replacement number map. -/
theorem coherentFourier_displaced_number_energy {K : Type*}
    (B : HilbertBasis K ℂ OneBoson) (α : ℝ) (h : OneBoson) (u : FreeFormDomain)
    (U : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3))
    (hU : (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U =
      fullSpaceFockFourier B u.val) :
    ∃ v : (physicalNumberPower (1/2)).domain,
      v.val = (fiberWeylUnitary (fun _ => (α:ℂ) • h) stronglyMeasurable_const).symm u.val ∧
      ‖numberHalfMap.compLpL 2 volume
        ((weylWeightedMap (1/2) (by norm_num) (by norm_num)
          ((-α:ℂ) • physicalFourierUnitary (H := ℂ) h)).compLpL 2 volume U)‖^2 =
      ‖physicalNumberPower (1/2) v‖^2 := by
  let f := (α:ℂ) • h
  let uw : FreeFormDomain := ⟨fiberWeylUnitary (fun _ => -f) stronglyMeasurable_const u.val,
    fiberWeyl_const_freeForm_mem (-f) u⟩
  let v := uniformRootInput uw
  let w := fullSpaceFockFourierNumberHalfInput B v
  let W := (weylWeightedMap (1/2) (by norm_num) (by norm_num)
    ((-α:ℂ) • physicalFourierUnitary (H := ℂ) h)).compLpL 2 volume U
  have hv : v.val = (fiberWeylUnitary (fun _ => (α:ℂ) • h) stronglyMeasurable_const).symm u.val := by
    exact (fiberWeylUnitary_symm_apply (fun _ => f) stronglyMeasurable_const u.val).symm
  have he : (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume W = w.val := by
    rw [electronNumberGraph_weyl_embedding,hU]
    change fiberWeylUnitary (fun _ => (-α:ℂ) • physicalFourierUnitary (H := ℂ) h)
      stronglyMeasurable_const (fullSpaceFockFourier B u.val) =
      fullSpaceFockFourier B (fiberWeylUnitary (fun _ => -f) stronglyMeasurable_const u.val)
    simpa only [f,map_neg,map_smul,neg_smul] using (fullSpaceFockFourier_weyl_const B (-f) u.val).symm
  refine ⟨v,hv,?_⟩
  rw [electronNumberGraph_numberHalf_physical W w he]
  change ‖physicalNumberPower (1/2) (fullSpaceFockFourierNumberHalfInput B v)‖^2 = _
  rw [fullSpaceFockFourier_numberHalf_action,LinearIsometryEquiv.norm_map]

/-- Displaced-number comparison on the original full form domain.
The law and number-graph representative are fixed before the test field h;
the displaced physical vector is literally W(alpha h)^* applied to u. -/
theorem coherentDisplacedNumberComparison {K : Type*}
    (B : HilbertBasis K ℂ OneBoson) (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson)
    (L α : ℝ) (hL : 0 < L) (hα : 0 < α) (N : ℕ)
    (u : FreeFormDomain) (hcut : (cutoff Sector N).compLp (u.val : ElectronPhononSpace) = u.val)
    (hunit : ‖(u.val : ElectronPhononSpace)‖^2 = 1) :
    ∃ U : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3),
      (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U = fullSpaceFockFourier B u.val ∧
      IsProbabilityMeasure (localizedCoherentFieldLaw b L α (fullSpaceFockFourier B u.val)) ∧
      Integrable (localizedComplementNumberEnergy b L U) ∧
      ∀ h : OneBoson, ∃ w : (physicalNumberPower (1/2)).domain,
        w.val = (fiberWeylUnitary (fun _ => (α:ℂ) • h) stronglyMeasurable_const).symm u.val ∧
        Integrable (fun f : OneBoson => ‖f-h‖^2)
          (localizedCoherentFieldLaw b L α (fullSpaceFockFourier B u.val)) ∧
        |(α^2)⁻¹*‖physicalNumberPower (1/2) w‖^2 -
          ∫ f : OneBoson, ‖f-h‖^2 ∂localizedCoherentFieldLaw b L α (fullSpaceFockFourier B u.val)| ≤
          (α^2)⁻¹*(∫ y : Spatial.EuclideanSpace3, localizedComplementNumberEnergy b L U y) +
          2*‖h‖*Real.sqrt ((α^2)⁻¹*(∫ y : Spatial.EuclideanSpace3, localizedComplementNumberEnergy b L U y)) +
          (d:ℝ)*(α^2)⁻¹ := by
  let v := fullSpaceFockFourierFormInput B u
  have hvcut : (cutoff Sector N).compLp (v.val : ElectronPhononSpace) = v.val :=
    fullSpaceFockFourier_numberSupport B N u.val hcut
  have hvunit : ‖(v.val : ElectronPhononSpace)‖^2 = 1 := by
    change ‖fullSpaceFockFourier B u.val‖^2 = 1
    rw [LinearIsometryEquiv.norm_map,hunit]
  obtain ⟨G,hG,hD⟩ := exists_freeForm_electronSobolevGraph v
  obtain ⟨U,hU⟩ := exists_electronNumberGraph_lift v.val (uniformRootInput v).property
  have hUG := hU.trans hG.symm
  have hGcut : (cutoff Sector N).compLp (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) = G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1) := by
    rw [hG]
    exact hvcut
  have hUcut : (cutoff Sector N).compLpL 2 volume
      ((numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U) =
      (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U := by
    rw [hU]
    exact hvcut
  have hGunit : ‖G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)‖^2 = 1 := by rw [hG]; exact hvunit
  have hp := localizedCoherentFieldLaw_isProbability b L α hL hα N G hGcut hGunit
  rw [hG] at hp
  refine ⟨U,hU,hp,localizedComplementNumberEnergy_integrable b L hL N U hUcut,?_⟩
  intro h
  obtain ⟨w,hw,henergy⟩ := coherentFourier_displaced_number_energy B α h u U hU
  have hi := (localizedCoherentFieldLaw_shifted_norm_integral b L α hL hα N G hGcut h).1
  have hb := coherentDisplacedNumberComparison_fourier b L α hL hα N G hGcut hGunit U hUG h
  rw [henergy,hG] at hb
  rw [hG] at hi
  exact ⟨w,hw,hi,hb⟩

end Spatial.Analysis

end
end
