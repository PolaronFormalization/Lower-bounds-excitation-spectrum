import ExcitationLowerBound.Center.Measure.EmpiricalCenterScoreMap
import ExcitationLowerBound.Coherent.Ordering.CoherentObservableBudget
import ExcitationLowerBound.Moments.CoherentDisplacedNumberLaw
import StrongCoupling.Analysis.Sobolev.Test
import StrongCoupling.Analysis.Sobolev.WeakGraph
import StrongCoupling.Classical.Functional.Basic
import StrongCoupling.Classical.Functional.FieldEnergy
import StrongCoupling.Classical.Minimizers.Centered
import StrongCoupling.Classical.Stability.Field
import StrongCoupling.Spatial.Basic

/-!
# Pekar Nearest Translate Selector
-/

section

/-! One original coherent law with the physical energy constant also uniform in
the complement index returned by actual mode extension. One original coherent law for energy, every observable degree/kernel and
every displaced-number reference. All graphs and budgets are constructed from
the original cutoff form vector; no separate-law identification is assumed. -/
noncomputable section
open MeasureTheory
open scoped BigOperators InnerProductSpace Classical
namespace Spatial.Analysis
open Spatial.Bosons
private local instance : MeasurableSpace Spatial.OnePhonon := borel _
private local instance : BorelSpace Spatial.OnePhonon := ⟨rfl⟩
variable {K : Type*}

/-- The actual energy construction supplies the same graph representatives
for all later tests. The single law is chosen before degree, kernel or reference. -/
theorem uniformCommonCoherentBudgets (B : HilbertBasis K ℂ OneBoson) (C₀ : ℝ) (hC : 0 ≤ C₀) :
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
        (let law := localizedCoherentFieldLaw b L α (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))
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
             (C₀+((momentumCubeModeCount Λ h (lt_of_lt_of_le zero_lt_one hΛ):ℝ)+m)*(α^2)⁻¹)^m)) ∧
        (∀ (D : ℝ), (momentumCubeModeCount Λ h (lt_of_lt_of_le zero_lt_one hΛ):ℝ)*α⁻¹^2 ≤ D →
          ∀ (k : ℕ) (F : Coordinates (k+1) → ℝ) (hF : Measurable F) (A : ℝ) (hA : 0 ≤ A) (hbound : ∀ z, |F z| ≤ A),
          |(⟪(u.val : ElectronPhononSpace),
            (empiricalPolynomialCutoffAction α A (k+1) N F hF hA hbound).compLpL 2 volume (u.val : ElectronPhononSpace)⟫_ℂ).re -
            (∫ f : Spatial.OnePhonon, fieldDensityPolynomial F f
              ∂localizedCoherentFieldLaw b L α (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)))| ≤
          empiricalCollisionConstant (k+1) C₀ α A +
          2*Real.sqrt ((k+1:ℕ):ℝ)*C₀^(((k+1:ℕ):ℝ)-1/2)*A *
            Real.sqrt ((α^2)⁻¹ * ∫ y : Spatial.EuclideanSpace3, localizedComplementNumberEnergy b L U y) +
          coherentOrderingErrorConstant (k+1) C₀ D * A *
            ((momentumCubeModeCount Λ h (lt_of_lt_of_le zero_lt_one hΛ):ℝ)*α⁻¹^2)) ∧
        (∀ ref : OneBoson, ∃ w : (physicalNumberPower (1/2)).domain,
          w.val = (fiberWeylUnitary (fun _ => (α:ℂ) • ref) stronglyMeasurable_const).symm u.val ∧
          Integrable (fun f : OneBoson => ‖f-ref‖^2)
            (localizedCoherentFieldLaw b L α (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))) ∧
          |(α^2)⁻¹*‖physicalNumberPower (1/2) w‖^2 -
            (∫ f : OneBoson, ‖f-ref‖^2 ∂localizedCoherentFieldLaw b L α (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)))| ≤
          (α^2)⁻¹*(∫ y : Spatial.EuclideanSpace3, localizedComplementNumberEnergy b L U y) +
          2*‖ref‖*Real.sqrt ((α^2)⁻¹*(∫ y : Spatial.EuclideanSpace3, localizedComplementNumberEnergy b L U y)) +
          (momentumCubeModeCount Λ h (lt_of_lt_of_le zero_lt_one hΛ):ℝ)*(α^2)⁻¹) := by
  obtain ⟨C,hCp,hEnergy⟩ := uniformCoherentEnergyBudget B C₀ hC
  refine ⟨C,hCp,?_⟩
  intro J α Λ h L ε hα hΛ hh hhΛ hL hε0 hε1 b hb N hN u hunit hcut henergy
  obtain ⟨G,U,hG,hUG,hrest⟩ := hEnergy J α Λ h L ε hα hΛ hh hhΛ hL hε0 hε1 b hb N hN u hunit hcut henergy
  have ha : 0 < α := lt_of_lt_of_le zero_lt_one hα
  have hl : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hvcut : (cutoff Sector N).compLp ((fullSpaceFockFourierFormInput B u).val : ElectronPhononSpace) =
      (fullSpaceFockFourierFormInput B u).val := fullSpaceFockFourier_numberSupport B N u.val hcut
  have hGc : (cutoff Sector N).compLp (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) = G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1) := by rw [hG]; exact hvcut
  have hGu : ‖G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)‖^2 = 1 := by
    rw [hG]
    change ‖fullSpaceFockFourier B u.val‖^2 = 1
    rw [LinearIsometryEquiv.norm_map,hunit,one_pow]
  have hp : (secondQuantization b (physicalFourierUnitary (H := ℂ)).symm).toContinuousLinearEquiv.toContinuousLinearMap.compLpL
      2 volume (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) = (u.val : ElectronPhononSpace) := by
    rw [hG]
    exact coherentObservablePhysicalState_inverseFourier B b u.val
  refine ⟨G,U,hG,hUG,hrest,?_,?_⟩
  · intro D hD k F hF A hA hbound
    have hobs := physical_empirical_polynomial_law_bound b L α C₀ D A k N hl ha hC hN hD F hF hA hbound U G hUG hGc hGu
    dsimp only at hobs
    rw [hp] at hobs
    exact hobs
  · intro ref
    have hU : (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U = fullSpaceFockFourier B u.val :=
      hUG.trans hG
    obtain ⟨w,hw,hnum⟩ := coherentFourier_displaced_number_energy B α ref u U hU
    have hi := (localizedCoherentFieldLaw_shifted_norm_integral b L α hl ha N G hGc ref).1
    have hd := coherentDisplacedNumberComparison_fourier b L α hl ha N G hGc hGu U hUG ref
    rw [hnum] at hd
    exact ⟨w,hw,hi,hd⟩

end Spatial.Analysis

end
end

section

/-! One Borel approximate nearest-translate selector, with values in a fixed
rational enumeration, chosen before any observable kernel. -/
noncomputable section
open MeasureTheory Set
open scoped Topology
namespace Spatial.Analysis
private local instance : MeasurableSpace Spatial.OnePhonon := borel _
private local instance : BorelSpace Spatial.OnePhonon := ⟨rfl⟩

def rationalTranslationCenter (q : Fin 3 → ℚ) : Spatial.EuclideanSpace3 :=
  WithLp.toLp 2 (fun j => (q j:ℝ))

theorem denseRange_rationalTranslationCenter : DenseRange rationalTranslationCenter := by
  have hr : DenseRange (Pi.map (fun _ : Fin 3 => ((↑) : ℚ → ℝ))) :=
    DenseRange.piMap (fun _ => Rat.denseRange_cast)
  exact ((PiLp.homeomorph 2 (fun _ : Fin 3 => ℝ)).symm.surjective.denseRange).comp hr
    (PiLp.homeomorph 2 (fun _ : Fin 3 => ℝ)).symm.continuous

/-- A single enumeration, independent of eta, the field, or any observable. -/
def rationalTranslationEnumeration (n : ℕ) : Spatial.EuclideanSpace3 :=
  rationalTranslationCenter (((Encodable.decode n : Option (Fin 3 → ℚ))).getD 0)

theorem denseRange_rationalTranslationEnumeration : DenseRange rationalTranslationEnumeration := by
  apply denseRange_rationalTranslationCenter.mono
  rintro y ⟨q,rfl⟩
  obtain ⟨n,hn⟩ := Encodable.surjective_decode_getD (Fin 3 → ℚ) 0 q
  exact ⟨n,congrArg rationalTranslationCenter hn⟩

private def nearestTranslateIndexSet (η : ℝ) (n : ℕ) : Set Spatial.OnePhonon :=
  {f | ‖f-StrongCoupling.Analysis.Sobolev.lpTranslation 2 (rationalTranslationEnumeration n) StrongCoupling.Pekar.centeredField‖ <
    StrongCoupling.Pekar.fieldOrbitDistance f+η}

private theorem measurableSet_nearestTranslateIndexSet (η : ℝ) (n : ℕ) :
    MeasurableSet (nearestTranslateIndexSet η n) :=
  (isOpen_lt (continuous_id.sub continuous_const).norm
    ((Metric.continuous_infDist_pt _).add continuous_const)).measurableSet

private theorem exists_nearestTranslateIndex (η : ℝ) (hη : 0 < η) (f : Spatial.OnePhonon) :
    ∃ n, f ∈ nearestTranslateIndexSet η n := by
  let O : Set Spatial.EuclideanSpace3 :=
    {q | ‖f-StrongCoupling.Analysis.Sobolev.lpTranslation 2 q StrongCoupling.Pekar.centeredField‖ < StrongCoupling.Pekar.fieldOrbitDistance f+η}
  have ho : IsOpen O := isOpen_lt
    (continuous_const.sub (StrongCoupling.Analysis.Sobolev.continuous_lpTranslation_orbit 2 (by norm_num) StrongCoupling.Pekar.centeredField)).norm continuous_const
  have hlt : Metric.infDist f (Set.range (fun q : Spatial.EuclideanSpace3 => StrongCoupling.Analysis.Sobolev.lpTranslation 2 q StrongCoupling.Pekar.centeredField)) <
      StrongCoupling.Pekar.fieldOrbitDistance f+η := by change StrongCoupling.Pekar.fieldOrbitDistance f < _; linarith
  obtain ⟨g,⟨q,rfl⟩,hq⟩ := (Metric.infDist_lt_iff
    (Set.range_nonempty (fun q : Spatial.EuclideanSpace3 => StrongCoupling.Analysis.Sobolev.lpTranslation 2 q StrongCoupling.Pekar.centeredField))).mp hlt
  have hnorm : ‖f-StrongCoupling.Analysis.Sobolev.lpTranslation 2 q StrongCoupling.Pekar.centeredField‖ < StrongCoupling.Pekar.fieldOrbitDistance f+η := by
    simpa only [dist_eq_norm] using hq
  have hO : O.Nonempty := ⟨q,hnorm⟩
  exact denseRange_rationalTranslationEnumeration.exists_mem_open ho hO

def pekarNearestTranslateSelector (η : ℝ) : Spatial.OnePhonon → Spatial.EuclideanSpace3 :=
  leastIndexSelection (nearestTranslateIndexSet η)
    (fun n _ => rationalTranslationEnumeration n) (rationalTranslationEnumeration 0)

theorem measurable_pekarNearestTranslateSelector (η : ℝ) :
    Measurable (pekarNearestTranslateSelector η) :=
  measurable_leastIndexSelection (measurableSet_nearestTranslateIndexSet η)
    (fun _ => measurable_const) _

/-- Approximate nearest translate, in the fixed rational enumeration. -/
theorem pekarNearestTranslateSelector_spec (η : ℝ) (hη : 0 < η) (f : Spatial.OnePhonon) :
    ‖f-StrongCoupling.Analysis.Sobolev.lpTranslation 2 (pekarNearestTranslateSelector η f) StrongCoupling.Pekar.centeredField‖ <
      StrongCoupling.Pekar.fieldOrbitDistance f+η ∧
    ∃ n, pekarNearestTranslateSelector η f = rationalTranslationEnumeration n := by
  classical
  classical
  have hc := exists_nearestTranslateIndex η hη f
  have hm : f ∈ leastIndexCell (nearestTranslateIndexSet η) (Nat.find hc) :=
    mem_leastIndexCell_iff.mpr ⟨Nat.find_spec hc,fun k hk => Nat.find_min hc hk⟩
  have he : pekarNearestTranslateSelector η f = rationalTranslationEnumeration (Nat.find hc) :=
    leastIndexSelection_eq_of_mem hm
  refine ⟨?_,⟨Nat.find hc,he⟩⟩
  rw [he]
  exact Nat.find_spec hc

end Spatial.Analysis

end
end
