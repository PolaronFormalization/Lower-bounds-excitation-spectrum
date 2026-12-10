import ExcitationLowerBound.Coherent.Ordering.ElectronEmpiricalCompression
import ExcitationLowerBound.Moments.CoherentEnergyBudget
import ExcitationLowerBound.Moments.PekarNearestTranslateSelector
import ExcitationLowerBound.Moments.PolynomialObservableTransfer
import ExcitationLowerBound.Tube.Partition.RealConfigurationKernel
import StrongCoupling.Analysis.Sobolev.Test
import StrongCoupling.Analysis.Sobolev.WeakGraph
import StrongCoupling.Classical.Functional.Basic
import StrongCoupling.Classical.Minimizers.Centered
import StrongCoupling.Classical.Stability.Field
import StrongCoupling.Spatial.Basic

/-!
# Concentration Rate Budget
-/

section

/-! Uniform original-law moments for the SINGLE selector-transfer step,
derived from the already verified radial moments and dimension budget. -/
noncomputable section
open MeasureTheory Filter
open scoped BigOperators InnerProductSpace Classical
namespace Spatial.Analysis
private local instance : MeasurableSpace Spatial.OnePhonon := borel _
private local instance : BorelSpace Spatial.OnePhonon := ⟨rfl⟩

theorem one_add_nonneg_pow_le (r : ℝ) (hr : 0 ≤ r) (n : ℕ) :
    (1+r)^n ≤ (2:ℝ)^n*(1+r^n) := by
  have h2 : 0 ≤ (2:ℝ)^n := by positivity
  by_cases h : r ≤ 1
  · have hp := pow_le_pow_left₀ (by positivity : 0 ≤ 1+r) (show 1+r ≤ (2:ℝ) by linarith) n
    have ht := mul_nonneg h2 (pow_nonneg hr n)
    nlinarith
  · have hp := pow_le_pow_left₀ (by positivity : 0 ≤ 1+r) (show 1+r ≤ 2*r by linarith) n
    rw [mul_pow] at hp
    nlinarith

/-- Actual radial moments control the required one-plus-norm moment, including
integrability, for the same probability measure. -/
theorem law_one_add_norm_moment_bound (law : Measure Spatial.OnePhonon)
    (hprob : IsProbabilityMeasure law) (m : ℕ) (R : ℝ)
    (hi : Integrable (fun f : Spatial.OnePhonon => ‖f‖^(2*m)) law)
    (hb : (∫ f : Spatial.OnePhonon, ‖f‖^(2*m) ∂law) ≤ R) :
    Integrable (fun f : Spatial.OnePhonon => (1+‖f‖)^(2*m)) law ∧
    (∫ f : Spatial.OnePhonon, (1+‖f‖)^(2*m) ∂law) ≤ (2:ℝ)^(2*m)*(1+R) := by
  let : IsProbabilityMeasure law := hprob
  have hiS : Integrable (fun f : Spatial.OnePhonon => 1+‖f‖^(2*m)) law := (integrable_const 1).add hi
  have hiD := hiS.const_mul ((2:ℝ)^(2*m))
  have hiO : Integrable (fun f : Spatial.OnePhonon => (1+‖f‖)^(2*m)) law := hiD.mono'
    ((continuous_const.add continuous_norm).pow (2*m)).aestronglyMeasurable
    (Eventually.of_forall (fun f => by
      change ‖(1+‖f‖)^(2*m)‖ ≤ (2:ℝ)^(2*m)*(1+‖f‖^(2*m))
      rw [Real.norm_of_nonneg (by positivity)]
      exact one_add_nonneg_pow_le ‖f‖ (norm_nonneg _) (2*m)))
  refine ⟨hiO,?_⟩
  calc
    _ ≤ ∫ f : Spatial.OnePhonon, (2:ℝ)^(2*m)*(1+‖f‖^(2*m)) ∂law :=
      integral_mono hiO hiD (fun f => one_add_nonneg_pow_le ‖f‖ (norm_nonneg _) (2*m))
    _ = (2:ℝ)^(2*m)*(1+∫ f : Spatial.OnePhonon, ‖f‖^(2*m) ∂law) := by
      rw [integral_const_mul,integral_add (integrable_const 1) hi,integral_const,probReal_univ,one_smul]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith

/-- The radial cutoff coefficient is uniformly bounded when d/alpha² is. -/
theorem coherentCutoffMomentBase_le (α C D : ℝ) (hα : 1 ≤ α) (d m : ℕ)
    (hD : (d:ℝ)*α⁻¹^2 ≤ D) :
    C+((d:ℝ)+m)*(α^2)⁻¹ ≤ C+D+m := by
  have hs : (1:ℝ) ≤ α^2 := by nlinarith [sq_nonneg (α-1)]
  have hi := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1) hs
  simp only [one_div,inv_one] at hi
  rw [inv_pow] at hD
  have hm := mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg m : (0:ℝ) ≤ m)
  nlinarith

/-- The moment supplied to polynomial/shift selector transfer has a constant
independent of the state, alpha and observable kernel. -/
theorem coherentLaw_uniform_one_add_moment
    (law : Measure Spatial.OnePhonon) (hprob : IsProbabilityMeasure law)
    (α C D : ℝ) (hα : 1 ≤ α) (hC : 0 ≤ C) (d m : ℕ) (hD : (d:ℝ)*α⁻¹^2 ≤ D)
    (hi : Integrable (fun f : Spatial.OnePhonon => ‖f‖^(2*m)) law)
    (hb : (∫ f : Spatial.OnePhonon, ‖f‖^(2*m) ∂law) ≤ (C+((d:ℝ)+m)*(α^2)⁻¹)^m) :
    Integrable (fun f : Spatial.OnePhonon => (1+‖f‖)^(2*m)) law ∧
    (∫ f : Spatial.OnePhonon, (1+‖f‖)^(2*m) ∂law) ≤
      (2:ℝ)^(2*m)*(1+(C+D+m)^m) := by
  have hp := pow_le_pow_left₀ (by positivity : 0 ≤ C+((d:ℝ)+m)*(α^2)⁻¹)
    (coherentCutoffMomentBase_le α C D hα d m hD) m
  exact law_one_add_norm_moment_bound law hprob m ((C+D+m)^m) hi (hb.trans hp)

end Spatial.Analysis

end
end

section

/-! ONE selector law for every degree/kernel and the fixed displaced reference,
with its moment premise derived from the actual cutoff radial moment family. -/
noncomputable section
open MeasureTheory
open scoped BigOperators InnerProductSpace Classical
namespace Spatial.Analysis
private local instance : MeasurableSpace Spatial.OnePhonon := borel _
private local instance : BorelSpace Spatial.OnePhonon := ⟨rfl⟩

/-- Only the original radial moment family and dimension cap are used to
construct the single polynomial/shift selector transfer. -/
theorem commonPekarSelectorTransfer (M : ℕ) (hM : 1 ≤ M) (C₀ D : ℝ) (hC : 0 ≤ C₀)
    (ref : Spatial.OnePhonon) :
    ∃ C : ℝ, 0 < C ∧ ∀ (law : Measure Spatial.OnePhonon) (hprob : IsProbabilityMeasure law)
      (α : ℝ), 1 ≤ α → ∀ (d : ℕ), (d:ℝ)*α⁻¹^2 ≤ D →
      ∀ (A0 η : ℝ), 0 < η →
      Integrable (fun f : Spatial.OnePhonon => (StrongCoupling.Pekar.fieldOrbitDistance f)^2) law →
      (∫ f : Spatial.OnePhonon, (StrongCoupling.Pekar.fieldOrbitDistance f)^2 ∂law) ≤ A0 →
      (∀ m : ℕ, 1 ≤ m → Integrable (fun f : Spatial.OnePhonon => ‖f‖^(2*m)) law ∧
        (∫ f : Spatial.OnePhonon, ‖f‖^(2*m) ∂law) ≤ (C₀+((d:ℝ)+m)*(α^2)⁻¹)^m) →
      IsProbabilityMeasure (pekarNearestTranslateLaw η law) ∧
      (∀ (k : ℕ), 1 ≤ k → k ≤ M → ∀ (F : Spatial.Bosons.Coordinates k → ℝ) (hF : Measurable F)
        (A : ℝ), 0 ≤ A → (∀ z, |F z| ≤ A) →
        Integrable (fieldDensityPolynomial F) law ∧
        Integrable (fun q : Spatial.EuclideanSpace3 => fieldDensityPolynomial F (StrongCoupling.Analysis.Sobolev.lpTranslation 2 q StrongCoupling.Pekar.centeredField))
          (pekarNearestTranslateLaw η law) ∧
        |(∫ f : Spatial.OnePhonon, fieldDensityPolynomial F f ∂law) -
          (∫ q : Spatial.EuclideanSpace3, fieldDensityPolynomial F (StrongCoupling.Analysis.Sobolev.lpTranslation 2 q StrongCoupling.Pekar.centeredField)
            ∂pekarNearestTranslateLaw η law)| ≤ C*A*(Real.sqrt A0+η)) ∧
      (Integrable (fun f : Spatial.OnePhonon => ‖f-ref‖^2) law ∧
       Integrable (fun q : Spatial.EuclideanSpace3 => ‖StrongCoupling.Analysis.Sobolev.lpTranslation 2 q StrongCoupling.Pekar.centeredField-ref‖^2)
         (pekarNearestTranslateLaw η law) ∧
       |(∫ f : Spatial.OnePhonon, ‖f-ref‖^2 ∂law) -
         (∫ q : Spatial.EuclideanSpace3, ‖StrongCoupling.Analysis.Sobolev.lpTranslation 2 q StrongCoupling.Pekar.centeredField-ref‖^2
           ∂pekarNearestTranslateLaw η law)| ≤ C*(Real.sqrt A0+η)) := by
  let m := 2*M-1
  let L0 : ℝ := (2:ℝ)^(4*M-2)*(1+(C₀+D+(m:ℝ))^m)
  obtain ⟨Cp,hCp,hpoly⟩ := polynomialObservableTransfer M hM L0
  obtain ⟨Cs,hCs,hshift⟩ := shiftedNormObservableTransfer ref L0
  refine ⟨Cp+Cs,add_pos hCp hCs,?_⟩
  intro law hprob α hα d hD A0 η hη hiDist hbDist hMom
  have hm : 1 ≤ m := by dsimp only [m]; omega
  have he : 2*m = 4*M-2 := by dsimp only [m]; omega
  have hr := hMom m hm
  have hu := coherentLaw_uniform_one_add_moment law hprob α C₀ D hα hC d m hD hr.1 hr.2
  have hi := hu.1
  have hb := hu.2
  rw [he] at hi hb
  have hbL : (∫ f : Spatial.OnePhonon, (1+‖f‖)^(4*M-2) ∂law) ≤ L0 := hb
  have hp := hpoly law hprob A0 η hη hiDist hbDist hi hbL
  have hs := hshift M hM law hprob A0 η hη hiDist hbDist hi hbL
  have hn : 0 ≤ Real.sqrt A0+η := add_nonneg (Real.sqrt_nonneg _) hη.le
  refine ⟨hp.1,?_,?_⟩
  · intro k hk hkM F hF A hA hbound
    have ht := hp.2 k hk hkM F hF A hA hbound
    refine ⟨ht.1,ht.2.1,ht.2.2.trans ?_⟩
    apply mul_le_mul_of_nonneg_right _ hn
    exact mul_le_mul_of_nonneg_right (by linarith : Cp ≤ Cp+Cs) hA
  · refine ⟨hs.1,hs.2.1,hs.2.2.trans ?_⟩
    exact mul_le_mul_of_nonneg_right (by linarith : Cs ≤ Cp+Cs) hn

end Spatial.Analysis

end
end

section

/-! One original-state concentration measure, before every polynomial test,
with the exact common energy budget retained for the scale choice. -/
noncomputable section
open MeasureTheory
open scoped BigOperators InnerProductSpace Classical
namespace Spatial.Analysis
open Spatial.Bosons
private local instance : MeasurableSpace Spatial.OnePhonon := borel _
private local instance : BorelSpace Spatial.OnePhonon := ⟨rfl⟩
variable {K : Type*}

theorem simultaneousConcentrationBudget (B : HilbertBasis K ℂ OneBoson)
    (M : ℕ) (hM : 1 ≤ M) (C₀ D : ℝ) (hC : 0 ≤ C₀) (ref : OneBoson) :
    ∃ Ce Cs : ℝ, 0 < Ce ∧ 0 < Cs ∧ ∀ (J : Type) (α Λ h L ε η : ℝ)
      (hα : 1 ≤ α) (hΛ : 1 ≤ Λ) (hh : 0 < h) (hhΛ : h ≤ Λ)
      (hL : 1 ≤ L) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hη : 0 < η)
      (b : HilbertBasis (Fin (momentumCubeModeCount Λ h (lt_of_lt_of_le zero_lt_one hΛ)) ⊕ J) ℂ OneBoson),
      (∀ j, b (Sum.inl j) = momentumCubeFiniteModes Λ h (lt_of_lt_of_le zero_lt_one hΛ) j) →
      (momentumCubeModeCount Λ h (lt_of_lt_of_le zero_lt_one hΛ):ℝ)*α⁻¹^2 ≤ D →
      ∀ (N : ℕ), (N:ℝ) ≤ C₀*α^2 → ∀ (u : FreeFormDomain), ‖u.val‖ = 1 →
      (cutoff Sector N).compLp (u.val : ElectronPhononSpace) = u.val →
      (fullSpacePhysicalForm α hα (show freeFormOperator.domain from u)
        (show freeFormOperator.domain from u)).re ≤ StrongCoupling.Pekar.massEnergy 1+ε →
      let A0 := ε+Ce*(L⁻¹^2+1/Real.sqrt Λ+L*h*Real.sqrt Λ) +
        (momentumCubeModeCount Λ h (lt_of_lt_of_le zero_lt_one hΛ):ℝ)*(α^2)⁻¹
      ∃ μ : Measure Spatial.EuclideanSpace3, IsProbabilityMeasure μ ∧
        (∀ (k : ℕ), k+1 ≤ M → ∀ (F : Coordinates (k+1) → ℝ) (hF : Measurable F)
          (A : ℝ) (hA : 0 ≤ A) (hbound : ∀ z, |F z| ≤ A),
          Integrable (fun q => fieldDensityPolynomial F (StrongCoupling.Analysis.Sobolev.lpTranslation 2 q StrongCoupling.Pekar.centeredField)) μ ∧
          |(⟪(u.val : ElectronPhononSpace),
            (empiricalPolynomialCutoffAction α A (k+1) N F hF hA hbound).compLpL 2 volume (u.val : ElectronPhononSpace)⟫_ℂ).re -
            (∫ q, fieldDensityPolynomial F (StrongCoupling.Analysis.Sobolev.lpTranslation 2 q StrongCoupling.Pekar.centeredField) ∂μ)| ≤
          empiricalCollisionConstant (k+1) C₀ α A +
          2*Real.sqrt ((k+1:ℕ):ℝ)*C₀^(((k+1:ℕ):ℝ)-1/2)*A*Real.sqrt A0 +
          coherentOrderingErrorConstant (k+1) C₀ D*A*
            ((momentumCubeModeCount Λ h (lt_of_lt_of_le zero_lt_one hΛ):ℝ)*α⁻¹^2) +
          Cs*A*(Real.sqrt (A0/StrongCoupling.Pekar.fieldStabilityConstant)+η)) ∧
        (∃ w : (physicalNumberPower (1/2)).domain,
          w.val = (fiberWeylUnitary (fun _ => (α:ℂ) • ref) stronglyMeasurable_const).symm u.val ∧
          Integrable (fun q => ‖StrongCoupling.Analysis.Sobolev.lpTranslation 2 q StrongCoupling.Pekar.centeredField-ref‖^2) μ ∧
          |(α^2)⁻¹*‖physicalNumberPower (1/2) w‖^2 -
            (∫ q, ‖StrongCoupling.Analysis.Sobolev.lpTranslation 2 q StrongCoupling.Pekar.centeredField-ref‖^2 ∂μ)| ≤
          A0+2*‖ref‖*Real.sqrt A0 +
          (momentumCubeModeCount Λ h (lt_of_lt_of_le zero_lt_one hΛ):ℝ)*(α^2)⁻¹ +
          Cs*(Real.sqrt (A0/StrongCoupling.Pekar.fieldStabilityConstant)+η)) := by
  obtain ⟨Ce,hCe,hcommon⟩ := uniformCommonCoherentBudgets B C₀ hC
  obtain ⟨Cs,hCs,hselector⟩ := commonPekarSelectorTransfer M hM C₀ D hC ref
  refine ⟨Ce,Cs,hCe,hCs,?_⟩
  intro J α Λ h L ε η hα hΛ hh hhΛ hL hε0 hε1 hη b hb hD N hN u hunit hcut henergy
  obtain ⟨G,U,hG,hUG,hrest,hobs,hshift⟩ :=
    hcommon J α Λ h L ε hα hΛ hh hhΛ hL hε0 hε1 b hb N hN u hunit hcut henergy
  rcases hrest with ⟨hprob,hiQ,hiE,hiDist,hE,htQ,hDist,hMom⟩
  let law := localizedCoherentFieldLaw b L α (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))
  let A0 := ε+Ce*(L⁻¹^2+1/Real.sqrt Λ+L*h*Real.sqrt Λ) +
    (momentumCubeModeCount Λ h (lt_of_lt_of_le zero_lt_one hΛ):ℝ)*(α^2)⁻¹
  have hs := hselector law hprob α hα _ hD (A0/StrongCoupling.Pekar.fieldStabilityConstant) η hη hiDist hDist hMom
  refine ⟨pekarNearestTranslateLaw η law,hs.1,?_,?_⟩
  · intro k hk F hF A hA hbound
    have hp := hs.2.1 (k+1) (by omega) hk F hF A hA hbound
    have ho := hobs D hD k F hF A hA hbound
    refine ⟨hp.2.1, (abs_sub_le _ _ _).trans (add_le_add ho hp.2.2) |>.trans ?_⟩
    have hc : 0 ≤ 2*Real.sqrt ((k+1:ℕ):ℝ)*C₀^(((k+1:ℕ):ℝ)-1/2)*A := by positivity
    have hh := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt htQ) hc
    dsimp only [A0] at hh ⊢
    linarith only [hh]
  · obtain ⟨w,hw,hi,hd⟩ := hshift ref
    refine ⟨w,hw,hs.2.2.2.1,(abs_sub_le _ _ _).trans (add_le_add hd hs.2.2.2.2) |>.trans ?_⟩
    have hh := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt htQ)
      (show 0 ≤ 2*‖ref‖ by positivity)
    dsimp only [A0] at hh ⊢
    linarith only [hh,htQ]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory Filter
open scoped BigOperators InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons

/-- Literal empirical-density moments against the DERIVED original Born law
are exactly the original physical multiplier expectations, with every repeated
index retained. All integrability and cutoff graph inputs are derived. -/
theorem jointConfiguration_empirical_expectation (α A : ℝ) (k N : ℕ)
    (F : Coordinates k → ℝ) (hF : Measurable F) (hA : 0 ≤ A) (hbound : ∀ z, |F z| ≤ A)
    (u : ElectronPhononSpace) (hcut : (cutoff Sector N).compLp u = u) :
    Integrable (fun c : JointConfiguration => densityPolynomialObservable F (scaledEmpiricalConfigurationMeasure α c.2))
      (jointConfigurationMeasure u) ∧
    (⟪u,(empiricalPolynomialCutoffAction α A k N F hF hA hbound).compLp u⟫_ℂ).re =
      ∫ c : JointConfiguration, densityPolynomialObservable F (scaledEmpiricalConfigurationMeasure α c.2)
        ∂jointConfigurationMeasure u := by
  let m := empiricalPolynomialCutoffSymbol α k N F
  let hm := empiricalPolynomialCutoffSymbol_measurable α k N F hF
  let B := ((α^2)⁻¹)^k*(N:ℝ)^k*A
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  let hb := empiricalPolynomialCutoffSymbol_bound α A k N F hA hbound
  let hp := empiricalPolynomialCutoffSymbol_permutation α k N F
  have hMeas : Measurable (fun c : JointConfiguration => m c.1 c.2) :=
    jointConfiguration_measurable _ hm
  have hi := jointConfigurationMeasure_integrable u (fun c => m c.1 c.2) hMeas B (fun c => hb c.1 c.2)
  have he : (fun c : JointConfiguration => densityPolynomialObservable F (scaledEmpiricalConfigurationMeasure α c.2)) =ᵐ[jointConfigurationMeasure u]
      (fun c => m c.1 c.2) := by
    filter_upwards [jointConfigurationMeasure_ae_cutoff u N hcut] with c hc
    simp only [m,empiricalPolynomialCutoffSymbol,ite_eq_left hc,empiricalPolynomialSymbol]
  have hExp := jointConfigurationMeasure_boundedFockAction_expectation m hm B hB hb hp u
  have hExp' : (⟪u,(empiricalPolynomialCutoffAction α A k N F hF hA hbound).compLp u⟫_ℂ).re =
      ∫ c : JointConfiguration, m c.1 c.2 ∂jointConfigurationMeasure u := hExp
  exact ⟨hi.congr he.symm,hExp'.trans (integral_congr_ae he.symm)⟩

end Spatial.Analysis

end
end

section

namespace Spatial.Analysis

/-- Turn the energy-scale error into the common concentration rate. -/
theorem concentration_sqrt_error_bound (ε r a b t : ℝ)
    (hε : 0 ≤ ε) (hr : 0 ≤ r) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ht : 0 ≤ t) (hbound : t ≤ a * ε + b * r ^ 2) :
    Real.sqrt t ≤ Real.sqrt (a + b) * max (Real.sqrt ε) r := by
  let δ := max (Real.sqrt ε) r
  have hd : 0 ≤ δ := le_trans hr (le_max_right _ _)
  have he : ε ≤ δ ^ 2 := by
    have he' : Real.sqrt ε ≤ δ := le_max_left _ _
    nlinarith only [Real.sq_sqrt hε, sq_nonneg (δ - Real.sqrt ε),
      mul_nonneg (Real.sqrt_nonneg ε) (sub_nonneg.mpr he')]
  have hr' : r ^ 2 ≤ δ ^ 2 := by
    have := le_max_right (Real.sqrt ε) r
    nlinarith only [this, hr, hd]
  have htotal : t ≤ (a + b) * δ ^ 2 := by
    nlinarith only [hbound, mul_le_mul_of_nonneg_left he ha,
      mul_le_mul_of_nonneg_left hr' hb]
  have hab : 0 ≤ a + b := add_nonneg ha hb
  have hp : 0 ≤ Real.sqrt (a + b) * δ := mul_nonneg (Real.sqrt_nonneg _) hd
  have hs := Real.sq_sqrt ht
  have hs' := Real.sq_sqrt hab
  change Real.sqrt t ≤ Real.sqrt (a + b) * δ
  nlinarith only [htotal, hs, hs', Real.sqrt_nonneg t, hp,
    sq_nonneg (Real.sqrt t - Real.sqrt (a + b) * δ)]

theorem concentration_linear_error_bound (ε r a b t : ℝ)
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hbound : t ≤ a * ε + b * r ^ 2) :
    t ≤ (a + b) * max (Real.sqrt ε) r := by
  have he : ε ≤ Real.sqrt ε := by
    have hs := Real.sq_sqrt hε
    have hn := Real.sqrt_nonneg ε
    nlinarith only [hs, hn, hε, hε1]
  have he' : ε ≤ max (Real.sqrt ε) r := he.trans (le_max_left _ _)
  have hr' : r ^ 2 ≤ max (Real.sqrt ε) r := by
    have := le_max_right (Real.sqrt ε) r
    nlinarith only [this, hr, hr1]
  nlinarith only [hbound, mul_le_mul_of_nonneg_left he' ha,
    mul_le_mul_of_nonneg_left hr' hb]

end Spatial.Analysis

end

section

noncomputable section
namespace Spatial.Analysis

/-- All energy and selector errors at a single rate, with constants chosen
before the state-dependent energy budget q. -/
theorem concentration_rate_budget (K τ ε r q : ℝ)
    (hK : 0 ≤ K) (hτ : 0 < τ) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hr : 0 ≤ r) (hr1 : r ≤ 1) (hq : 0 ≤ q) (hqb : q ≤ ε+K*r^2) :
    q ≤ (1+K)*max (Real.sqrt ε) r ∧
    Real.sqrt q ≤ Real.sqrt (1+K)*max (Real.sqrt ε) r ∧
    Real.sqrt (q/τ)+r ≤ (Real.sqrt (1/τ+K/τ)+1)*max (Real.sqrt ε) r ∧
    r^2 ≤ max (Real.sqrt ε) r := by
  have hq' : q ≤ 1*ε+K*r^2 := by simpa using hqb
  have hdiv : q/τ ≤ (1/τ)*ε+(K/τ)*r^2 := by
    have := div_le_div_of_nonneg_right hqb hτ.le
    calc
      q/τ ≤ (ε+K*r^2)/τ := this
      _ = (1/τ)*ε+(K/τ)*r^2 := by ring
  have hs := concentration_sqrt_error_bound ε r (1/τ) (K/τ) (q/τ)
    hε hr (by positivity) (div_nonneg hK hτ.le) (div_nonneg hq hτ.le) hdiv
  refine ⟨concentration_linear_error_bound ε r 1 K q hε hε1 hr hr1 (by norm_num) hK hq',
    concentration_sqrt_error_bound ε r 1 K q hε hr (by norm_num) hK hq hq', ?_, ?_⟩
  · have := le_max_right (Real.sqrt ε) r
    linarith only [hs,this]
  · have := le_max_right (Real.sqrt ε) r
    nlinarith only [this,hr,hr1]

end Spatial.Analysis

end
end
