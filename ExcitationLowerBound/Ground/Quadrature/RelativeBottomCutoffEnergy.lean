import ExcitationLowerBound.Ground.Displacement.ConfigurationLocalizationIdentity
import ExcitationLowerBound.Ground.Displacement.UnshiftedCenteredSupport
import ExcitationLowerBound.Ground.Displacement.PekarTranslationDensityMoment
import ExcitationLowerBound.Ground.Displacement.PhysicalEnergyWindowKinetic
import ExcitationLowerBound.Ground.Preparation.InverseFourthThreshold
import ExcitationLowerBound.Ground.Preparation.PhysicalSingularInteractionDecay
import ExcitationLowerBound.Tube.Gap.FiberExteriorGap
import StrongCoupling.Classical.Minimizers.Centered
import StrongCoupling.Spatial.Analysis.SmoothTestDensity

/-!
# Relative Bottom Cutoff Energy
-/

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

/-- Normalized chi(N/M) on the original joint form domain. -/
def normalizedNumberProfileFormInput (χ : ℝ → ℝ) (hχ : ∀ t, |χ t| ≤ 1)
    (M : ℝ) (u : FreeFormDomain) : FreeFormDomain :=
  ((‖(numberProfileFormInput χ hχ M u).val‖⁻¹:ℝ):ℂ) • numberProfileFormInput χ hχ M u

/-- The form-domain and strong-number normalizations have the same physical
value, for the same original state. -/
theorem normalizedNumberProfileFormInput_value (χ : ℝ → ℝ) (hχ : ∀ t, |χ t| ≤ 1)
    (M : ℝ) (u : FreeFormDomain) (U : physicalNumberOperator.domain) (he : u.val=U.val) :
    (normalizedNumberProfileFormInput χ hχ M u).val=
      (normalizedPhysicalNumberProfileInput χ hχ M U).val := by
  have hX : (numberProfileFormInput χ hχ M u).val=(physicalNumberProfileInput χ hχ M U).val :=
    congrArg (amplify volume (numberProfileMultiplier χ hχ M)) he
  change ((‖(numberProfileFormInput χ hχ M u).val‖⁻¹:ℝ):ℂ) •
      (numberProfileFormInput χ hχ M u).val = _
  rw [hX]
  rfl

/-- Native constant Weyl maps are linear on the original full form domain. -/
lemma constantWeylFormInput_smul (f : OneBoson) (c : ℂ) (u : FreeFormDomain) :
    constantWeylFormInput f (c • u)=c • constantWeylFormInput f u := by
  apply Subtype.ext
  exact (fiberWeylUnitary (fun _ => f) stronglyMeasurable_const).map_smul c u.val

lemma constantWeylPhysicalEnergy_real_smul (α : ℝ) (ha : 1 ≤ α)
    (f : OneBoson) (c : ℝ) (u : FreeFormDomain) :
    constantWeylPhysicalEnergy α ha f ((c:ℂ) • u)=c^2*constantWeylPhysicalEnergy α ha f u := by
  unfold constantWeylPhysicalEnergy
  rw [constantWeylFormInput_smul]
  exact fullSpacePhysicalForm_real_smul α ha c (constantWeylFormInput f u)

/-- Exact original shifted energy of the retained normalized state. -/
theorem normalizedNumberProfileFormInput_energy (α : ℝ) (ha : 1 ≤ α)
    (f : OneBoson) (χ : ℝ → ℝ) (hχ : ∀ t, |χ t| ≤ 1) (M : ℝ) (u : FreeFormDomain) :
    constantWeylPhysicalEnergy α ha f (normalizedNumberProfileFormInput χ hχ M u)=
      constantWeylPhysicalEnergy α ha f (numberProfileFormInput χ hχ M u)/
        ‖(numberProfileFormInput χ hχ M u).val‖^2 := by
  unfold normalizedNumberProfileFormInput
  rw [constantWeylPhysicalEnergy_real_smul]
  simp only [div_eq_mul_inv, inv_pow]
  ring

end Spatial.Analysis

end
end

section

noncomputable section
open scoped InnerProductSpace NNReal
namespace Spatial.Analysis
open Spatial.Bosons Spatial.Operators SpatialInteraction.GrossTransform

/-- Native shifted IMS estimate, retaining the actual graph norms before
specialization to the source uniform kinetic/number window. -/
theorem numberProfile_shiftedIMS :
    ∃ C : ℝ, 0 < C ∧ ∀ (α : ℝ) (ha : 1 ≤ α) (f : OneBoson)
      (χ η : ℝ → ℝ) (hχ : ∀ t, |χ t| ≤ 1) (hη : ∀ t, |η t| ≤ 1)
      (hpart : ∀ t, χ t^2+η t^2=1) (Lχ Lη : ℝ≥0)
      (hLχ : LipschitzWith Lχ χ) (hLη : LipschitzWith Lη η) (M : ℝ), 1 ≤ M →
      ∀ u : FreeFormDomain,
      let X := numberProfileFormInput χ hχ M u
      let Y := numberProfileFormInput η hη M u
      |constantWeylPhysicalEnergy α ha f X+constantWeylPhysicalEnergy α ha f Y-
        constantWeylPhysicalEnergy α ha f u| ≤
      C*(((Lχ:ℝ)^2+(Lη:ℝ)^2)/M^2)*
        (‖freeMomentumModulus ⟨u.val,freeForm_momentum_mem
          (show freeFormOperator.domain from u)⟩‖^2+
         α⁻¹^2*‖physicalNumberPower (1/2) (uniformRootInput u)‖^2+‖u.val‖^2)+
      2*α⁻¹^2*(((Lχ:ℝ)^2+(Lη:ℝ)^2)/(2*M^2))*‖f‖*‖u.val‖*‖freeFormNumberMap u‖ := by
  obtain ⟨C,hC,hims⟩ := numberProfile_fullIMS
  refine ⟨C,hC,?_⟩
  intro α ha f χ η hχ hη hpart Lχ Lη hLχ hLη M hM u
  have hfull := hims α ha χ η hχ hη hpart Lχ Lη hLχ hLη M hM u
  have hc := numberProfile_constantAnnihilation_localization_bound χ η hχ hη hpart Lχ Lη hLχ hLη M hM f u
  have hs : 0 ≤ 2*α⁻¹^2 := by positivity
  dsimp only
  rw [numberProfile_shiftedEnergy_localization_identity α ha f χ η hχ hη hpart M u]
  have hreal := (Complex.abs_re_le_norm
    (physicalConstantAnnihilationPairing f (numberProfileFormInput χ hχ M u)+
      physicalConstantAnnihilationPairing f (numberProfileFormInput η hη M u)-
      physicalConstantAnnihilationPairing f u)).trans hc
  have hscaled := mul_le_mul_of_nonneg_left hreal hs
  have habs : |2*α⁻¹^2*(physicalConstantAnnihilationPairing f (numberProfileFormInput χ hχ M u)+
      physicalConstantAnnihilationPairing f (numberProfileFormInput η hη M u)-
      physicalConstantAnnihilationPairing f u).re| ≤
      2*α⁻¹^2*(((Lχ:ℝ)^2+(Lη:ℝ)^2)/(2*M^2))*‖f‖*‖u.val‖*‖freeFormNumberMap u‖ := by
    rw [abs_mul,abs_of_nonneg hs]
    exact hscaled.trans_eq (by ring)
  exact (abs_add_le _ _).trans (add_le_add hfull habs)

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons SpatialInteraction.GrossTransform

/-- Original full physical complement mass bound, from the actual retained
number-graph disintegration and the unscaled physical Nhalf. -/
theorem numberProfile_full_complement_mass (η : ℝ → ℝ) (hη : ∀ t, |η t| ≤ 1)
    (M : ℝ) (hM : 1 ≤ M) (hzero : ∀ t : ℝ, t ≤ 1/2 → η t=0)
    (u : FreeFormDomain) :
    ‖amplify volume (numberProfileMultiplier η hη M) u.val‖^2 ≤
      (2/M)*‖physicalNumberPower (1/2) (uniformRootInput u)‖^2 := by
  let G := unshiftedNumberGraphFamily u
  let Y := numberProfileMultiplier η hη M
  have hhalf := electronNumberGraph_numberHalf_physical G (uniformRootInput u)
    (unshiftedNumberGraphFamily_embedding u)
  rw [← hhalf,l2_norm_sq (𝕜 := ℂ),l2_norm_sq (𝕜 := ℂ),← integral_const_mul]
  have hi := (Lp.memLp (numberHalfMap.compLpL 2 volume G)).integrable_norm_pow (p := 2) (by norm_num)
  apply integral_mono_ae
    ((Lp.memLp (amplify volume Y u.val)).integrable_norm_pow (p := 2) (by norm_num)) (hi.const_mul (2/M))
  filter_upwards [amplify_ae volume Y u.val,unshiftedNumberGraphFamily_embedding_ae u,
    numberHalfMap.coeFn_compLpL G] with x hy hg hn
  rw [hy,hn,← hg]
  exact numberProfile_complement_mass η hη M hM hzero (G x)

/-- Literal beta=1-norm(Xw)^2 and its original unscaled number-energy bound. -/
theorem numberProfile_retained_mass (χ η : ℝ → ℝ)
    (hχ : ∀ t, |χ t| ≤ 1) (hη : ∀ t, |η t| ≤ 1)
    (hpart : ∀ t, χ t^2+η t^2=1) (M : ℝ) (hM : 1 ≤ M)
    (hzero : ∀ t : ℝ, t ≤ 1/2 → η t=0) (u : FreeFormDomain) (hu : ‖u.val‖=1) :
    ‖amplify volume (numberProfileMultiplier η hη M) u.val‖^2=
      1-‖amplify volume (numberProfileMultiplier χ hχ M) u.val‖^2 ∧
    ‖amplify volume (numberProfileMultiplier η hη M) u.val‖^2 ≤
      (2/M)*‖physicalNumberPower (1/2) (uniformRootInput u)‖^2 := by
  have hn := numberProfile_full_partition_norm χ η hχ hη hpart M u.val
  rw [hu,one_pow] at hn
  exact ⟨by linarith only [hn],numberProfile_full_complement_mass η hη M hM hzero u⟩

end Spatial.Analysis

end
end

section

noncomputable section
open scoped NNReal
namespace Spatial.Analysis
open Spatial.Bosons Spatial.Operators SpatialInteraction.GrossTransform

/-- Shifted-number IMS and retained norm, for the original
W(alpha phi)* H_alpha W(alpha phi) physical energy. No ground-energy input. -/
theorem shiftedNumberLocalization
    (χ η : ℝ → ℝ) (hχ : ∀ t, |χ t| ≤ 1) (hη : ∀ t, |η t| ≤ 1)
    (hpart : ∀ t, χ t^2+η t^2=1) (Lχ Lη : ℝ≥0)
    (hLχ : LipschitzWith Lχ χ) (hLη : LipschitzWith Lη η)
    (hzero : ∀ t : ℝ, t ≤ 1/2 → η t=0) (B : ℝ) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (α : ℝ) (ha : 1 ≤ α) (M : ℝ), 1 ≤ M →
      ∀ u : FreeFormDomain, ‖u.val‖=1 →
      ‖freeMomentumModulus ⟨u.val,freeForm_momentum_mem
        (show freeFormOperator.domain from u)⟩‖+‖u.val‖ ≤ B →
      ‖freeFormNumberMap u‖ ≤ B*α →
      let X := numberProfileFormInput χ hχ M u
      let Y := numberProfileFormInput η hη M u
      |constantWeylPhysicalEnergy α ha ((α:ℂ) • StrongCoupling.Pekar.centeredField) X+
        constantWeylPhysicalEnergy α ha ((α:ℂ) • StrongCoupling.Pekar.centeredField) Y-
        constantWeylPhysicalEnergy α ha ((α:ℂ) • StrongCoupling.Pekar.centeredField) u| ≤ C/M^2 ∧
      ‖Y.val‖^2=1-‖X.val‖^2 ∧
      ‖Y.val‖^2 ≤ (2/M)*‖physicalNumberPower (1/2) (uniformRootInput u)‖^2 := by
  obtain ⟨C₀,hC₀,hims⟩ := numberProfile_shiftedIMS
  let K := (Lχ:ℝ)^2+(Lη:ℝ)^2
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  let C := C₀*K*(3*B^2)+K*‖StrongCoupling.Pekar.centeredField‖*B+1
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C,hC,?_⟩
  intro α ha M hM u hn hkin hnumber
  have hp : 0 < α := lt_of_lt_of_le zero_lt_one ha
  have hMp : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hbase : ‖u.val‖ ≤ B := by linarith only [hkin,norm_nonneg (freeMomentumModulus
    ⟨u.val,freeForm_momentum_mem (show freeFormOperator.domain from u)⟩)]
  have hpkin : ‖freeMomentumModulus ⟨u.val,freeForm_momentum_mem
      (show freeFormOperator.domain from u)⟩‖ ≤ B := by linarith only [hkin,norm_nonneg u.val]
  have hNsq := (sq_le_sq₀ (norm_nonneg (freeFormNumberMap u)) (mul_nonneg hB.le hp.le)).mpr hnumber
  have hgraph := freeFormNumberMap_norm_sq u
  have hhalf : ‖physicalNumberPower (1/2) (uniformRootInput u)‖^2 ≤ (B*α)^2 := by
    nlinarith only [hNsq,hgraph,sq_nonneg ‖u.val‖]
  have hnscaled : α⁻¹^2*‖physicalNumberPower (1/2) (uniformRootInput u)‖^2 ≤ B^2 := by
    have hh := mul_le_mul_of_nonneg_left hhalf (sq_nonneg α⁻¹)
    exact hh.trans_eq (by field_simp)
  have hbasesq := (sq_le_sq₀ (norm_nonneg u.val) hB.le).mpr hbase
  have hkinsq := (sq_le_sq₀ (norm_nonneg _) hB.le).mpr hpkin
  have hsum : ‖freeMomentumModulus ⟨u.val,freeForm_momentum_mem
      (show freeFormOperator.domain from u)⟩‖^2+
      α⁻¹^2*‖physicalNumberPower (1/2) (uniformRootInput u)‖^2+‖u.val‖^2 ≤ 3*B^2 := by
    linarith only [hnscaled,hbasesq,hkinsq]
  have hraw := hims α ha ((α:ℂ) • StrongCoupling.Pekar.centeredField) χ η hχ hη hpart Lχ Lη hLχ hLη M hM u
  rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg hp.le,hn] at hraw
  have hmain := mul_le_mul_of_nonneg_left hsum
    (mul_nonneg hC₀.le (div_nonneg hK (sq_nonneg M)))
  rw [hn] at hmain
  have hcorr := mul_le_mul_of_nonneg_left hnumber
    (by positivity : 0 ≤ 2*α⁻¹^2*(K/(2*M^2))*(α*‖StrongCoupling.Pekar.centeredField‖)*1)
  have hcorr' : 2*α⁻¹^2*(K/(2*M^2))*(α*‖StrongCoupling.Pekar.centeredField‖)*1*‖freeFormNumberMap u‖ ≤
      K*‖StrongCoupling.Pekar.centeredField‖*B/M^2 := hcorr.trans_eq (by field_simp)
  have hmass := numberProfile_retained_mass χ η hχ hη hpart M hM hzero u hn
  refine ⟨hraw.trans ((add_le_add hmain hcorr').trans ?_),hmass⟩
  dsimp only [C]
  have hpos : 0 ≤ (M^2)⁻¹ := inv_nonneg.mpr (sq_nonneg M)
  field_simp
  nlinarith only [hMp]

end Spatial.Analysis

end
end

section

noncomputable section
namespace Spatial.Analysis
open Spatial.Bosons

/-- Actual ambient norm preservation of the original constant Weyl form map. -/
theorem constantWeylFormInput_norm (f : OneBoson) (u : FreeFormDomain) :
    ‖(constantWeylFormInput f u).val‖=‖u.val‖ :=
  (fiberWeylUnitary (fun _ => f) MeasureTheory.stronglyMeasurable_const).norm_map u.val

/-- Actual inverse in the same original full form domain. -/
theorem constantWeylFormInput_neg_cancel (f : OneBoson) (u : FreeFormDomain) :
    constantWeylFormInput f (constantWeylFormInput (-f) u)=u := by
  apply Subtype.ext
  change fiberWeylUnitary (fun _ => f) MeasureTheory.stronglyMeasurable_const
    (fiberWeylUnitary (fun _ => -f) MeasureTheory.stronglyMeasurable_const u.val)=u.val
  rw [← fiberWeylUnitary_symm_apply (fun _ => f) MeasureTheory.stronglyMeasurable_const]
  exact LinearIsometryEquiv.apply_symm_apply _ _

/-- Shifted unit energies are EXACTLY the original physical unit energies,
not merely bounded below by a different variational quantity. -/
theorem constantWeylPhysicalUnitEnergies_eq (α : ℝ) (ha : 1 ≤ α) (f : OneBoson) :
    (constantWeylPhysicalEnergy α ha f '' {u : FreeFormDomain | ‖u.val‖=1})=
      fullSpacePhysicalUnitEnergies α ha := by
  ext e
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact ⟨constantWeylFormInput f u,(constantWeylFormInput_norm f u).trans hu,rfl⟩
  · rintro ⟨u,hu,rfl⟩
    refine ⟨constantWeylFormInput (-f) u,(constantWeylFormInput_norm (-f) u).trans hu,?_⟩
    unfold constantWeylPhysicalEnergy
    rw [constantWeylFormInput_neg_cancel]

/-- Exact variational-bottom identity, with the original ambient normalization. -/
theorem constantWeylPhysicalBottom_eq (α : ℝ) (ha : 1 ≤ α) (f : OneBoson) :
    sInf (constantWeylPhysicalEnergy α ha f '' {u : FreeFormDomain | ‖u.val‖=1})=
      fullSpacePhysicalBottom α ha := by
  rw [constantWeylPhysicalUnitEnergies_eq]
  rfl

/-- The original exact bottom bounds the actual shifted physical form
homogeneously on every original form vector. -/
theorem constantWeylPhysicalBottom_lower_bound (α : ℝ) (ha : 1 ≤ α) (f : OneBoson)
    (u : FreeFormDomain) :
    fullSpacePhysicalBottom α ha*‖u.val‖^2 ≤ constantWeylPhysicalEnergy α ha f u := by
  have h := fullSpacePhysicalBottom_lower_bound α ha (constantWeylFormInput f u)
  rw [constantWeylFormInput_norm] at h
  exact h

end Spatial.Analysis

end
end

section

noncomputable section
open scoped NNReal
namespace Spatial.Analysis
open Spatial.Bosons Spatial.Operators

/-- Source normalized cutoff energy relative to ANY proved bottom on the
actual shifted physical form. No sign restriction on the bottom is used. -/
theorem relativeBottomCutoffEnergy
    (χ η : ℝ → ℝ) (hχ : ∀ t, |χ t| ≤ 1) (hη : ∀ t, |η t| ≤ 1)
    (hpart : ∀ t, χ t^2+η t^2=1) (Lχ Lη : ℝ≥0)
    (hLχ : LipschitzWith Lχ χ) (hLη : LipschitzWith Lη η)
    (hzero : ∀ t : ℝ, t ≤ 1/2 → η t=0) (B : ℝ) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (α : ℝ) (ha : 1 ≤ α) (M : ℝ), 1 ≤ M →
      ∀ u : FreeFormDomain, ‖u.val‖=1 →
      ‖freeMomentumModulus ⟨u.val,freeForm_momentum_mem
        (show freeFormOperator.domain from u)⟩‖+‖u.val‖ ≤ B →
      ‖freeFormNumberMap u‖ ≤ B*α →
      ∀ b : ℝ, (∀ v : FreeFormDomain, b*‖v.val‖^2 ≤
        constantWeylPhysicalEnergy α ha ((α:ℂ) • StrongCoupling.Pekar.centeredField) v) →
      let X := numberProfileFormInput χ hχ M u
      let Y := numberProfileFormInput η hη M u
      let β := ‖Y.val‖^2
      β < 1 →
      constantWeylPhysicalEnergy α ha ((α:ℂ) • StrongCoupling.Pekar.centeredField) X/(1-β)-
        constantWeylPhysicalEnergy α ha ((α:ℂ) • StrongCoupling.Pekar.centeredField) u ≤
      ((constantWeylPhysicalEnergy α ha ((α:ℂ) • StrongCoupling.Pekar.centeredField) u-b)*β+C/M^2)/(1-β) := by
  obtain ⟨C,hC,hims⟩ := shiftedNumberLocalization χ η hχ hη hpart Lχ Lη hLχ hLη hzero B hB
  refine ⟨C,hC,?_⟩
  intro α ha M hM u hn hkin hnumber b hbottom
  dsimp only
  intro hβ
  have hi := hims α ha M hM u hn hkin hnumber
  let X := numberProfileFormInput χ hχ M u
  let Y := numberProfileFormInput η hη M u
  let q := constantWeylPhysicalEnergy α ha ((α:ℂ) • StrongCoupling.Pekar.centeredField)
  have hloc : q X+q Y ≤ q u+C/M^2 := by
    have hh := (abs_le.mp hi.1).2
    linarith only [hh]
  have hret := Spatial.Forms.retained_energy_le_of_bottom_localization
    (sq_nonneg ‖Y.val‖) hβ (show q u ≤ b+(q u-b) by linarith)
    (hbottom Y) hloc
  linarith only [hret]

/-- Exact-bottom version uses the same original fullSpacePhysicalBottom,
whose variational transport and homogeneous lower bound are proved above. -/
theorem exactBottomCutoffEnergy
    (χ η : ℝ → ℝ) (hχ : ∀ t, |χ t| ≤ 1) (hη : ∀ t, |η t| ≤ 1)
    (hpart : ∀ t, χ t^2+η t^2=1) (Lχ Lη : ℝ≥0)
    (hLχ : LipschitzWith Lχ χ) (hLη : LipschitzWith Lη η)
    (hzero : ∀ t : ℝ, t ≤ 1/2 → η t=0) (B : ℝ) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (α : ℝ) (ha : 1 ≤ α) (M : ℝ), 1 ≤ M →
      ∀ u : FreeFormDomain, ‖u.val‖=1 →
      ‖freeMomentumModulus ⟨u.val,freeForm_momentum_mem
        (show freeFormOperator.domain from u)⟩‖+‖u.val‖ ≤ B →
      ‖freeFormNumberMap u‖ ≤ B*α →
      let X := numberProfileFormInput χ hχ M u
      let Y := numberProfileFormInput η hη M u
      let β := ‖Y.val‖^2
      β < 1 → ∀ ε : ℝ,
      constantWeylPhysicalEnergy α ha ((α:ℂ) • StrongCoupling.Pekar.centeredField) u ≤ fullSpacePhysicalBottom α ha+ε →
      constantWeylPhysicalEnergy α ha ((α:ℂ) • StrongCoupling.Pekar.centeredField) X/(1-β) ≤
        fullSpacePhysicalBottom α ha+(ε+C/M^2)/(1-β) := by
  obtain ⟨C,hC,hims⟩ := shiftedNumberLocalization χ η hχ hη hpart Lχ Lη hLχ hLη hzero B hB
  refine ⟨C,hC,?_⟩
  intro α ha M hM u hn hkin hnumber
  dsimp only
  intro hβ ε henergy
  have hi := hims α ha M hM u hn hkin hnumber
  let X := numberProfileFormInput χ hχ M u
  let Y := numberProfileFormInput η hη M u
  let q := constantWeylPhysicalEnergy α ha ((α:ℂ) • StrongCoupling.Pekar.centeredField)
  have hloc : q X+q Y ≤ q u+C/M^2 := by
    have hh := (abs_le.mp hi.1).2
    linarith only [hh]
  have hret := Spatial.Forms.retained_energy_le_of_bottom_localization
    (sq_nonneg ‖Y.val‖) hβ henergy
    (constantWeylPhysicalBottom_lower_bound α ha ((α:ℂ) • StrongCoupling.Pekar.centeredField) Y) hloc
  have hden : 1-‖Y.val‖^2 ≠ 0 := ne_of_gt (sub_pos.mpr hβ)
  have hupper : q u+(ε*‖Y.val‖^2+C/M^2)/(1-‖Y.val‖^2) ≤
      fullSpacePhysicalBottom α ha+ε+(ε*‖Y.val‖^2+C/M^2)/(1-‖Y.val‖^2) := by
    linarith only [henergy]
  have heq : fullSpacePhysicalBottom α ha+ε+(ε*‖Y.val‖^2+C/M^2)/(1-‖Y.val‖^2)=
      fullSpacePhysicalBottom α ha+(ε+C/M^2)/(1-‖Y.val‖^2) := by
    field_simp [hden]
    ring
  exact hret.trans (hupper.trans_eq heq)

end Spatial.Analysis

end
end
