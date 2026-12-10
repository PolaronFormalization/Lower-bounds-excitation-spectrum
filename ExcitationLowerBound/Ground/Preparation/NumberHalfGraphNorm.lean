import ExcitationLowerBound.Ground.Preparation.BoundedDensityCoherentAction
import StrongCoupling.Spatial.Fock.FiberWeyl
import StrongCoupling.Spatial.Fock.NumberConjugation
import StrongCoupling.Spatial.Fock.WeylGraphContinuity
import StrongCoupling.Spatial.Occupation.OccupationActions

/-!
# Number Half Graph Norm
-/

section

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Bosons

theorem boundedDensityOnNumber_smul (g : Spatial.EuclideanSpace3 → ℝ)
    (hg : Measurable g) (C : ℝ) (hC : 0 ≤ C) (hb : ∀ y, |g y| ≤ C)
    (c : ℂ) (u : numberOperator.domain) :
    boundedDensityOnNumber g hg C hC hb (c • u) =
      c • boundedDensityOnNumber g hg C hC hb u := by
  unfold boundedDensityOnNumber
  have hn : numberOperator (c • u) = c • numberOperator u := numberOperator.toFun.map_smul c u
  rw [hn, map_smul]

theorem boundedDensityOnNumber_weyl_coherent (g : Spatial.EuclideanSpace3 → ℝ)
    (hg : Measurable g) (C : ℝ) (hC : 0 ≤ C) (hb : ∀ y, |g y| ≤ C) (f t : OneBoson) :
    (weylUnitary f).symm
        (boundedDensityOnNumber g hg C hC hb (weylCoherentNumberInput f t)) =
      boundedDensityOnNumber g hg C hC hb (coherentNumberInput t) +
        ordinaryField (boundedDensityTest g hg C hb f)
          (coherentFieldInput (boundedDensityTest g hg C hb f) t) +
        ⟪f, boundedDensityTest g hg C hb f⟫_ℂ • exponentialVector t := by
  have hD : boundedDensityOnNumber g hg C hC hb (weylCoherentNumberInput f t) =
      weylCoefficient f t • coherentCreatorOne (t + f) (boundedDensityTest g hg C hb (t + f)) := by
    rw [weylCoherentNumberInput_eq, boundedDensityOnNumber_smul, boundedDensityOnNumber_coherent]
  rw [hD]
  have h := weyl_creation_coherent_conjugation f (boundedDensityTest g hg C hb (t + f)) t
  rw [weylCoherentCreation_action] at h
  rw [h, map_add, coherentCreatorOne_add, inner_add_right,
    boundedDensityTest_pairing g hg C hb f t, add_smul,
    boundedDensityOnNumber_coherent, coherentField_action]
  module

end Spatial.Bosons

end
end

section

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Bosons

theorem boundedDensityStrongMap_coherent (g : Spatial.EuclideanSpace3 → ℝ)
    (hg : Measurable g) (C : ℝ) (hC : 0 ≤ C) (hb : ∀ y, |g y| ≤ C) (t : OneBoson) :
    boundedDensityStrongMap g hg C hC hb (coherentExponentialWeighted 1 zero_le_one t) =
      boundedDensityOnNumber g hg C hC hb (coherentNumberInput t) := by
  rw [boundedDensityStrongMap_action]
  apply congrArg (boundedDensityOnNumber g hg C hC hb)
  exact Subtype.ext (coherentExponentialWeighted_ambient 1 zero_le_one t)

theorem boundedDensityStrongMap_weyl_coherent (g : Spatial.EuclideanSpace3 → ℝ)
    (hg : Measurable g) (C : ℝ) (hC : 0 ≤ C) (hb : ∀ y, |g y| ≤ C) (f t : OneBoson) :
    boundedDensityStrongMap g hg C hC hb
        (weylWeightedMap 1 zero_le_one le_rfl f (coherentExponentialWeighted 1 zero_le_one t)) =
      boundedDensityOnNumber g hg C hC hb (weylCoherentNumberInput f t) := by
  rw [weylWeightedMap_coherent, map_smul, boundedDensityStrongMap_coherent,
    weylCoherentNumberInput_eq, boundedDensityOnNumber_smul]

/-- The source coherent computation extends by continuity in the original
complete strong number graph. -/
theorem boundedDensityWeyl_graph (g : Spatial.EuclideanSpace3 → ℝ)
    (hg : Measurable g) (C : ℝ) (hC : 0 ≤ C) (hb : ∀ y, |g y| ≤ C) (f : OneBoson)
    (u : NumberWeightedDomain Sector 1 zero_le_one) :
    (weylUnitary f).symm (boundedDensityStrongMap g hg C hC hb
        (weylWeightedMap 1 zero_le_one le_rfl f u)) =
      boundedDensityStrongMap g hg C hC hb u +
        numberDomainField (boundedDensityTest g hg C hb f) u +
        ⟪f, boundedDensityTest g hg C hb f⟫_ℂ • numberDomainEmbedding 1 zero_le_one u := by
  let L := (weylUnitary f).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((boundedDensityStrongMap g hg C hC hb).comp (weylWeightedMap 1 zero_le_one le_rfl f))
  let R := boundedDensityStrongMap g hg C hC hb +
    numberDomainField (boundedDensityTest g hg C hb f) +
    ⟪f, boundedDensityTest g hg C hb f⟫_ℂ • numberDomainEmbedding 1 zero_le_one
  let K := (L - R).ker
  have hs : Submodule.span ℂ (Set.range (coherentExponentialWeighted 1 zero_le_one)) ≤ K := by
    apply Submodule.span_le.mpr
    rintro v ⟨t, rfl⟩
    change L (coherentExponentialWeighted 1 zero_le_one t) -
      R (coherentExponentialWeighted 1 zero_le_one t) = 0
    apply sub_eq_zero.mpr
    change (weylUnitary f).symm (boundedDensityStrongMap g hg C hC hb
      (weylWeightedMap 1 zero_le_one le_rfl f (coherentExponentialWeighted 1 zero_le_one t))) = _
    rw [boundedDensityStrongMap_weyl_coherent]
    change _ = boundedDensityStrongMap g hg C hC hb (coherentExponentialWeighted 1 zero_le_one t) +
      numberDomainField (boundedDensityTest g hg C hb f) (coherentExponentialWeighted 1 zero_le_one t) +
      ⟪f, boundedDensityTest g hg C hb f⟫_ℂ •
        numberDomainEmbedding 1 zero_le_one (coherentExponentialWeighted 1 zero_le_one t)
    rw [boundedDensityStrongMap_coherent, numberDomainField_coherent, numberDomainEmbedding_coherent]
    exact boundedDensityOnNumber_weyl_coherent g hg C hC hb f t
  have hd : Dense (K : Set (NumberWeightedDomain Sector 1 zero_le_one)) := by
    have htotal := coherentExponentialWeighted_graph_total 1 zero_le_one
      (⊤ : Submodule ℂ OneBoson) (by simp)
    have he : Set.range (fun t : (⊤ : Submodule ℂ OneBoson) =>
        coherentExponentialWeighted 1 zero_le_one t) =
        Set.range (coherentExponentialWeighted 1 zero_le_one) := by
      ext v
      constructor
      · rintro ⟨t, rfl⟩; exact ⟨t, rfl⟩
      · rintro ⟨t, rfl⟩; exact ⟨⟨t, Submodule.mem_top⟩, rfl⟩
    rw [he] at htotal
    exact htotal.mono hs
  have hc : IsClosed (K : Set (NumberWeightedDomain Sector 1 zero_le_one)) := (L - R).isClosed_ker
  have he : (K : Set (NumberWeightedDomain Sector 1 zero_le_one)) = Set.univ :=
    hc.closure_eq.symm.trans hd.closure_eq
  have hu : u ∈ K := by
    change u ∈ (K : Set (NumberWeightedDomain Sector 1 zero_le_one))
    rw [he]
    trivial
  exact sub_eq_zero.mp hu

end Spatial.Bosons

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Bosons

theorem numberWeightedStrong_graph (u : NumberWeightedDomain Sector 1 zero_le_one) :
    (numberDomainEmbedding 1 zero_le_one u, numberDomainNumber u) ∈ numberOperator.graph :=
  numberOperator.mem_graph_iff.mpr ⟨numberDomainNumberInput u,
    (numberDomainEmbedding_apply 1 zero_le_one u).symm, (numberDomainNumber_apply u).symm⟩

theorem weylWeightedMap_ambient (σ : ℝ) (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    (f : OneBoson) (u : NumberWeightedDomain Sector σ hσ₀) :
    numberDomainEmbedding σ hσ₀ (weylWeightedMap σ hσ₀ hσ₁ f u) =
      weylUnitary f (numberDomainEmbedding σ hσ₀ u) :=
  weylWeightedInput_embedding σ hσ₀ hσ₁ f u

theorem boundedDensityStrongMap_on_number (g : Spatial.EuclideanSpace3 → ℝ)
    (hg : Measurable g) (C : ℝ) (hC : 0 ≤ C) (hb : ∀ y, |g y| ≤ C)
    (u : numberOperator.domain) :
    boundedDensityStrongMap g hg C hC hb (numberConjugationGraphInput u) =
      boundedDensityOnNumber g hg C hC hb u := by
  have hn : numberDomainNumber (numberConjugationGraphInput u) = numberOperator u :=
    numberOperator.mem_graph_snd_inj (numberWeightedStrong_graph (numberConjugationGraphInput u))
      (numberOperator.mem_graph u) (numberConjugationGraphInput_embedding u)
  change boundedDensityMean g hg C hC hb (numberDomainNumber (numberConjugationGraphInput u)) = _
  exact congrArg (boundedDensityMean g hg C hC hb) hn

theorem boundedDensityStrongMap_on_weylNumber (g : Spatial.EuclideanSpace3 → ℝ)
    (hg : Measurable g) (C : ℝ) (hC : 0 ≤ C) (hb : ∀ y, |g y| ≤ C)
    (f : OneBoson) (u : numberOperator.domain) :
    boundedDensityStrongMap g hg C hC hb
      (weylWeightedMap 1 zero_le_one le_rfl f (numberConjugationGraphInput u)) =
        boundedDensityOnNumber g hg C hC hb (weylNumberInput f u) := by
  let z := weylWeightedMap 1 zero_le_one le_rfl f (numberConjugationGraphInput u)
  have he : numberDomainEmbedding 1 zero_le_one z = (weylNumberInput f u).val :=
    (weylWeightedMap_ambient 1 zero_le_one le_rfl f (numberConjugationGraphInput u)).trans
      (congrArg (weylUnitary f) (numberConjugationGraphInput_embedding u))
  have hn : numberDomainNumber z = numberOperator (weylNumberInput f u) :=
    numberOperator.mem_graph_snd_inj (numberWeightedStrong_graph z)
      (numberOperator.mem_graph (weylNumberInput f u)) he
  change boundedDensityMean g hg C hC hb (numberDomainNumber z) = _
  exact congrArg (boundedDensityMean g hg C hC hb) hn

end Spatial.Bosons

end
end

section

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Bosons

/-- Exact strong-domain Hilbert-space identity W(f)* dGamma(g) W(f). -/
theorem boundedDensityWeyl (g : Spatial.EuclideanSpace3 → ℝ) (hg : Measurable g)
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ y, |g y| ≤ C) (f : OneBoson) (u : numberOperator.domain) :
    (weylUnitary f).symm (boundedDensityOnNumber g hg C hC hb (weylNumberInput f u)) =
      boundedDensityOnNumber g hg C hC hb u +
        ordinaryField (boundedDensityTest g hg C hb f)
          (numberConjugationFieldInput (boundedDensityTest g hg C hb f) (numberConjugationGraphInput u)) +
        ⟪f, boundedDensityTest g hg C hb f⟫_ℂ • u.val := by
  have h := boundedDensityWeyl_graph g hg C hC hb f (numberConjugationGraphInput u)
  have hL := boundedDensityStrongMap_on_weylNumber g hg C hC hb f u
  have hD := boundedDensityStrongMap_on_number g hg C hC hb u
  have hF := numberDomainField_apply (boundedDensityTest g hg C hb f) (numberConjugationGraphInput u)
  have hE := numberConjugationGraphInput_embedding u
  calc
    _ = (weylUnitary f).symm (boundedDensityStrongMap g hg C hC hb
        (weylWeightedMap 1 zero_le_one le_rfl f (numberConjugationGraphInput u))) :=
      congrArg (weylUnitary f).symm hL.symm
    _ = _ := h
    _ = _ := congrArg₂ (fun (a v : BosonicFockSpace) => a +
        ⟪f, boundedDensityTest g hg C hb f⟫_ℂ • v)
      (congrArg₂ (fun a b : BosonicFockSpace => a + b) hD hF) hE

end Spatial.Bosons

end
end

section

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Bosons

/-- Native pointwise graph identity, ready for Bochner amplification without
assuming any slice-domain witness. -/
theorem boundedDensityWeyl_graph_action (g : Spatial.EuclideanSpace3 → ℝ)
    (hg : Measurable g) (C : ℝ) (hC : 0 ≤ C) (hb : ∀ y, |g y| ≤ C)
    (f : OneBoson) (u v Nu Nv : BosonicFockSpace)
    (hu : (u, Nu) ∈ numberOperator.graph) (hv : (v, Nv) ∈ numberOperator.graph)
    (hw : v = weylUnitary f u) (r : FiberRootDomain)
    (hr : numberDomainEmbedding (1 / 2) (by norm_num) r = u) :
    boundedDensityMean g hg C hC hb Nv = weylUnitary f
      (boundedDensityMean g hg C hC hb Nu +
        ordinaryFieldHalfMap (boundedDensityTest g hg C hb f) r +
        ⟪f, boundedDensityTest g hg C hb f⟫_ℂ • u) := by
  let U : numberOperator.domain := ⟨u, numberConjugation_graph_mem hu⟩
  have hNu : numberOperator U = Nu :=
    numberOperator.mem_graph_snd_inj (numberOperator.mem_graph U) hu rfl
  have hNv : numberOperator (weylNumberInput f U) = Nv :=
    numberOperator.mem_graph_snd_inj (numberOperator.mem_graph (weylNumberInput f U)) hv hw.symm
  have hF : ordinaryFieldHalfInput (boundedDensityTest g hg C hb f) r =
      numberConjugationFieldInput (boundedDensityTest g hg C hb f) (numberConjugationGraphInput U) :=
    Subtype.ext hr
  have ht := congrArg (weylUnitary f) (boundedDensityWeyl g hg C hC hb f U)
  rw [LinearIsometryEquiv.apply_symm_apply] at ht
  change boundedDensityMean g hg C hC hb (numberOperator (weylNumberInput f U)) = _ at ht
  rw [hNv] at ht
  change _ = weylUnitary f (boundedDensityMean g hg C hC hb (numberOperator U) +
    ordinaryField (boundedDensityTest g hg C hb f)
      (numberConjugationFieldInput (boundedDensityTest g hg C hb f) (numberConjugationGraphInput U)) +
    ⟪f, boundedDensityTest g hg C hb f⟫_ℂ • u) at ht
  rw [hNu, ← hF] at ht
  exact ht

end Spatial.Bosons

end
end

section

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace ENNReal
namespace Spatial.Analysis
open Spatial.Bosons

/-- The original physical density on the maximal strong number domain. -/
def physicalBoundedDensityOnNumber (g : Spatial.EuclideanSpace3 → ℝ)
    (hg : Measurable g) (C : ℝ) (hC : 0 ≤ C) (hb : ∀ y, |g y| ≤ C)
    (U : physicalNumberOperator.domain) : ElectronPhononSpace :=
  amplify volume (boundedDensityMean g hg C hC hb) (physicalNumberOperator U)

theorem physicalBoundedDensityOnNumber_bound (g : Spatial.EuclideanSpace3 → ℝ)
    (hg : Measurable g) (C : ℝ) (hC : 0 ≤ C) (hb : ∀ y, |g y| ≤ C)
    (U : physicalNumberOperator.domain) :
    ‖physicalBoundedDensityOnNumber g hg C hC hb U‖ ≤ C * ‖physicalNumberOperator U‖ := by
  exact ((amplify volume (boundedDensityMean g hg C hC hb)).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right
      ((amplify_norm_le volume _).trans (boundedDensityMean_opNorm g hg C hC hb)) (norm_nonneg _))

def constantWeylNumberInput (f : OneBoson) (U : physicalNumberOperator.domain) :
    physicalNumberOperator.domain :=
  fiberWeylNumberInput (fun _ => f) stronglyMeasurable_const
    ((eLpNormEssSup_le_of_ae_bound (Eventually.of_forall (fun _ => le_rfl)) :
      eLpNormEssSup (fun _ : Spatial.EuclideanSpace3 => f) volume ≤ ENNReal.ofReal ‖f‖).trans_lt
        ENNReal.ofReal_lt_top) U

def constantPhysicalFieldKernel (f : OneBoson) : BosonKernel ElectronL2 :=
  fiberKernel (fun _ => f) stronglyMeasurable_const.aestronglyMeasurable
    (Eventually.of_forall (fun _ => le_rfl : ∀ x : Spatial.EuclideanSpace3, ‖f‖ ≤ ‖f‖))

/-- Literal strong density Weyl identity on the original full space, without
energy, cutoff or normalization assumptions. -/
theorem physicalBoundedDensityWeyl (g : Spatial.EuclideanSpace3 → ℝ)
    (hg : Measurable g) (C : ℝ) (hC : 0 ≤ C) (hb : ∀ y, |g y| ≤ C)
    (f : OneBoson) (U : physicalNumberOperator.domain) :
    (fiberWeylUnitary (fun _ => f) stronglyMeasurable_const).symm
        (physicalBoundedDensityOnNumber g hg C hC hb (constantWeylNumberInput f U)) =
      physicalBoundedDensityOnNumber g hg C hC hb U +
        generalizedField (constantPhysicalFieldKernel (boundedDensityTest g hg C hb f))
          (fiberPhysicalNumberRootInput U) +
        ⟪f, boundedDensityTest g hg C hb f⟫_ℂ • U.val := by
  let V := constantWeylNumberInput f U
  let R := fiberPhysicalNumberRootInput U
  let G := fiberRootRepresentative (fiberPhysicalFromUnshifted R)
  let h := boundedDensityTest g hg C hb f
  have hG := fiberRootRepresentative_original_ae R
  have hF := fiberGeneralizedField_ae (fun _ : Spatial.EuclideanSpace3 => h)
    stronglyMeasurable_const ‖h‖ (Eventually.of_forall (fun _ => le_rfl)) R G hG
  have hGu : (fun x => numberDomainEmbedding (1 / 2) (by norm_num) (G x)) =ᵐ[volume] U.val := by
    filter_upwards [hG] with x hx
    exact hx.trans (congrArg (fun A : ElectronPhononSpace => A x) (fiberPhysicalNumberRootInput_value U))
  have hW : V.val = fiberWeylUnitary (fun _ => f) stronglyMeasurable_const U.val := rfl
  have hw := fiberWeylUnitary_ae (fun _ => f) stronglyMeasurable_const U.val
  rw [← hW] at hw
  have he : physicalBoundedDensityOnNumber g hg C hC hb V =
      fiberWeylUnitary (fun _ => f) stronglyMeasurable_const
        (physicalBoundedDensityOnNumber g hg C hC hb U +
          generalizedField (constantPhysicalFieldKernel h) R + ⟪f, h⟫_ℂ • U.val) := by
    apply Lp.ext
    filter_upwards [physicalNumberOperator_graph_ae U, physicalNumberOperator_graph_ae V,
      amplify_ae volume (boundedDensityMean g hg C hC hb) (physicalNumberOperator U),
      amplify_ae volume (boundedDensityMean g hg C hC hb) (physicalNumberOperator V),
      hGu, hF, hw,
      fiberWeylUnitary_ae (fun _ => f) stronglyMeasurable_const
        (physicalBoundedDensityOnNumber g hg C hC hb U +
          generalizedField (constantPhysicalFieldKernel h) R + ⟪f, h⟫_ℂ • U.val),
      Lp.coeFn_add (physicalBoundedDensityOnNumber g hg C hC hb U)
        (generalizedField (constantPhysicalFieldKernel h) R),
      Lp.coeFn_add (physicalBoundedDensityOnNumber g hg C hC hb U +
        generalizedField (constantPhysicalFieldKernel h) R) (⟪f, h⟫_ℂ • U.val),
      Lp.coeFn_smul ⟪f, h⟫_ℂ U.val] with x hNU hNV hDU hDV hGU hFU hWU hOut hSum hSumS hSmul
    change amplify volume (boundedDensityMean g hg C hC hb) (physicalNumberOperator V) x = _
    rw [hDV, hOut, hSumS, Pi.add_apply, hSum, Pi.add_apply, hSmul]
    change _ = weylUnitary f (physicalBoundedDensityOnNumber g hg C hC hb U x +
      generalizedField (constantPhysicalFieldKernel h) R x + ⟪f, h⟫_ℂ • U.val x)
    change physicalBoundedDensityOnNumber g hg C hC hb U x = _ at hDU
    change generalizedField (constantPhysicalFieldKernel h) R x = ordinaryFieldHalfMap h (G x) at hFU
    rw [hDU, hFU]
    exact boundedDensityWeyl_graph_action g hg C hC hb f (U.val x) (V.val x)
      (physicalNumberOperator U x) (physicalNumberOperator V x) hNU hNV hWU (G x) hGU
  rw [he, LinearIsometryEquiv.symm_apply_apply]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

/-- Actual full-space centered density action on the same original cutoff.
All pointwise number-domain and action data are derived from original graphs. -/
theorem physicalCenteredDensityCutoff_eq (g : Spatial.EuclideanSpace3 → ℝ)
    (hg : Measurable g) (C : ℝ) (hC : 0 ≤ C) (hb : ∀ y, |g y| ≤ C)
    (α c : ℝ) (N : ℕ) (U : physicalNumberOperator.domain)
    (hcut : (cutoff Sector N).compLp U.val = U.val) :
    (centeredDensityCutoffAction g hg C hC hb α c N).compLp U.val =
      ((α⁻¹ ^ 2 : ℝ) : ℂ) • physicalBoundedDensityOnNumber g hg C hC hb U - (c : ℂ) • U.val := by
  let T := centeredDensityCutoffAction g hg C hC hb α c N
  have hc : ∀ᵐ x ∂(volume : Measure Spatial.EuclideanSpace3), cutoff Sector N (U.val x) = U.val x := by
    have h := (cutoff Sector N).coeFn_compLp U.val
    rw [hcut] at h
    exact Filter.EventuallyEq.symm h
  apply Lp.ext
  filter_upwards [hc, physicalNumberOperator_graph_ae U, T.coeFn_compLp U.val,
    amplify_ae volume (boundedDensityMean g hg C hC hb) (physicalNumberOperator U),
    Lp.coeFn_sub (((α⁻¹ ^ 2 : ℝ) : ℂ) • physicalBoundedDensityOnNumber g hg C hC hb U) ((c : ℂ) • U.val),
    Lp.coeFn_smul ((α⁻¹ ^ 2 : ℝ) : ℂ) (physicalBoundedDensityOnNumber g hg C hC hb U),
    Lp.coeFn_smul (c : ℂ) U.val] with x hcutx hN hT hD hSub hA hCen
  change physicalBoundedDensityOnNumber g hg C hC hb U x =
    boundedDensityMean g hg C hC hb (physicalNumberOperator U x) at hD
  rw [hT, hSub, Pi.sub_apply, hA, hCen]
  change T (U.val x) = ((α⁻¹ ^ 2 : ℝ) : ℂ) •
    physicalBoundedDensityOnNumber g hg C hC hb U x - (c : ℂ) • U.val x
  rw [hD]
  let v : numberOperator.domain := ⟨U.val x, numberOperator.mem_domain_of_mem_graph hN⟩
  have hv : numberOperator v = physicalNumberOperator U x :=
    numberOperator.mem_graph_snd_inj (numberOperator.mem_graph v) hN rfl
  have hlocal : boundedDensityOnNumber g hg C hC hb v =
      boundedDensityMean g hg C hC hb (physicalNumberOperator U x) :=
    congrArg (boundedDensityMean g hg C hC hb) hv
  have h := centeredDensityCutoffAction_on_number g hg C hC hb α c N v hcutx
  rw [hlocal] at h
  exact h

end Spatial.Analysis

end
end

section

noncomputable section
namespace Spatial.Bosons

/-- The actual unshifted number-half energy on the original complete graph. -/
theorem numberHalfMap_norm_sq (u : PhononNumberFormGraph) :
    ‖numberHalfMap u‖ ^ 2 = ∑' n : ℕ, (n : ℝ) *
      ‖numberDomainEmbedding (1 / 2) (by norm_num) u n‖ ^ 2 := by
  have h := numberPower_norm_sq Sector (1 / 2) (by norm_num) (numberHalfWeightedInput u)
  change ‖numberHalfMap u‖ ^ 2 = ∑' n : ℕ, ((n : ℝ) ^ (1 / 2 : ℝ)) ^ 2 *
    ‖numberDomainEmbedding (1 / 2) (by norm_num) u n‖ ^ 2 at h
  calc
    _ = _ := h
    _ = _ := tsum_congr (fun n => by
      rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (Nat.cast_nonneg n)])

/-- Exact source (N+1)-half norm, with no additional numerical factor. -/
theorem numberHalfGraph_norm_sq (u : PhononNumberFormGraph) :
    ‖u‖ ^ 2 = ‖numberDomainEmbedding (1 / 2) (by norm_num) u‖ ^ 2 +
      ‖numberHalfMap u‖ ^ 2 := by
  have hm : Summable (fun n : ℕ => ‖numberDomainEmbedding (1 / 2) (by norm_num) u n‖ ^ 2) :=
    (Spatial.Analysis.memℓp_two_iff_sq _).mp
      (numberDomainEmbedding (1 / 2) (by norm_num) u).property
  have hn : Summable (fun n : ℕ => (n : ℝ) *
      ‖numberDomainEmbedding (1 / 2) (by norm_num) u n‖ ^ 2) :=
    (phononNumberHalf_domain_iff _).mp (numberHalfWeightedInput u).property
  have h := phononNumberFormGraph_norm_sq u
  have hv : (show BosonicFockSpace from
      (show (numberWeightedGraph Sector (1 / 2) (by norm_num)).domain from u)) =
      numberDomainEmbedding (1 / 2) (by norm_num) u :=
    (numberDomainEmbedding_apply (1 / 2) (by norm_num) u).symm
  rw [hv] at h
  calc
    _ = ∑' n : ℕ, ((n : ℝ) + 1) *
        ‖numberDomainEmbedding (1 / 2) (by norm_num) u n‖ ^ 2 := h
    _ = ∑' n : ℕ, (‖numberDomainEmbedding (1 / 2) (by norm_num) u n‖ ^ 2 +
        (n : ℝ) * ‖numberDomainEmbedding (1 / 2) (by norm_num) u n‖ ^ 2) :=
      tsum_congr (fun _ => by ring)
    _ = _ := hm.tsum_add hn
    _ = _ := by rw [← Spatial.Analysis.lp_norm_sq, ← numberHalfMap_norm_sq]

end Spatial.Bosons

end
end
