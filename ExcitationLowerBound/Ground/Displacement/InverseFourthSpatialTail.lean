import ExcitationLowerBound.Coherent.Measure.CoherentBudgetNumberEnergy
import ExcitationLowerBound.Ground.Displacement.FreeFormRadialNumberGraph
import ExcitationLowerBound.Ground.Displacement.LinfDensityCondensationVariance
import ExcitationLowerBound.Ground.Displacement.NumberProfileConstantFieldLocalization
import ExcitationLowerBound.Ground.Displacement.NumberProfileMultiplier
import ExcitationLowerBound.Ground.Displacement.PhysicalNumberProfileGraphs
import ExcitationLowerBound.Ground.Preparation.PhysicalSingularInteractionDecay
import StrongCoupling.Analysis.Riesz.RadialIntegration
import StrongCoupling.Classical.Minimizers.Centered
import StrongCoupling.Spatial.Analysis.SmoothTestDensity
import StrongCoupling.Spatial.Basic

/-!
# Inverse Fourth Spatial Tail
-/

section

noncomputable section
open scoped ENNReal NNReal
namespace Spatial.Bosons
variable (χ : ℝ → ℝ) (hχ : ∀ t, |χ t| ≤ 1) (M : ℝ)

/-- Creator commutator bound with the opposite neighboring coefficient. -/
theorem numberProfile_creation_commutator_bound (L : ℝ≥0) (hL : LipschitzWith L χ)
    (hM : 1 ≤ M) (g : OneBoson) (u : PhononNumberFormGraph) :
    ‖ordinaryCreationHalfMap g (numberProfileNumberInput χ hχ M u)-
      numberProfileMultiplier χ hχ M (ordinaryCreationHalfMap g u)‖ ≤
      ((L:ℝ)/M)*‖g‖*‖u‖ := by
  have hs : 0 ≤ (L:ℝ)/M := div_nonneg L.coe_nonneg (by linarith)
  have hdom : ‖ordinaryCreationHalfMap g (numberProfileNumberInput χ hχ M u)-
      numberProfileMultiplier χ hχ M (ordinaryCreationHalfMap g u)‖ ≤
      ‖(((L:ℝ)/M : ℝ):ℂ) • ordinaryCreationHalfMap g u‖ := by
    apply lp.norm_mono (by norm_num : (2:ℝ≥0∞) ≠ 0)
    intro n
    cases n with
    | zero =>
      rw [numberProfile_creation_commutator_zero,norm_zero]
      exact norm_nonneg _
    | succ n =>
      rw [numberProfile_creation_commutator_succ]
      change ‖(_ : ℂ) • _‖ ≤ ‖(((L:ℝ)/M : ℝ):ℂ) • ordinaryCreationHalfMap g u (n+1)‖
      rw [norm_smul,norm_smul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
        Real.norm_eq_abs,abs_of_nonneg hs,abs_sub_comm]
      exact mul_le_mul_of_nonneg_right (numberProfile_neighbor_bound χ M L hL hM n) (norm_nonneg _)
  rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg hs] at hdom
  let v : (shiftedNumberPower Sector (1/2)).domain := u
  have hC := creation_root_norm ordinarySectorKernel (ordinaryKernel g) v
  rw [ordinaryKernel_opNorm] at hC
  have he : ordinaryCreationRootInput g (numberHalfWeightedInput u) =
      (⟨v.val,creation_mem_shiftedRoot ordinarySectorKernel (ordinaryKernel g) v⟩ :
        (ordinaryCreation g).domain) := by
    apply Subtype.ext
    exact numberDomainEmbedding_apply (1/2) (by norm_num) u
  have hn : ‖shiftedNumberPower Sector (1/2) v‖=‖u‖ := by
    rw [Spatial.HilbertSpace.weightedDomain_norm]
    rfl
  change ‖ordinaryCreation g ⟨v.val,creation_mem_shiftedRoot ordinarySectorKernel (ordinaryKernel g) v⟩‖ ≤ _ at hC
  rw [← he,hn] at hC
  exact hdom.trans ((mul_le_mul_of_nonneg_left hC hs).trans_eq (by ring))

/-- The native original field restricted to E_N is the sum of its two
native graph maps, with no new operator or domain. -/
theorem ordinaryFieldHalfMap_eq_annihilation_add_creation (g : OneBoson) (u : PhononNumberFormGraph) :
    ordinaryFieldHalfMap g u=ordinaryAnnihilationHalfMap g u+ordinaryCreationHalfMap g u := rfl

/-- Exact source 2L||g||/M commutator estimate on the original E_N graph. -/
theorem numberProfile_field_commutator_bound (L : ℝ≥0) (hL : LipschitzWith L χ)
    (hM : 1 ≤ M) (g : OneBoson) (u : PhononNumberFormGraph) :
    ‖ordinaryFieldHalfMap g (numberProfileNumberInput χ hχ M u)-
      numberProfileMultiplier χ hχ M (ordinaryFieldHalfMap g u)‖ ≤
      (2*(L:ℝ)*‖g‖/M)*‖u‖ := by
  rw [ordinaryFieldHalfMap_eq_annihilation_add_creation,ordinaryFieldHalfMap_eq_annihilation_add_creation,map_add]
  have he : ordinaryAnnihilationHalfMap g (numberProfileNumberInput χ hχ M u)+
      ordinaryCreationHalfMap g (numberProfileNumberInput χ hχ M u)-
      (numberProfileMultiplier χ hχ M (ordinaryAnnihilationHalfMap g u)+
       numberProfileMultiplier χ hχ M (ordinaryCreationHalfMap g u)) =
      (ordinaryAnnihilationHalfMap g (numberProfileNumberInput χ hχ M u)-
       numberProfileMultiplier χ hχ M (ordinaryAnnihilationHalfMap g u))+
      (ordinaryCreationHalfMap g (numberProfileNumberInput χ hχ M u)-
       numberProfileMultiplier χ hχ M (ordinaryCreationHalfMap g u)) := by abel
  rw [he]
  exact (norm_add_le _ _).trans ((add_le_add
    (numberProfile_annihilation_commutator_bound χ hχ M L hL hM g u)
    (numberProfile_creation_commutator_bound χ hχ M L hL hM g u)).trans_eq (by ring))

end Spatial.Bosons

end
end

section

noncomputable section
open MeasureTheory
open scoped NNReal
namespace Spatial.Analysis
open Spatial.Bosons

/-- Actual original E_N disintegration of a strong physical number input. -/
def physicalStrongNumberHalfFamily (U : physicalNumberOperator.domain) :
    Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3) :=
  fiberRootRepresentative (fiberPhysicalFromUnshifted (fiberPhysicalNumberRootInput U))

theorem physicalStrongNumberHalfFamily_embedding_ae (U : physicalNumberOperator.domain) :
    (fun x => numberDomainEmbedding (1/2) (by norm_num) (physicalStrongNumberHalfFamily U x)) =ᵐ[volume]
      U.val := by
  have h := fiberRootRepresentative_original_ae (fiberPhysicalNumberRootInput U)
  filter_upwards [h] with x hx
  exact hx.trans (congrArg (fun v : ElectronPhononSpace => v x) (fiberPhysicalNumberRootInput_value U))

/-- Same physical graph disintegration after the original chi(N/M). -/
theorem physicalStrongNumberHalfFamily_numberProfile_ae
    (χ : ℝ → ℝ) (hχ : ∀ t, |χ t| ≤ 1) (M : ℝ) (U : physicalNumberOperator.domain) :
    physicalStrongNumberHalfFamily (physicalNumberProfileInput χ hχ M U) =ᵐ[volume]
      fun x => numberProfileNumberInput χ hχ M (physicalStrongNumberHalfFamily U x) := by
  filter_upwards [physicalStrongNumberHalfFamily_embedding_ae (physicalNumberProfileInput χ hχ M U),
    physicalStrongNumberHalfFamily_embedding_ae U,
    amplify_ae volume (numberProfileMultiplier χ hχ M) U.val] with x hx hu hX
  apply Subtype.ext
  have he : numberDomainEmbedding (1/2) (by norm_num)
      (physicalStrongNumberHalfFamily (physicalNumberProfileInput χ hχ M U) x)=
      numberDomainEmbedding (1/2) (by norm_num)
        (numberProfileNumberInput χ hχ M (physicalStrongNumberHalfFamily U x)) := by
    rw [hx,numberProfileNumberInput_embedding,hu]
    exact hX
  rw [numberDomainEmbedding_apply,numberDomainEmbedding_apply] at he
  exact he

/-- Source field cutoff commutator on the original full physical strong
number domain, including arbitrary original electron/Fock correlations. -/
theorem physicalNumberProfile_field_commutator_bound
    (χ : ℝ → ℝ) (hχ : ∀ t, |χ t| ≤ 1) (L : ℝ≥0) (hL : LipschitzWith L χ)
    (M : ℝ) (hM : 1 ≤ M) (g : OneBoson) (U : physicalNumberOperator.domain) :
    ‖generalizedField (constantPhysicalFieldKernel g)
        (fiberPhysicalNumberRootInput (physicalNumberProfileInput χ hχ M U))-
      amplify volume (numberProfileMultiplier χ hχ M)
        (generalizedField (constantPhysicalFieldKernel g) (fiberPhysicalNumberRootInput U))‖ ≤
      (2*(L:ℝ)*‖g‖/M)*‖physicalStrongNumberHalfFamily U‖ := by
  let V := physicalNumberProfileInput χ hχ M U
  let R := fiberPhysicalNumberRootInput U
  let S := fiberPhysicalNumberRootInput V
  let G := physicalStrongNumberHalfFamily U
  let H := physicalStrongNumberHalfFamily V
  have hG := fiberRootRepresentative_original_ae R
  have hH := fiberRootRepresentative_original_ae S
  have hfieldU := fiberGeneralizedField_ae (fun _ : Spatial.EuclideanSpace3 => g)
    stronglyMeasurable_const ‖g‖ (ae_of_all _ (fun _ => le_rfl)) R G hG
  have hfieldV := fiberGeneralizedField_ae (fun _ : Spatial.EuclideanSpace3 => g)
    stronglyMeasurable_const ‖g‖ (ae_of_all _ (fun _ => le_rfl)) S H hH
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hfieldU,hfieldV,physicalStrongNumberHalfFamily_numberProfile_ae χ hχ M U,
    amplify_ae volume (numberProfileMultiplier χ hχ M)
      (generalizedField (constantPhysicalFieldKernel g) R),
    Lp.coeFn_sub (generalizedField (constantPhysicalFieldKernel g) S)
      (amplify volume (numberProfileMultiplier χ hχ M)
        (generalizedField (constantPhysicalFieldKernel g) R))] with x hu hv hprof hX hsub
  change generalizedField (constantPhysicalFieldKernel g) R x=ordinaryFieldHalfMap g (G x) at hu
  change generalizedField (constantPhysicalFieldKernel g) S x=ordinaryFieldHalfMap g (H x) at hv
  change H x=numberProfileNumberInput χ hχ M (G x) at hprof
  rw [hsub,Pi.sub_apply,hv,hX,hu,hprof]
  exact numberProfile_field_commutator_bound χ hχ M L hL hM g (G x)

end Spatial.Analysis

end
end

section

noncomputable section
namespace Spatial.Bosons

/-- The master quadrature cutoff needs only chi=1 on [0,1/2]. Its retained
mass estimate is proved directly on the original number graph. -/
theorem numberProfile_retained_norm_bound (χ : ℝ → ℝ) (hχ : ∀ t, |χ t| ≤ 1)
    (M : ℝ) (hM : 0 < M) (hone : ∀ t : ℝ, 0 ≤ t → t ≤ 1/2 → χ t=1)
    (u : PhononNumberFormGraph) :
    0 ≤ ‖numberDomainEmbedding (1/2) (by norm_num) u‖^2-
      ‖numberProfileMultiplier χ hχ M (numberDomainEmbedding (1/2) (by norm_num) u)‖^2 ∧
    ‖numberDomainEmbedding (1/2) (by norm_num) u‖^2-
      ‖numberProfileMultiplier χ hχ M (numberDomainEmbedding (1/2) (by norm_num) u)‖^2 ≤
      (2/M)*‖numberHalfMap u‖^2 := by
  let v := numberDomainEmbedding (1/2) (by norm_num) u
  let X := numberProfileMultiplier χ hχ M
  have hn : ‖X v‖ ≤ ‖v‖ :=
    (X.le_opNorm v).trans ((mul_le_mul_of_nonneg_right (numberProfileMultiplier_norm χ hχ M) (norm_nonneg v)).trans_eq (one_mul _))
  have hpos : 0 ≤ ‖v‖^2-‖X v‖^2 := by nlinarith only [hn,norm_nonneg v,norm_nonneg (X v)]
  have hN : Summable (fun n : ℕ => (n:ℝ)*‖v n‖^2) :=
    (phononNumberHalf_domain_iff v).mp (numberHalfWeightedInput u).property
  have hv : Summable (fun n : ℕ => ‖v n‖^2) := (Spatial.Analysis.memℓp_two_iff_sq _).mp v.property
  have hX : Summable (fun n : ℕ => ‖X v n‖^2) := (Spatial.Analysis.memℓp_two_iff_sq _).mp (X v).property
  have hpoint (n : ℕ) : ‖v n‖^2 ≤ ‖X v n‖^2+(2/M)*((n:ℝ)*‖v n‖^2) := by
    rw [numberProfileMultiplier_sector,norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
    have hc : 1 ≤ χ ((n:ℝ)/M)^2+(2/M)*(n:ℝ) := by
      by_cases hh : (n:ℝ)/M ≤ 1/2
      · rw [hone _ (div_nonneg (Nat.cast_nonneg n) hM.le) hh,one_pow]
        have h := mul_nonneg (div_nonneg (by norm_num : (0:ℝ) ≤ 2) hM.le) (Nat.cast_nonneg (α := ℝ) n)
        linarith only [h]
      · have ht : M ≤ 2*(n:ℝ) := by
          have h := (lt_div_iff₀ hM).mp (lt_of_not_ge hh)
          linarith only [h]
        have htwo : 1 ≤ (2/M)*(n:ℝ) := by
          rw [div_mul_eq_mul_div]
          exact (le_div_iff₀ hM).mpr (by nlinarith only [ht])
        linarith only [htwo,sq_nonneg (χ ((n:ℝ)/M))]
    have h := mul_le_mul_of_nonneg_right hc (sq_nonneg ‖v n‖)
    nlinarith only [h]
  have hsum := Summable.tsum_le_tsum hpoint hv (hX.add (hN.mul_left (2/M)))
  rw [hX.tsum_add (hN.mul_left (2/M)),tsum_mul_left] at hsum
  have heN : ‖numberHalfMap u‖^2=∑' n : ℕ, (n:ℝ)*‖v n‖^2 := numberHalfMap_norm_sq u
  have heX := Spatial.Analysis.lp_norm_sq (X v)
  have hev := Spatial.Analysis.lp_norm_sq v
  refine ⟨hpos,?_⟩
  rw [← hev,← heX,← heN] at hsum
  change ‖v‖^2-‖X v‖^2 ≤ _
  linarith only [hsum]

end Spatial.Bosons

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

/-- Exact original E_N family inclusion for arbitrary strong physical states. -/
theorem physicalStrongNumberHalfFamily_embedding (U : physicalNumberOperator.domain) :
    (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume (physicalStrongNumberHalfFamily U)=U.val := by
  apply Lp.ext
  filter_upwards [(numberDomainEmbedding (1/2) (by norm_num)).coeFn_compLpL (physicalStrongNumberHalfFamily U),
    physicalStrongNumberHalfFamily_embedding_ae U] with x hx hu
  exact hx.trans hu

/-- Source R_N is EXACTLY the norm of the original (N+1)-half graph. -/
theorem physicalStrongNumberHalfFamily_norm_sq (U : physicalNumberOperator.domain) :
    ‖physicalStrongNumberHalfFamily U‖^2=‖U.val‖^2+
      ‖physicalNumberPower (1/2) (fiberPhysicalNumberRootInput U)‖^2 := by
  have he : (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume
      (physicalStrongNumberHalfFamily U)=(fiberPhysicalNumberRootInput U).val :=
    (physicalStrongNumberHalfFamily_embedding U).trans (fiberPhysicalNumberRootInput_value U).symm
  have hn := electronNumberGraph_numberHalf_physical (physicalStrongNumberHalfFamily U)
    (fiberPhysicalNumberRootInput U) he
  have h := electronNumberGraph_norm_energy (physicalStrongNumberHalfFamily U)
  rw [physicalStrongNumberHalfFamily_embedding,hn] at h
  exact h

/-- Retained norm in the master density-quadrature lemma, using only chi=1
on [0,1/2] and the original strong physical graph, without an energy premise. -/
theorem physicalNumberProfile_retained_norm_bound (χ : ℝ → ℝ) (hχ : ∀ t, |χ t| ≤ 1)
    (M : ℝ) (hM : 0 < M) (hone : ∀ t : ℝ, 0 ≤ t → t ≤ 1/2 → χ t=1)
    (U : physicalNumberOperator.domain) (hU : ‖U.val‖=1) :
    0 ≤ 1-‖(physicalNumberProfileInput χ hχ M U).val‖^2 ∧
    1-‖(physicalNumberProfileInput χ hχ M U).val‖^2 ≤
      (2/M)*‖physicalNumberPower (1/2) (fiberPhysicalNumberRootInput U)‖^2 := by
  let X := numberProfileMultiplier χ hχ M
  let V := physicalNumberProfileInput χ hχ M U
  let G := physicalStrongNumberHalfFamily U
  let H := numberHalfMap.compLpL 2 volume G
  have he : (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume G=
      (fiberPhysicalNumberRootInput U).val :=
    (physicalStrongNumberHalfFamily_embedding U).trans (fiberPhysicalNumberRootInput_value U).symm
  have hH : H=physicalNumberPower (1/2) (fiberPhysicalNumberRootInput U) :=
    electronNumberGraph_numberHalf_physical G (fiberPhysicalNumberRootInput U) he
  have hXV : ‖V.val‖ ≤ ‖U.val‖ :=
    ((amplify volume X).le_opNorm U.val).trans
      ((mul_le_mul_of_nonneg_right ((amplify_norm_le volume X).trans
        (numberProfileMultiplier_norm χ hχ M)) (norm_nonneg U.val)).trans_eq (one_mul _))
  have hpos : 0 ≤ 1-‖V.val‖^2 := by rw [hU] at hXV; nlinarith only [hXV,norm_nonneg V.val]
  have hb : ∀ᵐ x ∂volume, ‖U.val x‖^2 ≤ ‖V.val x‖^2+(2/M)*‖H x‖^2 := by
    filter_upwards [amplify_ae volume X U.val,physicalStrongNumberHalfFamily_embedding_ae U,
      numberHalfMap.coeFn_compLpL G] with x hx hu hh
    have h := (numberProfile_retained_norm_bound χ hχ M hM hone (G x)).2
    change V.val x=X (U.val x) at hx
    rw [hu,← hx,← hh] at h
    linarith only [h]
  have hiV := (Lp.memLp V.val).integrable_norm_pow (p := 2) (by norm_num)
  have hiH := (Lp.memLp H).integrable_norm_pow (p := 2) (by norm_num)
  have hi := integral_mono_ae
    ((Lp.memLp U.val).integrable_norm_pow (p := 2) (by norm_num))
    (hiV.add (hiH.const_mul (2/M))) hb
  simp only [Pi.add_apply] at hi
  rw [integral_add hiV (hiH.const_mul (2/M)),integral_const_mul,
    ← l2_norm_sq (𝕜 := ℂ) U.val,← l2_norm_sq (𝕜 := ℂ) V.val,← l2_norm_sq (𝕜 := ℂ) H,hH,hU,one_pow] at hi
  exact ⟨hpos,by linarith only [hi]⟩

end Spatial.Analysis

end
end

section

noncomputable section
namespace Spatial.Analysis
open Spatial.Bosons SpatialInteraction.GrossTransform

/-- The original electron kinetic norm is unchanged by the source inverse
constant Weyl displacement, on the original full form domain. -/
lemma pekarDisplacedFormInput_momentum_norm (α : ℝ) (Ψ : FreeFormDomain) :
    ‖freeMomentumModulus ⟨(pekarDisplacedFormInput α Ψ).val,
      freeForm_momentum_mem (show freeFormOperator.domain from pekarDisplacedFormInput α Ψ)⟩‖=
    ‖freeMomentumModulus ⟨Ψ.val,freeForm_momentum_mem (show freeFormOperator.domain from Ψ)⟩‖ :=
  constantWeylFreeInput_momentum_norm (-((α:ℂ) • StrongCoupling.Pekar.centeredField)) Ψ

/-- The source small number mean implies the actual original E_N family
bound needed for coarse quadrature, uniformly before the state. -/
theorem physicalStrongNumberHalfFamily_le_of_condensation (C α : ℝ)
    (hC : 0 ≤ C) (ha : 1 ≤ α) (U : physicalNumberOperator.domain) (hU : ‖U.val‖=1)
    (hmean : α⁻¹^2*‖physicalNumberPower (1/2) (fiberPhysicalNumberRootInput U)‖^2 ≤
      C*densityObservableRate α) :
    ‖physicalStrongNumberHalfFamily U‖ ≤ Real.sqrt (C+1)*α := by
  have hp : 0 < α := lt_of_lt_of_le zero_lt_one ha
  have hrate : densityObservableRate α ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos ha (by norm_num)
  have hsmall : α⁻¹^2*‖physicalNumberPower (1/2) (fiberPhysicalNumberRootInput U)‖^2 ≤ C :=
    hmean.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hrate hC)
  have hmul := mul_le_mul_of_nonneg_left hsmall (sq_nonneg α)
  have hi : α^2*α⁻¹^2=1 := by field_simp
  rw [←mul_assoc,hi,one_mul] at hmul
  have hnorm := physicalStrongNumberHalfFamily_norm_sq U
  rw [hU,one_pow] at hnorm
  have hαsq : 1 ≤ α^2 := by nlinarith only [ha,sq_nonneg (α-1)]
  have hsq : ‖physicalStrongNumberHalfFamily U‖^2 ≤ (Real.sqrt (C+1)*α)^2 := by
    rw [mul_pow,Real.sq_sqrt (by linarith only [hC] : 0 ≤ C+1)]
    nlinarith only [hnorm,hmul,hαsq]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hp.le)).mp hsq

/-- same original E_N norm from strong and full-form domain witnesses. -/
lemma physicalStrongNumberHalfFamily_norm_eq_freeFormNumberMap
    (u : FreeFormDomain) (U : physicalNumberOperator.domain) (hU : U.val=u.val) :
    ‖physicalStrongNumberHalfFamily U‖=‖freeFormNumberMap u‖ := by
  have hstrong := physicalStrongNumberHalfFamily_norm_sq U
  have hform := freeFormNumberMap_norm_sq u
  rw [hU,densityObservable_numberRoot_value u U hU] at hstrong
  nlinarith only [hstrong,hform,norm_nonneg (physicalStrongNumberHalfFamily U),
    norm_nonneg (freeFormNumberMap u)]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory Set Filter
namespace Spatial.Analysis

theorem lintegral_Ioi_inv_square (R : ℝ) (hR : 0 < R) :
    (∫⁻ r : ℝ in Ioi R, ENNReal.ofReal ((r^2)⁻¹)) = ENNReal.ofReal (R⁻¹) := by
  have hi := integrableOn_Ioi_rpow_of_lt (a := (-2:ℝ)) (by norm_num) hR
  have hn : 0 ≤ᵐ[volume.restrict (Ioi R)] (fun r : ℝ => r^(-2:ℝ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact Real.rpow_nonneg (le_of_lt (hR.trans hr)) _
  have he := (ofReal_integral_eq_lintegral_ofReal hi hn).symm
  have hv := integral_Ioi_rpow_of_lt (a := (-2:ℝ)) (by norm_num) hR
  norm_num [Real.rpow_neg_one] at hv he
  rw [hv] at he
  exact he

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace Spatial.Analysis

theorem lintegral_spatial_inverse_fourth_tail (R : ℝ) (hR : 0 < R) :
    (∫⁻ y : Spatial.EuclideanSpace3 in {y | R < ‖y‖}, ENNReal.ofReal ((‖y‖^4)⁻¹)) =
      ENNReal.ofReal (4*Real.pi)*ENNReal.ofReal (R⁻¹) := by
  let F : ℝ → ℝ≥0∞ := (Ioi R).indicator (fun r : ℝ => ENNReal.ofReal ((r^4)⁻¹))
  have hF : Measurable F := by
    dsimp only [F]
    exact (by fun_prop : Measurable (fun r : ℝ => ENNReal.ofReal ((r^4)⁻¹))).indicator measurableSet_Ioi
  have hs : MeasurableSet {y : Spatial.EuclideanSpace3 | R < ‖y‖} :=
    measurableSet_lt measurable_const continuous_norm.measurable
  have hp : (∫⁻ y : Spatial.EuclideanSpace3 in {y | R < ‖y‖}, ENNReal.ofReal ((‖y‖^4)⁻¹)) =
      ∫⁻ y : Spatial.EuclideanSpace3, F ‖y‖ := by
    rw [←lintegral_indicator hs]
    apply lintegral_congr
    intro y
    rfl
  rw [hp,StrongCoupling.Analysis.Riesz.lintegral_radial_spatial F hF]
  have he : (fun r : ℝ => ENNReal.ofReal (r^2)*F r) =
      (Ioi R).indicator (fun r : ℝ => ENNReal.ofReal ((r^2)⁻¹)) := by
    funext r
    by_cases hr : r ∈ Ioi R
    · dsimp only [F]
      rw [indicator_of_mem hr,indicator_of_mem hr,←ENNReal.ofReal_mul (sq_nonneg r)]
      congr 1
      field_simp [ne_of_gt (hR.trans hr)]

    · dsimp only [F]
      rw [indicator_of_notMem hr,indicator_of_notMem hr,mul_zero]
  rw [he,lintegral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi]
  rw [inter_eq_left.mpr (Ioi_subset_Ioi hR.le),lintegral_Ioi_inv_square R hR]

end Spatial.Analysis

end
end
