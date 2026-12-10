import ExcitationLowerBound.Center.Measure.CollectiveCenterInsertionAlgebra
import ExcitationLowerBound.Center.Measure.CollectiveCenterWorkingRadius
import StrongCoupling.Classical.Minimizers.Centered
import StrongCoupling.Spatial.Analysis.L2Quotient
import StrongCoupling.Spatial.Analysis.SmoothTestDensity
import StrongCoupling.Spatial.Energy.ConfigurationWeightedFieldDomains
import StrongCoupling.Spatial.Energy.ConfigurationWeightedFields
import StrongCoupling.Spatial.Fock.Bochner
import StrongCoupling.Spatial.Fourier.ConfigurationTranslations
import StrongCoupling.Spatial.Probability.FiniteBoundedLipschitzDistance

/-!
# Bochner Diagonal Graphs
-/

section

noncomputable section
namespace Spatial.Analysis

/-- One fixed source radius, strictly inside both the geometric and mass tubes. -/
def centerLiftTubeRadius : ℝ := min (collectiveCenterWorkingRadius/8) (‖StrongCoupling.Pekar.centeredField‖^2/4)

theorem centerLiftTubeRadius_pos : 0 < centerLiftTubeRadius := by
  have hw := collectiveCenterWorkingRadius_pos
  have hM := pekarChosenField_mass_pos
  exact lt_min (by positivity) (by positivity)

theorem centerLiftTubeRadius_lt_working_quarter : centerLiftTubeRadius < collectiveCenterWorkingRadius/4 := by
  have h := min_le_left (collectiveCenterWorkingRadius/8) (‖StrongCoupling.Pekar.centeredField‖^2/4)
  have hw := collectiveCenterWorkingRadius_pos
  change min (collectiveCenterWorkingRadius/8) (‖StrongCoupling.Pekar.centeredField‖^2/4) < collectiveCenterWorkingRadius/4
  linarith only [h,hw]

theorem centerLiftTubeRadius_lt_mass_half : centerLiftTubeRadius < ‖StrongCoupling.Pekar.centeredField‖^2/2 := by
  have h := min_le_right (collectiveCenterWorkingRadius/8) (‖StrongCoupling.Pekar.centeredField‖^2/4)
  have hM := pekarChosenField_mass_pos
  change min (collectiveCenterWorkingRadius/8) (‖StrongCoupling.Pekar.centeredField‖^2/4) < ‖StrongCoupling.Pekar.centeredField‖^2/2
  linarith only [h,hM]

theorem centerLiftTubeRadius_le_full : centerLiftTubeRadius ≤ collectiveCenterTubeRadius := by
  have hq := centerLiftTubeRadius_lt_working_quarter
  have hw := collectiveCenterWorkingRadius_pos
  have ht := collectiveCenterWorkingRadius_le_tube
  linarith only [hq,hw,ht]

end Spatial.Analysis

end
end

section

noncomputable section
namespace Spatial.Analysis

/-- The exact adjacent-sector coefficient in configuration IMS. -/
theorem configuration_partition_defect_identity (a b c d : ℝ)
    (hab : a^2+b^2=1) (hcd : c^2+d^2=1) :
    1-(a*c+b*d)=((c-a)^2+(d-b)^2)/2 := by
  nlinarith only [hab,hcd]

theorem configuration_partition_defect_bound (a b c d κ : ℝ)
    (hab : a^2+b^2=1) (hcd : c^2+d^2=1)
    (hinc : |c-a|^2+|d-b|^2 ≤ κ) :
    |a*c+b*d-1| ≤ κ/2 := by
  have he := configuration_partition_defect_identity a b c d hab hcd
  have hnonneg : 0 ≤ 1-(a*c+b*d) := by nlinarith only [he,sq_nonneg (c-a),sq_nonneg (d-b)]
  rw [show a*c+b*d-1 = -(1-(a*c+b*d)) by ring,abs_neg,abs_of_nonneg hnonneg,he]
  have hh : (c-a)^2+(d-b)^2 ≤ κ := by simpa only [sq_abs] using hinc
  exact div_le_div_of_nonneg_right hh (by norm_num)

theorem configuration_partition_component_bound (a b : ℝ) (hab : a^2+b^2=1) :
    |a| ≤ 1 ∧ |b| ≤ 1 := by
  constructor
  · have hs := sq_nonneg b
    have ha := abs_nonneg a
    nlinarith only [hab,hs,ha,sq_abs a]
  · have hs := sq_nonneg a
    have hb := abs_nonneg b
    nlinarith only [hab,hs,hb,sq_abs b]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped Classical
namespace Spatial.Analysis
variable {X : Type*}

def configurationPartitionFirst (a b : X → ℝ) (x : X) : ℝ :=
  if (a x)^2+(b x)^2=1 then a x else 1

def configurationPartitionSecond (a b : X → ℝ) (x : X) : ℝ :=
  if (a x)^2+(b x)^2=1 then b x else 0

theorem configurationPartitionRepresentatives_identity (a b : X → ℝ) (x : X) :
    (configurationPartitionFirst a b x)^2+(configurationPartitionSecond a b x)^2=1 := by
  unfold configurationPartitionFirst configurationPartitionSecond
  split_ifs with h
  · exact h
  · norm_num

theorem configurationPartitionRepresentatives_bound (a b : X → ℝ) (x : X) :
    |configurationPartitionFirst a b x| ≤ 1 ∧ |configurationPartitionSecond a b x| ≤ 1 :=
  configuration_partition_component_bound _ _ (configurationPartitionRepresentatives_identity a b x)

theorem configurationPartitionRepresentatives_invariant (a b : X → ℝ) (T : X → X)
    (ha : ∀ x, a (T x)=a x) (hb : ∀ x, b (T x)=b x) (x : X) :
    configurationPartitionFirst a b (T x)=configurationPartitionFirst a b x ∧
    configurationPartitionSecond a b (T x)=configurationPartitionSecond a b x := by
  simp only [configurationPartitionFirst,configurationPartitionSecond,ha,hb,and_self]

variable [MeasurableSpace X]

theorem configurationPartitionRepresentatives_measurable (a b : X → ℝ)
    (ha : Measurable a) (hb : Measurable b) :
    Measurable (configurationPartitionFirst a b) ∧ Measurable (configurationPartitionSecond a b) := by
  have hs : MeasurableSet {x | (a x)^2+(b x)^2=1} :=
    measurableSet_eq_fun ((ha.pow_const 2).add (hb.pow_const 2)) measurable_const
  exact ⟨ha.ite hs measurable_const,hb.ite hs measurable_const⟩

theorem configurationPartitionRepresentatives_ae (a b : X → ℝ) (μ : Measure X)
    (h : ∀ᵐ x ∂μ, (a x)^2+(b x)^2=1) :
    configurationPartitionFirst a b =ᵐ[μ] a ∧ configurationPartitionSecond a b =ᵐ[μ] b := by
  constructor
  · filter_upwards [h] with x hx
    exact ite_eq_left hx
  · filter_upwards [h] with x hx
    exact ite_eq_left hx

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

def configurationPartitionDefect (a b : ∀ n, Coordinates n → ℝ)
    (n : ℕ) (K : Coordinates (n+1)) : ℝ :=
  a n (fun i => K i.succ)*a (n+1) K+b n (fun i => K i.succ)*b (n+1) K-1

def configurationPartitionWeight (a b : ∀ n, Coordinates n → ℝ)
    (n : ℕ) (K : Coordinates (n+1)) : ℂ := (configurationPartitionDefect a b n K : ℂ)

theorem configurationPartitionDefect_measurable (a b : ∀ n, Coordinates n → ℝ)
    (ha : ∀ n, Measurable (a n)) (hb : ∀ n, Measurable (b n)) (n : ℕ) :
    Measurable (configurationPartitionDefect a b n) := by
  have ht : Measurable (fun K : Coordinates (n+1) => (fun i : Fin n => K i.succ)) :=
    Measurable.of_eval (fun i => measurable_pi_apply i.succ)
  exact (((ha n).comp ht).mul (ha (n+1))).add (((hb n).comp ht).mul (hb (n+1))) |>.sub measurable_const

theorem configurationPartitionWeight_measurable (a b : ∀ n, Coordinates n → ℝ)
    (ha : ∀ n, Measurable (a n)) (hb : ∀ n, Measurable (b n)) (n : ℕ) :
    Measurable (configurationPartitionWeight a b n) :=
  Complex.continuous_ofReal.measurable.comp (configurationPartitionDefect_measurable a b ha hb n)

theorem configurationPartitionWeight_bound (a b : ∀ n, Coordinates n → ℝ)
    (hpart : ∀ n Y, (a n Y)^2+(b n Y)^2=1) (κ : ℝ)
    (hinc : ∀ n, ∀ᵐ K ∂sectorMeasure (n+1),
      |a (n+1) K-a n (fun i => K i.succ)|^2+|b (n+1) K-b n (fun i => K i.succ)|^2 ≤ κ)
    (n : ℕ) : ∀ᵐ K ∂sectorMeasure (n+1), ‖configurationPartitionWeight a b n K‖ ≤ κ/2 := by
  filter_upwards [hinc n] with K hK
  have he := configuration_partition_defect_bound (a n (fun i => K i.succ)) (b n (fun i => K i.succ))
    (a (n+1) K) (b (n+1) K) κ (hpart n _) (hpart (n+1) K) hK
  simpa only [configurationPartitionWeight,configurationPartitionDefect,Complex.norm_real,Real.norm_eq_abs] using he

theorem configurationPartitionWeight_permutation (a b : ∀ n, Coordinates n → ℝ)
    (ha : ∀ n (τ : Equiv.Perm (Fin n)) Y, a n (fun i => Y (τ i))=a n Y)
    (hb : ∀ n (τ : Equiv.Perm (Fin n)) Y, b n (fun i => Y (τ i))=b n Y)
    (n : ℕ) (τ : Equiv.Perm (Fin n)) (K : Coordinates (n+1)) :
    configurationPartitionWeight a b n (coordinatePermutation (n+1) (extendSpectator n τ) K)=
      configurationPartitionWeight a b n K := by
  have ht : (fun i : Fin n => coordinatePermutation (n+1) (extendSpectator n τ) K i.succ)=
      (fun i : Fin n => K (τ i).succ) := by
    funext i
    rw [coordinatePermutation_apply,extendSpectator_succ]
  unfold configurationPartitionWeight configurationPartitionDefect
  rw [ht,ha n τ (fun i => K i.succ),hb n τ (fun i => K i.succ)]
  have ha' : a (n+1) (coordinatePermutation (n+1) (extendSpectator n τ) K)=a (n+1) K := by
    rw [coordinatePermutation_eq]
    exact ha (n+1) (extendSpectator n τ) K
  have hb' : b (n+1) (coordinatePermutation (n+1) (extendSpectator n τ) K)=b (n+1) K := by
    rw [coordinatePermutation_eq]
    exact hb (n+1) (extendSpectator n τ) K
  rw [ha',hb']

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

def configurationDressingWeight (a : ∀ n, Coordinates n → ℝ) (n : ℕ) (K : Coordinates (n+1)) : ℂ :=
  (a n (fun i => K i.succ):ℂ)*(a (n+1) K:ℂ)

theorem configurationDressingWeight_measurable (a : ∀ n, Coordinates n → ℝ)
    (ha : ∀ n, Measurable (a n)) (n : ℕ) : Measurable (configurationDressingWeight a n) := by
  have ht : Measurable (fun K : Coordinates (n+1) => (fun i : Fin n => K i.succ)) :=
    Measurable.of_eval (fun i => measurable_pi_apply i.succ)
  exact (Complex.continuous_ofReal.measurable.comp ((ha n).comp ht)).mul
    (Complex.continuous_ofReal.measurable.comp (ha (n+1)))

theorem configurationDressingWeight_bound (a : ∀ n, Coordinates n → ℝ)
    (hb : ∀ n Y, |a n Y| ≤ 1) (n : ℕ) :
    ∀ᵐ K ∂sectorMeasure (n+1), ‖configurationDressingWeight a n K‖ ≤ 1 := by
  apply ae_of_all
  intro K
  simp only [configurationDressingWeight,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  simpa only [one_mul] using mul_le_mul (hb n _) (hb (n+1) K) (abs_nonneg _) zero_le_one

theorem configurationDressingWeight_permutation (a : ∀ n, Coordinates n → ℝ)
    (hp : ∀ n (τ : Equiv.Perm (Fin n)) Y, a n (fun i => Y (τ i))=a n Y)
    (n : ℕ) (τ : Equiv.Perm (Fin n)) (K : Coordinates (n+1)) :
    configurationDressingWeight a n (coordinatePermutation (n+1) (extendSpectator n τ) K)=
      configurationDressingWeight a n K := by
  have ht : (fun i : Fin n => coordinatePermutation (n+1) (extendSpectator n τ) K i.succ)=
      (fun i : Fin n => K (τ i).succ) := by
    funext i
    rw [coordinatePermutation_apply,extendSpectator_succ]
  have hn : a (n+1) (coordinatePermutation (n+1) (extendSpectator n τ) K)=a (n+1) K := by
    rw [coordinatePermutation_eq]
    exact hp (n+1) (extendSpectator n τ) K
  unfold configurationDressingWeight
  rw [ht,hp n τ (fun i => K i.succ),hn]

theorem configurationPartitionWeight_decomposition (a b : ∀ n, Coordinates n → ℝ)
    (n : ℕ) (K : Coordinates (n+1)) :
    configurationPartitionWeight a b n K+1=configurationDressingWeight a n K+configurationDressingWeight b n K := by
  simp only [configurationPartitionWeight,configurationPartitionDefect,configurationDressingWeight,
    Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_one]
  ring

end Spatial.Analysis

end
end

section

noncomputable section
namespace Spatial.Analysis
open Spatial.Bosons

/-- The source assumes invariance only on positive sectors and writes Y+q.
The original translation operator writes Y-q; the scalar vacuum is automatic. -/
theorem configurationTranslation_of_positive_sectors (a : ∀ n, Coordinates n → ℝ)
    (hplus : ∀ n, 1 ≤ n → ∀ (Y : Coordinates n) (q : Spatial.EuclideanSpace3),
      a n (fun i => Y i+q)=a n Y) :
    ∀ n q Y, a n (configurationShift n q Y)=a n Y := by
  intro n q Y
  by_cases hn : n=0
  · subst n
    rw [show configurationShift 0 q Y=Y from Subsingleton.elim _ _]
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    have he : configurationShift n q Y=(fun i => Y i+(-q)) := by
      funext i
      change Y i-q=Y i+(-q)
      exact sub_eq_add_neg _ _
    rw [he]
    exact hplus n hn1 Y (-q)

theorem configurationPartitionWeight_translation (a b : ∀ n, Coordinates n → ℝ)
    (ha : ∀ n q Y, a n (configurationShift n q Y)=a n Y)
    (hb : ∀ n q Y, b n (configurationShift n q Y)=b n Y)
    (n : ℕ) (q : Spatial.EuclideanSpace3) (K : Coordinates (n+1)) :
    configurationPartitionWeight a b n (configurationShift (n+1) q K)=configurationPartitionWeight a b n K := by
  have ht : (fun i : Fin n => configurationShift (n+1) q K i.succ)=
      configurationShift n q (fun i => K i.succ) := rfl
  unfold configurationPartitionWeight configurationPartitionDefect
  rw [ht,ha n q (fun i => K i.succ),hb n q (fun i => K i.succ),ha (n+1) q K,hb (n+1) q K]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

def centerTubeSymbol (α δ : ℝ) : ∀ n, Coordinates n → ℝ := by
  classical
  exact fun n Y => if Y ∈ empiricalCenterTube n (Real.toNNReal ((α^2)⁻¹)) δ then 1 else 0

theorem centerTubeSymbol_measurable (α δ : ℝ) (n : ℕ) : Measurable (centerTubeSymbol α δ n) := by
  classical
  exact measurable_const.piecewise (isOpen_empiricalCenterTube n (Real.toNNReal ((α^2)⁻¹)) δ).measurableSet measurable_const

theorem centerTubeSymbol_bound (α δ : ℝ) (n : ℕ) (Y : Coordinates n) : |centerTubeSymbol α δ n Y| ≤ 1 := by
  classical
  unfold centerTubeSymbol
  split_ifs <;> norm_num

theorem centerTubeSymbol_permutation (α δ : ℝ) (n : ℕ) (σ : Equiv.Perm (Fin n)) (Y : Coordinates n) :
    centerTubeSymbol α δ n (fun i => Y (σ i))=centerTubeSymbol α δ n Y := by
  classical
  change centerTubeSymbol α δ n (Y ∘ σ) = centerTubeSymbol α δ n Y
  simp only [centerTubeSymbol, empiricalCenterTube_permutation]

theorem centerTubeSymbol_translation (α δ : ℝ) :
    ∀ n q Y, centerTubeSymbol α δ n (configurationShift n q Y)=centerTubeSymbol α δ n Y := by
  classical
  intro n q Y
  have he : configurationShift n q Y=(fun i => Y i+(-q)) := by
    funext i
    exact sub_eq_add_neg _ _
  rw [he]
  simp only [centerTubeSymbol,empiricalCenterTube_translation (Real.toNNReal ((α^2)⁻¹)) δ Y (-q)]

theorem centerTubeSymbol_complex_idempotent (α δ : ℝ) (n : ℕ) (Y : Coordinates n) :
    (centerTubeSymbol α δ n Y:ℂ)*(centerTubeSymbol α δ n Y:ℂ)=(centerTubeSymbol α δ n Y:ℂ) := by
  classical
  unfold centerTubeSymbol
  split_ifs <;> norm_num

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Exact partition of L2 norms for the actual vector-valued representatives.
No probability or finite-volume assumption is used. -/
theorem l2_real_partition_norm_sq (μ : Measure X) (a b : X → ℝ)
    (u v w : Lp E 2 μ) (hpart : ∀ᵐ x ∂μ, (a x)^2+(b x)^2=1)
    (hv : ∀ᵐ x ∂μ, v x=(a x:ℂ) • u x)
    (hw : ∀ᵐ x ∂μ, w x=(b x:ℂ) • u x) :
    ‖v‖^2+‖w‖^2=‖u‖^2 := by
  have hiv : Integrable (fun x => ‖v x‖^2) μ := (Lp.memLp v).integrable_norm_pow (p := 2) (by norm_num)
  have hiw : Integrable (fun x => ‖w x‖^2) μ := (Lp.memLp w).integrable_norm_pow (p := 2) (by norm_num)
  rw [l2_norm_sq (𝕜 := ℂ) v,l2_norm_sq (𝕜 := ℂ) w,l2_norm_sq (𝕜 := ℂ) u,←integral_add hiv hiw]
  apply integral_congr_ae
  filter_upwards [hpart,hv,hw] with x hp hv hw
  rw [hv,hw]
  simp only [norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
  rw [←add_mul,hp,one_mul]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

variable (a : ∀ n, Coordinates n → ℝ) (ha : ∀ n, Measurable (a n))
  (hb : ∀ n Y, |a n Y| ≤ 1)
  (hp : ∀ n (τ : Equiv.Perm (Fin n)) Y, a n (fun i => Y (τ i))=a n Y)

def realConfigurationMultiplier : BosonicFockSpace →L[ℂ] BosonicFockSpace :=
  fockSpatialMultiplier (fun n Y => (a n Y:ℂ))
    (fun n => Complex.continuous_ofReal.measurable.comp (ha n)) (by norm_num : (0:ℝ) ≤ 1)
    (fun n Y => by simpa only [Complex.norm_real,Real.norm_eq_abs] using hb n Y)
    (fun n τ Y => congrArg Complex.ofReal (hp n τ Y))

theorem realConfigurationMultiplier_norm : ‖realConfigurationMultiplier a ha hb hp‖ ≤ 1 :=
  fockSpatialMultiplier_norm _ _ _ _ _

theorem realConfigurationMultiplier_kernel (u : BosonicFockSpace) (n : ℕ) :
    ∀ᵐ Y ∂sectorMeasure n,
      SpatialInteraction.physicalSector n (realConfigurationMultiplier a ha hb hp u n) Y=
        (a n Y:ℂ) • SpatialInteraction.physicalSector n (u n) Y :=
  (fockSpatialMultiplier_ae _ _ _ _ _ u n).symm

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Bosons
variable {X : Type*} [MeasurableSpace X] (μ : Measure X)
variable (E : ℕ → Type*) [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℂ (E n)]

/-- Exact original Bochner diagonal graph, with its actual output rather
than only an existential domain witness. -/
theorem bochnerDiagonal_graph_iff_ae (a : ℕ → ℝ) (U V : BochnerFock μ E) :
    (U,V) ∈ (bochnerDiagonal μ E a).graph ↔
      ∀ᵐ x ∂μ, (U x,V x) ∈ (scalarDiagonal E a).graph := by
  constructor
  · intro h
    obtain ⟨u,hu,hv⟩ := (bochnerDiagonal μ E a).mem_graph_iff.mp h
    have hc := bochnerDiagonal_coordinates μ E a u
    rw [hu,hv] at hc
    exact hc.mono (fun x hx => (scalarDiagonal_graph_iff E a (U x,V x)).mpr hx)
  · intro h
    have hU := (bochnerDiagonal_domain_iff_graph μ E a U).mpr ⟨V,h⟩
    have hc := bochnerDiagonal_coordinates μ E a ⟨U,hU⟩
    have hv := h.mono (fun x hx => (scalarDiagonal_graph_iff E a (U x,V x)).mp hx)
    have he : bochnerDiagonal μ E a ⟨U,hU⟩=V := by
      apply Lp.ext
      filter_upwards [hc,hv] with x hx hy
      apply lp.ext
      funext n
      exact (hx n).trans (hy n).symm
    exact (bochnerDiagonal μ E a).mem_graph_iff.mpr ⟨⟨U,hU⟩,rfl,he⟩

end Spatial.Bosons

end
end
