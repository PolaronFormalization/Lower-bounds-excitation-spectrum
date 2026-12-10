import ExcitationLowerBound.Coherent.Measure.FiniteModeElectronGraph
import ExcitationLowerBound.Electron.Localization.ElectronLocalizationMomentumDomination
import StrongCoupling.Analysis.Sobolev.Embedding
import StrongCoupling.Analysis.Sobolev.FirstOrder
import StrongCoupling.Analysis.Sobolev.Identities
import StrongCoupling.Analysis.Sobolev.Test
import StrongCoupling.Analysis.Sobolev.WeakGraph
import StrongCoupling.Spatial.Analysis.SmoothTestDensity
import StrongCoupling.Spatial.Analysis.TestFunctions
import StrongCoupling.Spatial.Analysis.WeakDerivatives
import StrongCoupling.Spatial.Fourier.RealMultiplierPhase

/-!
# Physical Electron Sobolev Graph
-/

section

/-! The moving coherent frame on the original Fock and number-half graphs.
All strong continuity is transported from the verified translation theorem. -/
noncomputable section
open scoped Topology
namespace Spatial.Bosons
variable {J : Type*}

/-- Fourier-side modulation is the original Fourier conjugate of translation. -/
theorem continuous_secondQuantization_modulation (b : HilbertBasis J ℂ OneBoson)
    (u : BosonicFockSpace) :
    Continuous (fun y : Spatial.EuclideanSpace3 => secondQuantization b (oneBosonModulation y) u) := by
  have hc := (fockPhysicalFourier b).continuous.comp
    (fockTranslation_strong_continuous b ((fockPhysicalFourier b).symm u))
  exact hc.congr (fun y => by
    change fockPhysicalFourier b (fockTranslation b y ((fockPhysicalFourier b).symm u)) = _
    rw [fockPhysicalFourier_translation,LinearIsometryEquiv.apply_symm_apply])

private theorem continuous_inverse_unitary_family {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (T : Spatial.EuclideanSpace3 → E ≃ₗᵢ[ℂ] E)
    (hT : ∀ u : E, Continuous (fun y => T y u)) (u : E) :
    Continuous (fun y => (T y).symm u) := by
  apply continuous_iff_continuousAt.mpr
  intro y₀
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  obtain ⟨δ,hδ,hnear⟩ := Metric.continuousAt_iff.mp (hT ((T y₀).symm u)).continuousAt ε hε
  refine ⟨δ,hδ,fun y hy => ?_⟩
  have ht := hnear hy
  rw [← (T y).dist_map,LinearIsometryEquiv.apply_symm_apply]
  simpa only [LinearIsometryEquiv.apply_symm_apply,dist_comm] using ht

/-- Exactly the inverse frame used to define the coherent coefficient. -/
theorem continuous_secondQuantization_modulation_inverse (b : HilbertBasis J ℂ OneBoson)
    (u : BosonicFockSpace) :
    Continuous (fun y : Spatial.EuclideanSpace3 => (secondQuantization b (oneBosonModulation y)).symm u) :=
  continuous_inverse_unitary_family (fun y => secondQuantization b (oneBosonModulation y))
    (continuous_secondQuantization_modulation b) u

/-- The complete original number-half graph uses the already verified
reciprocal-number coordinate isometry. -/
theorem continuous_secondQuantizationNumberGraph_modulation (b : HilbertBasis J ℂ OneBoson)
    (u : PhononNumberFormGraph) :
    Continuous (fun y : Spatial.EuclideanSpace3 =>
      secondQuantizationNumberGraph b (oneBosonModulation y) u) := by
  have hc := phononNumberFormGraphCoordinates.symm.continuous.comp
    (continuous_secondQuantization_modulation b (phononNumberFormGraphCoordinates u))
  exact hc

theorem continuous_secondQuantizationNumberGraph_modulation_inverse (b : HilbertBasis J ℂ OneBoson)
    (u : PhononNumberFormGraph) :
    Continuous (fun y : Spatial.EuclideanSpace3 =>
      (secondQuantizationNumberGraph b (oneBosonModulation y)).symm u) :=
  continuous_inverse_unitary_family (fun y => secondQuantizationNumberGraph b (oneBosonModulation y))
    (continuous_secondQuantizationNumberGraph_modulation b) u

end Spatial.Bosons

end
end

section

/-! Strong continuity of the actual moving Fock frame on electron Bochner L².
The common majorant is exactly 4‖U(x)‖²; no graph regularity is assumed here. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace
namespace Spatial.Analysis
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The required lift of a strongly continuous unitary frame to the electron L² space. -/
theorem continuous_electron_compLp_unitary_frame
    (T : Spatial.EuclideanSpace3 → E ≃ₗᵢ[ℂ] E)
    (hT : ∀ u : E, Continuous (fun y => T y u))
    (U : Lp E 2 (volume : Measure Spatial.EuclideanSpace3)) :
    Continuous (fun y => (T y).toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 volume U) := by
  let A (y : Spatial.EuclideanSpace3) : Lp E 2 (volume : Measure Spatial.EuclideanSpace3) →L[ℂ]
      Lp E 2 (volume : Measure Spatial.EuclideanSpace3) :=
    (T y).toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 volume
  apply continuous_iff_continuousAt.mpr
  intro y₀
  change Tendsto (fun y => A y U) (𝓝 y₀) (𝓝 (A y₀ U))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  let f (y : Spatial.EuclideanSpace3) (x : Spatial.EuclideanSpace3) : ℝ :=
    ‖T y (U x)-T y₀ (U x)‖^2
  have hf (y) : AEStronglyMeasurable (f y) volume :=
    (((T y).continuous.comp_aestronglyMeasurable (Lp.memLp U).aestronglyMeasurable).sub
      ((T y₀).continuous.comp_aestronglyMeasurable (Lp.memLp U).aestronglyMeasurable)).norm.pow 2
  have hb (y) : ∀ᵐ x ∂volume, ‖f y x‖ ≤ 4*‖U x‖^2 := by
    filter_upwards [] with x
    have h := norm_sub_le (T y (U x)) (T y₀ (U x))
    rw [(T y).norm_map,(T y₀).norm_map] at h
    change ‖‖T y (U x)-T y₀ (U x)‖^2‖ ≤ _
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    nlinarith [norm_nonneg (T y (U x)-T y₀ (U x)),norm_nonneg (U x)]
  have hlim : ∀ᵐ x ∂volume, Tendsto (fun y => f y x) (𝓝 y₀) (𝓝 (0:ℝ)) := by
    filter_upwards [] with x
    have ht : Tendsto (fun y => T y (U x)) (𝓝 y₀) (𝓝 (T y₀ (U x))) := (hT (U x)).continuousAt
    have hc : Tendsto (fun _ : Spatial.EuclideanSpace3 => T y₀ (U x)) (𝓝 y₀)
        (𝓝 (T y₀ (U x))) := tendsto_const_nhds
    simpa only [sub_self,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)] using (ht.sub hc).norm.pow 2
  have hint := tendsto_integral_filter_of_dominated_convergence (fun x => 4*‖U x‖^2)
    (Eventually.of_forall hf) (Eventually.of_forall hb)
    (((memLp_two_iff_integrable_sq_norm (Lp.memLp U).aestronglyMeasurable).mp (Lp.memLp U)).const_mul 4)
    hlim
  have he (y) : ‖A y U-A y₀ U‖^2 = ∫ x, f y x ∂volume := by
    rw [l2_norm_sq (𝕜 := ℂ)]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (A y U) (A y₀ U),
      (T y).toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLpL U,
      (T y₀).toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLpL U] with x hs hy h₀
    change (A y U-A y₀ U) x = A y U x - A y₀ U x at hs
    change A y U x = T y (U x) at hy
    change A y₀ U x = T y₀ (U x) at h₀
    rw [hs,hy,h₀]
  have hs : Tendsto (fun y => ‖A y U-A y₀ U‖^2) (𝓝 y₀) (𝓝 (0:ℝ)) := by
    simpa only [he,integral_zero] using hint
  simpa only [Real.sqrt_sq_eq_abs,abs_norm,Real.sqrt_zero] using hs.sqrt

/-- The amplified unitary preserves the original electron L² norm exactly. -/
theorem electron_compLp_unitary_norm (T : E ≃ₗᵢ[ℂ] E)
    (U : Lp E 2 (volume : Measure Spatial.EuclideanSpace3)) :
    ‖T.toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 volume U‖ = ‖U‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg U)).mp
  rw [l2_norm_sq (𝕜 := ℂ),l2_norm_sq (𝕜 := ℂ)]
  apply integral_congr_ae
  filter_upwards [T.toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLpL U] with x hx
  rw [hx]
  change ‖T (U x)‖^2 = ‖U x‖^2
  rw [T.norm_map]

/-- The same physical unitary acts simultaneously on the value and all weak derivatives. -/
def residualElectronSobolevFrameValue (T : E ≃ₗᵢ[ℂ] E) (G : ResidualElectronSobolevSpace E) :
    ResidualElectronSobolevSpace E :=
  ⟨WithLp.toLp 2 (fun β => T.toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 volume (G.val β)),
    (mem_residualElectronSobolevGraph _).mpr
      (residualElectronWeakGraph_map T.toContinuousLinearEquiv.toContinuousLinearMap
        (fun β => G.val β) ((mem_residualElectronSobolevGraph G.val).mp G.property))⟩

def residualElectronSobolevFrame (T : E ≃ₗᵢ[ℂ] E) :
    ResidualElectronSobolevSpace E →ₗᵢ[ℂ] ResidualElectronSobolevSpace E where
  toFun := residualElectronSobolevFrameValue T
  map_add' G H := by
    apply Subtype.ext
    apply WithLp.ofLp_injective 2
    funext β
    change T.toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 volume (G.val β+H.val β) = _
    exact map_add _ _ _
  map_smul' c G := by
    apply Subtype.ext
    apply WithLp.ofLp_injective 2
    funext β
    change T.toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 volume (c • G.val β) = _
    exact map_smul _ _ _
  norm_map' G := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg G)).mp
    rw [residualElectronSobolevSpace_norm_sq,residualElectronSobolevSpace_norm_sq]
    apply Finset.sum_congr rfl
    intro β _
    change ‖T.toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 volume (G.val β)‖^2 = _
    rw [electron_compLp_unitary_norm]

theorem continuous_residualElectronSobolevFrame
    (T : Spatial.EuclideanSpace3 → E ≃ₗᵢ[ℂ] E)
    (hT : ∀ u : E, Continuous (fun y => T y u)) (G : ResidualElectronSobolevSpace E) :
    Continuous (fun y => residualElectronSobolevFrame (T y) G) := by
  have hc : Continuous (fun y : Spatial.EuclideanSpace3 => WithLp.toLp 2
      (fun β : StrongCoupling.Analysis.Sobolev.MultiIndex 1 =>
        (T y).toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 volume (G.val β))) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi (fun β =>
      continuous_electron_compLp_unitary_frame T hT (G.val β)))
  exact hc.subtype_mk _

open Spatial.Bosons
variable {J : Type*}

/-- Continuity of the precise inverse coherent frame on the physical electron H¹ graph. -/
theorem continuous_coherentInverseFrame_electronGraph (b : HilbertBasis J ℂ OneBoson)
    (G : ResidualElectronSobolevSpace BosonicFockSpace) :
    Continuous (fun y : Spatial.EuclideanSpace3 =>
      residualElectronSobolevFrame (secondQuantization b (oneBosonModulation y)).symm G) :=
  continuous_residualElectronSobolevFrame _ (continuous_secondQuantization_modulation_inverse b) G

/-- The same inverse frame is continuous on the original electron L²(number-half graph). -/
theorem continuous_coherentInverseFrame_electronNumberGraph (b : HilbertBasis J ℂ OneBoson)
    (U : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3)) :
    Continuous (fun y : Spatial.EuclideanSpace3 =>
      (secondQuantizationNumberGraph b (oneBosonModulation y)).symm.toContinuousLinearEquiv.toContinuousLinearMap.compLpL
        2 volume U) :=
  continuous_electron_compLp_unitary_frame _ (continuous_secondQuantizationNumberGraph_modulation_inverse b) U

end Spatial.Analysis

end
end

section

/-! The physical momentum domains imply the vector weak H¹ graph used in
coherent conditioning. The momentum is -i times the weak derivative. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace ContDiff
namespace Spatial.Analysis
variable {R : Type*} [NormedAddCommGroup R] [InnerProductSpace ℂ R] [CompleteSpace R]

private theorem scalarSchwartzVector_compact_toLp (φ : StrongCoupling.Analysis.Sobolev.Test) (r : R) :
    (scalarSchwartzVector φ.val r).toLp 2 (volume : Measure Spatial.EuclideanSpace3) =
      residualElectronBasisLift r (StrongCoupling.Analysis.Sobolev.Test.toLp 2 φ) := by
  rw [scalarSchwartzVector_toLp]
  rfl

private theorem schwartzMomentumDerivative_compact_vector_toLp
    (j : Fin 3) (φ : StrongCoupling.Analysis.Sobolev.Test) (r : R) :
    (schwartzMomentumDerivative j (scalarSchwartzVector φ.val r)).toLp 2
        (volume : Measure Spatial.EuclideanSpace3) =
      (-Complex.I) • residualElectronBasisLift r
        (StrongCoupling.Analysis.Sobolev.Test.toLp 2 (StrongCoupling.Analysis.Sobolev.Test.coordinateDerivative j φ)) := by
  apply Lp.ext
  filter_upwards [(schwartzMomentumDerivative j (scalarSchwartzVector φ.val r)).coeFn_toLp 2
      (volume : Measure Spatial.EuclideanSpace3),
    Lp.coeFn_smul (-Complex.I) (residualElectronBasisLift r
      (StrongCoupling.Analysis.Sobolev.Test.toLp 2 (StrongCoupling.Analysis.Sobolev.Test.coordinateDerivative j φ))),
    residualElectronBasisLift_ae r (StrongCoupling.Analysis.Sobolev.Test.toLp 2 (StrongCoupling.Analysis.Sobolev.Test.coordinateDerivative j φ)),
    StrongCoupling.Analysis.Sobolev.Test.toLp_ae 2 (StrongCoupling.Analysis.Sobolev.Test.coordinateDerivative j φ)] with x hp hs hl hd
  rw [hp,hs,Pi.smul_apply,hl,hd]
  change (-Complex.I) • fderiv ℝ (fun z => φ.val z • r) x (momentumAxis j) =
    (-Complex.I) • (fderiv ℝ φ.val x (momentumAxis j) • r)
  have hφ : Differentiable ℝ (φ.val : Spatial.EuclideanSpace3 → ℂ) :=
    (φ.val.smooth (⊤ : ℕ∞)).differentiable (by simp)
  rw [((hφ x).hasFDerivAt.smul_const r).fderiv]
  rfl

/-- Every original momentum graph pair has the required weak derivative,
with the exact factor i and conjugate-first inner convention. -/
theorem momentum_graph_implies_residual_weak_derivative (j : Fin 3)
    (U V : Lp R 2 (volume : Measure Spatial.EuclideanSpace3))
    (hUV : (U,V) ∈ (momentumOperator (H := R) j).graph)
    (φ : StrongCoupling.Analysis.Sobolev.Test) (r : R) :
    ⟪residualElectronBasisLift r (StrongCoupling.Analysis.Sobolev.Test.toLp 2 φ),Complex.I • V⟫_ℂ =
      -⟪residualElectronBasisLift r
        (StrongCoupling.Analysis.Sobolev.Test.toLp 2 (StrongCoupling.Analysis.Sobolev.Test.coordinateDerivative j φ)),U⟫_ℂ := by
  have h := momentum_graph_implies_weak j U V hUV φ.toSmoothScalarTest r
  have hφ : φ.toSmoothScalarTest.toSchwartzMap = φ.val := by ext x; rfl
  rw [hφ,schwartzMomentumDerivative_compact_vector_toLp,scalarSchwartzVector_compact_toLp] at h
  simp only [inner_smul_left,map_neg,Complex.conj_I,neg_neg] at h
  rw [inner_smul_right,← h]
  simp [← mul_assoc,Complex.I_mul_I]

/-- The physical value and the three genuine weak derivatives in the fixed
four-component graph order. -/
def residualElectronFirstCoordinates
    (U : Lp R 2 (volume : Measure Spatial.EuclideanSpace3))
    (D : Fin 3 → Lp R 2 (volume : Measure Spatial.EuclideanSpace3)) : ResidualElectronSobolevAmbient R :=
  WithLp.toLp 2 (fun β => match StrongCoupling.Analysis.Sobolev.firstOrderIndexEquiv.symm β with
    | none => U
    | some j => D j)

@[simp] theorem residualElectronFirstCoordinates_zero
    (U : Lp R 2 (volume : Measure Spatial.EuclideanSpace3))
    (D : Fin 3 → Lp R 2 (volume : Measure Spatial.EuclideanSpace3)) :
    residualElectronFirstCoordinates U D (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1) = U := by
  change (match StrongCoupling.Analysis.Sobolev.firstOrderIndexEquiv.symm (StrongCoupling.Analysis.Sobolev.firstOrderIndexEquiv none) with
    | none => U | some j => D j) = U
  simp only [Equiv.symm_apply_apply]

@[simp] theorem residualElectronFirstCoordinates_first
    (U : Lp R 2 (volume : Measure Spatial.EuclideanSpace3))
    (D : Fin 3 → Lp R 2 (volume : Measure Spatial.EuclideanSpace3)) (j : Fin 3) :
    residualElectronFirstCoordinates U D (StrongCoupling.Analysis.Sobolev.firstIndex j) = D j := by
  change (match StrongCoupling.Analysis.Sobolev.firstOrderIndexEquiv.symm (StrongCoupling.Analysis.Sobolev.firstOrderIndexEquiv (some j)) with
    | none => U | some i => D i) = D j
  simp only [Equiv.symm_apply_apply]

theorem residualElectronFirstCoordinates_mem
    (U : Lp R 2 (volume : Measure Spatial.EuclideanSpace3))
    (D : Fin 3 → Lp R 2 (volume : Measure Spatial.EuclideanSpace3))
    (hD : ∀ j : Fin 3, (U,(-Complex.I) • D j) ∈ (momentumOperator (H := R) j).graph) :
    residualElectronFirstCoordinates U D ∈ residualElectronSobolevGraph R := by
  apply (mem_residualElectronSobolevGraph _).mpr
  intro β φ r
  obtain ⟨o,rfl⟩ := StrongCoupling.Analysis.Sobolev.firstOrderIndexEquiv.surjective β
  cases o with
  | none =>
      change ⟪residualElectronBasisLift r (StrongCoupling.Analysis.Sobolev.Test.toLp 2 φ),
        residualElectronFirstCoordinates U D (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)⟫_ℂ =
        (-1:ℂ)^(StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1).degree * ⟪residualElectronBasisLift r
          (StrongCoupling.Analysis.Sobolev.Test.toLp 2 (StrongCoupling.Analysis.Sobolev.testDerivative (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1) φ)),
          residualElectronFirstCoordinates U D (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)⟫_ℂ
      rw [StrongCoupling.Analysis.Sobolev.testDerivative_zero]
      simp [StrongCoupling.Analysis.Sobolev.MultiIndex.degree,StrongCoupling.Analysis.Sobolev.MultiIndex.zero]
  | some j =>
      change ⟪residualElectronBasisLift r (StrongCoupling.Analysis.Sobolev.Test.toLp 2 φ),
        residualElectronFirstCoordinates U D (StrongCoupling.Analysis.Sobolev.firstIndex j)⟫_ℂ =
        (-1:ℂ)^(StrongCoupling.Analysis.Sobolev.firstIndex j).degree * ⟪residualElectronBasisLift r
          (StrongCoupling.Analysis.Sobolev.Test.toLp 2 (StrongCoupling.Analysis.Sobolev.testDerivative (StrongCoupling.Analysis.Sobolev.firstIndex j) φ)),
          residualElectronFirstCoordinates U D (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)⟫_ℂ
      rw [residualElectronFirstCoordinates_first,residualElectronFirstCoordinates_zero,StrongCoupling.Analysis.Sobolev.testDerivative_firstIndex]
      have hd : (StrongCoupling.Analysis.Sobolev.firstIndex j).degree = 1 := by
        unfold StrongCoupling.Analysis.Sobolev.firstIndex
        rw [StrongCoupling.Analysis.Sobolev.MultiIndex.degree_increment]
        simp [StrongCoupling.Analysis.Sobolev.MultiIndex.degree,StrongCoupling.Analysis.Sobolev.MultiIndex.zero]
      rw [hd,pow_one,neg_one_mul]
      have h := momentum_graph_implies_residual_weak_derivative j U ((-Complex.I) • D j) (hD j) φ r
      simpa only [smul_smul,mul_neg,Complex.I_mul_I,neg_neg,one_smul] using h

def residualElectronSobolevOfMomentum
    (U : Lp R 2 (volume : Measure Spatial.EuclideanSpace3))
    (D : Fin 3 → Lp R 2 (volume : Measure Spatial.EuclideanSpace3))
    (hD : ∀ j : Fin 3, (U,(-Complex.I) • D j) ∈ (momentumOperator (H := R) j).graph) :
    ResidualElectronSobolevSpace R := ⟨residualElectronFirstCoordinates U D,residualElectronFirstCoordinates_mem U D hD⟩

open Spatial.Bosons

/-- Every original finite-energy form state belongs to the physical electron H¹ graph. -/
theorem exists_freeForm_electronSobolevGraph (u : FreeFormDomain) :
    ∃ G : ResidualElectronSobolevSpace BosonicFockSpace,
      G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1) = (u.val : ElectronPhononSpace) ∧
      ∀ j : Fin 3, ∃ hj : (u.val : ElectronPhononSpace) ∈ (momentumOperator (H := BosonicFockSpace) j).domain,
        G.val (StrongCoupling.Analysis.Sobolev.firstIndex j) = Complex.I •
          momentumOperator (H := BosonicFockSpace) j ⟨(u.val : ElectronPhononSpace),hj⟩ := by
  let hj (j : Fin 3) := (electronLocalization_form_momentum_domination j u).choose
  let V (j : Fin 3) := momentumOperator (H := BosonicFockSpace) j ⟨(u.val : ElectronPhononSpace),hj j⟩
  let D (j : Fin 3) := Complex.I • V j
  have hD (j : Fin 3) : ((u.val : ElectronPhononSpace),(-Complex.I) • D j) ∈
      (momentumOperator (H := BosonicFockSpace) j).graph := by
    have he : (-Complex.I) • D j = V j := by
      simp only [D,smul_smul,neg_mul,Complex.I_mul_I,neg_neg,one_smul]
    rw [he]
    exact (momentumOperator (H := BosonicFockSpace) j).mem_graph ⟨(u.val : ElectronPhononSpace),hj j⟩
  refine ⟨residualElectronSobolevOfMomentum (u.val : ElectronPhononSpace) D hD,?_,?_⟩
  · exact residualElectronFirstCoordinates_zero _ _
  · intro j
    exact ⟨hj j,residualElectronFirstCoordinates_first _ _ j⟩

end Spatial.Analysis

end
end
