module

public import StrongCoupling.Classical.Electron.SquareCompletion
public import StrongCoupling.Classical.Hessian.Operator.Bilinear
public import StrongCoupling.Classical.Hessian.Operator.Trace
public import StrongCoupling.Classical.Minimizers.Centered

/-!
# The Hessian at the centered minimizer and its square completion
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2 StrongCoupling.Analysis.Sobolev StrongCoupling.Analysis.Riesz

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open MeasureTheory Filter
open scoped ContDiff InnerProductSpace ENNReal
namespace StrongCoupling.Pekar
local notation "E" => ℝ³
local notation "F" => Lp ℝ 2 (volume : Measure ℝ³)

/-- The real profile of the centered positive minimizer. -/
def hessianRealProfile (x : E) : ℝ := (centeredRepresentative x).re

lemma hessianRealProfile_contDiff : ContDiff ℝ ∞ hessianRealProfile := by
  exact Complex.reCLM.contDiff.comp centeredRepresentative_contDiff

lemma hessianRealProfile_pos (x : E) : 0 < hessianRealProfile x :=
  centeredRepresentative_pos x

lemma hessianRealProfile_ae :
    centeredMinimizer.val (MultiIndex.zero 1) =ᵐ[volume]
      (fun x => (hessianRealProfile x : ℂ)) := by
  filter_upwards [centeredRepresentative_ae] with x hx
  rw [hx]
  apply Complex.ext
  · rfl
  · exact centeredRepresentative_im x

lemma centeredRepresentative_memLp_two :
    MemLp centeredRepresentative 2 (volume : Measure E) :=
  (Lp.memLp (centeredMinimizer.val (MultiIndex.zero 1))).ae_eq
    centeredRepresentative_ae

lemma centeredRepresentative_memLp_three :
    MemLp centeredRepresentative 3 (volume : Measure E) :=
  (memLp_three_of_interpolation centeredMinimizer).ae_eq centeredRepresentative_ae

/-- Ordinary L¹ membership comes from the proved positive exponential rate. -/
lemma centeredRepresentative_integrable : Integrable centeredRepresentative (volume : Measure E) := by
  have hμ : 0 < -3 * massEnergy 1 := by linarith [massEnergy_one_neg]
  have hs : 0 < Real.sqrt (-3 * massEnergy 1) := Real.sqrt_pos.2 hμ
  let a := Real.sqrt (-3 * massEnergy 1) / 2
  have ha : 0 < a := half_pos hs
  have haμ : a < Real.sqrt (-3 * massEnergy 1) := half_lt_self hs
  obtain ⟨B, hB, hb⟩ := (centeredRepresentative_exponential_decay ha haμ).1 []
  have hm : AEStronglyMeasurable centeredRepresentative (volume : Measure E) :=
    centeredRepresentative_contDiff.continuous.aestronglyMeasurable
  apply ((integrable_spatial_exp_neg_norm ha).const_mul B).mono' hm
  exact Eventually.of_forall (fun x => by simpa only [coordinateWordDerivative, List.map_nil, ContDiff.orderedDirectionalDerivative] using hb x)

/-- The Tη=RQ(−2ψI₁η), with the prescribed real field input. -/
def electronResponse : F →L[ℝ] WeakSpace 1 :=
  ((hessianElectronResponse centeredMinimizer centeredMinimizer_mass
    centeredMinimizer_energy hessianRealProfile hessianRealProfile_contDiff
    hessianRealProfile_pos hessianRealProfile_ae centeredRepresentative
    centeredRepresentative_memLp_three).restrictScalars ℝ).comp hessianRealFieldInclusion

lemma electronResponse_apply (η : F) :
    electronResponse η =
      reducedInverseH1 centeredMinimizer centeredMinimizer_mass
        centeredMinimizer_energy hessianRealProfile hessianRealProfile_contDiff
        hessianRealProfile_pos hessianRealProfile_ae
        ((-2 : ℂ) • hessianRieszProduct centeredRepresentative
          centeredRepresentative_memLp_three (hessianRealFieldInclusion η)) := rfl

/-- The positive response operator K on real L². The quadratic term in the field energy
involves I − K. -/
def responseOperator : F →L[ℝ] F :=
  realResponseGramOperator centeredMinimizer centeredMinimizer_mass
    centeredMinimizer_energy hessianRealProfile hessianRealProfile_contDiff
    hessianRealProfile_pos hessianRealProfile_ae centeredRepresentative
    centeredRepresentative_memLp_three

/-- The Pekar field Hessian I − K at the centered minimizer. -/
def hessian : F →L[ℝ] F :=
  ContinuousLinearMap.id ℝ F - responseOperator

lemma hessian_quadratic (η : F) :
    ⟪η, hessian η⟫_ℝ = ‖η‖ ^ 2 - ⟪η, responseOperator η⟫_ℝ := by
  change ⟪η, η - responseOperator η⟫_ℝ = _
  rw [inner_sub_right, real_inner_self_eq_norm_sq]

lemma responseOperator_gram (η ζ : F) :
    ⟪η, responseOperator ζ⟫_ℝ =
      (electronSesq centeredMinimizer centeredMinimizer_mass centeredMinimizer_energy
        (electronResponse η) (electronResponse ζ)).re :=
  realResponseGramOperator_pairing centeredMinimizer centeredMinimizer_mass
    centeredMinimizer_energy hessianRealProfile hessianRealProfile_contDiff
    hessianRealProfile_pos hessianRealProfile_ae centeredRepresentative
    centeredRepresentative_memLp_three η ζ

lemma responseOperator_diagonal (η : F) :
    ⟪η, responseOperator η⟫_ℝ =
      electronForm centeredMinimizer (electronResponse η) :=
  realResponseGramOperator_diagonal centeredMinimizer centeredMinimizer_mass
    centeredMinimizer_energy hessianRealProfile hessianRealProfile_contDiff
    hessianRealProfile_pos hessianRealProfile_ae centeredRepresentative
    centeredRepresentative_memLp_three η

/-- The response operator K is compact and positive with finite positive trace. -/
theorem responseOperator_traceEstimate :
    IsCompactOperator responseOperator ∧ responseOperator.IsPositive ∧
      hessianPositiveTrace responseOperator ≠ (⊤ : ℝ≥0∞) :=
  responseTraceEstimate centeredMinimizer centeredMinimizer_mass
    centeredMinimizer_energy hessianRealProfile hessianRealProfile_contDiff
    hessianRealProfile_pos hessianRealProfile_ae centeredRepresentative
    centeredRepresentative_memLp_three centeredRepresentative_integrable
    centeredRepresentative_memLp_two

/-- The trace bounds the sum of the eigenvalues of every orthonormal family, including
multiplicities. -/
theorem responseOperator_eigenvalues_summable
    (e : ℕ → F) (he : Orthonormal ℝ e) (lam : ℕ → ℝ)
    (hlam : ∀ j, responseOperator (e j) = lam j • e j) :
    (∀ j, 0 ≤ lam j) ∧ Summable lam ∧ (∑' j, lam j) ≤
      (hessianPositiveTrace responseOperator).toReal :=
  realResponseGramOperator_eigenvalues_summable centeredMinimizer centeredMinimizer_mass
    centeredMinimizer_energy hessianRealProfile hessianRealProfile_contDiff
    hessianRealProfile_pos hessianRealProfile_ae centeredRepresentative
    centeredRepresentative_memLp_three centeredRepresentative_integrable
    centeredRepresentative_memLp_two e he lam hlam

end StrongCoupling.Pekar

end

section

open MeasureTheory Filter
open scoped InnerProductSpace
namespace StrongCoupling.Pekar
local notation "E" => ℝ³
local notation "F" => Lp ℝ 2 (volume : Measure ℝ³)
local instance instPekarChosenHessianSquare1 : Fact (1 ≤ (3 : ENNReal)) := ⟨by norm_num⟩

private lemma chosen_square_real_inner_eq_re (x y : L²₃) :
    ⟪x, y⟫_ℝ = (⟪x, y⟫_ℂ).re := by
  have hr := norm_add_sq_real x y
  have hc := norm_add_sq (𝕜 := ℂ) x y
  change ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + 2 * (⟪x, y⟫_ℂ).re + ‖y‖ ^ 2 at hc
  linarith

private lemma chosen_forcing_eq_raw :
    hessianElectronForcing centeredRepresentative centeredRepresentative_memLp_three =
      hessianElectronForcing (centeredMinimizer.val (MultiIndex.zero 1))
        (memLp_three_of_interpolation centeredMinimizer) := by
  have hc : centeredRepresentative_memLp_three.toLp centeredRepresentative =
      (memLp_three_of_interpolation centeredMinimizer).toLp
        (centeredMinimizer.val (MultiIndex.zero 1)) := by
    apply Lp.ext
    exact centeredRepresentative_memLp_three.coeFn_toLp.trans
      (centeredRepresentative_ae.symm.trans (memLp_three_of_interpolation centeredMinimizer).coeFn_toLp.symm)
  unfold hessianElectronForcing hessianRieszProduct
  rw [hc]

/-- The source in the reduced electron equation at the centered minimizer. -/
def hessianForcing : F →L[ℝ] L²₃ :=
  ((hessianElectronForcing centeredRepresentative
    centeredRepresentative_memLp_three).restrictScalars ℝ).comp hessianRealFieldInclusion

lemma hessianForcing_pairing (h : WeakSpace 1) (η : F) :
    ⟪hessianForcing η, h.val (MultiIndex.zero 1)⟫_ℝ =
      -2 * ⟪hessianRealFieldInclusion η, crossDensityField centeredMinimizer h⟫_ℝ := by
  change ⟪hessianElectronForcing centeredRepresentative centeredRepresentative_memLp_three
    (hessianRealFieldInclusion η), h.val (MultiIndex.zero 1)⟫_ℝ = _
  rw [chosen_forcing_eq_raw]
  exact hessianElectronForcing_crossDensity_pairing centeredMinimizer h
    (RealWeakSpace.coordinate_ae_real centeredRealMinimizer (MultiIndex.zero 1)) η

lemma electronResponse_mem (η : F) :
    electronResponse η ∈ electronOrthogonal centeredMinimizer :=
  hessianElectronResponse_mem centeredMinimizer centeredMinimizer_mass
    centeredMinimizer_energy hessianRealProfile hessianRealProfile_contDiff
    hessianRealProfile_pos hessianRealProfile_ae centeredRepresentative
    centeredRepresentative_memLp_three (hessianRealFieldInclusion η)

private lemma chosen_orthogonal_real (h : WeakSpace 1)
    (hh : h ∈ electronOrthogonal centeredMinimizer) :
    ⟪centeredMinimizer.val (MultiIndex.zero 1), h.val (MultiIndex.zero 1)⟫_ℝ = 0 := by
  have hc := (mem_electronOrthogonal centeredMinimizer h).mp hh
  rw [real_inner_comm, chosen_square_real_inner_eq_re, hc, Complex.zero_re]

/-- The joint second variation splits into an electron square and the field Hessian form. -/
theorem hessian_electron_square (h : WeakSpace 1)
    (hh : h ∈ electronOrthogonal centeredMinimizer) (η : F) :
    electronVariationQuadratic centeredMinimizer h -
        3 * massEnergy 1 * ‖h.val (MultiIndex.zero 1)‖ ^ 2 +
        ‖hessianRealFieldInclusion η -
          (2 : ℝ) • crossDensityField centeredMinimizer h‖ ^ 2 =
      electronForm centeredMinimizer (h + electronResponse η) + ⟪η, hessian η⟫_ℝ := by
  let f := hessianForcing η
  have ht : reducedInverseH1 centeredMinimizer centeredMinimizer_mass
      centeredMinimizer_energy hessianRealProfile hessianRealProfile_contDiff
      hessianRealProfile_pos hessianRealProfile_ae f = electronResponse η := rfl
  have he := electron_square_completion centeredMinimizer centeredMinimizer_mass
    centeredMinimizer_energy hessianRealProfile hessianRealProfile_contDiff
    hessianRealProfile_pos hessianRealProfile_ae h hh (-f) 1 (by norm_num)
  simp only [one_mul, inv_one, one_smul, map_neg, inner_neg_left, inner_neg_right,
    Complex.neg_re, neg_neg, sub_neg_eq_add] at he
  rw [ht] at he
  have hp : (⟪f, reducedInverseL2 centeredMinimizer centeredMinimizer_mass
      centeredMinimizer_energy hessianRealProfile hessianRealProfile_contDiff
      hessianRealProfile_pos hessianRealProfile_ae f⟫_ℂ).re =
      electronForm centeredMinimizer (electronResponse η) := by
    calc
      _ = (⟪reducedInverseL2 centeredMinimizer centeredMinimizer_mass
          centeredMinimizer_energy hessianRealProfile hessianRealProfile_contDiff
          hessianRealProfile_pos hessianRealProfile_ae f, f⟫_ℂ).re :=
        inner_re_symm (𝕜 := ℂ) _ _
      _ = _ := by
        have hs := congrArg Complex.re (reducedInverseL2_self_pairing centeredMinimizer
          centeredMinimizer_mass centeredMinimizer_energy hessianRealProfile
          hessianRealProfile_contDiff hessianRealProfile_pos hessianRealProfile_ae f)
        simpa only [Complex.ofReal_re, ht] using hs
  have hf : (⟪f, h.val (MultiIndex.zero 1)⟫_ℂ).re =
      -2 * ⟪hessianRealFieldInclusion η, crossDensityField centeredMinimizer h⟫_ℝ := by
    rw [← chosen_square_real_inner_eq_re]
    exact hessianForcing_pairing h η
  rw [hp, hf] at he
  have hj := joint_quadratic_square_identity centeredMinimizer h (hessianRealFieldInclusion η)
  change _ = electronForm centeredMinimizer h + ‖hessianRealFieldInclusion η‖ ^ 2 -
    4 * ⟪hessianRealFieldInclusion η, crossDensityField centeredMinimizer h⟫_ℝ at hj
  rw [hj, norm_hessianRealFieldInclusion, hessian_quadratic, responseOperator_diagonal]
  linarith

/-- K≤I follows from the proved joint second variation at h=−Tη. -/
theorem responseOperator_quadratic_le_norm (η : F) :
    ⟪η, responseOperator η⟫_ℝ ≤ ‖η‖ ^ 2 := by
  have hm : -electronResponse η ∈ electronOrthogonal centeredMinimizer :=
    (electronOrthogonal centeredMinimizer).neg_mem (electronResponse_mem η)
  have hn := minimizer_joint_quadratic_nonneg centeredMinimizer
    (-electronResponse η) centeredMinimizer_mass centeredMinimizer_energy
    (chosen_orthogonal_real _ hm) (hessianRealFieldInclusion η)
  have hs := hessian_electron_square (-electronResponse η) hm η
  simp only [neg_add_cancel, electronForm_zero, zero_add, hessian_quadratic] at hs
  rw [hs] at hn
  linarith

/-- The operator I − K is positive. -/
lemma hessian_positive : hessian.IsPositive := by
  unfold hessian
  have hk := responseOperator_traceEstimate.2.1.isSymmetric
  refine ⟨?_, ?_⟩
  · intro η ζ
    change ⟪η - responseOperator η, ζ⟫_ℝ = ⟪η, ζ - responseOperator ζ⟫_ℝ
    have hsym := hk η ζ
    change ⟪responseOperator η, ζ⟫_ℝ = ⟪η, responseOperator ζ⟫_ℝ at hsym
    rw [inner_sub_left, inner_sub_right, hsym]
  · intro η
    change 0 ≤ ⟪η - responseOperator η, η⟫_ℝ
    rw [inner_sub_left, real_inner_self_eq_norm_sq]
    have hcomm : ⟪responseOperator η, η⟫_ℝ = ⟪η, responseOperator η⟫_ℝ := real_inner_comm _ _
    rw [hcomm]
    exact sub_nonneg.mpr (responseOperator_quadratic_le_norm η)

end StrongCoupling.Pekar

end
