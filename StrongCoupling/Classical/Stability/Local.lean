module

public import MathPhys.Analysis.Measure.Multiplier
public import StrongCoupling.Analysis.Riesz.Coulomb
public import StrongCoupling.Analysis.Sobolev
public import StrongCoupling.Analysis.Sobolev.FirstOrder
public import StrongCoupling.Analysis.Sobolev.Motions
public import StrongCoupling.Classical.Functional.FieldEnergy
public import StrongCoupling.Classical.Hessian.Radial.DilationDomain
public import StrongCoupling.Classical.Stability.Distance
public import StrongCoupling.Classical.Stability.Selection
public import StrongCoupling.Classical.Stability.Tangent
public import StrongCoupling.Classical.Stability.TangentGap

/-!
# Local orbital stability from coercivity and the cubic remainder
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2
open StrongCoupling.Analysis.Sobolev StrongCoupling.Analysis.Riesz StrongCoupling.Pekar

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open MeasureTheory Filter
open scoped Topology InnerProductSpace
namespace StrongCoupling.Pekar

private lemma inverse_sqrt_defect (s : ℝ) (hs : 0 ≤ s) :
    0 ≤ 1 - (Real.sqrt (1+s))⁻¹ ∧ 1 - (Real.sqrt (1+s))⁻¹ ≤ s/2 := by
  let R := Real.sqrt (1+s)
  have hR : 1 ≤ R := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1+s by linarith)
  have hp : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hsq : R^2 = 1+s := Real.sq_sqrt (by linarith)
  have hi : 0 ≤ R⁻¹ := inv_nonneg.mpr hp.le
  have he : R * R⁻¹ = 1 := mul_inv_cancel₀ hp.ne'
  have he2 : R^2 * R⁻¹ = R := by rw [pow_two,mul_assoc,he,mul_one]
  have hnon := mul_nonneg (sub_nonneg.mpr hR) hi
  have hpoly := mul_nonneg (sq_nonneg (R-1)) hi
  constructor
  · change 0 ≤ 1-R⁻¹
    nlinarith only [hnon,he]
  · change 1-R⁻¹ ≤ s/2
    have ha : 1-R⁻¹ ≤ R-1 := by nlinarith only [hpoly,he,he2]
    have hb : R-1 ≤ s/2 := by nlinarith only [hsq,sq_nonneg (R-1)]
    exact ha.trans hb

/-- The precise chart-return coefficient A₀=1+P/2, with P the H¹ norm
of the centered minimizer. -/
theorem normalizedTangent_return_norm_le (z : WeakSpace 1)
    (hz : ‖z‖ ≤ 1) :
    ‖normalizedTangent centeredMinimizer z 1 - centeredMinimizer‖ ≤
      (1 + ‖centeredMinimizer‖ / 2) * ‖z‖ := by
  let s := ‖z.val (MultiIndex.zero 1)‖ ^ 2
  let R := Real.sqrt (1+s)
  have hs : 0 ≤ s := sq_nonneg _
  obtain ⟨hd,hu⟩ := inverse_sqrt_defect s hs
  have hi : 0 ≤ R⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hi1 : R⁻¹ ≤ 1 := by change 0 ≤ 1-R⁻¹ at hd; linarith
  have hst : s ≤ ‖z‖ := by
    have hn := firstOrder_norm_sq z
    have hgrad := sq_nonneg (gradientNorm z)
    have hzz := mul_le_mul_of_nonneg_left hz (norm_nonneg z)
    dsimp only [s]
    nlinarith
  have he : normalizedTangent centeredMinimizer z 1 - centeredMinimizer =
      R⁻¹ • z + (R⁻¹-1) • centeredMinimizer := by
    unfold normalizedTangent
    simp only [one_smul,one_pow,mul_one]
    change R⁻¹ • (centeredMinimizer+z) - centeredMinimizer = _
    rw [smul_add,sub_smul,one_smul]
    abel
  rw [he]
  calc
    _ ≤ ‖R⁻¹ • z‖ + ‖(R⁻¹-1) • centeredMinimizer‖ := norm_add_le _ _
    _ = R⁻¹ * ‖z‖ + (1-R⁻¹) * ‖centeredMinimizer‖ := by
      rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
        abs_of_nonneg hi,abs_of_nonpos (sub_nonpos.mpr hi1)]
      ring
    _ ≤ ‖z‖ + (s/2) * ‖centeredMinimizer‖ :=
      add_le_add (by nlinarith [mul_le_mul_of_nonneg_right hi1 (norm_nonneg z)])
        (mul_le_mul_of_nonneg_right hu (norm_nonneg _))
    _ ≤ ‖z‖ + (‖z‖/2) * ‖centeredMinimizer‖ :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right (by linarith : s/2 ≤ ‖z‖/2)
        (norm_nonneg centeredMinimizer))
    _ = _ := by ring

/-- The physical derivative modes agree with the first weak derivatives by
integration by parts and uniqueness. -/
theorem centeredRealDerivativeMode_value_eq_first (j : Fin 3) :
    (centeredRealDerivativeMode j).val (MultiIndex.zero 1) =
      centeredMinimizer.val (firstIndex j) := by
  let D (j : Fin 3) := (centeredRealDerivativeMode j).val (MultiIndex.zero 1)
  have hF : MemLp centeredRepresentative 2 volume :=
    (Lp.memLp (centeredMinimizer.val (MultiIndex.zero 1))).ae_eq
      centeredRepresentative_ae
  have hD (j : Fin 3) : MemLp
      (fun x => fderiv ℝ centeredRepresentative x (axis j)) 2 volume :=
    (Lp.memLp (D j)).ae_eq (centeredRealDerivativeMode_zeroth_ae j)
  have hFeq : hF.toLp centeredRepresentative =
      centeredMinimizer.val (MultiIndex.zero 1) := by
    apply Lp.ext
    exact hF.coeFn_toLp.trans centeredRepresentative_ae.symm
  have hDeq (j : Fin 3) : (hD j).toLp
      (fun x => fderiv ℝ centeredRepresentative x (axis j)) = D j := by
    apply Lp.ext
    exact (hD j).coeFn_toLp.trans (centeredRealDerivativeMode_zeroth_ae j).symm
  have hw (j : Fin 3) (φ : Test) :
      ⟪Test.toLp 2 φ,D j⟫_ℂ =
        -⟪Test.toLp 2 (Test.coordinateDerivative j φ),
          centeredMinimizer.val (MultiIndex.zero 1)⟫_ℂ := by
    have hh := smooth_memLp_weakDerivative_inner centeredRepresentative
      centeredRepresentative_contDiff hF hD j φ
    rw [hFeq,hDeq] at hh
    exact hh
  let H := firstOrderOfWeakDerivatives
    (centeredMinimizer.val (MultiIndex.zero 1)) D hw
  have he : H = centeredMinimizer := by
    apply weakSpace_zeroth_injective 1
    change firstOrderCoordinates (centeredMinimizer.val (MultiIndex.zero 1)) D
      (MultiIndex.zero 1) = _
    exact firstOrderCoordinates_zero _ _
  have hc := congrArg (fun u : WeakSpace 1 => u.val (firstIndex j)) he
  change firstOrderCoordinates (centeredMinimizer.val (MultiIndex.zero 1)) D
    (firstIndex j) = _ at hc
  rw [firstOrderCoordinates_first] at hc
  exact hc

private lemma real_graph_inner_im (h k : RealWeakSpace 1) :
    (⟪RealWeakSpace.toComplex h,RealWeakSpace.toComplex k⟫_ℂ).im = 0 := by
  change (⟪h.val,k.val⟫_ℂ).im = 0
  rw [PiLp.inner_apply]
  change Complex.imCLM (∑ β : MultiIndex 1,⟪h.val β,k.val β⟫_ℂ) = 0
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro β hβ
  exact L2.inner_im_eq_zero_of_real_ae _ _
    (RealWeakSpace.coordinate_ae_real h β)
    (RealWeakSpace.coordinate_ae_real k β)

/-- The real/imaginary decomposition preserves the exact full H¹ norm. -/
theorem realImaginary_h1_norm_sq (h k : RealWeakSpace 1) :
    ‖RealWeakSpace.toComplex h + Complex.I • RealWeakSpace.toComplex k‖ ^ 2 =
      ‖h‖ ^ 2 + ‖k‖ ^ 2 := by
  have hi : (⟪RealWeakSpace.toComplex h,
      Complex.I • RealWeakSpace.toComplex k⟫_ℂ).re = 0 := by
    calc
      _ = (Complex.I * ⟪RealWeakSpace.toComplex h,RealWeakSpace.toComplex k⟫_ℂ).re := by
        apply congrArg Complex.re
        with_unfolding_all exact (inner_smul_right (𝕜 := ℂ)
          (RealWeakSpace.toComplex h) (RealWeakSpace.toComplex k) Complex.I)
      _ = 0 := by
        simp only [Complex.mul_re,Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_sub]
        with_unfolding_all exact (neg_eq_zero.mpr (real_graph_inner_im h k))
  calc
    _ = ‖RealWeakSpace.toComplex h‖ ^ 2 +
        2 * (⟪RealWeakSpace.toComplex h,
          Complex.I • RealWeakSpace.toComplex k⟫_ℂ).re +
        ‖Complex.I • RealWeakSpace.toComplex k‖ ^ 2 := by
      with_unfolding_all exact (norm_add_sq (𝕜 := ℂ) (RealWeakSpace.toComplex h)
        (Complex.I • RealWeakSpace.toComplex k))
    _ = _ := by
      rw [hi,norm_smul,Complex.norm_I,one_mul]
      simp only [RealWeakSpace.norm_toComplex,mul_zero,add_zero]

private lemma local_real_inner_eq_re (x y : L²₃) :
    ⟪x,y⟫_ℝ = (⟪x,y⟫_ℂ).re := by
  have hr := norm_add_sq_real x y
  have hc := norm_add_sq (𝕜 := ℂ) x y
  change ‖x+y‖^2 = ‖x‖^2 + 2 * (⟪x,y⟫_ℂ).re + ‖y‖^2 at hc
  linarith

private lemma real_value_inner (b h : RealWeakSpace 1) :
    ⟪b.val (MultiIndex.zero 1),h.val (MultiIndex.zero 1)⟫_ℂ =
      (⟪b.val (MultiIndex.zero 1),h.val (MultiIndex.zero 1)⟫_ℝ : ℂ) := by
  apply Complex.ext
  · exact (local_real_inner_eq_re _ _).symm
  · exact L2.inner_im_eq_zero_of_real_ae _ _
      (RealWeakSpace.coordinate_ae_real b (MultiIndex.zero 1))
      (RealWeakSpace.coordinate_ae_real h (MultiIndex.zero 1))

private lemma real_decomposition_pairing (b h k : RealWeakSpace 1) :
    ⟪b.val (MultiIndex.zero 1),
      h.val (MultiIndex.zero 1) + Complex.I • k.val (MultiIndex.zero 1)⟫_ℂ =
      (⟪b.val (MultiIndex.zero 1),h.val (MultiIndex.zero 1)⟫_ℝ : ℂ) +
        Complex.I * (⟪b.val (MultiIndex.zero 1),k.val (MultiIndex.zero 1)⟫_ℝ : ℂ) := by
  have hi : ⟪b.val (MultiIndex.zero 1),Complex.I • k.val (MultiIndex.zero 1)⟫_ℂ =
      Complex.I * ⟪b.val (MultiIndex.zero 1),k.val (MultiIndex.zero 1)⟫_ℂ := by
    with_unfolding_all exact (inner_smul_right (𝕜 := ℂ)
      (b.val (MultiIndex.zero 1)) (k.val (MultiIndex.zero 1)) Complex.I)
  rw [inner_add_right,hi,real_value_inner,real_value_inner]

/-- Full normalized tangent chart, retaining real/imaginary constraints and
both directions of the H¹ estimate, with the prescribed constants. -/
theorem exists_normalized_tangent_chart (w : WeakSpace 1)
    (hm : ‖w.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (hw : ‖w-centeredMinimizer‖ ≤ (1/2 : ℝ))
    (ho : ∀ i : Option (Fin 3), ⟪w.val (MultiIndex.zero 1) -
      centeredMinimizer.val (MultiIndex.zero 1),
        (orbitGenerator i).val (MultiIndex.zero 1)⟫_ℝ = 0) :
    (1/2 ≤ tangentChartCoefficient w ∧
      ⟪centeredMinimizer.val (MultiIndex.zero 1),
        w.val (MultiIndex.zero 1)⟫_ℂ = (tangentChartCoefficient w : ℂ)) ∧
    ∃ h k : RealWeakSpace 1,
      tangentChartCoordinate w = RealWeakSpace.toComplex h +
        Complex.I • RealWeakSpace.toComplex k ∧
      ⟪centeredMinimizer.val (MultiIndex.zero 1),h.val (MultiIndex.zero 1)⟫_ℝ = 0 ∧
      ⟪centeredMinimizer.val (MultiIndex.zero 1),k.val (MultiIndex.zero 1)⟫_ℝ = 0 ∧
      (∀ j : Fin 3, ⟪(centeredRealDerivativeMode j).val (MultiIndex.zero 1),
        h.val (MultiIndex.zero 1)⟫_ℝ = 0) ∧
      w = normalizedTangent centeredMinimizer (tangentChartCoordinate w) 1 ∧
      ‖tangentChartCoordinate w‖ ≤ 2 * (1+‖centeredMinimizer‖) * ‖w-centeredMinimizer‖ ∧
      (‖tangentChartCoordinate w‖ ≤ 1 → ‖w-centeredMinimizer‖ ≤
        (1+‖centeredMinimizer‖/2) * ‖tangentChartCoordinate w‖) := by
  refine ⟨⟨tangentChartCoefficient_ge_half w hw,tangentChart_pairing_real w (ho none)⟩,?_⟩
  obtain ⟨h,k,hz,_,_⟩ := exists_tangentChart_real_imag (tangentChartCoordinate w)
  have hz0 := congrArg (coordinate 1 (MultiIndex.zero 1)) hz
  simp only [map_add,map_smul,coordinate_apply,
    RealWeakSpace.toComplex_coordinate] at hz0
  have hmass := tangentChartCoordinate_orthogonal w hw (ho none)
  have hp := real_decomposition_pairing centeredRealMinimizer h k
  change ⟪centeredMinimizer.val (MultiIndex.zero 1),
      h.val (MultiIndex.zero 1) + Complex.I • k.val (MultiIndex.zero 1)⟫_ℂ = _ at hp
  rw [← hz0,hmass] at hp
  have hh0 : ⟪centeredMinimizer.val (MultiIndex.zero 1),
      h.val (MultiIndex.zero 1)⟫_ℝ = 0 := by
    have hh : ⟪centeredRealMinimizer.val (MultiIndex.zero 1),
        h.val (MultiIndex.zero 1)⟫_ℝ = 0 := by
      simpa using (congrArg Complex.re hp).symm
    with_unfolding_all exact hh
  have hk0 : ⟪centeredMinimizer.val (MultiIndex.zero 1),
      k.val (MultiIndex.zero 1)⟫_ℝ = 0 := by
    have hh : ⟪centeredRealMinimizer.val (MultiIndex.zero 1),
        k.val (MultiIndex.zero 1)⟫_ℝ = 0 := by
      simpa using (congrArg Complex.im hp).symm
    with_unfolding_all exact hh
  have hd (j : Fin 3) : ⟪(centeredRealDerivativeMode j).val (MultiIndex.zero 1),
      h.val (MultiIndex.zero 1)⟫_ℝ = 0 := by
    have hsp := tangentChartCoordinate_spatial_orthogonal w j (ho (some j))
    have hsp' : ⟪(centeredRealDerivativeMode j).val (MultiIndex.zero 1),
        (tangentChartCoordinate w).val (MultiIndex.zero 1)⟫_ℝ = 0 := by
      rw [centeredRealDerivativeMode_value_eq_first]
      exact hsp
    have hpj := real_decomposition_pairing (centeredRealDerivativeMode j) h k
    rw [← hz0] at hpj
    have he := congrArg Complex.re hpj
    simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,
      Complex.I_im,Complex.ofReal_im,mul_zero,zero_mul,sub_zero,add_zero] at he
    rw [← local_real_inner_eq_re] at he
    exact he.symm.trans hsp'
  have hr := tangentChart_normalized_representation w hm hw (ho none)
  refine ⟨h,k,hz,hh0,hk0,hd,hr,tangentChartCoordinate_norm_le w hw,?_⟩
  intro hzsmall
  calc
    _ = ‖normalizedTangent centeredMinimizer (tangentChartCoordinate w) 1 -
      centeredMinimizer‖ := congrArg (fun u => ‖u-centeredMinimizer‖) hr
    _ ≤ _ := normalizedTangent_return_norm_le _ hzsmall

/-- A fixed derived choice of the proved tangent coercivity constant. -/
def stabilityTangentGap : ℝ := Classical.choose constrained_tangent_gap

def localStabilityTangentRadius : ℝ := min 1 (stabilityTangentGap / (2 * quarticRemainderConstant))

def localStabilityRadius : ℝ :=
  min modulationInputRadius (min (1 / (4 * modulationChartConstant))
    (localStabilityTangentRadius /
      (4 * (1 + ‖centeredMinimizer‖) * modulationChartConstant)))

def localStabilityConstant : ℝ :=
  stabilityTangentGap / (2 * (1 + ‖centeredMinimizer‖ / 2)^2)

lemma localStability_constants_pos :
    0 < stabilityTangentGap ∧ 0 < localStabilityTangentRadius ∧
      0 < localStabilityRadius ∧ 0 < localStabilityConstant := by
  have hk : 0 < stabilityTangentGap := (Classical.choose_spec constrained_tangent_gap).1
  have hC : 0 < modulationChartConstant := by
    unfold modulationChartConstant
    have hn := div_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
      modulationInputBound_nonneg) orbitLipschitzBound_nonneg) orbitGramLowerBound_pos.le
    linarith
  have ht : 0 < localStabilityTangentRadius :=
    lt_min (by norm_num) (div_pos hk (mul_pos (by norm_num) quarticRemainderConstant_pos))
  refine ⟨hk,ht,?_,?_⟩
  · unfold localStabilityRadius
    apply lt_min modulationInputRadius_pos
    apply lt_min
    · positivity
    · exact div_pos ht (by positivity)
  · unfold localStabilityConstant
    exact div_pos hk (by positivity)

/-- The energy gain in the normalized, modulated chart. -/
theorem localStability_chart_energy_lower (w : WeakSpace 1)
    (hm : ‖w.val (MultiIndex.zero 1)‖^2 = 1)
    (hw : ‖w-centeredMinimizer‖ ≤ (1/2 : ℝ))
    (ho : ∀ i : Option (Fin 3), ⟪w.val (MultiIndex.zero 1) -
      centeredMinimizer.val (MultiIndex.zero 1),
        (orbitGenerator i).val (MultiIndex.zero 1)⟫_ℝ = 0)
    (ht : ‖tangentChartCoordinate w‖ ≤ localStabilityTangentRadius) :
    (stabilityTangentGap / 2) * ‖tangentChartCoordinate w‖^2 ≤
      electronEnergy w - massEnergy 1 := by
  obtain ⟨h,k,hz,hho,hko,hd,hr,_,_⟩ := (exists_normalized_tangent_chart w hm hw ho).2
  have hgap := (Classical.choose_spec constrained_tangent_gap).2 h k hho hko hd
  have hn : ‖tangentChartCoordinate w‖^2 = ‖h‖^2 + ‖k‖^2 := by
    calc
      _ = ‖RealWeakSpace.toComplex h + Complex.I • RealWeakSpace.toComplex k‖^2 :=
        congrArg (fun z : WeakSpace 1 => ‖z‖^2) hz
      _ = _ := realImaginary_h1_norm_sq h k
  have hq : stabilityTangentGap * ‖tangentChartCoordinate w‖^2 ≤
      quadraticForm (tangentChartCoordinate w) := by
    calc
      _ = stabilityTangentGap * (‖h‖^2 + ‖k‖^2) := congrArg (stabilityTangentGap * ·) hn
      _ ≤ _ := hgap
      _ = _ := congrArg quadraticForm hz.symm
  have ht1 : ‖tangentChartCoordinate w‖ ≤ 1 := ht.trans (min_le_left _ _)
  have hto : ⟪centeredMinimizer.val (MultiIndex.zero 1),
      (tangentChartCoordinate w).val (MultiIndex.zero 1)⟫_ℂ = 0 :=
    tangentChartCoordinate_orthogonal w hw (ho none)
  have hrem := (abs_le.mp (quartic_cubic_remainder_complex_tangent _ hto ht1)).1
  rw [← hr] at hrem
  have htr : ‖tangentChartCoordinate w‖ ≤ stabilityTangentGap / (2 * quarticRemainderConstant) :=
    ht.trans (min_le_right _ _)
  have ha : quarticRemainderConstant * ‖tangentChartCoordinate w‖ ≤ stabilityTangentGap / 2 := by
    have hh := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) quarticRemainderConstant_pos)).mp htr
    nlinarith only [hh]
  have hs := mul_le_mul_of_nonneg_right ha (sq_nonneg ‖tangentChartCoordinate w‖)
  nlinarith only [hq,hrem,hs]

private lemma orbit_real_inner (p : ℝ × ℝ³) (u v : L²₃) :
    ⟪orbitActionL2 p u,orbitActionL2 p v⟫_ℝ = ⟪u,v⟫_ℝ := by
  rw [local_real_inner_eq_re,local_real_inner_eq_re]
  with_unfolding_all exact (congrArg Complex.re ((orbitL2Unitary p).inner_map_map u v))

/-- The modulation zero gives residual orthogonality after pullback. -/
theorem localStability_modulated_orthogonal (u : WeakSpace 1)
    (x : EuclideanSpace ℝ (Fin 4))
    (hF : modulationEuclideanMap (u.val (MultiIndex.zero 1)) x = 0) :
    ∀ i : Option (Fin 3),
      ⟪(orbitAction (-modulationParameterCLM x) u).val (MultiIndex.zero 1) -
        centeredMinimizer.val (MultiIndex.zero 1),
        (orbitGenerator i).val (MultiIndex.zero 1)⟫_ℝ = 0 := by
  intro i
  let p := modulationParameterCLM x
  let U := orbitL2Unitary (-p)
  have hh := (modulation_zero_iff_orthogonality _ x).mp hF i
  have he : U (u.val (MultiIndex.zero 1) - orbitActionL2 p
      (centeredMinimizer.val (MultiIndex.zero 1))) =
      (orbitAction (-p) u).val (MultiIndex.zero 1) -
        centeredMinimizer.val (MultiIndex.zero 1) := by
    rw [map_sub]
    exact congrArg₂ (· - ·) rfl (orbitActionL2_neg_left p _)
  have ht := orbit_real_inner (-p)
    (u.val (MultiIndex.zero 1) - orbitActionL2 p
      (centeredMinimizer.val (MultiIndex.zero 1)))
    (orbitActionL2 p ((orbitGenerator i).val (MultiIndex.zero 1)))
  change ⟪U _,U _⟫_ℝ = _ at ht
  rw [he] at ht
  change ⟪(orbitAction (-p) u).val (MultiIndex.zero 1) -
      centeredMinimizer.val (MultiIndex.zero 1),
      orbitActionL2 (-p) (orbitActionL2 p ((orbitGenerator i).val (MultiIndex.zero 1)))⟫_ℝ = _ at ht
  rw [orbitActionL2_neg_left] at ht
  exact ht.trans hh

/-- Uniform local orbital stability, with exactly the stability argument radius and
constant, on the normalized Pekar functional. -/
theorem local_orbital_stability (u : WeakSpace 1)
    (hm : ‖u.val (MultiIndex.zero 1)‖^2 = 1)
    (hd : h1OrbitDistance centeredMinimizer u < localStabilityRadius / 2) :
    localStabilityConstant * (h1OrbitDistance centeredMinimizer u)^2 ≤
      electronEnergy u - massEnergy 1 := by
  obtain ⟨hk,htpos,hδpos,hcloc⟩ := localStability_constants_pos
  have hC : 0 < modulationChartConstant := by
    unfold modulationChartConstant
    have hn := div_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
      modulationInputBound_nonneg) orbitLipschitzBound_nonneg) orbitGramLowerBound_pos.le
    linarith
  have hdδ : h1OrbitDistance centeredMinimizer u < localStabilityRadius :=
    hd.trans (half_lt_self hδpos)
  obtain ⟨r,⟨p0,rfl⟩,hp0⟩ := exists_lt_of_csInf_lt
    (Set.range_nonempty (fun p : ℝ × ℝ³ =>
      ‖u - Complex.exp ((p.1 : ℂ) * Complex.I) • translate 1 p.2 centeredMinimizer‖)) hdδ
  let u0 := orbitAction (-p0) u
  have hu0 : ‖u0-centeredMinimizer‖ < localStabilityRadius := by
    have he := orbitAction_norm (-p0) (u-orbitAction p0 centeredMinimizer)
    rw [orbitAction_sub,orbitAction_neg_left] at he
    exact he.trans_lt hp0
  have hcoord : ‖u0.val (MultiIndex.zero 1) -
      centeredMinimizer.val (MultiIndex.zero 1)‖ ≤ ‖u0-centeredMinimizer‖ := by
    change ‖(u0-centeredMinimizer).val (MultiIndex.zero 1)‖ ≤ ‖u0-centeredMinimizer‖
    have hn := firstOrder_norm_sq (u0-centeredMinimizer)
    nlinarith [norm_nonneg (u0-centeredMinimizer),
      norm_nonneg ((u0-centeredMinimizer).val (MultiIndex.zero 1)),
      sq_nonneg (gradientNorm (u0-centeredMinimizer))]
  have hinput : ‖u0.val (MultiIndex.zero 1) -
      centeredMinimizer.val (MultiIndex.zero 1)‖ ≤ modulationInputRadius :=
    hcoord.trans (hu0.le.trans (min_le_left _ _))
  let v : ↥modulationInputBall := ⟨u0.val (MultiIndex.zero 1),by
    simpa only [modulationInputBall,Metric.mem_closedBall,dist_eq_norm] using hinput⟩
  let x := modulationSelectedParameter v
  let p := modulationParameterCLM x
  let w := orbitAction (-p) u0
  have hx : ‖x‖ ≤ modulationRadius := modulationSelectedParameter_norm v
  have hF : modulationEuclideanMap (u0.val (MultiIndex.zero 1)) x = 0 :=
    modulationSelectedParameter_zero v
  have hwbound : ‖w-centeredMinimizer‖ ≤
      modulationChartConstant * localStabilityRadius :=
    (modulation_chart_error_bound u0 hinput x hx hF).trans
      (mul_le_mul_of_nonneg_left hu0.le hC.le)
  have hδ2 : localStabilityRadius ≤ 1 / (4 * modulationChartConstant) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hδ3 : localStabilityRadius ≤ localStabilityTangentRadius /
      (4 * (1+‖centeredMinimizer‖) * modulationChartConstant) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hδ2' := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 4) hC)).mp hδ2
  have hw : ‖w-centeredMinimizer‖ ≤ (1/2 : ℝ) := by nlinarith only [hwbound,hδ2']
  have hz := tangentChartCoordinate_norm_le w hw
  have hz' : ‖tangentChartCoordinate w‖ ≤
      2 * (1+‖centeredMinimizer‖) *
        (modulationChartConstant * localStabilityRadius) :=
    hz.trans (mul_le_mul_of_nonneg_left hwbound (by positivity))
  have hδ3' := (le_div_iff₀ (by positivity :
    0 < 4 * (1+‖centeredMinimizer‖) * modulationChartConstant)).mp hδ3
  have hzt : ‖tangentChartCoordinate w‖ ≤ localStabilityTangentRadius := by
    nlinarith only [hz',hδ3',htpos]
  have hzt1 : ‖tangentChartCoordinate w‖ ≤ 1 := hzt.trans (min_le_left _ _)
  have hwm : ‖w.val (MultiIndex.zero 1)‖^2 = 1 := by
    change ‖orbitActionL2 (-p) (orbitActionL2 (-p0)
      (u.val (MultiIndex.zero 1)))‖^2 = 1
    rw [orbitActionL2_norm,orbitActionL2_norm]
    exact hm
  have hwo := localStability_modulated_orthogonal u0 x hF
  have henergy := localStability_chart_energy_lower w hwm hw hwo hzt
  have hwe : electronEnergy w = electronEnergy u := by
    dsimp only [w,u0]
    rw [orbitAction_energy,orbitAction_energy]
  have hwrepr := tangentChart_normalized_representation w hwm hw (hwo none)
  have hreturn : ‖w-centeredMinimizer‖ ≤
      (1+‖centeredMinimizer‖/2) * ‖tangentChartCoordinate w‖ := by
    calc
      _ = ‖normalizedTangent centeredMinimizer (tangentChartCoordinate w) 1 -
        centeredMinimizer‖ := congrArg (fun a => ‖a-centeredMinimizer‖) hwrepr
      _ ≤ _ := normalizedTangent_return_norm_le _ hzt1
  have hwgroup : w = orbitAction ((-p)+(-p0)) u := by
    dsimp only [w,u0]
    exact orbitAction_add (-p) (-p0) u
  have hdw : h1OrbitDistance centeredMinimizer u ≤ ‖w-centeredMinimizer‖ := by
    have hh := h1OrbitDistance_le_aligned_norm centeredMinimizer u
      (((-p)+(-p0)).1) (((-p)+(-p0)).2)
    change h1OrbitDistance centeredMinimizer u ≤
      ‖orbitAction ((-p)+(-p0)) u-centeredMinimizer‖ at hh
    rw [← hwgroup] at hh
    exact hh
  have hds := mul_self_le_mul_self (h1OrbitDistance_nonneg centeredMinimizer u)
    (hdw.trans hreturn)
  have hds' : (h1OrbitDistance centeredMinimizer u)^2 ≤
      (1+‖centeredMinimizer‖/2)^2 * ‖tangentChartCoordinate w‖^2 := by nlinarith only [hds]
  have hden : 0 < 2 * (1+‖centeredMinimizer‖/2)^2 := by positivity
  unfold localStabilityConstant
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ hden).mpr
  calc
    _ ≤ stabilityTangentGap * ((1+‖centeredMinimizer‖/2)^2 *
      ‖tangentChartCoordinate w‖^2) := mul_le_mul_of_nonneg_left hds' hk.le
    _ = ((stabilityTangentGap/2) * ‖tangentChartCoordinate w‖^2) *
      (2 * (1+‖centeredMinimizer‖/2)^2) := by ring
    _ ≤ (electronEnergy w-massEnergy 1) *
      (2 * (1+‖centeredMinimizer‖/2)^2) := mul_le_mul_of_nonneg_right henergy hden.le
    _ = _ := by rw [hwe]

end StrongCoupling.Pekar

end
