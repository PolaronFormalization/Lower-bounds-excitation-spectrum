module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.LocallyConvex.Bounded
public import StrongCoupling.Classical.Electron.Gap

/-!
# The Hilbert space of the reduced electron form
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2 StrongCoupling.Analysis.Sobolev StrongCoupling.Analysis.Riesz

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open MeasureTheory Filter
open scoped InnerProductSpace Topology
namespace StrongCoupling.Pekar

theorem exists_electron_potential_bound (u : WeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy u = massEnergy 1) :
    ∃ B : ℝ, ∀ᵐ x ∂(volume : Measure ℝ³), ‖eulerPotential u x‖ ≤ B := by
  obtain ⟨C, _, hC⟩ := exists_complex_minimizer_potential_derivative_bounds
    u hmass henergy 2 (by norm_num)
  exact ⟨C (MultiIndex.zero 2), Eventually.of_forall (hC (MultiIndex.zero 2))⟩

/-- Multiplication by the potential as a bounded operator on complex L². -/
def potentialCLM (u : WeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy u = massEnergy 1) :
    L²₃ →L[ℂ] L²₃ :=
  boundedMultiplier (E := ℂ) (μ := (volume : Measure ℝ³))
    (eulerPotential u) (eulerPotential_continuous u).measurable
    (Classical.choose_spec (exists_electron_potential_bound u hmass henergy))

lemma potentialCLM_apply (u : WeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy u = massEnergy 1) (f : L²₃) :
    potentialCLM u hmass henergy f = potentialMul u f := by
  apply Lp.ext
  exact (boundedMultiplier_ae (eulerPotential u)
    (eulerPotential_continuous u).measurable
    (Classical.choose_spec (exists_electron_potential_bound u hmass henergy)) f).symm.trans
      (by simpa only [smul_eq_mul] using (potentialMul_ae u f).symm)

lemma potentialCLM_hermitian (u : WeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy u = massEnergy 1) (f g : L²₃) :
    ⟪potentialCLM u hmass henergy f, g⟫_ℂ =
      ⟪f, potentialCLM u hmass henergy g⟫_ℂ := by
  rw [potentialCLM_apply, potentialCLM_apply,
    L2.inner_def (𝕜 := ℂ), L2.inner_def (𝕜 := ℂ)]
  apply integral_congr_ae
  filter_upwards [potentialMul_ae u f, potentialMul_ae u g] with x hf hg
  rw [hf, hg, RCLike.inner_apply', RCLike.inner_apply', eulerPotential_eq_ofReal]
  let c : ℝ := (1 / (2 * Real.pi)) * ∫ y, ‖x - y‖⁻¹ * electronDensity u y
  change (starRingEnd ℂ) ((c : ℂ) * f x) * g x = _
  rw [map_mul]
  have hc : (starRingEnd ℂ) (c : ℂ) = (c : ℂ) := Complex.conj_ofReal c
  rw [hc]
  ring

/-- The closed subspace of the H¹ graph whose L² coordinate
is orthogonal to the ground state. -/
def electronOrthogonal (u : WeakSpace 1) : Submodule ℂ (WeakSpace 1) :=
  ((innerSL ℂ (u.val (MultiIndex.zero 1))).comp
    (coordinate 1 (MultiIndex.zero 1))).ker

lemma mem_electronOrthogonal (u h : WeakSpace 1) :
    h ∈ electronOrthogonal u ↔
      ⟪h.val (MultiIndex.zero 1), u.val (MultiIndex.zero 1)⟫_ℂ = 0 := by
  change ⟪u.val (MultiIndex.zero 1), h.val (MultiIndex.zero 1)⟫_ℂ = 0 ↔ _
  exact inner_eq_zero_symm

lemma isClosed_electronOrthogonal (u : WeakSpace 1) :
    IsClosed (electronOrthogonal u : Set (WeakSpace 1)) :=
  ContinuousLinearMap.isClosed_ker _

/-- The sesquilinear electron form, conjugate-linear in the first argument. -/
def electronSesq (u : WeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy u = massEnergy 1)
    (h k : WeakSpace 1) : ℂ :=
  ⟪gradientMap h, gradientMap k⟫_ℂ -
    (3 * massEnergy 1 : ℝ) * ⟪h.val (MultiIndex.zero 1), k.val (MultiIndex.zero 1)⟫_ℂ -
    ⟪potentialCLM u hmass henergy (h.val (MultiIndex.zero 1)),
      k.val (MultiIndex.zero 1)⟫_ℂ

lemma electronSesq_add_left (u : WeakSpace 1) hmass henergy
    (h k z : WeakSpace 1) :
    electronSesq u hmass henergy (h + k) z =
      electronSesq u hmass henergy h z + electronSesq u hmass henergy k z := by
  simp only [electronSesq, map_add, inner_add_left]
  change _ - _ * ⟪h.val (MultiIndex.zero 1) + k.val (MultiIndex.zero 1), _⟫_ℂ -
    ⟪potentialCLM u hmass henergy (h.val (MultiIndex.zero 1) + k.val (MultiIndex.zero 1)), _⟫_ℂ = _
  rw [inner_add_left, map_add, inner_add_left]
  ring

lemma electronSesq_smul_left (u : WeakSpace 1) hmass henergy
    (h k : WeakSpace 1) (c : ℂ) :
    electronSesq u hmass henergy (c • h) k = star c * electronSesq u hmass henergy h k := by
  simp only [electronSesq, map_smul, inner_smul_left]
  change _ - _ * ⟪c • h.val (MultiIndex.zero 1), _⟫_ℂ -
    ⟪potentialCLM u hmass henergy (c • h.val (MultiIndex.zero 1)), _⟫_ℂ = _
  rw [inner_smul_left, map_smul, inner_smul_left]
  simp only [starRingEnd_apply]
  ring

lemma electronSesq_conj_symm (u : WeakSpace 1) hmass henergy
    (h k : WeakSpace 1) :
    star (electronSesq u hmass henergy k h) = electronSesq u hmass henergy h k := by
  simp only [electronSesq, star_sub, star_mul, inner_conj_symm,
    Complex.star_def, Complex.conj_ofReal]
  rw [← potentialCLM_hermitian]
  ring

private lemma sesq_real_complex_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [InnerProductSpace ℂ E] (x y : E) :
    ⟪x, y⟫_ℝ = (⟪x, y⟫_ℂ).re := by
  have hr := norm_add_sq_real x y
  have hc := norm_add_sq (𝕜 := ℂ) x y
  change ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + 2 * (⟪x, y⟫_ℂ).re + ‖y‖ ^ 2 at hc
  linarith

lemma electronSesq_re_self (u : WeakSpace 1) hmass henergy
    (h : WeakSpace 1) :
    (electronSesq u hmass henergy h h).re = electronForm u h := by
  rw [electronForm_eq_potential, sesq_real_complex_inner]
  have hg := norm_sq_eq_re_inner (𝕜 := ℂ) (gradientMap h)
  have hz := norm_sq_eq_re_inner (𝕜 := ℂ) (h.val (MultiIndex.zero 1))
  change ‖gradientMap h‖ ^ 2 = (⟪gradientMap h, gradientMap h⟫_ℂ).re at hg
  change ‖h.val (MultiIndex.zero 1)‖ ^ 2 =
    (⟪h.val (MultiIndex.zero 1), h.val (MultiIndex.zero 1)⟫_ℂ).re at hz
  simp only [electronSesq, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, potentialCLM_apply]
  rw [← hg, ← hz, gradientMap_norm]

end StrongCoupling.Pekar

end

section

open MeasureTheory
open scoped Topology InnerProductSpace ContDiff
namespace StrongCoupling.Pekar

lemma electronSesq_self (u : WeakSpace 1) hmass henergy
    (h : WeakSpace 1) :
    electronSesq u hmass henergy h h = (electronForm u h : ℂ) := by
  have hi := congrArg Complex.im (electronSesq_conj_symm u hmass henergy h h)
  change -(electronSesq u hmass henergy h h).im =
    (electronSesq u hmass henergy h h).im at hi
  apply Complex.ext
  · simpa only [Complex.ofReal_re] using electronSesq_re_self u hmass henergy h
  · simp only [Complex.ofReal_im]
    linarith

lemma continuous_electronSesq_diagonal (u : WeakSpace 1) hmass henergy :
    Continuous (fun h : WeakSpace 1 => electronSesq u hmass henergy h h) := by
  have he : (fun h : WeakSpace 1 => electronSesq u hmass henergy h h) =
      (fun h => (electronForm u h : ℂ)) := funext (electronSesq_self u hmass henergy)
  rw [he]
  exact Complex.ofRealCLM.continuous.comp (continuous_electronForm u hmass henergy)

/-- On the orthogonal complement the electron form defines an inner product. -/
@[instance_reducible]
def electronEnergyCore (u : WeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy u = massEnergy 1)
    (r : ℝ³ → ℝ) (hr : ContDiff ℝ ∞ r) (hpos : ∀ x, 0 < r x)
    (hu : u.val (MultiIndex.zero 1) =ᵐ[volume] (fun x => (r x : ℂ))) :
    InnerProductSpace.Core ℂ (electronOrthogonal u) where
  inner x y := electronSesq u hmass henergy x.val y.val
  conj_inner_symm x y := electronSesq_conj_symm u hmass henergy x.val y.val
  add_left x y z := electronSesq_add_left u hmass henergy x.val y.val z.val
  smul_left x y c := electronSesq_smul_left u hmass henergy x.val y.val c
  re_inner_nonneg x := by
    change 0 ≤ (electronSesq u hmass henergy x.val x.val).re
    rw [electronSesq_re_self]
    exact electronForm_nonneg u hmass henergy x.val
  definite x hxx := by
    obtain ⟨c, C, hc, hC, hb⟩ := exists_electronForm_h1_equivalence
      u hmass henergy r hr hpos hu
    have ha : electronForm u x.val = 0 := by
      rw [← electronSesq_re_self u hmass henergy x.val, hxx]
      rfl
    have hlow := (hb x.val ((mem_electronOrthogonal u x.val).mp x.property)).1
    rw [ha] at hlow
    have hn : ‖x.val‖ ^ 2 ≤ 0 := (mul_le_mul_iff_right₀ hc).mp (by
      simpa only [mul_zero] using hlow)
    apply Subtype.ext
    apply norm_eq_zero.mp
    nlinarith [norm_nonneg x.val]

end StrongCoupling.Pekar

end

section

open MeasureTheory Set Bornology
open scoped ContDiff Topology InnerProductSpace
namespace StrongCoupling.Pekar

variable (u : WeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy u = massEnergy 1)
    (r : ℝ³ → ℝ) (hr : ContDiff ℝ ∞ r) (hpos : ∀ x, 0 < r x)
    (hu : u.val (MultiIndex.zero 1) =ᵐ[volume] (fun x => (r x : ℂ)))

lemma energy_diagonal_continuous :
    ContinuousAt (fun x : electronOrthogonal u =>
      electronSesq u hmass henergy x.val x.val) 0 :=
  ((continuous_electronSesq_diagonal u hmass henergy).comp continuous_subtype_val).continuousAt

include r hr hpos hu in
lemma energy_unitBall_bounded :
    IsVonNBounded ℂ {x : electronOrthogonal u |
      (electronSesq u hmass henergy x.val x.val).re < 1} := by
  obtain ⟨c, C, hc, hC, hb⟩ := exists_electronForm_h1_equivalence u hmass henergy r hr hpos hu
  let : NormedSpace ℂ (electronOrthogonal u) :=
    Submodule.normedSpace (𝕜 := ℂ) (R := ℂ) (electronOrthogonal u)
  apply NormedSpace.isVonNBounded_of_isBounded (E := electronOrthogonal u) ℂ
  apply isBounded_iff_forall_norm_le.mpr
  refine ⟨Real.sqrt (1 / c), ?_⟩
  intro x hx
  change (electronSesq u hmass henergy x.val x.val).re < 1 at hx
  rw [electronSesq_re_self] at hx
  have hl := (hb x.val ((mem_electronOrthogonal u x.val).mp x.property)).1
  have hs : ‖x.val‖ ^ 2 ≤ 1 / c := (le_div_iff₀ hc).mpr (by nlinarith)
  exact Real.le_sqrt_of_sq_le hs

/-- The energy norm, supplied explicitly with the topology. -/
@[instance_reducible]
def electronEnergyNormedGroup : NormedAddCommGroup (electronOrthogonal u) :=
  (electronEnergyCore u hmass henergy r hr hpos hu).toNormedAddCommGroupOfTopology
    (energy_diagonal_continuous u hmass henergy)
    (energy_unitBall_bounded u hmass henergy r hr hpos hu)

/-- The inner product is indexed by the explicit energy norm structure. -/
@[instance_reducible]
def electronEnergyInner :
    @InnerProductSpace ℂ (electronOrthogonal u) _
      (electronEnergyNormedGroup u hmass henergy r hr hpos hu).toSeminormedAddCommGroup :=
  InnerProductSpace.ofCoreOfTopology (electronEnergyCore u hmass henergy r hr hpos hu)
    (energy_diagonal_continuous u hmass henergy)
    (energy_unitBall_bounded u hmass henergy r hr hpos hu)

lemma electronEnergy_inner (x y : electronOrthogonal u) :
    @inner ℂ (electronOrthogonal u)
      (electronEnergyInner u hmass henergy r hr hpos hu).toInner x y =
        electronSesq u hmass henergy x.val y.val := rfl

lemma electronEnergy_norm_sq (x : electronOrthogonal u) :
    @norm (electronOrthogonal u)
      (electronEnergyNormedGroup u hmass henergy r hr hpos hu).toNorm x ^ 2 =
        electronForm u x.val := by
  exact ((electronEnergyInner u hmass henergy r hr hpos hu).norm_sq_eq_re_inner x).trans
    (electronSesq_re_self u hmass henergy x.val)

/-- Completeness follows from the closed H¹ subspace and equality
of additive-group uniformities, with every structure pinned explicitly. -/
theorem electronEnergy_complete :
    @CompleteSpace (electronOrthogonal u)
      (electronEnergyNormedGroup u hmass henergy r hr hpos hu).toMetricSpace.toUniformSpace := by
  let oldU : UniformSpace (electronOrthogonal u) := inferInstance
  have hold : @CompleteSpace (electronOrthogonal u) oldU :=
    (isClosed_electronOrthogonal u).completeSpace_coe
  let oldI : @IsUniformAddGroup (electronOrthogonal u) oldU inferInstance := inferInstance
  let N := electronEnergyNormedGroup u hmass henergy r hr hpos hu
  have hnewI : @IsUniformAddGroup (electronOrthogonal u) N.toMetricSpace.toUniformSpace inferInstance :=
    @SeminormedAddCommGroup.to_isUniformAddGroup (electronOrthogonal u) N.toSeminormedAddCommGroup
  have heq : oldU = N.toMetricSpace.toUniformSpace :=
    IsUniformAddGroup.ext oldI hnewI rfl
  exact (congrArg (fun U : UniformSpace (electronOrthogonal u) =>
    @CompleteSpace (electronOrthogonal u) U) heq).mp hold

end StrongCoupling.Pekar

end
