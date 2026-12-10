module

public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.Order.OrderIsoNat
public import StrongCoupling.Classical.Hessian.Operator.BasisDensity
public import StrongCoupling.Classical.Hessian.Operator.Compactness

/-!
# Real and complex orthonormal bases from rational boxes
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2 StrongCoupling.Analysis.Sobolev StrongCoupling.Analysis.Riesz StrongCoupling.Analysis.Spectral StrongCoupling.Analysis.Compactness

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open MeasureTheory Set Submodule InnerProductSpace
open scoped InnerProductSpace
namespace StrongCoupling.Pekar

local instance instRationalBoxGramSchmidt1 : Nonempty RationalFieldBoxIndex :=
  ⟨⟨(fun _ => 0, fun _ => 1), by intro j; norm_num⟩⟩

/-- An enumeration of all rational boxes. -/
def rationalFieldBoxEnumeration : ℕ → RationalFieldBoxIndex :=
  (exists_surjective_nat RationalFieldBoxIndex).choose

lemma rationalFieldBoxEnumeration_surjective : Function.Surjective rationalFieldBoxEnumeration :=
  (exists_surjective_nat RationalFieldBoxIndex).choose_spec

def rationalFieldBoxSequence (n : ℕ) :
    Lp ℝ 2 (volume : Measure ℝ³) :=
  rationalFieldBoxIndicator (rationalFieldBoxEnumeration n)

lemma range_rationalFieldBoxSequence :
    Set.range rationalFieldBoxSequence = Set.range rationalFieldBoxIndicator := by
  ext f
  constructor
  · rintro ⟨n, rfl⟩
    exact ⟨rationalFieldBoxEnumeration n, rfl⟩
  · rintro ⟨q, rfl⟩
    obtain ⟨n, rfl⟩ := rationalFieldBoxEnumeration_surjective q
    exact ⟨n, rfl⟩

/-- The normalized residual at the enumeration index. -/
def rationalBoxGramSchmidtVector (n : ℕ) :
    Lp ℝ 2 (volume : Measure ℝ³) :=
  gramSchmidtNormed ℝ rationalFieldBoxSequence n

abbrev RationalBoxGramSchmidtIndex := {n : ℕ // rationalBoxGramSchmidtVector n ≠ 0}

def rationalBoxGramSchmidtFamily (i : RationalBoxGramSchmidtIndex) :
    Lp ℝ 2 (volume : Measure ℝ³) := rationalBoxGramSchmidtVector i

lemma orthonormal_rationalBoxGramSchmidtFamily :
    Orthonormal ℝ rationalBoxGramSchmidtFamily :=
  gramSchmidtNormed_orthonormal' (𝕜 := ℝ) rationalFieldBoxSequence

lemma span_rationalBoxGramSchmidtFamily :
    Submodule.span ℝ (Set.range rationalBoxGramSchmidtFamily) =
      Submodule.span ℝ (Set.range rationalFieldBoxIndicator) := by
  have hremove : Submodule.span ℝ (Set.range rationalBoxGramSchmidtFamily) =
      Submodule.span ℝ (Set.range rationalBoxGramSchmidtVector) := by
    apply le_antisymm
    · apply Submodule.span_mono
      rintro f ⟨i, rfl⟩
      exact ⟨i.val, rfl⟩
    · apply Submodule.span_le.mpr
      rintro f ⟨n, rfl⟩
      by_cases hz : rationalBoxGramSchmidtVector n = 0
      · rw [hz]
        exact Submodule.zero_mem _
      · exact Submodule.subset_span ⟨⟨n, hz⟩, rfl⟩
  rw [hremove]
  change Submodule.span ℝ (Set.range (gramSchmidtNormed ℝ rationalFieldBoxSequence)) = _
  rw [span_gramSchmidtNormed_range, span_gramSchmidt, range_rationalFieldBoxSequence]

lemma rationalBoxGramSchmidtFamily_denseSpan :
    (Submodule.span ℝ (Set.range rationalBoxGramSchmidtFamily)).topologicalClosure = ⊤ := by
  rw [span_rationalBoxGramSchmidtFamily, rationalFieldBoxIndicator_denseSpan]

/-- The Hilbert basis consists precisely of the nonzero normalized
residuals of the rational-box sequence. -/
def rationalBoxHilbertBasis : HilbertBasis RationalBoxGramSchmidtIndex ℝ
    (Lp ℝ 2 (volume : Measure ℝ³)) :=
  HilbertBasis.mk orthonormal_rationalBoxGramSchmidtFamily
    (by rw [rationalBoxGramSchmidtFamily_denseSpan])

@[simp] lemma rationalBoxHilbertBasis_apply (i : RationalBoxGramSchmidtIndex) :
    rationalBoxHilbertBasis i = rationalBoxGramSchmidtVector i := by
  exact congrFun (HilbertBasis.coe_mk orthonormal_rationalBoxGramSchmidtFamily
    (by rw [rationalBoxGramSchmidtFamily_denseSpan])) i

end StrongCoupling.Pekar

end

section

open MeasureTheory Set
open scoped InnerProductSpace Topology ENNReal
namespace StrongCoupling.Pekar

def rationalUnitBoxIndex (n : ℕ) : RationalFieldBoxIndex :=
  ⟨(fun j => if j = 0 then 2 * (n : ℚ) else 0,
    fun j => (if j = 0 then 2 * (n : ℚ) else 0) + 1), by intro j; linarith⟩

def rationalUnitBoxCorner (n : ℕ) : ℝ³ :=
  WithLp.toLp 2 (fun j : Fin 3 => if j = 0 then 2 * (n : ℝ) else 0)

private lemma rationalUnitBox_eq (n : ℕ) :
    rationalFieldBox (rationalUnitBoxIndex n) =
      halfOpenCoordinateCube (rationalUnitBoxCorner n) 1 := by
  ext x
  simp only [rationalFieldBox, rationalUnitBoxIndex, halfOpenCoordinateCube, rationalUnitBoxCorner,
    Set.mem_ofPred_eq]
  apply forall_congr'
  intro j
  by_cases hj : j = 0 <;> simp [hj]

private lemma volume_rationalUnitBox (n : ℕ) :
    (volume : Measure ℝ³) (rationalFieldBox (rationalUnitBoxIndex n)) = 1 := by
  rw [rationalUnitBox_eq,
    measure_congr (halfOpenCoordinateCube_ae_eq_closed (rationalUnitBoxCorner n) 1),
    volume_translatedCoordinateCube _ _ (by norm_num)]
  norm_num

private lemma rationalUnitBox_disjoint {n m : ℕ} (hnm : n ≠ m) :
    rationalFieldBox (rationalUnitBoxIndex n) ∩ rationalFieldBox (rationalUnitBoxIndex m) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  have hn : (2 : ℝ) * n ≤ x 0 ∧ x 0 < 2 * n + 1 := by
    simpa [rationalUnitBoxIndex] using hx.1 (0 : Fin 3)
  have hm : (2 : ℝ) * m ≤ x 0 ∧ x 0 < 2 * m + 1 := by
    simpa [rationalUnitBoxIndex] using hx.2 (0 : Fin 3)
  rcases lt_or_gt_of_ne hnm with hlt | hlt
  · have hgap : (n : ℝ) + 1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt hlt
    linarith
  · have hgap : (m : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt hlt
    linarith

/-- Disjoint unit boxes give an orthonormal sequence of real indicators. -/
private lemma orthonormal_rationalUnitBoxIndicators :
    Orthonormal ℝ (fun n : ℕ => rationalFieldBoxIndicator (rationalUnitBoxIndex n)) := by
  classical
  rw [orthonormal_iff_ite]
  intro n m
  rw [rationalFieldBoxIndicator_inner]
  by_cases hnm : n = m
  · subst m
    rw [ite_eq_left rfl, Set.inter_self]
    change ((volume : Measure ℝ³)
      (rationalFieldBox (rationalUnitBoxIndex n))).toReal = 1
    rw [volume_rationalUnitBox]
    norm_num
  · rw [ite_eq_right hnm, rationalUnitBox_disjoint hnm]
    simp

private lemma realField_not_finiteDimensional :
    ¬ FiniteDimensional ℝ (Lp ℝ 2 (volume : Measure ℝ³)) := by
  intro h
  let := h
  exact Module.Finite.not_linearIndependent_of_infinite (R := ℝ) _
    orthonormal_rationalUnitBoxIndicators.linearIndependent

/-- The least-nonzero-residual procedure cannot stop after finitely many steps. -/
theorem rationalBoxGramSchmidtIndex_infinite : Infinite RationalBoxGramSchmidtIndex := by
  apply not_finite_iff_infinite.mp
  intro hf
  let := hf
  let : Fintype RationalBoxGramSchmidtIndex := Fintype.ofFinite _
  have hdim : FiniteDimensional ℝ (Lp ℝ 2 (volume : Measure ℝ³)) :=
    Module.Finite.of_basis rationalBoxHilbertBasis.toOrthonormalBasis.toBasis
  exact realField_not_finiteDimensional hdim

/-- Enumerate the nonzero Gram–Schmidt vectors in increasing order of their indices. -/
def rationalBoxSurvivingIndex : ℕ ≃o RationalBoxGramSchmidtIndex := by
  letI := rationalBoxGramSchmidtIndex_infinite
  exact Nat.Subtype.orderIsoOfNat {n : ℕ | rationalBoxGramSchmidtVector n ≠ 0}

lemma rationalBoxSurvivingIndex_strictMono :
    StrictMono (fun n : ℕ => (rationalBoxSurvivingIndex n).val) :=
  rationalBoxSurvivingIndex.strictMono

/-- The specified real field basis, indexed by all natural numbers. -/
def rationalFieldBasis (n : ℕ) : Lp ℝ 2 (volume : Measure ℝ³) :=
  rationalBoxGramSchmidtFamily (rationalBoxSurvivingIndex n)

lemma orthonormal_rationalFieldBasis : Orthonormal ℝ rationalFieldBasis :=
  orthonormal_rationalBoxGramSchmidtFamily.comp rationalBoxSurvivingIndex
    rationalBoxSurvivingIndex.injective

lemma rationalFieldBasis_denseSpan :
    (Submodule.span ℝ (Set.range rationalFieldBasis)).topologicalClosure = ⊤ := by
  have he : Set.range rationalFieldBasis = Set.range rationalBoxGramSchmidtFamily := by
    ext f
    constructor
    · rintro ⟨n, rfl⟩
      exact ⟨rationalBoxSurvivingIndex n, rfl⟩
    · rintro ⟨i, rfl⟩
      obtain ⟨n, rfl⟩ := rationalBoxSurvivingIndex.surjective i
      exact ⟨n, rfl⟩
  rw [he, rationalBoxGramSchmidtFamily_denseSpan]

def rationalFieldHilbertBasis : HilbertBasis ℕ ℝ
    (Lp ℝ 2 (volume : Measure ℝ³)) :=
  HilbertBasis.mk orthonormal_rationalFieldBasis (by rw [rationalFieldBasis_denseSpan])

@[simp] lemma rationalFieldHilbertBasis_apply (n : ℕ) :
    rationalFieldHilbertBasis n = rationalFieldBasis n :=
  congrFun (HilbertBasis.coe_mk orthonormal_rationalFieldBasis
    (by rw [rationalFieldBasis_denseSpan])) n

/-- Orthogonal projection onto the first N vectors of the real field basis. -/
def rationalFieldProjection (N : ℕ)
    (f : Lp ℝ 2 (volume : Measure ℝ³)) :=
  hessianRealFiniteProjection rationalFieldBasis N f

lemma norm_sub_rationalFieldProjection_sq (N : ℕ)
    (f : Lp ℝ 2 (volume : Measure ℝ³)) :
    ‖f - rationalFieldProjection N f‖ ^ 2 =
      ‖f‖ ^ 2 - ∑ j ∈ Finset.range N, |⟪rationalFieldBasis j, f⟫_ℝ| ^ 2 := by
  simpa only [rationalFieldProjection, hessianRealFiniteProjection, Real.norm_eq_abs] using
    StrongCoupling.Analysis.Spectral.norm_sub_projection_sq orthonormal_rationalFieldBasis (Finset.range N) f

/-- These finite projections converge strongly to every real field. -/
theorem rationalFieldProjection_tendsto (f : Lp ℝ 2 (volume : Measure ℝ³)) :
    Filter.Tendsto (fun N => rationalFieldProjection N f) Filter.atTop (𝓝 f) := by
  have ht := (rationalFieldHilbertBasis.hasSum_repr f).tendsto_sum_nat
  simpa only [HilbertBasis.repr_apply_apply, rationalFieldHilbertBasis_apply,
    rationalFieldProjection, hessianRealFiniteProjection] using ht

end StrongCoupling.Pekar

end

section

open MeasureTheory Filter Set
open scoped InnerProductSpace Topology ContDiff
namespace StrongCoupling.Pekar

private lemma rationalFieldBasis_total
    (g : Lp ℝ 2 (volume : Measure ℝ³))
    (hg : ∀ j, ⟪rationalFieldBasis j, g⟫_ℝ = 0) : g = 0 := by
  have hz (N : ℕ) : rationalFieldProjection N g = 0 := by
    simp only [rationalFieldProjection, hessianRealFiniteProjection, hg, zero_smul, Finset.sum_const_zero]
  have ht := rationalFieldProjection_tendsto g
  simp_rw [hz] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

private lemma real_imag_field_decomposition (f : L²₃) :
    f = hessianRealFieldInclusion (Complex.reCLM.compLpL 2 volume f) +
      Complex.I • hessianRealFieldInclusion (Complex.imCLM.compLpL 2 volume f) := by
  let a := Complex.reCLM.compLpL 2 (volume : Measure ℝ³) f
  let b := Complex.imCLM.compLpL 2 (volume : Measure ℝ³) f
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (hessianRealFieldInclusion a) (Complex.I • hessianRealFieldInclusion b),
    Lp.coeFn_smul Complex.I (hessianRealFieldInclusion b),
    hessianRealFieldInclusion_ae a, hessianRealFieldInclusion_ae b,
    Complex.reCLM.coeFn_compLpL (p := 2) (μ := (volume : Measure ℝ³)) f,
    Complex.imCLM.coeFn_compLpL (p := 2) (μ := (volume : Measure ℝ³)) f]
      with x hadd hsmul ha hb hre him
  change f x = (hessianRealFieldInclusion a + Complex.I • hessianRealFieldInclusion b) x
  rw [hadd]
  simp only [Pi.add_apply]
  rw [hsmul]
  simp only [Pi.smul_apply]
  rw [ha, hb, hre, him]
  apply Complex.ext <;> simp [smul_eq_mul]

/-- The prescribed real basis is total also after canonical complexification. -/
lemma rationalFieldBasis_complex_total (f : L²₃)
    (hf : ∀ j, ⟪hessianRealFieldInclusion (rationalFieldBasis j), f⟫_ℂ = 0) : f = 0 := by
  let a := Complex.reCLM.compLpL 2 (volume : Measure ℝ³) f
  let b := Complex.imCLM.compLpL 2 (volume : Measure ℝ³) f
  have hdecomp : f = hessianRealFieldInclusion a + Complex.I • hessianRealFieldInclusion b :=
    real_imag_field_decomposition f
  have hparts (j : ℕ) : ⟪rationalFieldBasis j, a⟫_ℝ = 0 ∧
      ⟪rationalFieldBasis j, b⟫_ℝ = 0 := by
    have hp := hf j
    rw [hdecomp, inner_add_right, inner_smul_right,
      hessianRealFieldInclusion_inner, hessianRealFieldInclusion_inner] at hp
    have hre := congrArg Complex.re hp
    have him := congrArg Complex.im hp
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, zero_mul, mul_zero, sub_zero,
      add_zero, Complex.zero_re] at hre
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, one_mul, mul_zero, zero_add,
      Complex.zero_im] at him
    exact ⟨hre, him⟩
  have ha := rationalFieldBasis_total a (fun j => (hparts j).1)
  have hb := rationalFieldBasis_total b (fun j => (hparts j).2)
  simpa only [ha, hb, map_zero, smul_zero, add_zero] using hdecomp

/-- The real basis vectors also form a Hilbert basis of complex L². -/
def rationalComplexHilbertBasis : HilbertBasis ℕ ℂ L²₃ :=
  HilbertBasis.mkOfOrthogonalEqBot
    (orthonormal_hessianRealFieldInclusion rationalFieldBasis orthonormal_rationalFieldBasis)
    (by
      apply le_antisymm
      · intro f hf
        change f = 0
        apply rationalFieldBasis_complex_total f
        intro j
        exact (Submodule.mem_orthogonal _ f).mp hf _ (Submodule.subset_span ⟨j, rfl⟩)
      · exact bot_le)

@[simp] lemma rationalComplexHilbertBasis_apply (j : ℕ) :
    rationalComplexHilbertBasis j = hessianRealFieldInclusion (rationalFieldBasis j) := by
  exact congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot
    (orthonormal_hessianRealFieldInclusion rationalFieldBasis orthonormal_rationalFieldBasis) _) j

/-- The complex P_N restricts to exactly the specified real P_N. -/
theorem rationalComplexProjection_real (N : ℕ)
    (f : Lp ℝ 2 (volume : Measure ℝ³)) :
    hessianFiniteProjection rationalComplexHilbertBasis N (hessianRealFieldInclusion f) =
      hessianRealFieldInclusion (rationalFieldProjection N f) := by
  rw [hessianFiniteProjection_apply]
  simp only [HilbertBasis.repr_apply_apply, rationalComplexHilbertBasis_apply]
  exact (hessianRealFieldInclusion_finiteProjection rationalFieldBasis N f).symm

/-- Actual response compactness now has no basis-existence parameter. -/
theorem isCompactOperator_hessianElectronResponse_rationalBasis
    (u : WeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy u = massEnergy 1)
    (r : ℝ³ → ℝ) (hr : ContDiff ℝ ∞ r) (hpos : ∀ x, 0 < r x)
    (hu : u.val (MultiIndex.zero 1) =ᵐ[volume] (fun x => (r x : ℂ)))
    (ψ : ℝ³ → ℂ)
    (h1 : Integrable ψ (volume : Measure ℝ³))
    (h2 : MemLp ψ 2 (volume : Measure ℝ³))
    (h3 : MemLp ψ 3 (volume : Measure ℝ³)) :
    IsCompactOperator (hessianElectronResponse u hmass henergy r hr hpos hu ψ h3) :=
  isCompactOperator_hessianElectronResponse u hmass henergy r hr hpos hu ψ h1 h2 h3 rationalComplexHilbertBasis

end StrongCoupling.Pekar

end
