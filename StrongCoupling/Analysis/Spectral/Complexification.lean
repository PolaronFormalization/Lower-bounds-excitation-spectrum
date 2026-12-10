module

public import MathPhys.Analysis.Measure.L2
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Tactic.Abel

/-!
# Complexification of real L² operators

For a measure `μ`, real functions embed isometrically into complex L².
The complexification applies a real operator to the real and imaginary
parts separately. This construction preserves the operator norm, compactness,
positivity, and multiplicities of real eigenvalues with finite eigenspaces.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter
open scoped InnerProductSpace

namespace StrongCoupling.Analysis.Spectral

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

local notation "F" => Lp ℝ 2 μ
local notation "G" => Lp ℂ 2 μ

/-- The canonical real-linear inclusion of real L² into complex L². -/
def realInclusion : F →L[ℝ] G := Complex.ofRealCLM.compLpL 2 μ

lemma realInclusion_ae (f : F) :
    realInclusion f =ᵐ[μ] (fun x => (f x : ℂ)) :=
  Complex.ofRealCLM.coeFn_compLpL f

/-- Inner products of real functions are preserved by the inclusion. -/
lemma inner_realInclusion (f g : F) :
    ⟪realInclusion f, realInclusion g⟫_ℂ = (⟪f, g⟫_ℝ : ℂ) := by
  rw [L2.inner_def, L2.inner_def]
  calc
    _ = ∫ x, (⟪f x, g x⟫_ℝ : ℂ) ∂μ := by
      apply integral_congr_ae
      filter_upwards [realInclusion_ae f, realInclusion_ae g]
        with x hx hy
      rw [hx, hy, RCLike.inner_apply', Real.inner_apply]
      change (starRingEnd ℂ) (f x : ℂ) * (g x : ℂ) = ((f x * g x : ℝ) : ℂ)
      rw [Complex.conj_ofReal, Complex.ofReal_mul]
    _ = _ := Complex.ofRealCLM.integral_comp_comm (L2.integrable_inner (𝕜 := ℝ) f g)

lemma norm_realInclusion (f : F) :
    ‖realInclusion f‖ = ‖f‖ := by
  have hs : ‖realInclusion f‖ ^ 2 = ‖f‖ ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), inner_realInclusion]
    change ((⟪f, f⟫_ℝ : ℝ) : ℂ).re = ‖f‖ ^ 2
    rw [Complex.ofReal_re, real_inner_self_eq_norm_sq]
  nlinarith [norm_nonneg (realInclusion f), norm_nonneg f]

/-- View the inclusion as a linear isometry. -/
def realInclusionIsometry : F →ₗᵢ[ℝ] G :=
  ⟨realInclusion.toLinearMap, norm_realInclusion⟩

lemma orthonormal_realInclusion {ι : Type*}
    (e : ι → F)
    (he : Orthonormal ℝ e) : Orthonormal ℂ (fun j => realInclusion (e j)) := by
  classical
  rw [orthonormal_iff_ite] at he ⊢
  intro i j
  rw [inner_realInclusion, he i j]
  split_ifs <;> simp only [Complex.ofReal_one, Complex.ofReal_zero]

/-- Real part on complex field classes. -/
def realPart : G →L[ℝ] F := Complex.reCLM.compLpL 2 μ

/-- Imaginary part on complex field classes. -/
def imaginaryPart : G →L[ℝ] F := Complex.imCLM.compLpL 2 μ

lemma realPart_ae (f : G) :
    realPart f =ᵐ[μ] (fun x => (f x).re) :=
  Complex.reCLM.coeFn_compLpL (p := 2) (μ := μ) f

lemma imaginaryPart_ae (f : G) :
    imaginaryPart f =ᵐ[μ] (fun x => (f x).im) :=
  Complex.imCLM.coeFn_compLpL (p := 2) (μ := μ) f

lemma eq_realPart_add_I_smul_imaginaryPart (f : G) :
    f = realInclusion (realPart f) +
      Complex.I • realInclusion (imaginaryPart f) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (realInclusion (realPart f))
      (Complex.I • realInclusion (imaginaryPart f)),
    Lp.coeFn_smul Complex.I (realInclusion (imaginaryPart f)),
    realInclusion_ae (realPart f),
    realInclusion_ae (imaginaryPart f),
    realPart_ae f,
    imaginaryPart_ae f]
    with x hadd hsmul ha hb hre him
  rw [hadd]
  simp only [Pi.add_apply]
  rw [hsmul]
  simp only [Pi.smul_apply]
  rw [ha, hb, hre, him]
  apply Complex.ext <;> simp [smul_eq_mul]

/-- Pythagoras for the real and imaginary parts. -/
lemma norm_realInclusion_add_I_smul_sq (u v : F) :
    ‖realInclusion u + Complex.I • realInclusion v‖ ^ 2 =
      ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
  rw [norm_add_sq (𝕜 := ℂ), inner_smul_right, inner_realInclusion,
    norm_realInclusion, norm_smul, norm_realInclusion]
  simp only [Complex.norm_I, one_mul]
  change ‖u‖ ^ 2 + 2 * (Complex.I * (⟪u, v⟫_ℝ : ℂ)).re + ‖v‖ ^ 2 = _
  simp

lemma norm_sq_eq_realPart_add_imaginaryPart_sq (f : G) :
    ‖f‖ ^ 2 = ‖realPart f‖ ^ 2 + ‖imaginaryPart f‖ ^ 2 := by
  conv_lhs => rw [eq_realPart_add_I_smul_imaginaryPart f]
  exact norm_realInclusion_add_I_smul_sq _ _

lemma realPart_inclusion (u : F) :
    realPart (realInclusion u) = u := by
  apply Lp.ext
  filter_upwards [realPart_ae (realInclusion u),
    realInclusion_ae u] with x hx hu
  change realPart (realInclusion u) x = u x
  rw [hx, hu]
  rfl

lemma imaginaryPart_inclusion (u : F) :
    imaginaryPart (realInclusion u) = 0 := by
  apply Lp.ext
  filter_upwards [imaginaryPart_ae (realInclusion u),
    realInclusion_ae u, Lp.coeFn_zero ℝ 2 μ]
    with x hx hu hz
  change imaginaryPart (realInclusion u) x = (0 : F) x
  rw [hx, hu, hz]
  rfl

lemma realPart_I_smul (f : G) :
    realPart (Complex.I • f) = -imaginaryPart f := by
  apply Lp.ext
  filter_upwards [realPart_ae (Complex.I • f), imaginaryPart_ae f,
    Lp.coeFn_smul Complex.I f, Lp.coeFn_neg (imaginaryPart f)] with x ha hb hc hd
  rw [ha, hd]
  simp only [Pi.neg_apply]
  rw [hb, hc]
  simp [Complex.mul_re]

lemma imaginaryPart_I_smul (f : G) :
    imaginaryPart (Complex.I • f) = realPart f := by
  apply Lp.ext
  filter_upwards [imaginaryPart_ae (Complex.I • f), realPart_ae f,
    Lp.coeFn_smul Complex.I f] with x ha hb hc
  rw [ha, hb, hc]
  simp [Complex.mul_im]

/-- The real-linear expression underlying complexification. -/
def extendReal (A : F →L[ℝ] F) : G →L[ℝ] G :=
  realInclusion.comp (A.comp realPart) +
    Complex.I • realInclusion.comp (A.comp imaginaryPart)

lemma extendReal_apply (A : F →L[ℝ] F) (f : G) :
    extendReal A f = realInclusion (A (realPart f)) +
      Complex.I • realInclusion (A (imaginaryPart f)) := rfl

lemma extendReal_I_smul (A : F →L[ℝ] F) (f : G) :
    extendReal A (Complex.I • f) = Complex.I • extendReal A f := by
  simp only [extendReal_apply, realPart_I_smul,
    imaginaryPart_I_smul, map_neg, smul_add, smul_smul, Complex.I_mul_I, neg_one_smul]
  abel

private lemma smul_eq_real_add_imaginary (z : ℂ) (f : G) :
    z • f = z.re • f + z.im • (Complex.I • f) := by
  have hz : z = (z.re : ℂ) + (z.im : ℂ)*Complex.I := by apply Complex.ext <;> simp
  calc
    z • f = ((z.re : ℂ)+(z.im : ℂ)*Complex.I) • f := congrArg (fun c : ℂ => c • f) hz
    _ = _ := by rw [add_smul, mul_smul]; rfl

lemma extendReal_complex_smul (A : F →L[ℝ] F) (z : ℂ) (f : G) :
    extendReal A (z • f) = z • extendReal A f := by
  calc
    _ = extendReal A (z.re • f + z.im • (Complex.I • f)) :=
      congrArg (extendReal A) (smul_eq_real_add_imaginary z f)
    _ = z.re • extendReal A f + z.im • (Complex.I • extendReal A f) := by
      rw [map_add, map_smul, map_smul, extendReal_I_smul]
    _ = _ := (smul_eq_real_add_imaginary z (extendReal A f)).symm

/-- The bounded complex-linear extension defined by `Aℂ(u + iv) = Au + iAv`. -/
def complexify (A : F →L[ℝ] F) : G →L[ℂ] G where
  toFun := extendReal A
  map_add' := (extendReal A).map_add
  map_smul' := extendReal_complex_smul A
  cont := (extendReal A).continuous

lemma complexify_apply (A : F →L[ℝ] F) (f : G) :
    complexify A f = realInclusion (A (realPart f)) +
      Complex.I • realInclusion (A (imaginaryPart f)) := rfl

lemma complexify_inclusion (A : F →L[ℝ] F) (u : F) :
    complexify A (realInclusion u) = realInclusion (A u) := by
  simp only [complexify_apply, realPart_inclusion,
    imaginaryPart_inclusion, map_zero, smul_zero, add_zero]

lemma realPart_complexify (A : F →L[ℝ] F) (f : G) :
    realPart (complexify A f) = A (realPart f) := by
  simp only [complexify_apply, map_add, realPart_I_smul,
    realPart_inclusion, imaginaryPart_inclusion, neg_zero, add_zero]

lemma imaginaryPart_complexify (A : F →L[ℝ] F) (f : G) :
    imaginaryPart (complexify A f) = A (imaginaryPart f) := by
  simp only [complexify_apply, map_add, imaginaryPart_I_smul,
    realPart_inclusion, imaginaryPart_inclusion, zero_add]

lemma injective_complexify (A : F →L[ℝ] F) (hi : Function.Injective A) :
    Function.Injective (complexify A) := by
  intro f g he
  have hr := congrArg realPart he
  have hm := congrArg imaginaryPart he
  simp only [realPart_complexify] at hr
  simp only [imaginaryPart_complexify] at hm
  calc
    f = _ := eq_realPart_add_I_smul_imaginaryPart f
    _ = realInclusion (realPart g) +
        Complex.I • realInclusion (imaginaryPart g) := by rw [hi hr, hi hm]
    _ = g := (eq_realPart_add_I_smul_imaginaryPart g).symm

lemma isCompactOperator_complexify (A : F →L[ℝ] F) (hc : IsCompactOperator A) :
    IsCompactOperator (complexify A) := by
  have hr := (hc.clm_comp realInclusion).comp_clm realPart
  have hm := ((hc.clm_comp realInclusion).comp_clm imaginaryPart).smul Complex.I
  exact hr.add hm

/-- The complex extension has exactly the real operator norm. -/
theorem norm_complexify (A : F →L[ℝ] F) :
    ‖complexify A‖ = ‖A‖ := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A)
    intro f
    have hr := mul_self_le_mul_self (norm_nonneg (A (realPart f)))
      (A.le_opNorm (realPart f))
    have hi := mul_self_le_mul_self (norm_nonneg (A (imaginaryPart f)))
      (A.le_opNorm (imaginaryPart f))
    have hp := congrArg (fun t : ℝ => ‖A‖ ^ 2 * t) (norm_sq_eq_realPart_add_imaginaryPart_sq f)
    have hn : ‖complexify A f‖ ^ 2 ≤ (‖A‖ * ‖f‖) ^ 2 := by
      rw [complexify_apply, norm_realInclusion_add_I_smul_sq]
      nlinarith [hr, hi, hp]
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg A) (norm_nonneg f))).mp hn
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (complexify A))
    intro u
    have h := (complexify A).le_opNorm (realInclusion u)
    rw [complexify_inclusion, norm_realInclusion,
      norm_realInclusion] at h
    exact h

/-- Symmetry extends from real inputs by the exact complex coordinate expansion. -/
theorem isSymmetric_complexify (A : F →L[ℝ] F) (hA : A.IsSymmetric) :
    (complexify A).IsSymmetric := by
  have hs (u v : F) :
      ⟪complexify A (realInclusion u), realInclusion v⟫_ℂ =
        ⟪realInclusion u, complexify A (realInclusion v)⟫_ℂ := by
    rw [complexify_inclusion, complexify_inclusion,
      inner_realInclusion, inner_realInclusion]
    exact congrArg (fun t : ℝ => (t : ℂ)) (hA u v)
  intro f g
  change ⟪complexify A f, g⟫_ℂ = ⟪f, complexify A g⟫_ℂ
  conv_lhs => rw [eq_realPart_add_I_smul_imaginaryPart f, eq_realPart_add_I_smul_imaginaryPart g]
  conv_rhs => rw [eq_realPart_add_I_smul_imaginaryPart f, eq_realPart_add_I_smul_imaginaryPart g]
  simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hs]

lemma isSelfAdjoint_complexify (A : F →L[ℝ] F) (hA : A.IsSymmetric) :
    IsSelfAdjoint (complexify A) :=
  (isSymmetric_complexify A hA).isSelfAdjoint

/-- Positivity is preserved on complex L². -/
theorem isPositive_complexify (A : F →L[ℝ] F) (hA : A.IsPositive) :
    (complexify A).IsPositive := by
  refine ⟨isSymmetric_complexify A hA.isSymmetric, ?_⟩
  intro f
  have hr := hA.inner_nonneg_left (realPart f)
  have hi := hA.inner_nonneg_left (imaginaryPart f)
  change 0 ≤ (⟪complexify A f, f⟫_ℂ).re
  rw [eq_realPart_add_I_smul_imaginaryPart f]
  simp only [map_add, map_smul, complexify_inclusion,
    inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, inner_realInclusion]
  simpa [Complex.mul_re] using add_nonneg hr hi

/-- A real eigenvalue equation splits into exactly its two real equations. -/
theorem complexify_eigenvector_iff (A : F →L[ℝ] F)
    (r : ℝ) (f : G) :
    complexify A f = (r : ℂ) • f ↔
      A (realPart f) = r • realPart f ∧
      A (imaginaryPart f) = r • imaginaryPart f := by
  change complexify A f = r • f ↔ _
  constructor
  · intro he
    have hr := congrArg realPart he
    have hi := congrArg imaginaryPart he
    simp only [realPart_complexify, map_smul] at hr
    simp only [imaginaryPart_complexify, map_smul] at hi
    exact ⟨hr, hi⟩
  · rintro ⟨hr, hi⟩
    have hR : realPart (complexify A f) =
        realPart (r • f) := by rw [realPart_complexify, map_smul, hr]
    have hI : imaginaryPart (complexify A f) =
        imaginaryPart (r • f) := by rw [imaginaryPart_complexify, map_smul, hi]
    calc
      _ = _ := eq_realPart_add_I_smul_imaginaryPart (complexify A f)
      _ = realInclusion (realPart (r • f)) +
          Complex.I • realInclusion (imaginaryPart (r • f)) := by rw [hR, hI]
      _ = _ := (eq_realPart_add_I_smul_imaginaryPart (r • f)).symm

/-- Any total real family remains total after the canonical inclusion. -/
theorem total_realInclusion {ι : Type*} (e : ι → F)
    (ht : ∀ u : F, (∀ i, ⟪e i, u⟫_ℝ = 0) → u = 0)
    (f : G) (hf : ∀ i, ⟪realInclusion (e i), f⟫_ℂ = 0) : f = 0 := by
  have hparts (i : ι) : ⟪e i, realPart f⟫_ℝ = 0 ∧
      ⟪e i, imaginaryPart f⟫_ℝ = 0 := by
    have h := hf i
    rw [eq_realPart_add_I_smul_imaginaryPart f, inner_add_right, inner_smul_right,
      inner_realInclusion, inner_realInclusion] at h
    have hr := congrArg Complex.re h
    have hi := congrArg Complex.im h
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, zero_mul, one_mul, add_zero, zero_add, sub_zero] at hr hi
    exact ⟨hr, hi⟩
  have hr := ht (realPart f) (fun i => (hparts i).1)
  have hi := ht (imaginaryPart f) (fun i => (hparts i).2)
  rw [eq_realPart_add_I_smul_imaginaryPart f, hr, hi, map_zero, smul_zero, add_zero]

lemma inner_realInclusion_eq_realPart_add_I_smul_imaginaryPart (u : F) (f : G) :
    ⟪realInclusion u, f⟫_ℂ = (⟪u, realPart f⟫_ℝ : ℂ) +
      Complex.I * (⟪u, imaginaryPart f⟫_ℝ : ℂ) := by
  conv_lhs => rw [eq_realPart_add_I_smul_imaginaryPart f]
  rw [inner_add_right, inner_smul_right, inner_realInclusion, inner_realInclusion]

lemma inner_realInclusion_eq_zero_iff (u : F) (f : G) :
    ⟪realInclusion u, f⟫_ℂ = 0 ↔
      ⟪u, realPart f⟫_ℝ = 0 ∧ ⟪u, imaginaryPart f⟫_ℝ = 0 := by
  rw [inner_realInclusion_eq_realPart_add_I_smul_imaginaryPart, Complex.ext_iff]
  simp

/-- Every finite real eigenspace has complexification of exactly the same
complex dimension; the two coordinate equations supply spanning. -/
theorem finrank_eigenspace_complexify (A : F →L[ℝ] F) (r : ℝ)
    [FiniteDimensional ℝ (Module.End.eigenspace A.toLinearMap r)] :
    FiniteDimensional ℂ (Module.End.eigenspace (complexify A).toLinearMap (r : ℂ)) ∧
      Module.finrank ℂ (Module.End.eigenspace (complexify A).toLinearMap (r : ℂ)) =
        Module.finrank ℝ (Module.End.eigenspace A.toLinearMap r) := by
  classical
  let S := Module.End.eigenspace A.toLinearMap r
  let T := Module.End.eigenspace (complexify A).toLinearMap (r : ℂ)
  let b : OrthonormalBasis (Fin (Module.finrank ℝ S)) ℝ S := stdOrthonormalBasis ℝ S
  clear_value b
  let v : Fin (Module.finrank ℝ S) → T := fun i =>
    ⟨realInclusion (b i).val, by
      apply Module.End.mem_eigenspace_iff.mpr
      change complexify A (realInclusion (b i).val) =
        (r : ℂ) • realInclusion (b i).val
      rw [complexify_inclusion]
      have he : A (b i).val = r • (b i).val := Module.End.mem_eigenspace_iff.mp (b i).property
      rw [he]
      exact realInclusion.map_smul r (b i).val⟩
  have honR : Orthonormal ℝ (fun i => (b i).val) :=
    ⟨fun i => b.orthonormal.norm_eq_one i, fun _ _ h => b.orthonormal.inner_eq_zero h⟩
  have honC := orthonormal_realInclusion _ honR
  have hon : Orthonormal ℂ v :=
    ⟨fun i => honC.norm_eq_one i, fun _ _ h => honC.inner_eq_zero h⟩
  have htotal (f : T) (hf : ∀ i, ⟪v i, f⟫_ℂ = 0) : f = 0 := by
    have he : complexify A f.val = (r : ℂ) • f.val :=
      Module.End.mem_eigenspace_iff.mp f.property
    have hp := (complexify_eigenvector_iff A r f.val).mp he
    let u : S := ⟨realPart f.val, Module.End.mem_eigenspace_iff.mpr hp.1⟩
    let w : S := ⟨imaginaryPart f.val, Module.End.mem_eigenspace_iff.mpr hp.2⟩
    have hparts (i : Fin (Module.finrank ℝ S)) :
        ⟪(b i).val, realPart f.val⟫_ℝ = 0 ∧
          ⟪(b i).val, imaginaryPart f.val⟫_ℝ = 0 :=
      (inner_realInclusion_eq_zero_iff (b i).val f.val).mp (hf i)
    have hu : u = 0 := by
      apply b.repr.injective
      ext i
      calc
        b.repr u i = ⟪b i, u⟫_ℝ := b.repr_apply_apply u i
        _ = 0 := (hparts i).1
        _ = b.repr 0 i := by simp
    have hw : w = 0 := by
      apply b.repr.injective
      ext i
      calc
        b.repr w i = ⟪b i, w⟫_ℝ := b.repr_apply_apply w i
        _ = 0 := (hparts i).2
        _ = b.repr 0 i := by simp
    have hR : realPart f.val = 0 := congrArg Subtype.val hu
    have hI : imaginaryPart f.val = 0 := congrArg Subtype.val hw
    apply Subtype.ext
    rw [eq_realPart_add_I_smul_imaginaryPart f.val, hR, hI, map_zero, smul_zero, add_zero]
    rfl
  have hspan : (Submodule.span ℂ (Set.range v))ᗮ = ⊥ := by
    apply le_antisymm ?_ bot_le
    intro f hf
    change f = 0
    apply htotal f
    intro i
    exact (Submodule.mem_orthogonal _ _).mp hf _ (Submodule.subset_span ⟨i, rfl⟩)
  let bC := OrthonormalBasis.mkOfOrthogonalEqBot hon hspan
  let : FiniteDimensional ℂ T := Module.Finite.of_basis bC.toBasis
  refine ⟨inferInstance, ?_⟩
  rw [Module.finrank_eq_card_basis bC.toBasis]
  simp
  rfl

end StrongCoupling.Analysis.Spectral
