module

public import MathPhys.Analysis.Measure.L2
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Tactic.FinCases

/-!
# Compact smooth tests and translations on ℝ³

A test is a compactly supported Schwartz map. Its canonical Lᵖ class is dense for
every finite exponent. Spatial translation acts by `u(x-a)`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

open MeasureTheory Set
open scoped Topology ContDiff ENNReal

namespace StrongCoupling.Analysis.Sobolev

/-- The coordinate directions of Euclidean three-space. -/
def axis (j : Fin 3) : ℝ³ := EuclideanSpace.single j 1

lemma axis_norm (j : Fin 3) : ‖axis j‖ = 1 := by
  change ‖PiLp.single (β := fun _ : Fin 3 => ℝ) 2 j (1:ℝ)‖ = 1
  rw [PiLp.norm_single]
  exact norm_one

lemma axis_expansion (h : ℝ³) :
    h (0:Fin 3) • axis 0 + h 1 • axis 1 + h 2 • axis 2 = h := by
  ext j
  fin_cases j <;> simp [axis, EuclideanSpace.single]

/-- Compactly supported complex-valued Schwartz functions. -/
abbrev Test :=
  {f : SchwartzMap ℝ³ ℂ //
    HasCompactSupport (f : ℝ³ → ℂ)}

namespace Test

/-- Construct a compact Schwartz test from its pointwise smooth representative. -/
def ofFunction (f : ℝ³ → ℂ)
    (hs : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) : Test :=
  ⟨hc.toSchwartzMap hs, hc⟩

@[simp] lemma ofFunction_apply (f : ℝ³ → ℂ)
    (hs : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (x : ℝ³) :
    (ofFunction f hs hc).val x = f x := rfl

def add (f g : Test) : Test :=
  ofFunction (fun x => f.val x + g.val x)
    ((f.val.smooth (⊤ : ℕ∞)).add (g.val.smooth (⊤ : ℕ∞))) (f.property.add g.property)

def smul (c : ℂ) (f : Test) : Test :=
  ofFunction (fun x => c * f.val x)
    (contDiff_const.mul (f.val.smooth (⊤ : ℕ∞)))
    (f.property.comp_left (g := fun z : ℂ => c * z) (by simp))

def conj (f : Test) : Test :=
  ofFunction (fun x => star (f.val x))
    (Complex.conjCLE.contDiff.comp (f.val.smooth (⊤ : ℕ∞)))
    (f.property.comp_left (g := fun z : ℂ => star z) (by simp))

def mul (f g : Test) : Test :=
  ofFunction (fun x => f.val x * g.val x)
    ((f.val.smooth (⊤ : ℕ∞)).mul (g.val.smooth (⊤ : ℕ∞))) f.property.mul_right

/-- Translation convention: `translate a f x = f (x - a)`. -/
def translate (a : ℝ³) (f : Test) :
    Test :=
  ofFunction (fun x => f.val (x - a))
    ((f.val.smooth (⊤ : ℕ∞)).comp (contDiff_id.sub contDiff_const))
    (by simpa only [Function.comp_def, Homeomorph.coe_addRight, sub_eq_add_neg] using
      f.property.comp_homeomorph (Homeomorph.addRight (-a)))

@[simp] lemma add_apply (f g : Test) (x : ℝ³) :
    (add f g).val x = f.val x + g.val x := rfl
@[simp] lemma smul_apply (c : ℂ) (f : Test) (x : ℝ³) :
    (smul c f).val x = c * f.val x := rfl
@[simp] lemma conj_apply (f : Test) (x : ℝ³) :
    (conj f).val x = star (f.val x) := rfl
@[simp] lemma mul_apply (f g : Test) (x : ℝ³) :
    (mul f g).val x = f.val x * g.val x := rfl
@[simp] lemma translate_apply (a : ℝ³) (f : Test)
    (x : ℝ³) : (translate a f).val x = f.val (x - a) := rfl

lemma tsupport_add_subset (f g : Test) :
    tsupport (add f g).val ⊆ tsupport f.val ∪ tsupport g.val :=
  tsupport_add _ _

lemma tsupport_mul_subset_left (f g : Test) :
    tsupport (mul f g).val ⊆ tsupport f.val :=
  _root_.tsupport_mul_subset_left

lemma tsupport_mul_subset_right (f g : Test) :
    tsupport (mul f g).val ⊆ tsupport g.val :=
  _root_.tsupport_mul_subset_right

lemma tsupport_smul_subset (c : ℂ) (f : Test) :
    tsupport (smul c f).val ⊆ tsupport f.val :=
  _root_.tsupport_mul_subset_right

lemma tsupport_conj (f : Test) :
    tsupport (conj f).val = tsupport f.val := by
  change tsupport ((fun z : ℂ => star z) ∘ f.val) = tsupport f.val
  exact tsupport_comp_eq (by simp) _

lemma tsupport_translate (a : ℝ³) (f : Test) :
    tsupport (translate a f).val = (fun x => x - a) ⁻¹' tsupport f.val := by
  change tsupport (fun x => f.val (x - a)) = _
  simpa only [Function.comp_def, Homeomorph.coe_addRight, sub_eq_add_neg] using
    tsupport_comp_eq_preimage f.val (Homeomorph.addRight (-a))

/-- Directional differentiation is the restriction of the Schwartz derivative operator. -/
def directionalDerivative (v : ℝ³) (f : Test) :
    Test :=
  ⟨LineDeriv.lineDerivOp v f.val,
    f.property.isCompact.of_isClosed_subset (isClosed_tsupport _)
      (SchwartzMap.tsupport_lineDerivOp_subset v f.val)⟩

lemma directionalDerivative_apply (v : ℝ³) (f : Test)
    (x : ℝ³) :
    (directionalDerivative v f).val x = fderiv ℝ f.val x v := rfl

lemma tsupport_directionalDerivative_subset (v : ℝ³)
    (f : Test) :
    tsupport (directionalDerivative v f).val ⊆ tsupport f.val :=
  SchwartzMap.tsupport_lineDerivOp_subset v f.val

/-- Coordinate derivatives along the chosen orthonormal axes. -/
def coordinateDerivative (j : Fin 3) (f : Test) : Test :=
  directionalDerivative (axis j) f

lemma coordinateDerivative_apply (j : Fin 3) (f : Test)
    (x : ℝ³) :
    (coordinateDerivative j f).val x = fderiv ℝ f.val x (axis j) := rfl

lemma tsupport_coordinateDerivative_subset (j : Fin 3) (f : Test) :
    tsupport (coordinateDerivative j f).val ⊆ tsupport f.val :=
  tsupport_directionalDerivative_subset _ _

/-- The canonical map into `Lᵖ` is the restriction of the Schwartz CLM. -/
def toLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : Test) :
    Lp ℂ p (volume : Measure ℝ³) :=
  SchwartzMap.toLpCLM ℂ ℂ p volume f.val

lemma continuous_toLp (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Continuous (toLp p) :=
  (SchwartzMap.toLpCLM ℂ ℂ p (volume : Measure ℝ³)).continuous.comp
    continuous_subtype_val

lemma toLp_ae (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : Test) :
    toLp p f =ᵐ[(volume : Measure ℝ³)] f.val :=
  f.val.coeFn_toLp p volume

end Test
end StrongCoupling.Analysis.Sobolev

open scoped ContDiff
namespace StrongCoupling.Analysis.Sobolev.Test

/-- Ordered coordinate differentiation, restricted from the Schwartz operator. -/
def iteratedCoordinateDerivative {n : ℕ} (j : Fin n → Fin 3)
    (f : Test) : Test :=
  ⟨LineDeriv.iteratedLineDerivOp (fun i => axis (j i)) f.val,
    f.property.isCompact.of_isClosed_subset (isClosed_tsupport _)
      (SchwartzMap.tsupport_iteratedLineDerivOp_subset _ _)⟩

/-- This identifies ordered derivatives with the multilinear derivative used in estimates. -/
theorem iteratedCoordinateDerivative_apply {n : ℕ} (j : Fin n → Fin 3)
    (f : Test) (x : ℝ³) :
    (iteratedCoordinateDerivative j f).val x =
      iteratedFDeriv ℝ n f.val x (fun i => axis (j i)) :=
  SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv

theorem tsupport_iteratedCoordinateDerivative_subset {n : ℕ} (j : Fin n → Fin 3)
    (f : Test) :
    tsupport (iteratedCoordinateDerivative j f).val ⊆ tsupport f.val :=
  SchwartzMap.tsupport_iteratedLineDerivOp_subset _ _

end StrongCoupling.Analysis.Sobolev.Test

open MeasureTheory Set
open scoped Topology ENNReal ContDiff
namespace StrongCoupling.Analysis.Sobolev

/-- Spatial translation on represented `Lᵖ`: the representative is `u (x - a)`. -/
def lpTranslation (p : ℝ≥0∞) [Fact (1 ≤ p)] (a : ℝ³) :
    Lp ℂ p (volume : Measure ℝ³) →ₗᵢ[ℂ]
      Lp ℂ p (volume : Measure ℝ³) :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun x => x - a) (measurePreserving_sub_right volume a)

lemma lpTranslation_ae (p : ℝ≥0∞) [Fact (1 ≤ p)] (a : ℝ³)
    (u : Lp ℂ p (volume : Measure ℝ³)) :
    lpTranslation p a u =ᵐ[volume] fun x => u (x - a) :=
  Lp.coeFn_compMeasurePreserving u (measurePreserving_sub_right volume a)

@[simp] lemma lpTranslation_zero (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (u : Lp ℂ p (volume : Measure ℝ³)) :
    lpTranslation p 0 u = u := by
  apply Lp.ext
  filter_upwards [lpTranslation_ae p 0 u] with x hx
  simpa only [sub_zero] using hx

lemma lpTranslation_add (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (a b : ℝ³)
    (u : Lp ℂ p (volume : Measure ℝ³)) :
    lpTranslation p a (lpTranslation p b u) = lpTranslation p (a + b) u := by
  apply Lp.ext
  have hpull := (measurePreserving_sub_right
    (volume : Measure ℝ³) a).quasiMeasurePreserving.ae
      (lpTranslation_ae p b u)
  filter_upwards [lpTranslation_ae p a (lpTranslation p b u), hpull,
    lpTranslation_ae p (a + b) u] with x ha hb hab
  rw [ha, hb, hab]
  congr 1
  abel

@[simp] lemma lpTranslation_neg_left (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (a : ℝ³)
    (u : Lp ℂ p (volume : Measure ℝ³)) :
    lpTranslation p (-a) (lpTranslation p a u) = u := by
  rw [lpTranslation_add, neg_add_cancel, lpTranslation_zero]

@[simp] lemma lpTranslation_neg_right (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (a : ℝ³)
    (u : Lp ℂ p (volume : Measure ℝ³)) :
    lpTranslation p a (lpTranslation p (-a) u) = u := by
  rw [lpTranslation_add, add_neg_cancel, lpTranslation_zero]

/-- Joint continuity uses the compact-open topology on continuous translations. -/
lemma continuous_lpTranslation (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    Continuous (fun au : ℝ³ ×
      Lp ℂ p (volume : Measure ℝ³) => lpTranslation p au.1 au.2) := by
  let family : C(ℝ³, C(ℝ³,
      ℝ³)) :=
    ContinuousMap.curry ⟨fun ax => ax.2 - ax.1, continuous_snd.sub continuous_fst⟩
  have hc : Continuous (fun au : ℝ³ ×
      Lp ℂ p (volume : Measure ℝ³) => family au.1) :=
    family.continuous.comp continuous_fst
  exact continuous_snd.compMeasurePreservingLp hc
    (fun au => measurePreserving_sub_right volume au.1) hp

/-- Canonical compact Schwartz tests are dense in every finite `Lᵖ`. -/
lemma Test.denseRange_toLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    DenseRange (Test.toLp p) := by
  apply (Lp.dense_hasCompactSupport_contDiff
    (E := ℝ³) (F := ℂ)
    (μ := (volume : Measure ℝ³)) hp).mono
  rintro u ⟨f, huf, hcompact, hsmooth⟩
  refine ⟨Test.ofFunction f hsmooth hcompact, ?_⟩
  apply Lp.ext
  exact (Test.toLp_ae p _).trans huf.symm

end StrongCoupling.Analysis.Sobolev

open MeasureTheory Filter
open scoped ENNReal Topology
namespace StrongCoupling.Analysis.Sobolev

/-- Continuity of a single represented translation orbit. -/
lemma continuous_lpTranslation_orbit (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (u : Lp ℂ p (volume : Measure ℝ³)) :
    Continuous (fun a : ℝ³ => lpTranslation p a u) := by
  have hpair : Continuous (fun a : ℝ³ => (a, u)) :=
    continuous_id.prodMk continuous_const
  exact (continuous_lpTranslation p hp).comp hpair

/-- Uniform control of a single represented translation orbit near zero. -/
lemma lpTranslation_local_norm_sub_bound (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (u : Lp ℂ p (volume : Measure ℝ³)) (δ : ℝ) (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ a : ℝ³,
      ‖a‖ ≤ η → ‖lpTranslation p a u - u‖ ≤ δ := by
  have ht := continuous_lpTranslation_orbit p hp u
  have hT : Tendsto (fun a : ℝ³ => lpTranslation p a u)
      (𝓝 (0 : ℝ³)) (𝓝 u) := by
    simpa only [ContinuousAt, lpTranslation_zero] using (ht.continuousAt (x := 0))
  have hn : {a : ℝ³ | dist (lpTranslation p a u) u < δ} ∈
      𝓝 (0 : ℝ³) := hT.eventually (Metric.ball_mem_nhds u hδ)
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp hn
  refine ⟨r / 2, half_pos hr, ?_⟩
  intro a ha
  have hm : a ∈ Metric.ball (0 : ℝ³) r := by
    rw [Metric.mem_ball, dist_zero_right]
    linarith only [ha, hr]
  have he : dist (lpTranslation p a u) u < δ := hb hm
  exact (show ‖lpTranslation p a u - u‖ < δ from by
    simpa only [dist_eq_norm] using he).le

end StrongCoupling.Analysis.Sobolev
