module

public import StrongCoupling.Classical.Electron.Response

/-!
# Factorization and square completion on the reduced space
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2 StrongCoupling.Analysis.Sobolev StrongCoupling.Analysis.Riesz

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open MeasureTheory
open scoped ContDiff InnerProductSpace
namespace StrongCoupling.Pekar

lemma electronSesq_zero_right (u : WeakSpace 1) hmass henergy (x : WeakSpace 1) :
    electronSesq u hmass henergy x 0 = 0 := by
  simp only [electronSesq, map_zero]
  change ⟪gradientMap x, 0⟫_ℂ - (3 * massEnergy 1 : ℝ) *
    ⟪x.val (MultiIndex.zero 1), (0 : L²₃)⟫_ℂ -
    ⟪potentialCLM u hmass henergy (x.val (MultiIndex.zero 1)), (0 : L²₃)⟫_ℂ = 0
  simp only [inner_zero_right, mul_zero, sub_zero]

/-- Orthogonal complement of the fixed minimizer in L². -/
def electronL2Orthogonal (u : WeakSpace 1) : Submodule ℂ L²₃ :=
  (innerSL ℂ (u.val (MultiIndex.zero 1))).ker

lemma mem_electronL2Orthogonal (u : WeakSpace 1) (f : L²₃) :
    f ∈ electronL2Orthogonal u ↔ ⟪f, u.val (MultiIndex.zero 1)⟫_ℂ = 0 := by
  change ⟪u.val (MultiIndex.zero 1), f⟫_ℂ = 0 ↔ _
  exact inner_eq_zero_symm

variable (u : WeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy u = massEnergy 1)
    (r : ℝ³ → ℝ) (hr : ContDiff ℝ ∞ r) (hpos : ∀ x, 0 < r x)
    (hu : u.val (MultiIndex.zero 1) =ᵐ[volume] (fun x => (r x : ℂ)))

lemma reducedInverseL2_mem (f : L²₃) :
    reducedInverseL2 u hmass henergy r hr hpos hu f ∈ electronL2Orthogonal u := by
  apply (mem_electronL2Orthogonal u _).mpr
  exact (mem_electronOrthogonal u _).mp
    (reducedInverseH1_mem u hmass henergy r hr hpos hu f)

/-- The bounded reduced inverse on QL², with no alternative L² carrier. -/
def reducedInverse : (electronL2Orthogonal u) →L[ℂ] (electronL2Orthogonal u) :=
  ((reducedInverseL2 u hmass henergy r hr hpos hu).comp
    (electronL2Orthogonal u).subtypeL).codRestrict (electronL2Orthogonal u)
      (fun f => reducedInverseL2_mem u hmass henergy r hr hpos hu f.val)

/-- A source orthogonal to the minimizer is zero if its reduced inverse vanishes. -/
theorem reducedInverseL2_eq_zero (f : L²₃)
    (hf : f ∈ electronL2Orthogonal u)
    (hzero : reducedInverseL2 u hmass henergy r hr hpos hu f = 0) : f = 0 := by
  have hRH : reducedInverseH1 u hmass henergy r hr hpos hu f = 0 :=
    weakSpace_zero_of_zeroth_zero _ hzero
  have huof : ⟪u.val (MultiIndex.zero 1), f⟫_ℂ = 0 := by
    exact (inner_eq_zero_symm).mp ((mem_electronL2Orthogonal u f).mp hf)
  have hunorm : ‖u.val (MultiIndex.zero 1)‖ = 1 := by
    nlinarith [norm_nonneg (u.val (MultiIndex.zero 1))]
  have hunit : ⟪u.val (MultiIndex.zero 1), u.val (MultiIndex.zero 1)⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hunorm]
    norm_num
  apply (Test.denseRange_toLp 2 (by norm_num)).eq_zero_of_inner_right ℂ
  intro φ
  let x := ofTest 1 φ
  let c : ℂ := ⟪u.val (MultiIndex.zero 1), x.val (MultiIndex.zero 1)⟫_ℂ
  let h := x - c • u
  have hh : h ∈ electronOrthogonal u := by
    change ⟪u.val (MultiIndex.zero 1),
      x.val (MultiIndex.zero 1) - c • u.val (MultiIndex.zero 1)⟫_ℂ = 0
    rw [inner_sub_right, inner_smul_right, hunit, mul_one]
    exact sub_self c
  have ht := reducedInverseH1_spec u hmass henergy r hr hpos hu f h hh
  rw [hRH, electronSesq_zero_right] at ht
  have ht' := ht.symm
  change ⟪x.val (MultiIndex.zero 1) - c • u.val (MultiIndex.zero 1), f⟫_ℂ = 0 at ht'
  rw [inner_sub_left, inner_smul_left, huof, mul_zero, sub_zero] at ht'
  simpa only [x, ofTest_zeroth] using ht'

theorem reducedInverse_injective :
    Function.Injective (reducedInverse u hmass henergy r hr hpos hu) := by
  intro f g hfg
  have hh : reducedInverseL2 u hmass henergy r hr hpos hu (f.val - g.val) = 0 := by
    rw [map_sub]
    exact sub_eq_zero.mpr (congrArg Subtype.val hfg)
  have hz := reducedInverseL2_eq_zero u hmass henergy r hr hpos hu (f.val - g.val)
    ((electronL2Orthogonal u).sub_mem f.property g.property) hh
  exact Subtype.ext (sub_eq_zero.mp hz)

end StrongCoupling.Pekar

end

section

open MeasureTheory
open scoped ContDiff InnerProductSpace
namespace StrongCoupling.Pekar

local instance instPekarReducedElectronSquareCompletion1 (u : WeakSpace 1) : CompleteSpace (electronL2Orthogonal u) :=
  (ContinuousLinearMap.isClosed_ker (innerSL ℂ (u.val (MultiIndex.zero 1)))).completeSpace_coe

variable (u : WeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy u = massEnergy 1)
    (r : ℝ³ → ℝ) (hr : ContDiff ℝ ∞ r) (hpos : ∀ x, 0 < r x)
    (hu : u.val (MultiIndex.zero 1) =ᵐ[volume] (fun x => (r x : ℂ)))

lemma reducedInverse_positive :
    (reducedInverse u hmass henergy r hr hpos hu).IsPositive := by
  refine ⟨?_, ?_⟩
  · intro f g
    exact reducedInverseL2_hermitian u hmass henergy r hr hpos hu f.val g.val
  · intro f
    exact (reducedInverseL2_positive u hmass henergy r hr hpos hu).re_inner_nonneg_left f.val

lemma reducedInverse_selfAdjoint :
    IsSelfAdjoint (reducedInverse u hmass henergy r hr hpos hu) :=
  (reducedInverse_positive u hmass henergy r hr hpos hu).isSelfAdjoint

include r hr hpos hu in
set_option maxHeartbeats 800000 in
/-- Expand the electron form of a difference using the real part of the pairing. -/
private lemma electron_energy_sub_real (z v : electronOrthogonal u) (c : ℝ) :
    electronForm u (z.val - c • v.val) = electronForm u z.val -
      2 * c * (electronSesq u hmass henergy z.val v.val).re +
      c ^ 2 * electronForm u v.val := by
  let N := electronEnergyNormedGroup u hmass henergy r hr hpos hu
  let I := electronEnergyInner u hmass henergy r hr hpos hu
  let : NormedAddCommGroup (electronOrthogonal u) := N
  let : SeminormedAddCommGroup (electronOrthogonal u) := N.toSeminormedAddCommGroup
  let : Norm (electronOrthogonal u) := N.toNorm
  let : Inner ℂ (electronOrthogonal u) := I.toInner
  let : InnerProductSpace ℂ (electronOrthogonal u) := I
  have he := @norm_sub_sq ℂ (electronOrthogonal u) _ N.toSeminormedAddCommGroup I z ((c : ℂ) • v)
  rw [inner_smul_right, norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs] at he
  rw [electronEnergy_norm_sq u hmass henergy r hr hpos hu (z - (c : ℂ) • v),
    electronEnergy_norm_sq u hmass henergy r hr hpos hu z,
    electronEnergy_norm_sq u hmass henergy r hr hpos hu v,
    electronEnergy_inner u hmass henergy r hr hpos hu z v] at he
  have hscalar (w : ℂ) : RCLike.re ((c : ℂ) * w) = c * w.re := by
    change Complex.re ((c : ℂ) * w) = c * w.re
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [hscalar] at he
  have hcoerce : ((z - (c : ℂ) • v : electronOrthogonal u) : WeakSpace 1) =
      z.val - c • v.val := by
    change z.val - (c : ℂ) • v.val = z.val - c • v.val
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ) (E := WeakSpace 1) c v.val]
    rfl
  rw [hcoerce] at he
  nlinarith [he]

/-- Complete the square in the electron variable on the orthogonal form domain. -/
theorem electron_square_completion (z : WeakSpace 1)
    (hz : z ∈ electronOrthogonal u) (f : L²₃) (d : ℝ) (hd : 0 < d) :
    d * electronForm u z - 2 * (⟪f, z.val (MultiIndex.zero 1)⟫_ℂ).re =
      d * electronForm u (z - d⁻¹ • reducedInverseH1 u hmass henergy r hr hpos hu f) -
        d⁻¹ * (⟪f, reducedInverseL2 u hmass henergy r hr hpos hu f⟫_ℂ).re := by
  let v := reducedInverseH1 u hmass henergy r hr hpos hu f
  let v' : electronOrthogonal u :=
    ⟨v, reducedInverseH1_mem u hmass henergy r hr hpos hu f⟩
  let z' : electronOrthogonal u := ⟨z, hz⟩
  have he := electron_energy_sub_real u hmass henergy r hr hpos hu z' v' d⁻¹
  have hcross : (electronSesq u hmass henergy z v).re =
      (⟪f, z.val (MultiIndex.zero 1)⟫_ℂ).re := by
    rw [reducedInverseH1_spec u hmass henergy r hr hpos hu f z hz]
    exact inner_re_symm (𝕜 := ℂ) (z.val (MultiIndex.zero 1)) f
  have hp : (⟪f, reducedInverseL2 u hmass henergy r hr hpos hu f⟫_ℂ).re =
      electronForm u v := by
    calc
      _ = (⟪reducedInverseL2 u hmass henergy r hr hpos hu f, f⟫_ℂ).re :=
        inner_re_symm (𝕜 := ℂ) f (reducedInverseL2 u hmass henergy r hr hpos hu f)
      _ = _ := congrArg Complex.re (reducedInverseL2_self_pairing u hmass henergy r hr hpos hu f)
  change electronForm u (z - d⁻¹ • v) = electronForm u z -
    2 * d⁻¹ * (electronSesq u hmass henergy z v).re + d⁻¹ ^ 2 * electronForm u v at he
  rw [hcross] at he
  change d * electronForm u z - 2 * (⟪f, z.val (MultiIndex.zero 1)⟫_ℂ).re =
    d * electronForm u (z - d⁻¹ • v) -
      d⁻¹ * (⟪f, reducedInverseL2 u hmass henergy r hr hpos hu f⟫_ℂ).re
  rw [he, hp]
  field_simp [hd.ne']
 ; ring

/-- The corresponding sharp variational lower bound. -/
theorem electron_square_completion_lower_bound (z : WeakSpace 1)
    (hz : z ∈ electronOrthogonal u) (f : L²₃) (d : ℝ) (hd : 0 < d) :
    -d⁻¹ * (⟪f, reducedInverseL2 u hmass henergy r hr hpos hu f⟫_ℂ).re ≤
      d * electronForm u z - 2 * (⟪f, z.val (MultiIndex.zero 1)⟫_ℂ).re := by
  rw [electron_square_completion u hmass henergy r hr hpos hu z hz f d hd]
  have hh := mul_nonneg hd.le (electronForm_nonneg u hmass henergy
    (z - d⁻¹ • reducedInverseH1 u hmass henergy r hr hpos hu f))
  linarith

end StrongCoupling.Pekar

end
