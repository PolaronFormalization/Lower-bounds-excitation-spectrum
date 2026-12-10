module

public import MathPhys.Analysis.Fourier.Physical
public import StrongCoupling.Analysis.Sobolev
public import StrongCoupling.Analysis.Sobolev.IntegrableFourier
public import StrongCoupling.Analysis.Sobolev.WeightedNorm
public import StrongCoupling.Analysis.Sobolev.Weights

/-!
# Gain of two derivatives under the shifted Laplacian resolvent

For μ > 0 the multiplier 1 / (|k|² + μ) maps Hᵐ into Hᵐ⁺² with an explicit norm bound.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open MeasureTheory Filter
namespace StrongCoupling.Analysis.Sobolev

def resolventFactor (μ : ℝ) : ℝ := max 1 μ⁻¹

lemma one_le_resolventFactor (μ : ℝ) : 1 ≤ resolventFactor μ :=
  le_max_left _ _

lemma resolventFactor_nonneg (μ : ℝ) : 0 ≤ resolventFactor μ :=
  zero_le_one.trans (one_le_resolventFactor μ)

lemma spatial_resolvent_ratio_le (μ : ℝ) (hμ : 0 < μ) (k : ℝ³) :
    (1 + ‖k‖ ^ 2) / (‖k‖ ^ 2 + μ) ≤ resolventFactor μ := by
  have hden : 0 < ‖k‖ ^ 2 + μ := add_pos_of_nonneg_of_pos (sq_nonneg _) hμ
  apply (div_le_iff₀ hden).mpr
  have hμC : 1 ≤ resolventFactor μ * μ := by
    have h := mul_le_mul_of_nonneg_right (le_max_right 1 μ⁻¹) hμ.le
    simpa only [inv_mul_cancel₀ hμ.ne', resolventFactor] using h
  have ht := mul_le_mul_of_nonneg_right (one_le_resolventFactor μ)
    (sq_nonneg ‖k‖)
  dsimp only [resolventFactor] at *
  nlinarith

/-- The two gained powers are controlled at the representative level by the actual
Fourier equation. No pointwise inversion of arbitrary `L²` functions is used. -/
lemma weightedFourier_resolvent_bound {m : ℕ} (μ : ℝ) (hμ : 0 < μ)
    (u : L²₃) (f : WeakSpace m)
    (heq : (fun k => ((‖k‖ ^ 2 + μ : ℝ) : ℂ) * (physicalFourier ℝ³ ℂ) u k)
      =ᵐ[volume] (physicalFourier ℝ³ ℂ) (f.val (MultiIndex.zero m))) :
    ∀ᵐ k ∂volume, ‖weightedFourier (m + 2) u k‖ ≤
      resolventFactor μ *
        ‖weightedFourier m (f.val (MultiIndex.zero m)) k‖ := by
  filter_upwards [heq] with k hk
  have hden : 0 < ‖k‖ ^ 2 + μ := add_pos_of_nonneg_of_pos (sq_nonneg _) hμ
  have hn := congrArg norm hk
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hden.le] at hn
  have hr : 1 + ‖k‖ ^ 2 ≤ resolventFactor μ * (‖k‖ ^ 2 + μ) :=
    (div_le_iff₀ hden).mp (spatial_resolvent_ratio_le μ hμ k)
  have hb : (1 + ‖k‖ ^ 2) * ‖(physicalFourier ℝ³ ℂ) u k‖ ≤
      resolventFactor μ *
        ‖(physicalFourier ℝ³ ℂ) (f.val (MultiIndex.zero m)) k‖ := by
    calc
      _ ≤ (resolventFactor μ * (‖k‖ ^ 2 + μ)) *
          ‖(physicalFourier ℝ³ ℂ) u k‖ := mul_le_mul_of_nonneg_right hr (norm_nonneg _)
      _ = _ := by rw [mul_assoc, hn]
  simp only [weightedFourier, norm_mul, Complex.norm_real]
  rw [Real.norm_of_nonneg (polynomialWeight_nonneg (m + 2) k),
    Real.norm_of_nonneg (polynomialWeight_nonneg m k), polynomialWeight_add_two]
  calc
    _ = polynomialWeight m k *
        ((1 + ‖k‖ ^ 2) * ‖(physicalFourier ℝ³ ℂ) u k‖) := by ring
    _ ≤ polynomialWeight m k * (resolventFactor μ *
        ‖(physicalFourier ℝ³ ℂ) (f.val (MultiIndex.zero m)) k‖) :=
      mul_le_mul_of_nonneg_left hb (polynomialWeight_nonneg m k)
    _ = _ := by ring

lemma memLp_weightedFourier_of_resolvent {m : ℕ} (μ : ℝ) (hμ : 0 < μ)
    (u : L²₃) (f : WeakSpace m)
    (heq : (fun k => ((‖k‖ ^ 2 + μ : ℝ) : ℂ) * (physicalFourier ℝ³ ℂ) u k)
      =ᵐ[volume] (physicalFourier ℝ³ ℂ) (f.val (MultiIndex.zero m))) :
    MemLp (weightedFourier (m + 2) u) 2 volume :=
  (memLp_weightedFourier_of_graph f).of_le_mul
    (aestronglyMeasurable_weightedFourier (m + 2) u)
    (weightedFourier_resolvent_bound μ hμ u f heq)

/-- A resolvent norm bound from the polynomial weight estimates. -/
def resolventGainConstant (m : ℕ) (μ : ℝ) : ℝ :=
  Real.sqrt ((Fintype.card (MultiIndex (m + 2)) : ℝ) *
    resolventFactor μ ^ 2 * (4 : ℝ) ^ m)

lemma resolventGainConstant_pos (m : ℕ) (μ : ℝ) :
    0 < resolventGainConstant m μ := by
  have : Nonempty (MultiIndex (m + 2)) := ⟨MultiIndex.zero _⟩
  apply Real.sqrt_pos.mpr
  have hc : (0 : ℝ) < Fintype.card (MultiIndex (m + 2)) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hfactor : 0 < resolventFactor μ :=
    zero_lt_one.trans_le (one_le_resolventFactor μ)
  exact mul_pos (mul_pos hc (sq_pos_of_pos hfactor)) (by positivity)

/-- Fourier-equation elliptic gain, with the `L²` class as zeroth coordinate
and an explicit bound in the weak Sobolev graph norms. -/
theorem exists_weakSpace_of_fourier_resolvent {m : ℕ} (μ : ℝ) (hμ : 0 < μ)
    (u : L²₃) (f : WeakSpace m)
    (heq : (fun k => ((‖k‖ ^ 2 + μ : ℝ) : ℂ) * (physicalFourier ℝ³ ℂ) u k)
      =ᵐ[volume] (physicalFourier ℝ³ ℂ) (f.val (MultiIndex.zero m))) :
    ∃ g : WeakSpace (m + 2),
      g.val (MultiIndex.zero (m + 2)) = u ∧
      ‖g‖ ≤ resolventGainConstant m μ * ‖f‖ := by
  obtain ⟨g, hg⟩ := (exists_weakSpace_iff_weightedFourier (m + 2) u).mpr
    (memLp_weightedFourier_of_resolvent μ hμ u f heq)
  have hweighted : ‖weightedFourierClass g‖ ^ 2 ≤
      resolventFactor μ ^ 2 * ‖weightedFourierClass f‖ ^ 2 := by
    rw [weightedFourierClass_norm_sq, weightedFourierClass_norm_sq, hg,
      ← integral_const_mul]
    apply integral_mono_ae
      (by simpa only [hg] using integrable_sq_weightedFourier g)
      ((integrable_sq_weightedFourier f).const_mul _)
    filter_upwards [weightedFourier_resolvent_bound μ hμ u f heq] with k hk
    exact (pow_le_pow_left₀ (norm_nonneg _) hk 2).trans_eq (mul_pow _ _ _)
  let K : ℝ := (Fintype.card (MultiIndex (m + 2)) : ℝ) *
    resolventFactor μ ^ 2 * (4 : ℝ) ^ m
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hbound : ‖g‖ ^ 2 ≤ K * ‖f‖ ^ 2 := by
    calc
      ‖g‖ ^ 2 ≤ (Fintype.card (MultiIndex (m + 2)) : ℝ) *
          ‖weightedFourierClass g‖ ^ 2 := sobolev_norm_sq_le_weightedFourierClass g
      _ ≤ (Fintype.card (MultiIndex (m + 2)) : ℝ) *
          (resolventFactor μ ^ 2 * ‖weightedFourierClass f‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hweighted (Nat.cast_nonneg _)
      _ ≤ (Fintype.card (MultiIndex (m + 2)) : ℝ) *
          (resolventFactor μ ^ 2 * ((4 : ℝ) ^ m * ‖f‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (weightedFourierClass_norm_sq_le_sobolev f) (sq_nonneg _))
          (Nat.cast_nonneg _)
      _ = K * ‖f‖ ^ 2 := by dsimp [K]; ring
  refine ⟨g, hg, ?_⟩
  have hsquare : (Real.sqrt K * ‖f‖) ^ 2 = K * ‖f‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hK]
  change ‖g‖ ≤ Real.sqrt K * ‖f‖
  nlinarith [norm_nonneg g, mul_nonneg (Real.sqrt_nonneg K) (norm_nonneg f)]

end StrongCoupling.Analysis.Sobolev

end

section

open MeasureTheory Filter
namespace StrongCoupling.Analysis.Sobolev

/-- Compact frequency support ensures integrability for every polynomial weight. -/
theorem exists_weakSpace_inverse_compactFourier (m : ℕ) (φ : Test) :
    ∃ g : WeakSpace m,
      g.val (MultiIndex.zero m) =
        (physicalFourier ℝ³ ℂ).symm (Test.toLp 2 φ) := by
  let u := (physicalFourier ℝ³ ℂ).symm (Test.toLp 2 φ)
  have hF : (physicalFourier ℝ³ ℂ) u =ᵐ[volume] φ.val := by
    change (physicalFourier ℝ³ ℂ) ((physicalFourier ℝ³ ℂ).symm _) =ᵐ[volume] _
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact Test.toLp_ae 2 φ
  have hc : Continuous (fun k : ℝ³ =>
      (polynomialWeight m k : ℂ) * φ.val k) :=
    (Complex.continuous_ofReal.comp (continuous_polynomialWeight m)).mul φ.val.continuous
  have hs : HasCompactSupport (fun k : ℝ³ =>
      (polynomialWeight m k : ℂ) * φ.val k) := φ.property.mul_left
  have hp : MemLp (fun k : ℝ³ =>
      (polynomialWeight m k : ℂ) * φ.val k) 2 volume :=
    hc.memLp_of_hasCompactSupport hs
  apply (exists_weakSpace_iff_weightedFourier m u).mpr
  exact hp.ae_eq ((Filter.EventuallyEq.symm hF).mono (fun k hk => congrArg
    (fun z : ℂ => (polynomialWeight m k : ℂ) * z) hk))

end StrongCoupling.Analysis.Sobolev

end
