module

public import ExcitationLowerBound.FiberComparison
public import StrongCoupling.Localization.Cutoff

/-!
# Preparing trial vectors for the comparison

Smooth number localization reduces the fiber problem to a hard particle
window. A second linear localization can then take values in a smaller
space, such as the fixed center tube. Normalization is used only to apply
the estimates. The trial map itself is a composition of linear maps.

The respective energy windows have widths D, D + 1 and D + 2 in units of
α⁻². Thus the lift may select the tube radius before the constants for the
localization to that tube are fixed.
-/

@[expose] public section

set_option autoImplicit false

open MathPhys MathPhys.Form Froehlich.Fiber
open StrongCoupling.Hamiltonian StrongCoupling.MinMax
open StrongCoupling.Localization StrongCoupling.Pekar

namespace ExcitationLowerBound

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- Transport after imposing a hard cutoff on the input. The linear map
remains defined on the whole physical form domain. -/
def HardNumberTransport (r : Form F) : Prop :=
  ∀ D C₀ : ℝ, 0 < D → 0 < C₀ →
    ∃ A C : ℝ, 1 ≤ A ∧ 0 < C ∧ ∀ α : ℝ, 1 ≤ α → A ≤ α →
      ∃ T : energyDomain 0 →ₗ[ℂ] F, ∀ u : energyDomain 0, ‖u‖ = 1 →
        (∀ n : ℕ, C₀ * α ^ 2 < (n : ℝ) → u.val n = 0) →
        diagonal (momentumDomainForm α 0) u ≤ massEnergy 1 + D * α⁻¹ ^ 2 →
        1 / 4 ≤ ‖T u‖ ^ 2 ∧
        diagonal r (T u) / ‖T u‖ ^ 2 ≤
          α ^ 2 * (diagonal (momentumDomainForm α 0) u - massEnergy 1) +
            3 / 2 + C * α ^ (-(1 : ℝ) / 58)

/-- Low-energy localization to a smaller domain. This is required for
each fixed positive radius and every fixed number and energy window. -/
def TubeCutoff (V : ℝ → ℝ → Submodule ℂ E)
    (q : ∀ α δ : ℝ, 1 ≤ α → Form (V α δ)) : Prop :=
  ∀ δ C₀ D : ℝ, 0 < δ → 0 < C₀ → 0 < D →
    ∃ A C : ℝ, 1 ≤ A ∧ 0 < C ∧ ∀ (α : ℝ) (ha : 1 ≤ α), A ≤ α →
      ∃ L : energyDomain 0 →ₗ[ℂ] V α δ, ∀ u : energyDomain 0, ‖u‖ = 1 →
        (∀ n : ℕ, C₀ * α ^ 2 < (n : ℝ) → u.val n = 0) →
        diagonal (momentumDomainForm α 0) u ≤ massEnergy 1 + D * α⁻¹ ^ 2 →
        1 / 2 ≤ ‖L u‖ ^ 2 ∧
        diagonal (q α δ ha) (L u) / ‖L u‖ ^ 2 ≤
          diagonal (momentumDomainForm α 0) u + C * α⁻¹ ^ 4

/-- The homogeneous lift can select a positive radius depending on the
desired energy window. No uniformity in the radius is needed. -/
def TubeLift (V : ℝ → ℝ → Submodule ℂ E)
    (q : ∀ α δ : ℝ, 1 ≤ α → Form (V α δ)) (r : Form F) : Prop :=
  ∀ D : ℝ, 0 < D →
    ∃ δ A C : ℝ, 0 < δ ∧ 1 ≤ A ∧ 0 < C ∧ ∀ (α : ℝ) (ha : 1 ≤ α), A ≤ α →
      ∃ S : V α δ →ₗ[ℂ] F, ∀ v : V α δ, v ≠ 0 →
        diagonal (q α δ ha) v / ‖v‖ ^ 2 ≤ massEnergy 1 + D * α⁻¹ ^ 2 →
        (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ ‖S v‖ ^ 2 ∧
        diagonal r (S v) / ‖S v‖ ^ 2 ≤
          α ^ 2 * (diagonal (q α δ ha) v / ‖v‖ ^ 2 - massEnergy 1) +
            3 / 2 + C * α ^ (-(1 : ℝ) / 58)

private theorem enlarge_window {α D C x y : ℝ} (ha : 1 ≤ α) (hlarge : C ≤ α)
    (hx : x ≤ massEnergy 1 + D * α⁻¹ ^ 2) (hy : y ≤ x + C * α⁻¹ ^ 4) :
    y ≤ massEnergy 1 + (D + 1) * α⁻¹ ^ 2 := by
  have hp := zero_lt_one.trans_le ha
  have hC : C ≤ α ^ 2 := hlarge.trans (by nlinarith only [ha])
  have herror : C * α⁻¹ ^ 4 ≤ α⁻¹ ^ 2 :=
    (mul_le_mul_of_nonneg_right hC (by positivity : 0 ≤ α⁻¹ ^ 4)).trans_eq (by field_simp)
  linarith only [hx,hy,herror]

private theorem absorb_localization_error {α C K x y z : ℝ} (ha : 1 ≤ α) (hC : 0 < C)
    (hy : y ≤ x + C * α⁻¹ ^ 4)
    (hz : z ≤ α ^ 2 * (y - massEnergy 1) + 3 / 2 + K * α ^ (-(1 : ℝ) / 58)) :
    z ≤ α ^ 2 * (x - massEnergy 1) + 3 / 2 + (K + C) * α ^ (-(1 : ℝ) / 58) := by
  have hp := zero_lt_one.trans_le ha
  have hscale : α ^ 2 * (C * α⁻¹ ^ 4) = C * α⁻¹ ^ 2 := by field_simp
  have hinv : α⁻¹ ^ 2 ≤ α ^ (-(1 : ℝ) / 58) := by
    rw [inv_pow, ← Real.rpow_two, ← Real.rpow_neg hp.le]
    exact Real.rpow_le_rpow_of_exponent_le ha (by norm_num)
  have h := mul_le_mul_of_nonneg_left hy (sq_nonneg α)
  rw [mul_add, hscale] at h
  linarith only [h, hz, mul_le_mul_of_nonneg_left hinv hC.le]

variable {r : Form F}

/-- Composing a fixed-tube localization with the lift retains at least
one quarter of the squared norm. -/
theorem hardNumberTransport_of_tube (V : ℝ → ℝ → Submodule ℂ E)
    (q : ∀ α δ : ℝ, 1 ≤ α → Form (V α δ))
    (hcut : TubeCutoff V q) (hlift : TubeLift V q r) : HardNumberTransport r := by
  intro D C₀ hD hC₀
  obtain ⟨δ,As,Cs,hδ,hAs,hCs,hs⟩ := hlift (D + 1) (by positivity)
  obtain ⟨At,Ct,hAt,hCt,ht⟩ := hcut δ C₀ D hδ hC₀ hD
  refine ⟨max As (max At Ct), Cs + Ct, hAs.trans (le_max_left _ _), by positivity, ?_⟩
  intro α ha hlarge
  obtain ⟨haS,haT,haC⟩ := (max_le_iff.mp hlarge).imp_right max_le_iff.mp
  obtain ⟨L,hL⟩ := ht α ha haT
  obtain ⟨S,hS⟩ := hs α ha haS
  refine ⟨S.comp L, ?_⟩
  intro u hu hsupport he
  obtain ⟨hm,hq⟩ := hL u hu hsupport he
  have hne : L u ≠ 0 := by
    intro hz
    rw [hz,norm_zero] at hm
    norm_num at hm
  obtain ⟨hSm,hSq⟩ := hS (L u) hne (enlarge_window ha haC he hq)
  exact ⟨show 1 / 4 ≤ ‖S (L u)‖ ^ 2 by linarith only [hm,hSm],
    absorb_localization_error ha hCt hq hSq⟩

/-- The smooth number cutoff turns transport on hard number windows into
transport on all normalized low-energy inputs on the original domain. -/
theorem fiberTransport_of_hardNumberTransport (h : HardNumberTransport r) :
    FiberTransport r := by
  intro D hD
  obtain ⟨C₀,Cn,hC₀,hCn,hn⟩ := number_cutoff 0 (massEnergy 1 + D)
  obtain ⟨A,C,hA,hC,ht⟩ := h (D + 1) (2 * C₀) (by positivity) (by positivity)
  refine ⟨max A Cn, C + Cn, hA.trans (le_max_left _ _), by positivity, ?_⟩
  intro α ha hlarge
  obtain ⟨haT,haC⟩ := max_le_iff.mp hlarge
  obtain ⟨T,hT⟩ := ht α ha haT
  refine ⟨T.comp (numberInner 0 C₀ α), ?_⟩
  intro u hu he
  have hp := zero_lt_one.trans_le ha
  have hi : α⁻¹ ^ 2 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ ha)
  have hB : diagonal (momentumDomainForm α 0) u ≤ massEnergy 1 + D :=
    he.trans (add_le_add le_rfl (mul_le_of_le_one_right hD.le hi))
  let v := numberInner 0 C₀ α u
  obtain ⟨hm,hq,hsupp⟩ := hn α ha u hu hB
  have hne : v ≠ 0 := by
    intro hz
    change 1 / 2 ≤ ‖v‖ ^ 2 at hm
    rw [hz,norm_zero] at hm
    norm_num at hm
  let c := (‖v‖ : ℂ)⁻¹
  have hc : c ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hne))
  have hv : ‖c • v‖ = 1 := norm_smul_inv_norm hne
  have hcut (n : ℕ) (hn' : 2 * C₀ * α ^ 2 < (n : ℝ)) : (c • v).val n = 0 := by
    change (c • (numberInner 0 C₀ α u).val) n = 0
    rw [lp.coeFn_smul, Pi.smul_apply, hsupp n hn', smul_zero]
  have hwindow : diagonal (momentumDomainForm α 0) (c • v) ≤
      massEnergy 1 + (D + 1) * α⁻¹ ^ 2 := by
    rw [show c = (‖v‖ : ℂ)⁻¹ from rfl, diagonal_normalize _ hne]
    exact enlarge_window ha haC he hq
  obtain ⟨hmT,hqT⟩ := hT (c • v) hv hcut hwindow
  rw [map_smul] at hmT hqT
  rw [rayleighQuotient_smul r c hc, show c = (‖v‖ : ℂ)⁻¹ from rfl,
    diagonal_normalize _ hne] at hqT
  have hmass : 1 / 8 ≤ ‖T v‖ ^ 2 := by
    have hprod := mul_le_mul_of_nonneg_left hmT (sq_nonneg ‖v‖)
    have hcancel : ‖v‖ ^ 2 * ‖c • T v‖ ^ 2 = ‖T v‖ ^ 2 := by
      rw [norm_smul, mul_pow, ← mul_assoc, mul_comm (‖v‖ ^ 2), ← mul_pow, ← norm_smul,
        hv, one_pow, one_mul]
    rw [hcancel] at hprod
    change 1 / 2 ≤ ‖v‖ ^ 2 at hm
    linarith only [hm,hprod]
  exact ⟨hmass, absorb_localization_error ha hCn hq hqT⟩

/-- Only fixed-tube localization and a homogeneous lift remain to obtain
the low-energy comparison on the entire fiber. -/
theorem fiberTransport_of_tube (V : ℝ → ℝ → Submodule ℂ E)
    (q : ∀ α δ : ℝ, 1 ≤ α → Form (V α δ))
    (hcut : TubeCutoff V q) (hlift : TubeLift V q r) : FiberTransport r :=
  fiberTransport_of_hardNumberTransport (hardNumberTransport_of_tube V q hcut hlift)

end ExcitationLowerBound
