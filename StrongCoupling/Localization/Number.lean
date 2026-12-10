module

public import StrongCoupling.Localization.IMS
public import StrongCoupling.Localization.Profile
public import MathPhys.QFT.Fock.FiniteParticle

/-!
# Smooth number localization on the physical fiber domain

The two linear maps multiply sector n by χ(n/(2 C₀ α²)) and its smooth
complement. The inner vector lies in the hard number window, and the outer
vector is supported above C₀ α². Neither fact requires an assumption on
the support of the input.
-/

@[expose] public section

noncomputable section

open Froehlich.Fiber StrongCoupling.Hamiltonian

namespace StrongCoupling.Localization

def numberPartition (C₀ α : ℝ) : NumberPartition where
  left := ⟨innerWeight C₀ α, fun _ => innerProfile_abs_le _⟩
  right := ⟨outerWeight C₀ α, fun _ => outerProfile_abs_le _⟩
  identity := numberWeights_identity C₀ α

variable (P : Fock.Momentum) (C₀ α : ℝ)

/-- Smooth retention of sectors below 2 C₀ α². -/
def numberInner : energyDomain P →ₗ[ℂ] energyDomain P :=
  (numberPartition C₀ α).left.onDomain P

/-- The complementary localization, vanishing up to C₀ α². -/
def numberOuter : energyDomain P →ₗ[ℂ] energyDomain P :=
  (numberPartition C₀ α).right.onDomain P

theorem numberInner_apply (u : energyDomain P) (n : ℕ) :
    (numberInner P C₀ α u).val n = (innerWeight C₀ α n : ℂ) • u.val n :=
  (numberPartition C₀ α).left.onDomain_apply P u n

theorem numberOuter_apply (u : energyDomain P) (n : ℕ) :
    (numberOuter P C₀ α u).val n = (outerWeight C₀ α n : ℂ) • u.val n :=
  (numberPartition C₀ α).right.onDomain_apply P u n

theorem number_partition_norm (u : energyDomain P) :
    ‖numberInner P C₀ α u‖ ^ 2 + ‖numberOuter P C₀ α u‖ ^ 2 = ‖u‖ ^ 2 :=
  (numberPartition C₀ α).domain_norm_sq P u

theorem numberInner_support (hC₀ : 0 < C₀) (hα : 0 < α)
    (u : energyDomain P) (n : ℕ) (hn : 2 * C₀ * α ^ 2 ≤ (n : ℝ)) :
    (numberInner P C₀ α u).val n = 0 := by
  rw [numberInner_apply, innerWeight_above _ _ hC₀ hα n hn, Complex.ofReal_zero, zero_smul]

theorem numberOuter_support (hC₀ : 0 < C₀) (hα : 0 < α)
    (u : energyDomain P) (n : ℕ) (hn : (n : ℝ) ≤ C₀ * α ^ 2) :
    (numberOuter P C₀ α u).val n = 0 := by
  rw [numberOuter_apply, outerWeight_below _ _ hC₀ hα n hn, Complex.ofReal_zero, zero_smul]

theorem cutoff_numberInner (hC₀ : 0 < C₀) (hα : 0 < α) (u : energyDomain P) :
    Fock.cutoff ⌊2 * C₀ * α ^ 2⌋₊ (numberInner P C₀ α u).val =
      (numberInner P C₀ α u).val := by
  apply lp.ext
  funext n
  rw [Fock.cutoff_apply]
  split_ifs with hn
  · rfl
  · exact (numberInner_support P C₀ α hC₀ hα u n
      ((Nat.floor_lt (by positivity : 0 ≤ 2 * C₀ * α ^ 2)).mp (lt_of_not_ge hn)).le).symm

/-- The smooth partition incurs an error O(α⁻⁴) on any fixed energy window.
One constant works for all total momenta. -/
theorem number_ims (hC₀ : 0 < C₀) (B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : Fock.Momentum) (α : ℝ), 1 ≤ α →
      ∀ u : energyDomain P, ‖u‖ = 1 → (momentumDomainForm α P).diagonal u ≤ B →
      |(momentumDomainForm α P).diagonal (numberInner P C₀ α u) +
        (momentumDomainForm α P).diagonal (numberOuter P C₀ α u) -
        (momentumDomainForm α P).diagonal u| ≤ C * α⁻¹ ^ 4 := by
  obtain ⟨K,hK,hinc⟩ := exists_numberWeights_increment
  let D := K * (2 * C₀)⁻¹ ^ 2 / 2
  have hD : 0 < D := by dsimp only [D]; positivity
  have hR := relativeConstant_nonneg
  refine ⟨D * (|B| + 2 * relativeConstant + 1), by positivity, ?_⟩
  intro P α hα u hu he
  have hpos := zero_lt_one.trans_le hα
  have hdef : 0 < D * α⁻¹ ^ 4 := by positivity
  have hb : ∀ n, |innerWeight C₀ α (n + 1) - innerWeight C₀ α n| ^ 2 +
      |outerWeight C₀ α (n + 1) - outerWeight C₀ α n| ^ 2 ≤ 2 * (D * α⁻¹ ^ 4) := by
    intro n
    apply (hinc C₀ α hC₀ hpos n).trans_eq
    dsimp only [D]
    ring
  apply ((numberPartition C₀ α).ims hdef hb hα P u).trans
  rw [hu, one_pow, mul_one, mul_right_comm D (|B| + 2 * relativeConstant + 1)]
  exact mul_le_mul_of_nonneg_left (by linarith only [he, le_abs_self B]) hdef.le

end StrongCoupling.Localization
