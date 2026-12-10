module

public import MathPhys.Analysis.Fourier.Physical
public import StrongCoupling.Analysis.Riesz.Representation
public import StrongCoupling.Analysis.Sobolev
public import StrongCoupling.Analysis.Sobolev.IntegrableFourier
public import StrongCoupling.Analysis.Sobolev.InverseDerivatives

/-!
# Classical representatives of weak derivatives and smooth functions

An Hʳ⁺² function has a Cʳ representative whose derivatives through order r
vanish at infinity. If every Sobolev order is available, one representative
works at all orders.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2
open StrongCoupling.Analysis.Riesz

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open MeasureTheory Filter
open scoped ContDiff Topology
namespace StrongCoupling.Analysis.Sobolev

def fourierCoordinateWord (w : List (Fin 3)) (k : ℝ³) : ℂ :=
  (w.map (fun j => Complex.I * (k j : ℂ))).prod

@[simp] lemma fourierCoordinateWord_nil (k : ℝ³) :
    fourierCoordinateWord [] k = 1 := rfl

@[simp] lemma fourierCoordinateWord_cons (j : Fin 3) (w : List (Fin 3))
    (k : ℝ³) :
    fourierCoordinateWord (j :: w) k = Complex.I * (k j : ℂ) * fourierCoordinateWord w k := rfl

lemma continuous_fourierCoordinateWord (w : List (Fin 3)) : Continuous (fourierCoordinateWord w) := by
  induction w with
  | nil => exact continuous_const
  | cons j w ih =>
    change Continuous (fun k : ℝ³ =>
      Complex.I * (k j : ℂ) * fourierCoordinateWord w k)
    have hc : Continuous (fun k : ℝ³ => Complex.I * (k j : ℂ)) := by fun_prop
    exact hc.mul ih

lemma norm_fourierCoordinateWord_le (w : List (Fin 3)) (k : ℝ³) :
    ‖fourierCoordinateWord w k‖ ≤ ‖k‖ ^ w.length := by
  induction w with
  | nil => simp
  | cons j w ih =>
    rw [fourierCoordinateWord_cons, norm_mul, norm_mul, Complex.norm_I,
      one_mul, Complex.norm_real, List.length_cons, pow_succ]
    exact (mul_le_mul (PiLp.norm_apply_le k j) ih (norm_nonneg _) (norm_nonneg k)).trans_eq
      (mul_comm _ _)

lemma integrable_fourierCoordinateWord_normMoment (w : List (Fin 3)) (p : ℕ)
    (f : ℝ³ → ℂ) (hf : Integrable f volume)
    (hm : Integrable (fun k => ‖k‖ ^ (w.length + p) * ‖f k‖) volume) :
    Integrable (fun k => ‖k‖ ^ p * ‖fourierCoordinateWord w k * f k‖) volume := by
  have hmeas : AEStronglyMeasurable
      (fun k => ‖k‖ ^ p * ‖fourierCoordinateWord w k * f k‖) volume :=
    (continuous_norm.pow p).aestronglyMeasurable.mul
      ((continuous_fourierCoordinateWord w).aestronglyMeasurable.mul hf.aestronglyMeasurable).norm
  apply hm.mono' hmeas
  exact Eventually.of_forall (fun k => by
    change ‖‖k‖ ^ p * ‖fourierCoordinateWord w k * f k‖‖ ≤ ‖k‖ ^ (w.length + p) * ‖f k‖
    rw [Real.norm_of_nonneg (by positivity), norm_mul]
    calc
      _ ≤ ‖k‖ ^ p * (‖k‖ ^ w.length * ‖f k‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (norm_fourierCoordinateWord_le w k) (norm_nonneg _))
          (pow_nonneg (norm_nonneg _) _)
      _ = _ := by rw [pow_add]; ring)

lemma integrable_fourierCoordinateWord (w : List (Fin 3))
    (f : ℝ³ → ℂ) (hf : Integrable f volume)
    (hm : Integrable (fun k => ‖k‖ ^ w.length * ‖f k‖) volume) :
    Integrable (fun k => fourierCoordinateWord w k * f k) volume := by
  have hi := integrable_fourierCoordinateWord_normMoment w 0 f hf (by simpa using hm)
  have hword : AEStronglyMeasurable (fourierCoordinateWord w)
      (volume : Measure ℝ³) :=
    (continuous_fourierCoordinateWord w).aestronglyMeasurable
  have hmeas : AEStronglyMeasurable
      (fun k : ℝ³ => fourierCoordinateWord w k * f k)
      (volume : Measure ℝ³) :=
    hword.mul hf.aestronglyMeasurable
  apply (integrable_norm_iff (μ := (volume : Measure ℝ³)) hmeas).mp
  simpa only [pow_zero, one_mul] using hi

/-- Repeated ordinary coordinate differentiation has precisely the ordered physical
frequency product. Differentiability of the intermediate inverses is proved from moments. -/
theorem coordinateWordDerivative_inverseFourierIntegral (w : List (Fin 3))
    (f : ℝ³ → ℂ) (hf : Integrable f volume)
    (hm : ∀ p : ℕ, p ≤ w.length → Integrable (fun k => ‖k‖ ^ p * ‖f k‖) volume) :
    coordinateWordDerivative w (inverseFourierIntegral f) =
      inverseFourierIntegral (fun k => fourierCoordinateWord w k * f k) := by
  induction w generalizing f with
  | nil => simp [coordinateWordDerivative, ContDiff.orderedDirectionalDerivative]
  | cons j w ih =>
    have hmt : ∀ p : ℕ, p ≤ w.length → Integrable (fun k => ‖k‖ ^ p * ‖f k‖) volume :=
      fun p hp => hm p (by simp only [List.length_cons]; omega)
    have ht := ih f hf hmt
    have hreg : ContDiff ℝ (j :: w).length (inverseFourierIntegral f) :=
      inverseFourierIntegral_contDiff _ f hm
    have htail : ContDiff ℝ 1
        (inverseFourierIntegral (fun k => fourierCoordinateWord w k * f k)) := by
      rw [← ht]
      exact coordinateWordDerivative_contDiff hreg w 1 (by simp)
    have hi := integrable_fourierCoordinateWord w f hf (hmt w.length le_rfl)
    have hi1 : Integrable (fun k => ‖k‖ * ‖fourierCoordinateWord w k * f k‖) volume := by
      simpa only [pow_one] using integrable_fourierCoordinateWord_normMoment w 1 f hf
        (hm (w.length + 1) (by simp))
    change (fun x => fderiv ℝ (coordinateWordDerivative w (inverseFourierIntegral f)) x
      (axis j)) = _
    rw [ht]
    funext x
    rw [← ((htail.differentiable (by norm_num)) x).lineDeriv_eq_fderiv,
      lineDeriv_inverseFourierIntegral _ hi hi1]
    apply congrArg (fun q : ℝ³ → ℂ => inverseFourierIntegral q x)
    funext k
    rw [fourierCoordinateWord_cons]
    ring

theorem coordinateWordDerivative_inverse_continuous_vanishes (w : List (Fin 3))
    (f : ℝ³ → ℂ) (hf : Integrable f volume)
    (hm : ∀ p : ℕ, p ≤ w.length → Integrable (fun k => ‖k‖ ^ p * ‖f k‖) volume) :
    Continuous (coordinateWordDerivative w (inverseFourierIntegral f)) ∧
      Tendsto (coordinateWordDerivative w (inverseFourierIntegral f))
        (cocompact ℝ³) (𝓝 0) := by
  rw [coordinateWordDerivative_inverseFourierIntegral w f hf hm]
  exact inverseFourierIntegral_continuous_vanishes _
    (integrable_fourierCoordinateWord w f hf (hm w.length le_rfl))

lemma fourierCoordinateWord_sobolev {m : ℕ} (β : MultiIndex m)
    (k : ℝ³) : fourierCoordinateWord β.word k = fourierMonomial β k := by
  simp [fourierCoordinateWord, MultiIndex.word, fourierMonomial,
    Fin.prod_univ_three, mul_assoc]

/-- The chosen classical representative is always the positive-phase inverse integral. -/
def classicalRepresentative {m : ℕ} (g : WeakSpace m) :
    ℝ³ → ℂ :=
  inverseFourierIntegral ((physicalFourier ℝ³ ℂ) (g.val (MultiIndex.zero m)))

/-- Each derivative of order at most r has a continuous vanishing representative,
and this is the ordinary derivative of the single chosen classical representative. -/
theorem classicalRepresentative_derivative {r : ℕ} (g : WeakSpace (r + 2))
    (β : MultiIndex (r + 2)) (hβ : β.degree ≤ r) :
    Continuous (coordinateWordDerivative β.word (classicalRepresentative g)) ∧
      Tendsto (coordinateWordDerivative β.word (classicalRepresentative g))
        (cocompact ℝ³) (𝓝 0) ∧
      coordinateWordDerivative β.word (classicalRepresentative g)
        =ᵐ[volume] (g.val β : ℝ³ → ℂ) := by
  let F := (physicalFourier ℝ³ ℂ) (g.val (MultiIndex.zero (r + 2)))
  have hF : Integrable F volume := by
    apply (integrable_norm_iff (Lp.memLp F).aestronglyMeasurable).mp
    simpa only [pow_zero, one_mul] using integrable_fourier_norm_moment (Nat.zero_le r) g
  have hm : ∀ p : ℕ, p ≤ β.word.length → Integrable (fun k => ‖k‖ ^ p * ‖F k‖) volume := by
    intro p hp
    exact integrable_fourier_norm_moment ((hp.trans_eq β.word_length).trans hβ) g
  have hcv := coordinateWordDerivative_inverse_continuous_vanishes β.word F hF hm
  refine ⟨hcv.1, hcv.2, ?_⟩
  change coordinateWordDerivative β.word (inverseFourierIntegral F) =ᵐ[volume] _
  rw [coordinateWordDerivative_inverseFourierIntegral β.word F hF hm]
  have he : (fun k => fourierCoordinateWord β.word k * F k) =
      (fun k => fourierMonomial β k * F k) :=
    funext (fun k => by rw [fourierCoordinateWord_sobolev])
  rw [he]
  have hi : Integrable (fun k => fourierMonomial β k * F k) volume := by
    rw [← he]
    exact integrable_fourierCoordinateWord β.word F hF (hm β.word.length le_rfl)
  have h2 : MemLp (fun k => fourierMonomial β k * F k) 2 volume :=
    memLp_fourierMonomial g β
  have hclass : h2.toLp (fun k => fourierMonomial β k * F k) =
      (physicalFourier ℝ³ ℂ) (g.val β) := by
    apply Lp.ext
    exact h2.coeFn_toLp.trans (weakSpace_fourier_ae g β).symm
  have hrep := inverseFourierIntegral_compat _ hi h2
  rw [hclass, LinearIsometryEquiv.symm_apply_apply] at hrep
  exact hrep

theorem classicalRepresentative_contDiff {r : ℕ} (g : WeakSpace (r + 2)) :
    ContDiff ℝ r (classicalRepresentative g) :=
  inverseFourierIntegral_contDiff r _
    (fun _ hp => integrable_fourier_norm_moment hp g)

theorem classicalRepresentative_ae {r : ℕ} (g : WeakSpace (r + 2)) :
    classicalRepresentative g =ᵐ[volume]
      (g.val (MultiIndex.zero (r + 2)) : ℝ³ → ℂ) := by
  have hi : Integrable ((physicalFourier ℝ³ ℂ) (g.val (MultiIndex.zero (r + 2)))) volume := by
    apply (integrable_norm_iff (Lp.memLp _).aestronglyMeasurable).mp
    simpa only [pow_zero, one_mul] using integrable_fourier_norm_moment (Nat.zero_le r) g
  have he := inverseFourierIntegral_compat _ hi
    (Lp.memLp ((physicalFourier ℝ³ ℂ) (g.val (MultiIndex.zero (r + 2)))))
  rw [Lp.toLp_coeFn, LinearIsometryEquiv.symm_apply_apply] at he
  exact he

end StrongCoupling.Analysis.Sobolev

end

section

open MeasureTheory Filter Set
open scoped Topology ContDiff
namespace StrongCoupling.Analysis.Sobolev

theorem exists_smooth_representative_of_all_sobolev_orders (u : L²₃)
    (hreg : ∀ m : ℕ, ∃ g : WeakSpace m, g.val (MultiIndex.zero m) = u) :
    ∃ φ : ℝ³ → ℂ,
      φ =ᵐ[volume] (u : ℝ³ → ℂ) ∧ ContDiff ℝ ∞ φ ∧
      ∀ w : List (Fin 3), Continuous (coordinateWordDerivative w φ) ∧
        Tendsto (coordinateWordDerivative w φ) (cocompact ℝ³) (𝓝 0) ∧
        Bornology.IsBounded (range (coordinateWordDerivative w φ)) := by
  let F : L²₃ := (physicalFourier ℝ³ ℂ) u
  let φ : ℝ³ → ℂ := inverseFourierIntegral F
  have hmoment (r j : ℕ) (hjr : j ≤ r) :
      Integrable (fun k => ‖k‖ ^ j * ‖F k‖) volume := by
    obtain ⟨g, hg⟩ := hreg (r + 2)
    have hi := integrable_fourier_norm_moment hjr g
    rw [hg] at hi
    exact hi
  have hFnorm : Integrable (fun k => ‖F k‖) volume := by
    simpa only [pow_zero, one_mul] using hmoment 0 0 le_rfl
  have hF : Integrable F volume := (integrable_norm_iff (Lp.aestronglyMeasurable F)).mp hFnorm
  have hφae : φ =ᵐ[volume] (u : ℝ³ → ℂ) := by
    obtain ⟨g, hg⟩ := hreg 2
    have ha := classicalRepresentative_ae (r := 0) g
    change inverseFourierIntegral ((physicalFourier ℝ³ ℂ) (g.val (MultiIndex.zero 2)))
      =ᵐ[volume] (g.val (MultiIndex.zero 2) : ℝ³ → ℂ) at ha
    rw [hg] at ha
    exact ha
  have hφsmooth : ContDiff ℝ ∞ φ := by
    apply contDiff_infty.mpr
    intro r
    exact inverseFourierIntegral_contDiff r F (fun j hj => hmoment r j hj)
  refine ⟨φ, hφae, hφsmooth, ?_⟩
  intro w
  have hm : ∀ j : ℕ, j ≤ w.length → Integrable (fun k => ‖k‖ ^ j * ‖F k‖) volume :=
    fun j hj => hmoment w.length j hj
  have hc := coordinateWordDerivative_inverse_continuous_vanishes w F hF hm
  refine ⟨hc.1, hc.2, ?_⟩
  change Bornology.IsBounded (range (coordinateWordDerivative w (inverseFourierIntegral F)))
  rw [coordinateWordDerivative_inverseFourierIntegral w F hF hm]
  exact inverseFourierIntegral_bounded _ (integrable_fourierCoordinateWord w F hF (hm w.length le_rfl))

/-- The previously chosen continuous representative acquires all regularity
and decay; no replacement of its pointwise values is needed. -/
theorem continuous_representative_smooth_of_all_sobolev_orders (u : L²₃)
    (hreg : ∀ m : ℕ, ∃ g : WeakSpace m, g.val (MultiIndex.zero m) = u)
    {φ : ℝ³ → ℂ} (hφ : Continuous φ)
    (hφae : φ =ᵐ[volume] (u : ℝ³ → ℂ)) :
    ContDiff ℝ ∞ φ ∧ ∀ w : List (Fin 3), Continuous (coordinateWordDerivative w φ) ∧
      Tendsto (coordinateWordDerivative w φ) (cocompact ℝ³) (𝓝 0) ∧
      Bornology.IsBounded (range (coordinateWordDerivative w φ)) := by
  obtain ⟨ψ, hψae, hψ, hwords⟩ := exists_smooth_representative_of_all_sobolev_orders u hreg
  have he : φ = ψ := (Continuous.ae_eq_iff_eq volume hφ hψ.continuous).mp (hφae.trans hψae.symm)
  rw [he]
  exact ⟨hψ, hwords⟩

end StrongCoupling.Analysis.Sobolev

end
