module

public import MathPhys.Analysis.Fourier.Physical
public import StrongCoupling.Analysis.Riesz.Representation
public import StrongCoupling.Analysis.Sobolev
public import StrongCoupling.Analysis.Sobolev.CoulombFourier
public import StrongCoupling.Analysis.Sobolev.CoulombMoments
public import StrongCoupling.Analysis.Sobolev.HigherIntegrability
public import StrongCoupling.Analysis.Sobolev.Representatives

/-!
# Continuous bounded derivatives of Coulomb potentials
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2
open StrongCoupling.Analysis.Riesz

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open MeasureTheory
open scoped ContDiff
namespace StrongCoupling.Analysis.Sobolev

/-- The Coulomb potential of an Hᵐ density in L¹ ∩ L³ belongs to Cᵐ. -/
theorem coulombPotential_contDiff_of_sobolev {m : ℕ} (g : WeakSpace m)
    (h1 : Integrable (g.val (MultiIndex.zero m)) volume)
    (h3 : MemLp (g.val (MultiIndex.zero m)) 3 volume) :
    ContDiff ℝ m (coulombPotential (g.val (MultiIndex.zero m))) := by
  let ρ : ℝ³ → ℂ := g.val (MultiIndex.zero m)
  let w : ℝ³ → ℂ :=
    fun k => ((‖k‖⁻¹) ^ 2 : ℝ) • fourierIntegral ρ k
  have hm : ∀ j : ℕ, j ≤ m → Integrable (fun k => ‖k‖ ^ j * ‖w k‖) volume := by
    intro j hj
    exact integrable_coulombFourier_norm_moment hj g h1
  have hreg : ContDiff ℝ m (inverseFourierIntegral w) :=
    inverseFourierIntegral_contDiff m w hm
  have he : coulombPotential ρ = fun x => (4 * Real.pi : ℝ) •
      inverseFourierIntegral w x := by
    funext x
    exact coulombPotential_eq_fourierInvIntegral ρ h1 (Lp.memLp _) h3 x
  rw [he]
  exact hreg.const_smul (4 * Real.pi : ℝ)

end StrongCoupling.Analysis.Sobolev

end

section

open MeasureTheory Filter
open scoped Topology
namespace StrongCoupling.Analysis.Sobolev

private lemma inverseFourierIntegral_real_smul (c : ℝ)
    (f : ℝ³ → ℂ) (x : ℝ³) :
    inverseFourierIntegral (fun k => c • f k) x =
      c • inverseFourierIntegral f x := by
  unfold inverseFourierIntegral fourierIntegral
  have he (k : ℝ³) :
      fourierPhase (-x) k • (c • f k) =
        c • (fourierPhase (-x) k • f k) := smul_comm _ _ _
  simp_rw [he, MeasureTheory.integral_smul]
  exact smul_comm _ _ _

/-- All ordinary coordinate derivatives are the inverse integrals
of their exact physical Fourier monomials. -/
theorem coulombPotential_coordinateWordDerivative {m : ℕ} (g : WeakSpace m)
    (h1 : Integrable (g.val (MultiIndex.zero m)) volume)
    (h3 : MemLp (g.val (MultiIndex.zero m)) 3 volume)
    (β : MultiIndex m) :
    coordinateWordDerivative β.word
      (coulombPotential (g.val (MultiIndex.zero m))) =
      inverseFourierIntegral (fun k => fourierMonomial β k *
        ((4 * Real.pi : ℝ) • (((‖k‖⁻¹) ^ 2 : ℝ) •
          fourierIntegral (g.val (MultiIndex.zero m)) k))) := by
  let ρ : ℝ³ → ℂ := g.val (MultiIndex.zero m)
  let w : ℝ³ → ℂ :=
    fun k => ((‖k‖⁻¹) ^ 2 : ℝ) • fourierIntegral ρ k
  let b : ℝ³ → ℂ := fun k => (4 * Real.pi : ℝ) • w k
  have hw : Integrable w volume :=
    integrable_inverse_sq_fourierIntegral ρ h1 (Lp.memLp _)
  have hb : Integrable b volume := by
    simpa only [b, Complex.real_smul] using
      (hw.const_mul (((4 * Real.pi : ℝ) : ℂ)))
  have hm : ∀ j : ℕ, j ≤ m → Integrable (fun k => ‖k‖ ^ j * ‖b k‖) volume := by
    intro j hj
    have h := (integrable_coulombFourier_norm_moment hj g h1).const_mul (4 * Real.pi : ℝ)
    convert h using 1
    funext k
    change ‖k‖ ^ j * ‖(4 * Real.pi : ℝ) • w k‖ =
      (4 * Real.pi : ℝ) * (‖k‖ ^ j * ‖w k‖)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 4 * Real.pi)]
    ring
  have he : coulombPotential ρ = inverseFourierIntegral b := by
    funext x
    rw [coulombPotential_eq_fourierInvIntegral ρ h1 (Lp.memLp _) h3 x]
    exact (inverseFourierIntegral_real_smul (4 * Real.pi) w x).symm
  rw [he]
  have hmβ : ∀ j : ℕ, j ≤ β.word.length →
      Integrable (fun k => ‖k‖ ^ j * ‖b k‖) volume := by
    intro j hj
    exact hm j ((hj.trans_eq β.word_length).trans β.property)
  rw [coordinateWordDerivative_inverseFourierIntegral β.word b hb hmβ]
  congr 1
  funext k
  rw [fourierCoordinateWord_sobolev]

/-- Hʳ⁺² regularity of the density implies the L³ hypothesis. -/
theorem coulombPotential_contDiff_of_highSobolev {r : ℕ}
    (g : WeakSpace (r + 2))
    (h1 : Integrable (g.val (MultiIndex.zero (r + 2))) volume) :
    ContDiff ℝ (r + 2)
      (coulombPotential (g.val (MultiIndex.zero (r + 2)))) :=
  coulombPotential_contDiff_of_sobolev g h1 (sobolevHighOrder_memLp_three g)

end StrongCoupling.Analysis.Sobolev

end

section

open MeasureTheory Filter
open scoped Topology
namespace StrongCoupling.Analysis.Sobolev

private lemma integrable_coulombDerivativeSymbol {m : ℕ} (g : WeakSpace m)
    (h1 : Integrable (g.val (MultiIndex.zero m)) volume)
    (β : MultiIndex m) :
    Integrable (fun k => fourierMonomial β k *
      ((4 * Real.pi : ℝ) • (((‖k‖⁻¹) ^ 2 : ℝ) • fourierIntegral
        (g.val (MultiIndex.zero m)) k))) volume := by
  have hi := (integrable_coulombFourier_monomial g h1 β).const_mul
    (((4 * Real.pi : ℝ) : ℂ))
  apply hi.congr
  exact Eventually.of_forall (fun k => by
    change (((4 * Real.pi : ℝ) : ℂ)) * (fourierMonomial β k *
      (((‖k‖⁻¹) ^ 2 : ℝ) • fourierIntegral
        (g.val (MultiIndex.zero m)) k)) = _
    simp only [Complex.real_smul]
    ring)

/-- Each classical Coulomb derivative is continuous and vanishes
at infinity, on the spatial representative. -/
theorem coulombPotential_derivative_continuous_vanishes {m : ℕ}
    (g : WeakSpace m)
    (h1 : Integrable (g.val (MultiIndex.zero m)) volume)
    (h3 : MemLp (g.val (MultiIndex.zero m)) 3 volume)
    (β : MultiIndex m) :
    Continuous (coordinateWordDerivative β.word
      (coulombPotential (g.val (MultiIndex.zero m)))) ∧
    Tendsto (coordinateWordDerivative β.word
      (coulombPotential (g.val (MultiIndex.zero m))))
      (cocompact ℝ³) (𝓝 0) := by
  rw [coulombPotential_coordinateWordDerivative g h1 h3 β]
  exact inverseFourierIntegral_continuous_vanishes _
    (integrable_coulombDerivativeSymbol g h1 β)

/-- The L¹ and Hᵐ norms control all derivatives through order m uniformly. -/
theorem exists_coulombPotential_derivative_bound (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : WeakSpace m),
      ∀ _h1 : Integrable (g.val (MultiIndex.zero m)) volume,
      ∀ _h3 : MemLp (g.val (MultiIndex.zero m)) 3 volume,
      ∀ (β : MultiIndex m) (x : ℝ³),
      ‖coordinateWordDerivative β.word
        (coulombPotential (g.val (MultiIndex.zero m))) x‖ ≤
      C * ((∫ y, ‖g.val (MultiIndex.zero m) y‖) + ‖g‖) := by
  obtain ⟨B, hB, hb⟩ := exists_coulombFourier_moment_bound m
  let A := dilationAmplitude ℝ³ (2 * Real.pi)
  have hA : 0 ≤ A := Real.rpow_nonneg (by positivity) _
  refine ⟨A * (4 * Real.pi) * B, by positivity, ?_⟩
  intro g h1 h3 β x
  let w : ℝ³ → ℂ := fun k => ((‖k‖⁻¹) ^ 2 : ℝ) •
    fourierIntegral (g.val (MultiIndex.zero m)) k
  let s : ℝ³ → ℂ := fun k =>
    fourierMonomial β k * ((4 * Real.pi : ℝ) • w k)
  have hs : Integrable s volume := integrable_coulombDerivativeSymbol g h1 β
  have hm : Integrable (fun k => ‖k‖ ^ β.degree * ‖w k‖) volume :=
    integrable_coulombFourier_norm_moment β.property g h1
  have hsymbol : (∫ k : ℝ³, ‖s k‖) ≤
      (4 * Real.pi) * ∫ k : ℝ³, ‖k‖ ^ β.degree * ‖w k‖ := by
    rw [← integral_const_mul]
    apply integral_mono hs.norm (hm.const_mul (4 * Real.pi))
    intro k
    change ‖fourierMonomial β k * ((4 * Real.pi : ℝ) • w k)‖ ≤
      (4 * Real.pi) * (‖k‖ ^ β.degree * ‖w k‖)
    rw [norm_mul, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 4 * Real.pi)]
    have hmono : ‖fourierMonomial β k‖ ≤ ‖k‖ ^ β.degree := by
      rw [← fourierCoordinateWord_sobolev]
      simpa only [β.word_length] using norm_fourierCoordinateWord_le β.word k
    nlinarith [mul_le_mul_of_nonneg_right hmono
      (mul_nonneg (by positivity : 0 ≤ 4 * Real.pi) (norm_nonneg (w k)))]
  have hbound := hb β.degree β.property g h1
  change (∫ k : ℝ³, ‖k‖ ^ β.degree * ‖w k‖) ≤
    B * ((∫ y, ‖g.val (MultiIndex.zero m) y‖) + ‖g‖) at hbound
  rw [coulombPotential_coordinateWordDerivative g h1 h3 β]
  have hnorm : ‖inverseFourierIntegral s x‖ ≤ A * ∫ k, ‖s k‖ :=
    inverseFourierIntegral_norm_bound s hs x
  change ‖inverseFourierIntegral s x‖ ≤
    (A * (4 * Real.pi) * B) * ((∫ y, ‖g.val (MultiIndex.zero m) y‖) + ‖g‖)
  calc
    _ ≤ A * (∫ k : ℝ³, ‖s k‖) := hnorm
    _ ≤ A * ((4 * Real.pi) *
        ∫ k : ℝ³, ‖k‖ ^ β.degree * ‖w k‖) :=
      mul_le_mul_of_nonneg_left hsymbol hA
    _ = (A * (4 * Real.pi)) *
        (∫ k : ℝ³, ‖k‖ ^ β.degree * ‖w k‖) := by ring
    _ ≤ (A * (4 * Real.pi)) *
        (B * ((∫ y, ‖g.val (MultiIndex.zero m) y‖) + ‖g‖)) :=
      mul_le_mul_of_nonneg_left hbound (mul_nonneg hA (by positivity))
    _ = _ := by ring

/-- Uniform derivative bounds for Coulomb potentials of integrable Hʳ⁺² densities. -/
theorem exists_coulombPotential_highSobolev_derivative_bound (r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : WeakSpace (r + 2)),
      ∀ _h1 : Integrable (g.val (MultiIndex.zero (r + 2))) volume,
      ∀ (β : MultiIndex (r + 2)) (x : ℝ³),
      ‖coordinateWordDerivative β.word
        (coulombPotential (g.val (MultiIndex.zero (r + 2)))) x‖ ≤
      C * ((∫ y, ‖g.val (MultiIndex.zero (r + 2)) y‖) + ‖g‖) := by
  obtain ⟨C, hC, hc⟩ := exists_coulombPotential_derivative_bound (r + 2)
  exact ⟨C, hC, fun g h1 β x => hc g h1 (sobolevHighOrder_memLp_three g) β x⟩

end StrongCoupling.Analysis.Sobolev

end
