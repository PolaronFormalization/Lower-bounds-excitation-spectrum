module

public import StrongCoupling.Analysis.Riesz.Homogeneous
public import StrongCoupling.Analysis.Sobolev.Orthogonal
public import StrongCoupling.Analysis.Sobolev.ReflectionIntegral

/-!
# Dirichlet energy under polarization

The orthogonal action on first derivatives preserves their sum of squares.
Combining the contributions of both half-spaces yields equality of kinetic
energies.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2
open StrongCoupling.Analysis.Riesz

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open Classical
open MeasureTheory Filter Set
open scoped InnerProductSpace
namespace StrongCoupling.Analysis.Sobolev

lemma halfSpacePolarization_reflected_pair_sum (n : ℝ³)
    (hn : ‖n‖ = 1) (b : ℝ) (u : ℝ³ → ℝ)
    (x : ℝ³) :
    halfSpacePolarization n b u x + halfSpacePolarization n b u (halfSpaceReflection n b x) =
      u x + u (halfSpaceReflection n b x) := by
  by_cases hx : x ∈ affinePositiveHalfSpace n b
  · have hs := (halfSpaceReflection_mem_negative_iff n hn b x).mpr hx
    have hnot : halfSpaceReflection n b x ∉ affinePositiveHalfSpace n b := by
      change ¬ b < inner ℝ n (halfSpaceReflection n b x)
      change inner ℝ n (halfSpaceReflection n b x) < b at hs
      linarith
    simp only [halfSpacePolarization, ite_eq_left hx, ite_eq_right hnot,
      halfSpaceReflection_involutive n b x]
    rw [min_comm]
    exact max_add_min _ _
  · by_cases hs : halfSpaceReflection n b x ∈ affinePositiveHalfSpace n b
    · simp only [halfSpacePolarization, ite_eq_right hx, ite_eq_left hs,
        halfSpaceReflection_involutive n b x]
      rw [max_comm]
      exact min_add_max _ _
    · have hplane : x ∈ affineReflectionPlane n b := by
        have hneg : x ∉ affineNegativeHalfSpace n b :=
          fun h => hs ((halfSpaceReflection_mem_positive_iff n hn b x).mpr h)
        change ¬ b < inner ℝ n x at hx
        change ¬ inner ℝ n x < b at hneg
        change inner ℝ n x = b
        linarith
      have hfix := (halfSpaceReflection_fixed_iff n hn b x).mpr hplane
      rw [hfix]
      simp [halfSpacePolarization, hx, hfix]

private lemma normal_eq_affine_zero (n x : ℝ³) :
    halfSpaceReflection n 0 x = normalReflection n x := by
  simp only [halfSpaceReflection_apply, zero_smul, sub_zero, add_zero]

/-- Reflection exchanges the two complementary polarized graph elements. This equality of
H¹ elements is proved through their zeroth classes. -/
theorem normalPolarization_reflection (n : ℝ³)
    (hn : ‖n‖ = 1) (u : RealWeakSpace 1) :
    realOrthogonalIsometry (normalReflection n) (normalPolarization n hn u) =
      u + realOrthogonalIsometry (normalReflection n) u - normalPolarization n hn u := by
  let R := realOrthogonalIsometry (normalReflection n)
  let P := normalPolarization n hn u
  let U := normalReflection n
  have hp := normalPolarization_zeroth_ae n hn u
  have hpr := (U.measurePreserving).quasiMeasurePreserving.ae hp
  have he : RealWeakSpace.toComplex (R P) =
      RealWeakSpace.toComplex (u + R u - P) := by
    apply weakSpace_zeroth_injective 1
    apply Lp.ext
    have hRP : (R P).val (MultiIndex.zero 1) =ᵐ[volume]
        fun x => P.val (MultiIndex.zero 1) (U x) := by
      rw [realOrthogonalIsometry_zero]
      exact orthogonalPullback_ae U _
    have hRu : (R u).val (MultiIndex.zero 1) =ᵐ[volume]
        fun x => u.val (MultiIndex.zero 1) (U x) := by
      rw [realOrthogonalIsometry_zero]
      exact orthogonalPullback_ae U _
    filter_upwards [hRP, hRu, hp, hpr,
      Lp.coeFn_sub (u.val (MultiIndex.zero 1) + (R u).val (MultiIndex.zero 1))
        (P.val (MultiIndex.zero 1)),
      Lp.coeFn_add (u.val (MultiIndex.zero 1)) ((R u).val (MultiIndex.zero 1)),
      RealWeakSpace.coordinate_ae_real u (MultiIndex.zero 1),
      (U.measurePreserving).quasiMeasurePreserving.ae
        (RealWeakSpace.coordinate_ae_real u (MultiIndex.zero 1))]
        with x hRP hRu hp hpr hs ht hi hj
    change (R P).val (MultiIndex.zero 1) x =
      (u.val (MultiIndex.zero 1) + (R u).val (MultiIndex.zero 1) -
        P.val (MultiIndex.zero 1)) x
    simp only [Pi.sub_apply, Pi.add_apply] at hs ht
    change P.val (MultiIndex.zero 1) (U x) = _ at hpr
    rw [hs, ht, hRP, hRu, hp, hpr]
    have hv : u.val (MultiIndex.zero 1) x =
        ((u.val (MultiIndex.zero 1) x).re : ℂ) := by
      apply Complex.ext <;> simp [hi]
    have hw : u.val (MultiIndex.zero 1) (U x) =
        ((u.val (MultiIndex.zero 1) (U x)).re : ℂ) := by
      apply Complex.ext <;> simp [hj]
    have hsum := congrArg (fun r : ℝ => (r : ℂ))
      (halfSpacePolarization_reflected_pair_sum n hn 0
        (fun y => (u.val (MultiIndex.zero 1) y).re) x)
    simp only [Complex.ofReal_add, normal_eq_affine_zero] at hsum
    rw [hv, hw]
    linear_combination hsum
  exact Subtype.ext (congrArg (fun g : WeakSpace 1 => g.val) he)

private def gradientEnergy (g : RealWeakSpace 1) : ℝ :=
  ∑ j : Fin 3, ‖g.val (firstIndex j)‖ ^ 2

private def gradientDensity (g : RealWeakSpace 1) (x : ℝ³) : ℝ :=
  ∑ j : Fin 3, ‖g.val (firstIndex j) x‖ ^ 2

private lemma gradientDensity_integrable (g : RealWeakSpace 1) :
    Integrable (gradientDensity g) volume := by
  unfold gradientDensity
  apply integrable_finsetSum Finset.univ
  intro j _
  exact (memLp_two_iff_integrable_sq_norm
    (Lp.aestronglyMeasurable (g.val (firstIndex j)))).mp
      (Lp.memLp (g.val (firstIndex j)))

private lemma gradientEnergy_eq_integral (g : RealWeakSpace 1) :
    gradientEnergy g = ∫ x, gradientDensity g x := by
  unfold gradientEnergy gradientDensity
  rw [integral_finsetSum _ (fun j _ =>
    (memLp_two_iff_integrable_sq_norm
      (Lp.aestronglyMeasurable (g.val (firstIndex j)))).mp
        (Lp.memLp (g.val (firstIndex j))))]
  apply Finset.sum_congr rfl
  intro j _
  exact MathPhys.L2.norm_sq (𝕜 := ℂ) _

lemma realOrthogonal_gradient_energy
    (U : ℝ³ ≃ₗᵢ[ℝ] ℝ³)
    (u : RealWeakSpace 1) :
    (∑ j : Fin 3, ‖(realOrthogonalIsometry U u).val (firstIndex j)‖ ^ 2) =
      ∑ j : Fin 3, ‖u.val (firstIndex j)‖ ^ 2 := by
  simp_rw [realOrthogonalIsometry_first]
  rw [l2_sum_norm_sq_orthogonal_gradient_mix]
  apply Finset.sum_congr rfl
  intro j _
  rw [(orthogonalPullback U).norm_map]

theorem normalPolarization_gradient_energy (n : ℝ³)
    (hn : ‖n‖ = 1) (u : RealWeakSpace 1) :
    (∑ j : Fin 3, ‖(normalPolarization n hn u).val (firstIndex j)‖ ^ 2) =
      ∑ j : Fin 3, ‖u.val (firstIndex j)‖ ^ 2 := by
  let R := realOrthogonalIsometry (normalReflection n)
  let P := normalPolarization n hn u
  let C := u + R u - P
  let M := latticeMax u (R u)
  let m := latticeMin u (R u)
  have hsum : u + R u = M + m := by
    dsimp only [M, m, latticeMax, latticeMin]
    abel
  have hC : R P = C := normalPolarization_reflection n hn u
  have hcoords (β : MultiIndex 1) : C.val β =ᵐ[volume]
      fun x => M.val β x + m.val β x - P.val β x := by
    have he : C.val β = M.val β + m.val β - P.val β := by
      change (u + R u - P).val β = _
      rw [hsum]
      rfl
    rw [he]
    filter_upwards [Lp.coeFn_sub (M.val β + m.val β) (P.val β),
      Lp.coeFn_add (M.val β) (m.val β)] with x hs ht
    simp only [Pi.sub_apply, Pi.add_apply] at hs ht
    rw [hs, ht]
  have hpoint : ∀ᵐ x ∂volume,
      gradientDensity P x + gradientDensity C x = gradientDensity u x + gradientDensity (R u) x := by
    have hall : ∀ᵐ x ∂volume, ∀ j : Fin 3,
        P.val (firstIndex j) x =
          (if x ∈ positiveNormalHalfSpace n then M.val (firstIndex j) x
            else m.val (firstIndex j) x) ∧
        C.val (firstIndex j) x = M.val (firstIndex j) x +
          m.val (firstIndex j) x - P.val (firstIndex j) x := by
      rw [ae_all_iff]
      intro j
      filter_upwards [normalPolarization_coordinate_ae n hn u (firstIndex j),
        hcoords (firstIndex j)] with x hp hc
      exact ⟨hp, hc⟩
    filter_upwards [hall, latticeMaxMin_gradient_energy_ae u (R u)] with x hx he
    change gradientDensity M x + gradientDensity m x =
      gradientDensity u x + gradientDensity (R u) x at he
    rw [← he]
    unfold gradientDensity
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [(hx j).2, (hx j).1]
    split_ifs <;> simp
    ring
  have hi := integral_congr_ae hpoint
  rw [integral_add (gradientDensity_integrable P) (gradientDensity_integrable C),
    integral_add (gradientDensity_integrable u) (gradientDensity_integrable (R u)),
    ← gradientEnergy_eq_integral, ← gradientEnergy_eq_integral,
    ← gradientEnergy_eq_integral, ← gradientEnergy_eq_integral] at hi
  have hRP : gradientEnergy (R P) = gradientEnergy P :=
    realOrthogonal_gradient_energy (normalReflection n) P
  have hRu : gradientEnergy (R u) = gradientEnergy u :=
    realOrthogonal_gradient_energy (normalReflection n) u
  rw [hC] at hRP
  change gradientEnergy P = gradientEnergy u
  linarith

theorem normalPolarization_gradientNorm (n : ℝ³)
    (hn : ‖n‖ = 1) (u : RealWeakSpace 1) :
    gradientNorm (RealWeakSpace.toComplex (normalPolarization n hn u)) =
      gradientNorm (RealWeakSpace.toComplex u) := by
  unfold gradientNorm
  congr 1
  exact normalPolarization_gradient_energy n hn u

end StrongCoupling.Analysis.Sobolev

end
