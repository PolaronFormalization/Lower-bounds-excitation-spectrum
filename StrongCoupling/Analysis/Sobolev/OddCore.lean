module

public import MathPhys.Analysis.Fourier.Physical
public import StrongCoupling.Analysis.Sobolev
public import StrongCoupling.Analysis.Sobolev.Reflection
public import StrongCoupling.Analysis.Sobolev.Rotation

/-!
# Odd test approximation and algebraic identities on the smooth core
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open MeasureTheory Filter
open scoped Topology
namespace StrongCoupling.Analysis.Sobolev

lemma ofTest_add (m : ℕ) (φ ψ : Test) :
    ofTest m (Test.add φ ψ) =
      ofTest m φ + ofTest m ψ := by
  apply weakSpace_zeroth_injective m
  change (ofTest m (Test.add φ ψ)).val (MultiIndex.zero m) =
    (ofTest m φ).val (MultiIndex.zero m) +
      (ofTest m ψ).val (MultiIndex.zero m)
  rw [ofTest_zeroth, ofTest_zeroth, ofTest_zeroth]
  apply Lp.ext
  filter_upwards [Test.toLp_ae 2 (Test.add φ ψ),
    Test.toLp_ae 2 φ, Test.toLp_ae 2 ψ,
    Lp.coeFn_add (Test.toLp 2 φ) (Test.toLp 2 ψ)]
    with x ha hφ hψ hs
  simp only [Pi.add_apply] at hs
  rw [ha, hs, hφ, hψ]
  rfl

lemma ofTest_smul (m : ℕ) (c : ℂ) (φ : Test) :
    ofTest m (Test.smul c φ) = c • ofTest m φ := by
  apply weakSpace_zeroth_injective m
  change (ofTest m (Test.smul c φ)).val (MultiIndex.zero m) =
    c • (ofTest m φ).val (MultiIndex.zero m)
  rw [ofTest_zeroth, ofTest_zeroth]
  apply Lp.ext
  filter_upwards [Test.toLp_ae 2 (Test.smul c φ),
    Test.toLp_ae 2 φ, Lp.coeFn_smul c (Test.toLp 2 φ)]
    with x hc hφ hs
  simp only [Pi.smul_apply] at hs
  rw [hc, hs, hφ]
  rfl

def Test.oddify (n : ℝ³)
    (φ : Test) : Test :=
  Test.smul (1 / 2)
    (Test.add φ (Test.smul (-1)
      (Test.compOrthogonal φ (normalReflection n))))

lemma Test.oddify_apply (n : ℝ³)
    (φ : Test) (x : ℝ³) :
    (φ.oddify n).val x = (1 / 2 : ℂ) * (φ.val x - φ.val (normalReflection n x)) := by
  change (1 / 2 : ℂ) * (φ.val x + (-1 : ℂ) * φ.val (normalReflection n x)) = _
  ring

lemma Test.oddify_odd (n : ℝ³)
    (φ : Test) (x : ℝ³) :
    (φ.oddify n).val (normalReflection n x) = -(φ.oddify n).val x := by
  have hs : normalReflection n (normalReflection n x) = x :=
    Submodule.reflection_reflection _ x
  rw [oddify_apply, oddify_apply, hs]
  ring

lemma ofTest_oddify (n : ℝ³)
    (φ : Test) :
    ofTest 1 (φ.oddify n) = (1 / 2 : ℂ) •
      (ofTest 1 φ -
        orthogonalIsometry (normalReflection n) (ofTest 1 φ)) := by
  rw [orthogonalIsometry_test]
  apply weakSpace_zeroth_injective 1
  change (ofTest 1 (φ.oddify n)).val (MultiIndex.zero 1) =
    (1 / 2 : ℂ) • ((ofTest 1 φ).val (MultiIndex.zero 1) -
      (ofTest 1
        (Test.compOrthogonal φ (normalReflection n))).val (MultiIndex.zero 1))
  rw [ofTest_zeroth, ofTest_zeroth, ofTest_zeroth]
  apply Lp.ext
  filter_upwards [Test.toLp_ae 2 (φ.oddify n),
    Test.toLp_ae 2 φ,
    Test.toLp_ae 2 (Test.compOrthogonal φ (normalReflection n)),
    Lp.coeFn_smul (1 / 2 : ℂ) (Test.toLp 2 φ -
      Test.toLp 2 (Test.compOrthogonal φ (normalReflection n))),
    Lp.coeFn_sub (Test.toLp 2 φ)
      (Test.toLp 2 (Test.compOrthogonal φ (normalReflection n)))]
      with x ho hφ hs hm hd
  simp only [Pi.smul_apply, Pi.sub_apply] at hm hd
  rw [ho, hm, hd, hφ, hs]
  exact Test.oddify_apply n φ x

/-- The H¹ approximation can be chosen pointwise odd whenever the
original graph element is odd under its verified reflection isometry. -/
theorem exists_odd_test_approximation (n : ℝ³)
    (g : WeakSpace 1)
    (hodd : orthogonalIsometry (normalReflection n) g = -g) :
    ∃ φ : ℕ → Test,
      (∀ k x, (φ k).val (normalReflection n x) = -(φ k).val x) ∧
      Tendsto (fun k => ofTest 1 (φ k)) atTop (𝓝 g) := by
  obtain ⟨_, _, φ, _, _, _, ht⟩ := exists_test_approximation 1 g
  refine ⟨fun k => (φ k).oddify n, fun k x => Test.oddify_odd n (φ k) x, ?_⟩
  have hr := ((orthogonalIsometry (normalReflection n)).continuous.tendsto g).comp ht
  have hlim := (tendsto_const_nhds (x := (1 / 2 : ℂ))).smul (ht.sub hr)
  have hfix : (1 / 2 : ℂ) •
      (g - orthogonalIsometry (normalReflection n) g) = g := by
    rw [hodd]
    module
  simpa only [Function.comp_def, ← ofTest_oddify, hfix] using hlim

end StrongCoupling.Analysis.Sobolev

end

section

namespace StrongCoupling.Analysis.Sobolev
namespace Test

lemma mul_add (f g h : Test) :
    mul f (add g h) = add (mul f g) (mul f h) := by
  apply Subtype.ext
  apply SchwartzMap.ext
  intro x
  simp only [mul_apply, add_apply]
  ring

lemma add_mul (f g h : Test) :
    mul (add f g) h = add (mul f h) (mul g h) := by
  apply Subtype.ext
  apply SchwartzMap.ext
  intro x
  simp only [mul_apply, add_apply]
  ring

lemma mul_smul (c : ℂ) (f g : Test) :
    mul f (smul c g) = smul c (mul f g) := by
  apply Subtype.ext
  apply SchwartzMap.ext
  intro x
  simp only [mul_apply, smul_apply]
  ring

lemma smul_mul (c : ℂ) (f g : Test) :
    mul (smul c f) g = smul c (mul f g) := by
  apply Subtype.ext
  apply SchwartzMap.ext
  intro x
  simp only [mul_apply, smul_apply]
  ring

/-- Expand the difference of products on compact tests. -/
lemma product_difference (f f' g g' : Test) :
    add (mul f g) (smul (-1) (mul f' g')) =
      add (mul (add f (smul (-1) f')) g)
        (mul f' (add g (smul (-1) g'))) := by
  apply Subtype.ext
  apply SchwartzMap.ext
  intro x
  simp only [mul_apply, smul_apply, add_apply]
  ring

end Test

lemma ofTest_difference (m : ℕ) (f g : Test) :
    ofTest m (Test.add f (Test.smul (-1) g)) =
      ofTest m f - ofTest m g := by
  rw [ofTest_add, ofTest_smul]
  simp only [neg_one_smul, sub_eq_add_neg]

/-- Product differences in the graph, suitable for two independent
compact-core approximating sequences. No continuity or norm estimate is assumed. -/
theorem ofTest_product_difference (m : ℕ)
    (f f' g g' : Test) :
    ofTest m (Test.mul f g) -
        ofTest m (Test.mul f' g') =
      ofTest m (Test.mul
        (Test.add f (Test.smul (-1) f')) g) +
      ofTest m (Test.mul f'
        (Test.add g (Test.smul (-1) g'))) := by
  have h := congrArg (ofTest m)
    (Test.product_difference f f' g g')
  simpa only [ofTest_add, ofTest_smul,
    neg_one_smul, ← sub_eq_add_neg] using h

end StrongCoupling.Analysis.Sobolev

end
