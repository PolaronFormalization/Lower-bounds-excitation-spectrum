module

public import MathPhys.Analysis.Fourier.Physical
public import Mathlib.MeasureTheory.Function.Holder
public import StrongCoupling.Analysis.Sobolev
public import StrongCoupling.Analysis.Sobolev.ProductLimit

/-!
# Multiplication in Hᵐ for m at least two

The multiplication estimate on compact tests extends by density to the graph.
The zeroth coordinate of the extension agrees almost everywhere with the pointwise
product. The product also belongs to L¹ by Cauchy–Schwarz.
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

/-- The completed graph contains the product of two original H^m
representatives, with the same order-dependent bound as on compact tests. -/
theorem exists_product {m : ℕ} (hm : 2 ≤ m)
    (u v : WeakSpace m) :
    ∃ w : WeakSpace m,
      w.val (MultiIndex.zero m) =ᵐ[volume]
        (fun x => u.val (MultiIndex.zero m) x *
          v.val (MultiIndex.zero m) x) ∧
      ‖w‖ ≤ testProductConstant m * ‖u‖ * ‖v‖ := by
  obtain ⟨_, _, f, _, _, _, hf⟩ := exists_test_approximation m u
  obtain ⟨_, _, g, _, _, _, hg⟩ := exists_test_approximation m v
  obtain ⟨w, hw, hbound⟩ := exists_sobolev_compact_product_limit hm f g u v hf hg
  exact ⟨w, sobolev_product_limit_identification f g u v w hf hg hw, hbound⟩

/-- Canonical multiplication in the H^m carrier. -/
def product {m : ℕ} (hm : 2 ≤ m)
    (u v : WeakSpace m) : WeakSpace m :=
  Classical.choose (exists_product hm u v)

theorem product_zeroth_ae {m : ℕ} (hm : 2 ≤ m)
    (u v : WeakSpace m) :
    (product hm u v).val (MultiIndex.zero m) =ᵐ[volume]
      (fun x => u.val (MultiIndex.zero m) x *
        v.val (MultiIndex.zero m) x) :=
  (Classical.choose_spec (exists_product hm u v)).1

theorem product_norm_le {m : ℕ} (hm : 2 ≤ m)
    (u v : WeakSpace m) :
    ‖product hm u v‖ ≤
      testProductConstant m * ‖u‖ * ‖v‖ :=
  (Classical.choose_spec (exists_product hm u v)).2

end StrongCoupling.Analysis.Sobolev

end

section

open MeasureTheory
namespace StrongCoupling.Analysis.Sobolev

theorem product_integrable {m : ℕ} (hm : 2 ≤ m)
    (u v : WeakSpace m) :
    Integrable ((product hm u v).val (MultiIndex.zero m)) volume := by
  have hi : Integrable (fun x =>
      u.val (MultiIndex.zero m) x * v.val (MultiIndex.zero m) x)
      volume := (Lp.memLp (u.val (MultiIndex.zero m))).integrable_mul
        (Lp.memLp (v.val (MultiIndex.zero m)))
  exact hi.congr (product_zeroth_ae hm u v).symm

end StrongCoupling.Analysis.Sobolev

end
