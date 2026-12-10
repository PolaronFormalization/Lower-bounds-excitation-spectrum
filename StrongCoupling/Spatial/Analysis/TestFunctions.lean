module
public import StrongCoupling.Spatial.Analysis.SmoothTestDensity
public import StrongCoupling.Analysis.Sobolev.Test

/-! # Compact Schwartz tests on the spatial energy domain -/

@[expose] public section
noncomputable section
open MeasureTheory Set Spatial.Analysis
open scoped Topology ContDiff ENNReal

namespace StrongCoupling.Analysis.Sobolev.Test

/-- No completion or almost-everywhere quotient is taken in this conversion. -/
def toSmoothScalarTest (f : Test) : SmoothScalarTest :=
  ⟨f.val, f.val.smooth (⊤ : ℕ∞), f.property⟩

def ofSmoothScalarTest (f : SmoothScalarTest) : Test :=
  ⟨f.toSchwartzMap, f.compact⟩

@[simp] lemma toSmoothScalarTest_value (f : Test)
    (x : Spatial.EuclideanSpace3) : f.toSmoothScalarTest.value x = f.val x := rfl

@[simp] lemma ofSmoothScalarTest_apply (f : SmoothScalarTest)
    (x : Spatial.EuclideanSpace3) : (ofSmoothScalarTest f).val x = f.value x := rfl

/-- The smooth test carrier and the canonical Schwartz subtype agree literally as functions. -/
def smoothScalarTestEquiv : Test ≃ SmoothScalarTest where
  toFun := toSmoothScalarTest
  invFun := ofSmoothScalarTest
  left_inv f := by
    apply Subtype.ext
    ext x
    rfl
  right_inv f := by
    cases f
    rfl

lemma toLp_two_eq_toL2 (f : Test) :
    toLp 2 f = f.toSmoothScalarTest.toL2 := by
  apply Lp.ext
  exact (toLp_ae 2 f).trans f.toSmoothScalarTest.toL2_ae.symm

lemma ofSmoothScalarTest_toLp_two (f : SmoothScalarTest) :
    toLp 2 (ofSmoothScalarTest f) = f.toL2 := by
  apply Lp.ext
  exact (toLp_ae 2 (ofSmoothScalarTest f)).trans f.toL2_ae.symm

end StrongCoupling.Analysis.Sobolev.Test
