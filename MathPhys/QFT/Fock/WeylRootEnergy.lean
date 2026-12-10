module

public import MathPhys.QFT.Fock.WeylNumberRoot

/-!
# Exact Weyl transformation of number energy

The number-energy identity extends from the number operator domain to
the whole number-root domain in complete form coordinates. It identifies
the quadratic number form after displacement, including the actual
field expectation and the scalar `‖f‖²` contribution.
-/

@[expose] public section

noncomputable section

open scoped Topology InnerProductSpace

namespace Fock

theorem weylRootAction_energy (f : OneParticleSpace) (u : Space) :
    ‖weylRootAction f u‖ ^ 2 = ‖numberRootMap u‖ ^ 2 +
      2 * (⟪numberEmbedding u, annihilationOnRoot f (numberInput u)⟫_ℂ).re +
      ‖f‖ ^ 2 * ‖numberEmbedding u‖ ^ 2 := by
  let S : Set Space := {x | ‖weylRootAction f x‖ ^ 2 = ‖numberRootMap x‖ ^ 2 +
    2 * (⟪numberEmbedding x, annihilationOnRoot f (numberInput x)⟫_ℂ).re +
    ‖f‖ ^ 2 * ‖numberEmbedding x‖ ^ 2}
  have ha : Continuous (fun x : Space => annihilationOnRoot f (numberInput x)) :=
    (numberEnergy.annihilationMap f).continuous
  have hc : IsClosed S := isClosed_eq ((weylRootAction f).continuous.norm.pow 2)
    ((numberRootMap.continuous.norm.pow 2).add
      (continuous_const.mul (Complex.continuous_re.comp (numberEmbedding.continuous.inner ha))) |>.add
        (continuous_const.mul (numberEmbedding.continuous.norm.pow 2)))
  have hd : Dense S := numberRootCore_dense.mono (by
    intro x hx
    change ‖weylRootAction f x‖ ^ 2 = _
    rw [weylRootAction_core f ⟨x, hx⟩]
    have h := weyl_numberRoot_sq_on_number f ⟨numberEmbedding x, numberRootCore_mem_number ⟨x, hx⟩⟩
    have he : numberRootInput ⟨numberEmbedding x, numberRootCore_mem_number ⟨x, hx⟩⟩ =
        numberInput x := Subtype.ext (numberRootInput_coe _)
    rw [he] at h
    exact h)
  have he : S = Set.univ := hc.closure_eq.symm.trans hd.closure_eq
  exact (Set.eq_univ_iff_forall.mp he) u

/-- Exact quadratic number-energy covariance on the whole maximal root domain. -/
theorem weyl_numberRoot_energy (f : OneParticleSpace) (u : NumberRoot) :
    ‖numberPower (1 / 2) (weylRootInput f u)‖ ^ 2 =
      ‖numberPower (1 / 2) u‖ ^ 2 + (⟪(u : Space), field f u⟫_ℂ).re +
        ‖f‖ ^ 2 * ‖(u : Space)‖ ^ 2 := by
  rw [weylRootInput_action]
  have h := weylRootAction_energy f (numberRootCoordinates u)
  rw [numberRootMap_coordinates, numberEmbedding_coordinates, numberInput_coordinates] at h
  rw [field_energy]
  exact h

end Fock
