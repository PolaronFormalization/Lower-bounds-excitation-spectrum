module

public import StrongCoupling.Analysis.EnergyScaling
public import StrongCoupling.Fock.Dilation
public import StrongCoupling.Hamiltonian.Scaling
public import Froehlich.Coupling.Fiber
public import MathPhys.QFT.Fock.Exponential

/-!
# The fiber Hamiltonian in strong-coupling units

The operator is obtained directly from the signed PolaronLibrary fiber.
The transported closed form uses the library energy coordinates. Its
variational values use the norm of their images in Fock space.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open MathPhys
open StrongCoupling.MinMax

namespace StrongCoupling.Hamiltonian

/-- Every finite dimension occurs in Fock space. One nonzero tensor power in
each of the first `n` sectors suffices. No Hilbert basis is selected. -/
theorem exists_independent_fock_vectors (n : ℕ) :
    ∃ v : Fin n → Fock.Space, LinearIndependent ℂ v := by
  let g := Froehlich.cutoffL2 1 1
  have hg : ‖g‖ ≠ 0 := by
    have h : ‖g‖ ^ 2 = 4 * Real.pi := by
      simp [g, Froehlich.cutoffL2_norm_sq]
    intro he
    rw [he, zero_pow (by decide : (2 : ℕ) ≠ 0)] at h
    exact (ne_of_gt (mul_pos (by norm_num : (0 : ℝ) < 4) Real.pi_pos)) h.symm
  let v : Fin n → Fock.Space := fun i => lp.single 2 i.val (Fock.tensorPower i.val g)
  refine ⟨v, linearIndependent_of_ne_zero_of_inner_eq_zero ?_ ?_⟩
  · intro i hi
    have h := congrArg (fun u : Fock.Space => u i.val) hi
    change lp.single 2 i.val (Fock.tensorPower i.val g) i.val = (0 : Fock.Sector i.val) at h
    rw [lp.single_apply_self] at h
    exact (pow_ne_zero i.val hg) (by rw [← Fock.tensorPower_norm, h, norm_zero])
  · intro i j hij
    dsimp only [v]
    rw [lp.inner_single_left, lp.single_apply_ne _ _ _ (fun he => hij (Fin.ext he)),
      inner_zero_right]

/-- The free energy coordinates cover Fock space. Transfer an independent
family to the embedded fiber domain with its ambient norm. -/
theorem fiber_trialSubspaces_nonempty (g : ℝ) (P : Fock.Momentum) (n : ℕ) :
    (trialSubspaces (E := (Froehlich.Signed.Fiber.form g P).domain) n).Nonempty := by
  let e := (Froehlich.Fiber.energyCoordinates P).symm.toLinearEquiv.trans
    (toDomain (Froehlich.Signed.Fiber.form g P))
  obtain ⟨v, hv⟩ := exists_independent_fock_vectors n
  exact trialSubspaces_nonempty_of_linearIndependent
    (hv.map' e.toLinearMap (LinearMap.ker_eq_bot.mpr e.injective))

/-- Signed and canonical coupling give identical variational values. -/
theorem signed_value_eq (g : ℝ) (P : Fock.Momentum) (n : ℕ) :
    embeddedValue (Froehlich.Signed.Fiber.form g P) n =
      embeddedValue (Froehlich.Fiber.form (Froehlich.coupling g) P) n := by
  apply embeddedValue_eq _ _ (Froehlich.Signed.Fiber.energyUnitary g P).toLinearEquiv
  · intro u
    change ‖Froehlich.Fiber.energyEmbedding P (Froehlich.Signed.Fiber.energyUnitary g P u)‖ =
      ‖Froehlich.Fiber.energyEmbedding P u‖
    rw [Froehlich.Signed.Fiber.embedding_unitary, LinearIsometryEquiv.norm_map]
  · intro u
    exact congrArg Complex.re (Froehlich.Signed.Fiber.form_unitary g P u u)

variable (α : ℝ) (hα : 0 < α) (P : Fock.Momentum)

/-- The operator in strong-coupling units. Both changes of scale and the
signed coupling are explicit in this definition. -/
def fiber : Fock.Space →ₗ.[ℂ] Fock.Space :=
  ((α⁻¹ ^ 2 : ℝ) : ℂ) •
    (Froehlich.Signed.Fiber.hamiltonian (signedCoupling α) (α • P)).unitaryConj
      (Fock.dilation α hα)

/-- Transport the existing closed form through the same dilation. -/
def fiberForm : CoerciveForm (Froehlich.Fiber.EnergySpace (α • P)) Fock.Space :=
  scaleEnergy ((Froehlich.Signed.Fiber.form (signedCoupling α) (α • P)).unitaryTransport
    (Fock.dilation α hα)) (α⁻¹ ^ 2) (by positivity)

theorem fiberForm_operator : (fiberForm α hα P).associatedOperator = fiber α hα P := by
  rw [fiberForm, scaleEnergy_operator, CoerciveForm.associatedOperator_unitaryTransport]
  rfl

theorem fiber_isSelfAdjoint : IsSelfAdjoint (fiber α hα P) := by
  rw [← fiberForm_operator]
  exact (fiberForm α hα P).associatedOperator_isSelfAdjoint

theorem fiberForm_domain :
    (fiberForm α hα P).domain =
      (Froehlich.Signed.Fiber.form (signedCoupling α) (α • P)).domain.map
        (Fock.dilation α hα).toLinearMap := by
  rw [fiberForm, scaleEnergy_domain, CoerciveForm.unitaryTransport_domain]

/-- The min–max levels in strong-coupling units. -/
def fiberLevel (n : ℕ) : ℝ := embeddedValue (fiberForm α hα P) n

theorem fiberLevel_eq_signed {n : ℕ} (hn : 1 ≤ n) :
    fiberLevel α hα P n =
      α⁻¹ ^ 2 * embeddedValue (Froehlich.Signed.Fiber.form (signedCoupling α) (α • P)) n := by
  let q := Froehlich.Signed.Fiber.form (signedCoupling α) (α • P)
  refine embeddedValue_scale q (fiberForm α hα P) (LinearEquiv.refl ℂ _)
    (fun u => (Fock.dilation α hα).norm_map (q.embedding u)) (by positivity)
    (fun u => scaleEnergy_diagonal _ _ _ u) hn (fiber_trialSubspaces_nonempty _ _ n)

theorem fiberLevel_eq_canonical {n : ℕ} (hn : 1 ≤ n) :
    fiberLevel α hα P n =
      α⁻¹ ^ 2 * embeddedValue
        (Froehlich.Fiber.form (Froehlich.coupling (signedCoupling α)) (α • P)) n := by
  rw [fiberLevel_eq_signed α hα P hn, signed_value_eq]

end StrongCoupling.Hamiltonian
