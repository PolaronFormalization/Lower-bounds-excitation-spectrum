module

public import StrongCoupling.Hamiltonian.Fiber
public import StrongCoupling.Hamiltonian.FiberDilation
public import StrongCoupling.Fock.DilationField
public import MathPhys.Analysis.Forms.ChangeCoordinates
public import MathPhys.Analysis.Forms.Polarization
public import Mathlib.Order.Filter.AtTopBot.Field

/-!
# The explicit strong-coupling fiber form

At momentum P the kinetic term is unchanged. The number term has coefficient
α⁻² and the field with positive Fourier normalization has coefficient −α⁻¹.
The interaction identity follows by dilation at finite cutoff and passage to
the library's ultraviolet limit.
-/

@[expose] public section

noncomputable section

open Froehlich.Fiber Filter MathPhys
open scoped InnerProductSpace Topology

namespace StrongCoupling.Hamiltonian

variable (α : ℝ) (hα : 0 < α) (P : Fock.Momentum)

theorem fiberForm_embedding (u : EnergySpace (α • P)) :
    (fiberForm α hα P).embedding u = energyEmbedding P (energyDilation α hα P u) :=
  (energyDilation_embedding α hα P u).symm

theorem fiberForm_domain_eq_energyDomain :
    (fiberForm α hα P).domain = energyDomain P := by
  ext x
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨energyDilation α hα P u, (fiberForm_embedding α hα P u).symm⟩
  · rintro ⟨u, rfl⟩
    refine ⟨(energyDilation α hα P).symm u, ?_⟩
    change (fiberForm α hα P).embedding _ = energyEmbedding P u
    rw [fiberForm_embedding, ContinuousLinearEquiv.apply_symm_apply]

theorem mem_fiberForm_domain_iff (u : Fock.Space) :
    u ∈ (fiberForm α hα P).domain ↔ u ∈ (Fock.numberPower (1 / 2)).domain ∧
      ∀ j : Fin 3, u ∈ (Fock.momentum j).domain := by
  rw [fiberForm_domain_eq_energyDomain, energyDomain_iff_momentum]

theorem numberInput_energyDilation (u : EnergySpace (α • P)) :
    numberInput P (energyDilation α hα P u) =
      Fock.dilationRoot α hα (numberInput (α • P) u) :=
  Subtype.ext (energyDilation_embedding α hα P u)

theorem fieldForm_energyDilation (f : Fock.OneParticleSpace) (u v : EnergySpace (α • P)) :
    (kineticEnergy (α • P)).fieldForm f u v =
      (kineticEnergy P).fieldForm (momentumDilation α hα f)
        (energyDilation α hα P u) (energyDilation α hα P v) := by
  rw [Fock.KineticEnergy.fieldForm_apply, Fock.KineticEnergy.fieldForm_apply]
  change ⟪energyEmbedding (α • P) u, Fock.field f (numberInput (α • P) v)⟫_ℂ =
    ⟪energyEmbedding P (energyDilation α hα P u), Fock.field (momentumDilation α hα f)
      (numberInput P (energyDilation α hα P v))⟫_ℂ
  rw [energyDilation_embedding, numberInput_energyDilation,
    ← Fock.dilation_field α hα (momentumDilation_ae α hα f), LinearIsometryEquiv.inner_map_map]

theorem scaled_cutoffInteraction (Λ : ℝ) (u v : EnergySpace (α • P)) :
    ((α⁻¹ ^ 2 : ℝ) : ℂ) *
        Froehlich.Signed.Fiber.cutoffInteraction (signedCoupling α) (α * Λ) (α • P) u v =
      ((-α⁻¹ : ℝ) : ℂ) * Froehlich.Signed.Fiber.cutoffInteraction fourierConstant Λ P
        (energyDilation α hα P u) (energyDilation α hα P v) := by
  unfold Froehlich.Signed.Fiber.cutoffInteraction
  rw [fieldForm_energyDilation α hα P]
  have he := congrArg (fun f => (kineticEnergy P).fieldForm f
    (energyDilation α hα P u) (energyDilation α hα P v)) (scaled_cutoffL2 α hα Λ)
  simpa only [Fock.KineticEnergy.fieldForm_real_smul, LinearMap.smul_apply, smul_eq_mul] using he

/-- The signed interaction in the ultraviolet limit, on all energy vectors. -/
theorem scaled_interaction (u v : EnergySpace (α • P)) :
    ((α⁻¹ ^ 2 : ℝ) : ℂ) *
        Froehlich.Signed.Fiber.interaction (signedCoupling α) (α • P) u v =
      ((-α⁻¹ : ℝ) : ℂ) * Froehlich.Signed.Fiber.interaction fourierConstant P
        (energyDilation α hα P u) (energyDilation α hα P v) := by
  have ht : Tendsto (fun Λ : ℝ => α * Λ) atTop atTop :=
    Tendsto.const_mul_atTop hα tendsto_id
  have h₁ := ((Froehlich.Signed.Fiber.cutoffInteraction_tendsto (signedCoupling α)
    (α • P) u v).comp ht).const_mul ((α⁻¹ ^ 2 : ℝ) : ℂ)
  have h₂ := (Froehlich.Signed.Fiber.cutoffInteraction_tendsto fourierConstant P
    (energyDilation α hα P u) (energyDilation α hα P v)).const_mul ((-α⁻¹ : ℝ) : ℂ)
  exact tendsto_nhds_unique (h₁.congr' (Filter.Eventually.of_forall (fun Λ =>
    scaled_cutoffInteraction α hα P Λ u v))) h₂

theorem fiberForm_diagonal (u : EnergySpace (α • P)) :
    (fiberForm α hα P).form.diagonal u =
      (∑ j : Fin 3, ‖kinetic P j (energyDilation α hα P u)‖ ^ 2) +
        α⁻¹ ^ 2 * ‖numberAction P (energyDilation α hα P u)‖ ^ 2 -
        α⁻¹ * (Froehlich.Signed.Fiber.interaction fourierConstant P).diagonal
          (energyDilation α hα P u) := by
  rw [← scaled_freeForm_diagonal]
  unfold fiberForm Form.diagonal
  rw [scaleEnergy_form, CoerciveForm.unitaryTransport_form, Froehlich.Signed.Fiber.form_apply,
    mul_add, scaled_interaction α hα P]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    neg_zero, add_zero, neg_mul, sub_eq_add_neg]

/-- Explicit form in the library energy coordinates at P. -/
def momentumForm : Form (EnergySpace P) :=
  (∑ j : Fin 3, Form.pullbackInner (kinetic P j)) +
    ((α⁻¹ ^ 2 : ℝ) : ℂ) • Form.pullbackInner (numberAction P) -
    ((α⁻¹ : ℝ) : ℂ) • Froehlich.Signed.Fiber.interaction fourierConstant P

theorem momentumForm_apply (u v : EnergySpace P) :
    momentumForm α P u v =
      (∑ j : Fin 3, ⟪kinetic P j u, kinetic P j v⟫_ℂ) +
        ((α⁻¹ ^ 2 : ℝ) : ℂ) * ⟪numberAction P u, numberAction P v⟫_ℂ -
        ((α⁻¹ : ℝ) : ℂ) * Froehlich.Signed.Fiber.interaction fourierConstant P u v := by
  simp only [momentumForm, LinearMap.sum_apply, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul, Form.pullbackInner_apply]

theorem momentumForm_hermitian : (momentumForm α P).IsHermitian := by
  intro u v
  have h := Froehlich.Signed.Fiber.interaction_hermitian fourierConstant P u v
  rw [Complex.star_def] at h
  simp only [momentumForm_apply, Complex.star_def, map_sub, map_add, map_sum, map_mul,
    Complex.conj_ofReal, inner_conj_symm, ← h]

theorem momentumForm_diagonal (u : EnergySpace P) :
    (momentumForm α P).diagonal u =
      (∑ j : Fin 3, ‖kinetic P j u‖ ^ 2) + α⁻¹ ^ 2 * ‖numberAction P u‖ ^ 2 -
        α⁻¹ * (Froehlich.Signed.Fiber.interaction fourierConstant P).diagonal u := by
  simp only [Form.diagonal, momentumForm_apply, Complex.sub_re, Complex.add_re, Complex.re_sum,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    norm_sq_eq_re_inner (𝕜 := ℂ)]
  rfl

/-- Full sesquilinear identity for the transported closed form. -/
theorem fiberForm_eq_pullback :
    (fiberForm α hα P).form =
      (momentumForm α P).pullback (energyDilation α hα P).toLinearMap := by
  refine Form.eq_of_diagonal _ _ (fiberForm α hα P).hermitian
    ((momentumForm_hermitian α P).pullback _) ?_
  intro u
  change _ = (momentumForm α P).diagonal (energyDilation α hα P u)
  rw [fiberForm_diagonal, momentumForm_diagonal]

/-- The same expression on the actual Fock subspace, with its ambient norm. -/
def momentumDomainForm : Form (energyDomain P) :=
  (momentumForm α P).pullback (LinearEquiv.ofInjective (energyEmbedding P).toLinearMap
    (energyEmbedding_injective P)).symm.toLinearMap

open MinMax

theorem fiberLevel_eq_momentumDomainForm (n : ℕ) :
    fiberLevel α hα P n = value (momentumDomainForm α P) n := by
  let q := fiberForm α hα P
  let r := Froehlich.Signed.Fiber.form fourierConstant P
  let T := (energyDilation α hα P).toLinearEquiv
  have h : ∀ u, ‖r.embedding (T u)‖ = ‖q.embedding u‖ :=
    fun u => congrArg norm (fiberForm_embedding α hα P u).symm
  symm
  apply value_eq_of_linearIsometryEquiv (ambientForm q) _ (domainIsometry q r T h)
  intro x
  change (momentumForm α P).diagonal
    ((toDomain r).symm (toDomain r (T ((toDomain q).symm x)))) =
    q.form.diagonal ((toDomain q).symm x)
  rw [LinearEquiv.symm_apply_apply]
  exact congrArg (fun f : Form (EnergySpace (α • P)) =>
    f.diagonal ((toDomain q).symm x)) (fiberForm_eq_pullback α hα P).symm

end StrongCoupling.Hamiltonian
