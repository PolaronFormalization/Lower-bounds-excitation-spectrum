module

public import MathPhys.QFT.Fock.DressingForm
public import MathPhys.QFT.Fock.WeylRootEnergy
public import MathPhys.QFT.Fock.WeylField
public import MathPhys.QFT.Fock.EnergyCommutator
public import MathPhys.Analysis.Forms.ChangeCoordinates

/-!
# Coherent displacement of a kinetic energy form

The actual number-root Weyl identity and the transformed kinetic actions
determine the full displaced free form. Polarization yields the mixed
identity from the quadratic energy calculation. The momentum commutator
is retained separately so a model can cancel its singular interaction.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace Fock.KineticEnergy

variable {Q ι : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [Fintype ι]
variable (d : KineticEnergy Q ι) (T : Q →ₗ[ℂ] Q) (f : OneParticleSpace)
variable (hJ : ∀ u, d.energy.embedding (T u) = weyl f (d.energy.embedding u))

include hJ

theorem numberInput_weyl (u : Q) : d.numberInput (T u) = weylRootInput f (d.numberInput u) := by
  apply Subtype.ext
  rw [d.numberInput_coe, weylRootInput_coe, d.numberInput_coe, hJ]

theorem fieldForm_weyl (v : OneParticleSpace) (u w : Q) :
    d.fieldForm v (T u) (T w) = d.fieldForm v u w +
      ((2 * (⟪v, f⟫_ℂ).re : ℝ) : ℂ) * ⟪d.energy.embedding u, d.energy.embedding w⟫_ℂ := by
  rw [d.fieldForm_eq_pairing, d.fieldForm_eq_pairing, hJ,
    d.numberInput_weyl T f hJ, weyl_field, d.numberInput_coe,
    LinearIsometryEquiv.inner_map_map, inner_add_right, inner_smul_right]

variable (g : ι → OneParticleSpace)
variable (hD : ∀ j u, d.momentum j (T u) =
  weyl f (d.momentum j u + d.fieldMap (g j) u))

include hD

theorem energy_weyl_diagonal (u : Q) :
    d.energy.form.diagonal (T u) =
      (d.dressingForm f g (‖f‖ ^ 2) + d.momentumForm g).diagonal u := by
  have hN := weyl_numberRoot_energy f (d.numberInput u)
  rw [← d.numberInput_weyl T f hJ, d.numberInput_coe,
    ← d.fieldForm_eq_pairing] at hN
  have hsum : (∑ j, ‖d.momentum j (T u)‖ ^ 2) =
      (∑ j, ‖d.momentum j u‖ ^ 2) +
      ((∑ j, (⟪d.momentum j u, d.fieldMap (g j) u⟫_ℂ +
        ⟪d.fieldMap (g j) u, d.momentum j u⟫_ℂ)) +
        ∑ j, ⟪d.fieldMap (g j) u, d.fieldMap (g j) u⟫_ℂ).re := by
    simp only [hD, LinearIsometryEquiv.norm_map, Complex.add_re, Complex.re_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    have hn : ‖d.momentum j u + d.fieldMap (g j) u‖ ^ 2 =
        ‖d.momentum j u‖ ^ 2 + 2 * (⟪d.momentum j u, d.fieldMap (g j) u⟫_ℂ).re +
        ‖d.fieldMap (g j) u‖ ^ 2 := norm_add_sq (𝕜 := ℂ) _ _
    have hs : (⟪d.fieldMap (g j) u, d.fieldMap (g j) u⟫_ℂ).re =
        ‖d.fieldMap (g j) u‖ ^ 2 := (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
    have hc : (⟪d.fieldMap (g j) u, d.momentum j u⟫_ℂ).re =
        (⟪d.momentum j u, d.fieldMap (g j) u⟫_ℂ).re := by
      rw [← inner_conj_symm (d.momentum j u) (d.fieldMap (g j) u)]
      rfl
    linarith
  rw [← d.dressingCorrection_add_momentumForm] at hsum
  have he := d.energy_identity u
  rw [d.energy_identity (T u), hsum, hN]
  change _ = (d.dressingForm f g (‖f‖ ^ 2) u u + d.momentumForm g u u).re
  rw [d.dressingForm_apply]
  have hs : (⟪d.energy.embedding u, d.energy.embedding u⟫_ℂ).re =
      ‖d.energy.embedding u‖ ^ 2 := (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, hs] at *
  change (d.energy.form u u).re = _ at he
  linarith

/-- Full sesquilinear identity, with exact number and momentum actions. -/
theorem energy_weyl : d.energy.form.pullback T =
    d.dressingForm f g (‖f‖ ^ 2) + d.momentumForm g :=
  MathPhys.Form.eq_of_diagonal _ _ (d.energy.hermitian.pullback T)
    ((d.dressingForm_hermitian f g (‖f‖ ^ 2)).add (d.momentumForm_hermitian g))
    (d.energy_weyl_diagonal T f hJ g hD)

end Fock.KineticEnergy
