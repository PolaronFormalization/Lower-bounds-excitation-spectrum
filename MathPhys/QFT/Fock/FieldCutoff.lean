module

public import MathPhys.QFT.Fock.NumberCutoff
public import MathPhys.Analysis.Operators.NonrealBounds

/-!
# The boundary term of a particle-cutoff field

Applying the initial field to a finite-particle truncation creates only
one sector beyond that truncation. Its pairing with an arbitrary Fock
vector is therefore a single boundary term. For an adjoint eigenvector,
the imaginary part of this identity controls the norm of every particle
truncation by two adjacent sector norms.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace Fock.FieldClosure

/-- Only the creation output in sector `R+1` lies outside the particle cutoff. -/
theorem boundary (f : OneParticleSpace) (R : ℕ) (u : Space) :
    field f (cutoffRoot R u) - cutoff R (field f (cutoffRoot R u)) =
      lp.single 2 (R+1) (creationSector f R (u R)) := by
  apply lp.ext
  funext n
  change field f (cutoffRoot R u) n - cutoff R (field f (cutoffRoot R u)) n = _
  rw [cutoff_apply]
  by_cases hn : n ≤ R
  · rw [ite_eq_left hn,sub_self,lp.single_apply_ne _ _ _ (by omega)]
  · rw [ite_eq_right hn,sub_zero,field_apply]
    change creationOnRoot f (cutoffRoot R u) n + annihilationOnRoot f (cutoffRoot R u) n = _
    rw [annihilationOnRoot_apply,cutoffRoot_coe,cutoff_apply,ite_eq_right (by omega),map_zero,add_zero]
    cases n with
    | zero => exact (hn (Nat.zero_le _)).elim
    | succ n =>
      rw [creationOnRoot_succ,cutoffRoot_coe,cutoff_apply]
      by_cases h : n = R
      · subst n
        rw [ite_eq_left le_rfl,lp.single_apply_self]
      · rw [ite_eq_right (by omega),map_zero,lp.single_apply_ne _ _ _ (by omega)]

theorem cutoff_inner (R : ℕ) (u : Space) :
    ⟪cutoff R u,u⟫_ℂ = (‖cutoff R u‖ ^ 2 : ℂ) := by
  have hi : cutoff R (cutoff R u) = cutoff R u := congrArg (fun T => T u) (cutoff_idempotent R)
  have h := cutoff_pairing R (cutoff R u) u
  rw [hi] at h
  exact h.trans (inner_self_eq_norm_sq_to_K _)

/-- The imaginary part of the truncated eigenvalue equation is exactly the boundary pairing. -/
theorem adjoint_boundary_im (f : OneParticleSpace) (z : ℂ)
    (u : (field f).adjoint.domain) (hu : (field f).adjoint u = z • (u : Space)) (R : ℕ) :
    z.im * ‖cutoff R (u : Space)‖ ^ 2 =
      (⟪creationSector f R ((u : Space) R),(u : Space) (R+1)⟫_ℂ).im := by
  have hp := (field f).adjoint_pairing (field_dense f) (cutoffRoot R u) u
  rw [hu,inner_smul_right,cutoffRoot_coe,cutoff_inner] at hp
  have hd : (⟪field f (cutoffRoot R u),cutoff R (u : Space)⟫_ℂ).im = 0 := by
    have hs := field_symmetric f (cutoffRoot R u) (cutoffRoot R u)
    rw [cutoffRoot_coe] at hs
    rw [hs]
    simpa only [cutoffRoot_coe] using
      (field f).symmetric_diagonal_im (field_symmetric f) (cutoffRoot R u)
  have hb := congrArg (fun v : Space => ⟪v,(u : Space)⟫_ℂ) (boundary f R u)
  rw [inner_sub_left,cutoff_pairing,lp.inner_single_left] at hb
  have h := congrArg Complex.im (hp.symm.trans (sub_eq_iff_eq_add.mp hb))
  simpa only [← Complex.ofReal_pow,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,add_zero,zero_add,
    Complex.add_im,hd] using h

/-- A nonreal adjoint eigenvalue controls every truncation by adjacent sector mass. -/
theorem adjoint_cutoff_bound (f : OneParticleSpace) (z : ℂ)
    (u : (field f).adjoint.domain) (hu : (field f).adjoint u = z • (u : Space)) (R : ℕ) :
    |z.im| * ‖cutoff R (u : Space)‖ ^ 2 ≤
      ‖f‖ * ((R : ℝ)+1) * (‖(u : Space) R‖ ^ 2 + ‖(u : Space) (R+1)‖ ^ 2) := by
  have hs : Real.sqrt (R+1 : ℕ) ≤ (R : ℝ)+1 := by
    simp only [Nat.cast_add,Nat.cast_one]
    have hsq := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ R+1)
    have hp := Real.sqrt_nonneg ((R : ℝ)+1)
    nlinarith [Nat.cast_nonneg (α := ℝ) R]
  have hpair := Complex.abs_im_le_norm
    (⟪creationSector f R ((u : Space) R),(u : Space) (R+1)⟫_ℂ)
  rw [← adjoint_boundary_im f z u hu,abs_mul,
    abs_of_nonneg (sq_nonneg ‖cutoff R (u : Space)‖)] at hpair
  have hnorm := norm_inner_le_norm (𝕜 := ℂ)
    (creationSector f R ((u : Space) R)) ((u : Space) (R+1))
  have hc := creationSector_bound f R ((u : Space) R)
  have hprod : ‖(u : Space) R‖ * ‖(u : Space) (R+1)‖ ≤
      ‖(u : Space) R‖ ^ 2 + ‖(u : Space) (R+1)‖ ^ 2 := by
    nlinarith [sq_nonneg (‖(u : Space) R‖-‖(u : Space) (R+1)‖),
      sq_nonneg ‖(u : Space) R‖,sq_nonneg ‖(u : Space) (R+1)‖]
  calc
    _ ≤ ‖creationSector f R ((u : Space) R)‖ * ‖(u : Space) (R+1)‖ := hpair.trans hnorm
    _ ≤ (Real.sqrt (R+1 : ℕ) * ‖f‖ * ‖(u : Space) R‖) * ‖(u : Space) (R+1)‖ :=
      mul_le_mul_of_nonneg_right hc (norm_nonneg _)
    _ ≤ (((R : ℝ)+1) * ‖f‖ * ‖(u : Space) R‖) * ‖(u : Space) (R+1)‖ := by
      gcongr
    _ = (‖f‖ * ((R : ℝ)+1)) * (‖(u : Space) R‖ * ‖(u : Space) (R+1)‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hprod (by positivity)

end Fock.FieldClosure
