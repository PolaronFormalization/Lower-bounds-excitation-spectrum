module

public import MathPhys.Analysis.Measure.L2

/-!
# Lifting pointwise relative bounds to L²

A pointwise estimate by a nonnegative linear combination of two Hilbert
norms gives the same estimate for the Bochner L² norms. The proof uses
the scalar norm functions and the L² triangle inequality. This retains
the exact relative-bound constants when integrating operator families.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace MathPhys.L2

variable {X E F G : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]

/-- A pointwise two-term norm estimate passes to Bochner L² with the same constants. -/
theorem norm_le_add_mul_norm (u : L2 X E μ) (v : L2 X F μ) (w : L2 X G μ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ᵐ x ∂μ, ‖u x‖ ≤ a * ‖v x‖ + b * ‖w x‖) :
    ‖u‖ ≤ a * ‖v‖ + b * ‖w‖ := by
  let vn : L2 X ℝ μ := (Lp.memLp v).norm.toLp (fun x => ‖v x‖)
  let wn : L2 X ℝ μ := (Lp.memLp w).norm.toLp (fun x => ‖w x‖)
  have hv : vn =ᵐ[μ] fun x => ‖v x‖ := (Lp.memLp v).norm.coeFn_toLp
  have hw : wn =ᵐ[μ] fun x => ‖w x‖ := (Lp.memLp w).norm.coeFn_toLp
  have hvn : ‖vn‖ = ‖v‖ := by
    dsimp only [vn]
    rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable v), Lp.norm_def]
  have hwn : ‖wn‖ = ‖w‖ := by
    dsimp only [wn]
    rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable w), Lp.norm_def]
  have hnorm : ‖u‖ ≤ ‖a • vn + b • wn‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [h, hv, hw, Lp.coeFn_add (a • vn) (b • wn),
      Lp.coeFn_smul a vn, Lp.coeFn_smul b wn] with x hx hv hw hs ha' hb'
    simp only [hs, Pi.add_apply, ha', hb', Pi.smul_apply, hv, hw]
    simpa only [smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ a * ‖v x‖ + b * ‖w x‖)]
      using hx
  exact hnorm.trans ((norm_add_le _ _).trans_eq (by
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb, hvn, hwn]))

end MathPhys.L2
