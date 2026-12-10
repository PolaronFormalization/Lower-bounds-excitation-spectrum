module

public import StrongCoupling.Analysis.Sobolev.Modulus
public import StrongCoupling.Analysis.Sobolev.Rotation
public import StrongCoupling.Analysis.Sobolev.Translation

/-!
# Translations and orthogonal maps on real Sobolev spaces

The isometries of the complex graph preserve the subspace of real functions.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open MeasureTheory Filter
namespace StrongCoupling.Analysis.Sobolev

lemma ambientTranslation_mem_realGraph {m : ℕ}
    (a : ℝ³) (g : RealWeakSpace m) :
    ambientTranslation m a g.val ∈ realWeakGraph m := by
  apply (mem_realWeakGraph_iff _).mpr
  refine ⟨ambientTranslation_mem a
    ((mem_realWeakGraph_iff _).mp g.property).1, ?_⟩
  intro β
  change l2Conjugation (lpTranslation 2 a (g.val β)) = lpTranslation 2 a (g.val β)
  apply Lp.ext
  have hreal := (measurePreserving_sub_right
    (volume : Measure ℝ³) a).quasiMeasurePreserving.ae
      (RealWeakSpace.coordinate_ae_real g β)
  filter_upwards [l2Conjugation_ae (lpTranslation 2 a (g.val β)),
    lpTranslation_ae 2 a (g.val β), hreal] with x hc ht hr
  rw [hc, ht]
  apply Complex.ext <;>
    simp only [Complex.star_def, Complex.conj_re, Complex.conj_im, hr, neg_zero]

/-- Translation as a real-linear isometry of the real graph, at every finite order, with
the complex L² coordinates. -/
def realTranslation (m : ℕ) (a : ℝ³) :
    RealWeakSpace m ≃ₗᵢ[ℝ] RealWeakSpace m where
  toFun g := ⟨ambientTranslation m a g.val, ambientTranslation_mem_realGraph a g⟩
  invFun g := ⟨ambientTranslation m (-a) g.val, ambientTranslation_mem_realGraph (-a) g⟩
  left_inv g := by
    apply Subtype.ext
    apply WithLp.ofLp_injective 2
    funext β
    exact lpTranslation_neg_left 2 a (g.val β)
  right_inv g := by
    apply Subtype.ext
    apply WithLp.ofLp_injective 2
    funext β
    exact lpTranslation_neg_right 2 a (g.val β)
  map_add' g h := by
    apply Subtype.ext
    exact (ambientTranslation m a).map_add g.val h.val
  map_smul' c g := by
    apply Subtype.ext
    exact (ambientTranslation m a).toLinearIsometry.toContinuousLinearMap.map_smul_of_tower c g.val
  norm_map' g := (ambientTranslation m a).norm_map g.val

@[simp] lemma realTranslation_coordinate (m : ℕ) (a : ℝ³)
    (g : RealWeakSpace m) (β : MultiIndex m) :
    (realTranslation m a g).val β = lpTranslation 2 a (g.val β) := rfl

lemma realTranslation_coordinate_ae (m : ℕ) (a : ℝ³)
    (g : RealWeakSpace m) (β : MultiIndex m) :
    (realTranslation m a g).val β =ᵐ[volume] (fun x => g.val β (x - a)) :=
  lpTranslation_ae 2 a (g.val β)

@[simp] lemma realTranslation_neg_left (m : ℕ) (a : ℝ³)
    (g : RealWeakSpace m) :
    realTranslation m (-a) (realTranslation m a g) = g :=
  (realTranslation m a).left_inv g

@[simp] lemma realTranslation_neg_right (m : ℕ) (a : ℝ³)
    (g : RealWeakSpace m) :
    realTranslation m a (realTranslation m (-a) g) = g :=
  (realTranslation m a).right_inv g

end StrongCoupling.Analysis.Sobolev

end

section

open MeasureTheory Filter
namespace StrongCoupling.Analysis.Sobolev

private lemma orthogonalPullback_fixed_conjugation
    (U : ℝ³ ≃ₗᵢ[ℝ] ℝ³)
    (u : L²₃) (hu : ∀ᵐ x ∂volume, (u x).im = 0) :
    l2Conjugation (orthogonalPullback U u) = orthogonalPullback U u := by
  apply Lp.ext
  have hreal := (U.measurePreserving).quasiMeasurePreserving.ae hu
  filter_upwards [l2Conjugation_ae (orthogonalPullback U u),
    orthogonalPullback_ae U u, hreal] with x hc hp hr
  rw [hc, hp]
  apply Complex.ext <;> simp only [Complex.star_def, Complex.conj_re, Complex.conj_im, hr, neg_zero]

lemma sobolevOrthogonalIsometry_mem_realGraph
    (U : ℝ³ ≃ₗᵢ[ℝ] ℝ³)
    (g : RealWeakSpace 1) :
    (orthogonalIsometry U (RealWeakSpace.toComplex g)).val ∈
      realWeakGraph 1 := by
  apply (mem_realWeakGraph_iff _).mpr
  refine ⟨(orthogonalIsometry U (RealWeakSpace.toComplex g)).property, ?_⟩
  intro β
  have hfix (γ : MultiIndex 1) :
      l2Conjugation (orthogonalPullback U (g.val γ)) = orthogonalPullback U (g.val γ) :=
    orthogonalPullback_fixed_conjugation U _ (RealWeakSpace.coordinate_ae_real g γ)
  obtain ⟨o, rfl⟩ := firstOrderIndexEquiv.surjective β
  cases o with
  | none =>
    change l2Conjugation
      ((orthogonalIsometry U (RealWeakSpace.toComplex g)).val (MultiIndex.zero 1)) =
        (orthogonalIsometry U (RealWeakSpace.toComplex g)).val (MultiIndex.zero 1)
    rw [orthogonalIsometry_zero]
    exact hfix _
  | some j =>
    change l2Conjugation
      ((orthogonalIsometry U (RealWeakSpace.toComplex g)).val (firstIndex j)) =
        (orthogonalIsometry U (RealWeakSpace.toComplex g)).val (firstIndex j)
    rw [orthogonalIsometry_first, map_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [map_smul]
    exact congrArg (fun v : L²₃ => (U (axis j)) k • v) (hfix _)

def realOrthogonal
    (U : ℝ³ ≃ₗᵢ[ℝ] ℝ³)
    (g : RealWeakSpace 1) : RealWeakSpace 1 :=
  ⟨(orthogonalIsometry U (RealWeakSpace.toComplex g)).val,
    sobolevOrthogonalIsometry_mem_realGraph U g⟩

/-- Orthogonal changes of variables preserve real H¹. -/
def realOrthogonalIsometry
    (U : ℝ³ ≃ₗᵢ[ℝ] ℝ³) :
    RealWeakSpace 1 ≃ₗᵢ[ℝ] RealWeakSpace 1 where
  toFun := realOrthogonal U
  invFun := realOrthogonal U.symm
  left_inv g := by
    apply Subtype.ext
    change (orthogonalPullbackH1 U.symm
      (orthogonalPullbackH1 U (RealWeakSpace.toComplex g))).val =
        (RealWeakSpace.toComplex g).val
    have h := orthogonalPullbackH1_symm_apply U.symm (RealWeakSpace.toComplex g)
    simpa only [LinearIsometryEquiv.symm_symm] using
      congrArg (fun v : WeakSpace 1 => v.val) h
  right_inv g := by
    apply Subtype.ext
    change (orthogonalPullbackH1 U
      (orthogonalPullbackH1 U.symm (RealWeakSpace.toComplex g))).val =
        (RealWeakSpace.toComplex g).val
    exact congrArg (fun v : WeakSpace 1 => v.val)
      (orthogonalPullbackH1_symm_apply U (RealWeakSpace.toComplex g))
  map_add' g h := by
    apply Subtype.ext
    change (orthogonalIsometry U
      (RealWeakSpace.toComplex g + RealWeakSpace.toComplex h)).val =
        (orthogonalIsometry U (RealWeakSpace.toComplex g)).val +
          (orthogonalIsometry U (RealWeakSpace.toComplex h)).val
    exact congrArg (fun v : WeakSpace 1 => v.val) ((orthogonalIsometry U).map_add
      (RealWeakSpace.toComplex g) (RealWeakSpace.toComplex h))
  map_smul' c g := by
    apply Subtype.ext
    change (orthogonalIsometry U (c • RealWeakSpace.toComplex g)).val =
      c • (orthogonalIsometry U (RealWeakSpace.toComplex g)).val
    exact congrArg (fun v : WeakSpace 1 => v.val)
      ((orthogonalIsometry U).toLinearIsometry.toContinuousLinearMap.map_smul_of_tower
        c (RealWeakSpace.toComplex g))
  norm_map' g := (orthogonalIsometry U).norm_map (RealWeakSpace.toComplex g)

@[simp] lemma realOrthogonalIsometry_zero
    (U : ℝ³ ≃ₗᵢ[ℝ] ℝ³)
    (g : RealWeakSpace 1) :
    (realOrthogonalIsometry U g).val (MultiIndex.zero 1) =
      orthogonalPullback U (g.val (MultiIndex.zero 1)) :=
  orthogonalIsometry_zero U (RealWeakSpace.toComplex g)

@[simp] lemma realOrthogonalIsometry_first
    (U : ℝ³ ≃ₗᵢ[ℝ] ℝ³)
    (g : RealWeakSpace 1) (j : Fin 3) :
    (realOrthogonalIsometry U g).val (firstIndex j) =
      ∑ k : Fin 3, (U (axis j)) k • orthogonalPullback U (g.val (firstIndex k)) :=
  orthogonalIsometry_first U (RealWeakSpace.toComplex g) j

end StrongCoupling.Analysis.Sobolev

end
