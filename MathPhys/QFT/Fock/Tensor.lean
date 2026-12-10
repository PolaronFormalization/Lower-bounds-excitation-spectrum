module

public import MathPhys.QFT.Fock.Creation
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic

/-!
# Finite products of one-particle wave functions

A finite family of one-particle L² vectors defines an actual L² vector on
configuration space by pointwise multiplication. Its norm and inner
product factor exactly. The resulting map is continuous multilinear in
its factors and supplies the tensors used in exponential vectors.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped Topology InnerProductSpace ENNReal

namespace Fock

def tensorRep (n : ℕ) (f : Fin n → OneParticleSpace) (k : Configuration n) : ℂ := ∏ i, f i (k i)

theorem tensorRep_strong (n : ℕ) (f : Fin n → OneParticleSpace) : StronglyMeasurable (tensorRep n f) := by
  apply Finset.stronglyMeasurable_fun_prod
  intro i _
  exact (Lp.stronglyMeasurable (f i)).comp_measurable (measurable_pi_apply i)

theorem tensorRep_memLp (n : ℕ) (f : Fin n → OneParticleSpace) :
    MemLp (tensorRep n f) 2 (sectorMeasure n) := by
  apply (memLp_two_iff_integrable_sq_norm (tensorRep_strong n f).aestronglyMeasurable).mpr
  have hi := Integrable.fintype_prod (fun i =>
    (Lp.memLp (f i)).integrable_norm_pow (p := 2) (by norm_num))
  apply hi.congr
  exact Eventually.of_forall (fun k => by simp [tensorRep,norm_prod,Finset.prod_pow])

def tensor (n : ℕ) (f : Fin n → OneParticleSpace) : AmbientSector n := (tensorRep_memLp n f).toLp _

theorem tensor_ae (n : ℕ) (f : Fin n → OneParticleSpace) :
    tensor n f =ᵐ[sectorMeasure n] tensorRep n f := MemLp.coeFn_toLp _

theorem tensor_norm (n : ℕ) (f : Fin n → OneParticleSpace) : ‖tensor n f‖ = ∏ i, ‖f i‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (Finset.prod_nonneg (fun i _ => norm_nonneg (f i)))).mp
  rw [MathPhys.L2.norm_sq (𝕜 := ℂ)]
  calc
    _ = ∫ k : Configuration n, ∏ i, ‖f i (k i)‖^2 ∂sectorMeasure n := by
      apply integral_congr_ae
      filter_upwards [tensor_ae n f] with k hk
      rw [hk]
      simp only [tensorRep,norm_prod,Finset.prod_pow]
    _ = ∏ i, ∫ k : Momentum, ‖f i k‖^2 :=
      integral_fintype_prod_eq_prod (μ := fun _ : Fin n => (volume : Measure Momentum))
        (fun (i : Fin n) (k : Momentum) => ‖f i k‖^2)
    _ = (∏ i, ‖f i‖)^2 := by
      simp_rw [← MathPhys.L2.norm_sq (𝕜 := ℂ)]
      rw [Finset.prod_pow]

theorem tensorRep_change (n : ℕ) (f : Fin n → OneParticleSpace) (r : Fin n → Momentum → ℂ)
    (hr : ∀ i, (f i : Momentum → ℂ) =ᵐ[volume] r i) :
    tensorRep n f =ᵐ[sectorMeasure n] fun k => ∏ i, r i (k i) := by
  have h i : ∀ᵐ k ∂sectorMeasure n, f i (k i) = r i (k i) :=
    (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => (volume : Measure Momentum)) i).ae (hr i)
  filter_upwards [ae_all_iff.mpr h] with k hk
  exact Finset.prod_congr rfl (fun i _ => hk i)

theorem tensor_inner_integrable (n : ℕ) (f g : Fin n → OneParticleSpace) :
    Integrable (fun k : Configuration n => ∏ i, (starRingEnd ℂ) (f i (k i)) * g i (k i)) (sectorMeasure n) := by
  exact Integrable.fintype_prod (μ := fun _ : Fin n => (volume : Measure Momentum))
    (f := fun i k => (starRingEnd ℂ) (f i k) * g i k)
    (fun i => by simpa only [RCLike.inner_apply,mul_comm] using (L2.integrable_inner (𝕜 := ℂ) (f i) (g i)))

theorem tensor_inner (n : ℕ) (f g : Fin n → OneParticleSpace) :
    ⟪tensor n f,tensor n g⟫_ℂ = ∏ i, ⟪f i,g i⟫_ℂ := by
  have hi := tensor_inner_integrable n f g
  rw [L2.inner_def]
  calc
    _ = ∫ k : Configuration n, ∏ i, (starRingEnd ℂ) (f i (k i)) * g i (k i) ∂sectorMeasure n := by
      apply integral_congr_ae
      filter_upwards [tensor_ae n f,tensor_ae n g] with k hf hg
      rw [hf,hg]
      simp only [tensorRep, RCLike.inner_apply, map_prod, Finset.prod_mul_distrib]
      exact mul_comm _ _
    _ = ∏ i, ∫ k : Momentum, (starRingEnd ℂ) (f i k) * g i k :=
      integral_fintype_prod_eq_prod (μ := fun _ : Fin n => (volume : Measure Momentum))
        (fun (i : Fin n) (k : Momentum) => (starRingEnd ℂ) (f i k) * g i k)
    _ = ∏ i, ⟪f i,g i⟫_ℂ := by
      apply Finset.prod_congr rfl
      intro i _
      simpa only [RCLike.inner_apply,mul_comm] using (L2.inner_def (𝕜 := ℂ) (f i) (g i)).symm
theorem tensorRep_update (n : ℕ) [DecidableEq (Fin n)] (f : Fin n → OneParticleSpace) (i : Fin n) (v : OneParticleSpace) (k : Configuration n) :
    tensorRep n (Function.update f i v) k = v (k i) * ∏ j ∈ Finset.univ \ {i}, f j (k j) := by
  classical
  have he : (fun j => Function.update f i v j (k j)) =
      Function.update (fun j => f j (k j)) i (v (k i)) := by
    funext j
    by_cases hj : j = i
    · subst j; simp
    · simp [Function.update_of_ne hj]
  unfold tensorRep
  rw [he]
  exact Finset.prod_update_of_mem (Finset.mem_univ i) _ _

theorem tensor_update_add (n : ℕ) [DecidableEq (Fin n)] (f : Fin n → OneParticleSpace) (i : Fin n) (v w : OneParticleSpace) :
    tensor n (Function.update f i (v+w)) = tensor n (Function.update f i v) + tensor n (Function.update f i w) := by
  apply Lp.ext
  filter_upwards [tensor_ae n (Function.update f i (v+w)),tensor_ae n (Function.update f i v),
    tensor_ae n (Function.update f i w),
    (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => (volume : Measure Momentum)) i).ae (Lp.coeFn_add v w),
    Lp.coeFn_add (tensor n (Function.update f i v)) (tensor n (Function.update f i w))] with k h₁ h₂ h₃ h₄ h₅
  simp only [Pi.add_apply] at h₄ h₅
  rw [h₁,h₅,h₂,h₃,tensorRep_update,tensorRep_update,tensorRep_update,h₄,add_mul]

theorem tensor_update_smul (n : ℕ) [DecidableEq (Fin n)] (f : Fin n → OneParticleSpace) (i : Fin n) (c : ℂ) (v : OneParticleSpace) :
    tensor n (Function.update f i (c • v)) = c • tensor n (Function.update f i v) := by
  apply Lp.ext
  filter_upwards [tensor_ae n (Function.update f i (c • v)),tensor_ae n (Function.update f i v),
    (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => (volume : Measure Momentum)) i).ae (Lp.coeFn_smul c v),
    Lp.coeFn_smul c (tensor n (Function.update f i v))] with k h₁ h₂ h₃ h₄
  simp only [Pi.smul_apply] at h₃ h₄
  rw [h₁,h₄,h₂,tensorRep_update,tensorRep_update,h₃,smul_eq_mul,smul_eq_mul,mul_assoc]

def tensorMultilinear (n : ℕ) : MultilinearMap (RingHom.id ℂ) (fun _ : Fin n => OneParticleSpace) (AmbientSector n) where
  toFun := tensor n
  map_update_add' := tensor_update_add n
  map_update_smul' := tensor_update_smul n

def tensorContinuous (n : ℕ) : ContinuousMultilinearMap ℂ (fun _ : Fin n => OneParticleSpace) (AmbientSector n) :=
  (tensorMultilinear n).mkContinuous 1 (fun f => by
    change ‖tensor n f‖ ≤ _
    rw [tensor_norm,one_mul])


end Fock
