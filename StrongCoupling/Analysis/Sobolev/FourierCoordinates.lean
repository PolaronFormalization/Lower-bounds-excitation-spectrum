module

public import MathPhys.Analysis.Fourier.Physical
public import StrongCoupling.Analysis.Sobolev
public import StrongCoupling.Analysis.Sobolev.Fourier

/-!
# Fourier multipliers of all weak derivative coordinates

Each derivative in the graph corresponds to multiplication by a monomial in i k.
The L² moment conditions reconstruct all the coordinates from the zeroth one.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open MeasureTheory Filter Finset
open scoped InnerProductSpace Topology
namespace StrongCoupling.Analysis.Sobolev

/-- The physical derivative multiplier `(ik)^β`. -/
def fourierMonomial {m : ℕ} (β : MultiIndex m)
    (k : ℝ³) : ℂ :=
  ∏ j : Fin 3, (Complex.I * (k j : ℂ)) ^ β.val j

@[simp] lemma fourierMonomial_zero (m : ℕ) (k : ℝ³) :
    fourierMonomial (MultiIndex.zero m) k = 1 := by
  simp [fourierMonomial, MultiIndex.zero]

lemma fourierMonomial_increment {m : ℕ} (β : MultiIndex m) (j : Fin 3)
    (horder : β.degree + 1 ≤ m) (k : ℝ³) :
    fourierMonomial (β.increment j horder) k =
      (Complex.I * (k j : ℂ)) * fourierMonomial β k := by
  classical
  simp only [fourierMonomial, MultiIndex.increment_apply, pow_add,
    Finset.prod_mul_distrib]
  have he : (∏ i : Fin 3, (Complex.I * (k i : ℂ)) ^ (if i = j then 1 else 0)) =
      Complex.I * (k j : ℂ) := by simp
  rw [he, mul_comm]

/-- The physical Fourier transform of each weak derivative is a monomial multiplier. -/
theorem weakSpace_fourier_ae {m : ℕ} (g : WeakSpace m)
    (β : MultiIndex m) :
    (physicalFourier ℝ³ ℂ) (g.val β) =ᵐ[volume]
      fun k => fourierMonomial β k *
        (physicalFourier ℝ³ ℂ) (g.val (MultiIndex.zero m)) k := by
  suffices hall : ∀ d : ℕ, ∀ β : MultiIndex m, β.degree = d →
      (physicalFourier ℝ³ ℂ) (g.val β) =ᵐ[volume]
        fun k => fourierMonomial β k *
          (physicalFourier ℝ³ ℂ) (g.val (MultiIndex.zero m)) k by
    exact hall β.degree β rfl
  intro d
  induction d with
  | zero =>
    intro β hβ
    have hz := β.eq_zero_of_degree_eq_zero hβ
    subst β
    exact Eventually.of_forall (fun k => by simp only [fourierMonomial_zero, one_mul])
  | succ d ih =>
    intro β hβ
    obtain ⟨j, hj⟩ := β.exists_positive_coordinate (by omega)
    let γ := β.decrement j
    have hdeg : γ.degree + 1 = β.degree := β.degree_decrement_add_one j hj
    have hγ : γ.degree = d := by omega
    have horder : γ.degree + 1 ≤ m := hdeg.trans_le β.property
    have hrec : γ.increment j horder = β := β.increment_decrement j hj horder
    have hd := (weak_coordinate_identity_iff_fourier j (g.val γ)
      (g.val (γ.increment j horder))).mp
        (weakSpace_adjacent_identity g γ j horder)
    rw [hrec] at hd
    filter_upwards [hd, ih γ hγ] with k hk hprev
    rw [← hk, hprev, ← hrec, fourierMonomial_increment]
    ring

lemma memLp_fourierMonomial {m : ℕ} (g : WeakSpace m)
    (β : MultiIndex m) :
    MemLp (fun k => fourierMonomial β k *
      (physicalFourier ℝ³ ℂ) (g.val (MultiIndex.zero m)) k) 2 volume :=
  (Lp.memLp ((physicalFourier ℝ³ ℂ) (g.val β))).ae_eq (weakSpace_fourier_ae g β)

/-- Construct the proposed derivative coordinates by the inverse unitary. -/
def fourierCoordinates (m : ℕ) (u : L²₃)
    (h : ∀ β : MultiIndex m,
      MemLp (fun k => fourierMonomial β k * (physicalFourier ℝ³ ℂ) u k) 2 volume) :
    Ambient m :=
  WithLp.toLp 2 (fun β => (physicalFourier ℝ³ ℂ).symm
    ((h β).toLp (fun k => fourierMonomial β k * (physicalFourier ℝ³ ℂ) u k)))

lemma fourierCoordinates_fourier_ae (m : ℕ) (u : L²₃)
    (h : ∀ β : MultiIndex m,
      MemLp (fun k => fourierMonomial β k * (physicalFourier ℝ³ ℂ) u k) 2 volume)
    (β : MultiIndex m) :
    (physicalFourier ℝ³ ℂ) (fourierCoordinates m u h β) =ᵐ[volume]
      fun k => fourierMonomial β k * (physicalFourier ℝ³ ℂ) u k := by
  change (physicalFourier ℝ³ ℂ) ((physicalFourier ℝ³ ℂ).symm ((h β).toLp _)) =ᵐ[volume] _
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact (h β).coeFn_toLp

lemma fourierCoordinates_mem (m : ℕ) (u : L²₃)
    (h : ∀ β : MultiIndex m,
      MemLp (fun k => fourierMonomial β k * (physicalFourier ℝ³ ℂ) u k) 2 volume) :
    fourierCoordinates m u h ∈ weakGraph m := by
  apply mem_weakGraph_of_adjacent_identities
  intro β j horder
  apply (weak_coordinate_identity_iff_fourier j _ _).mpr
  filter_upwards [fourierCoordinates_fourier_ae m u h β,
    fourierCoordinates_fourier_ae m u h (β.increment j horder)] with k hβ hn
  rw [hβ, hn, fourierMonomial_increment]
  ring

lemma fourierCoordinates_zeroth (m : ℕ) (u : L²₃)
    (h : ∀ β : MultiIndex m,
      MemLp (fun k => fourierMonomial β k * (physicalFourier ℝ³ ℂ) u k) 2 volume) :
    fourierCoordinates m u h (MultiIndex.zero m) = u := by
  apply (physicalFourier ℝ³ ℂ).injective
  apply Lp.ext
  filter_upwards [fourierCoordinates_fourier_ae m u h (MultiIndex.zero m)]
    with k hk
  simpa only [fourierMonomial_zero, one_mul] using hk

/-- Exact graph membership, expressed on the zeroth L2 coordinate. -/
theorem exists_weakSpace_iff_fourier_moments (m : ℕ) (u : L²₃) :
    (∃ g : WeakSpace m, g.val (MultiIndex.zero m) = u) ↔
      ∀ β : MultiIndex m,
        MemLp (fun k => fourierMonomial β k * (physicalFourier ℝ³ ℂ) u k) 2 volume := by
  constructor
  · rintro ⟨g, hg⟩ β
    simpa only [hg] using memLp_fourierMonomial g β
  · intro h
    exact ⟨⟨fourierCoordinates m u h, fourierCoordinates_mem m u h⟩,
      fourierCoordinates_zeroth m u h⟩

/-- The real coordinate monomial used in the moment criterion. -/
def coordinateMonomial {m : ℕ} (β : MultiIndex m)
    (k : ℝ³) : ℝ := ∏ j : Fin 3, (k j) ^ β.val j

lemma continuous_coordinateMonomial {m : ℕ} (β : MultiIndex m) :
    Continuous (coordinateMonomial β) := by
  unfold coordinateMonomial
  fun_prop

lemma continuous_fourierMonomial {m : ℕ} (β : MultiIndex m) :
    Continuous (fourierMonomial β) := by
  unfold fourierMonomial
  fun_prop

lemma norm_fourierMonomial {m : ℕ} (β : MultiIndex m)
    (k : ℝ³) :
    ‖fourierMonomial β k‖ = ‖(coordinateMonomial β k : ℂ)‖ := by
  simp [fourierMonomial, coordinateMonomial, norm_prod, norm_pow]

/-- The phase in `(ik)^β` preserves square integrability. -/
lemma memLp_coordinateMonomial_iff {m : ℕ} (β : MultiIndex m)
    (u : L²₃) :
    MemLp (fun k => (coordinateMonomial β k : ℂ) * (physicalFourier ℝ³ ℂ) u k) 2 volume ↔
      MemLp (fun k => fourierMonomial β k * (physicalFourier ℝ³ ℂ) u k) 2 volume := by
  have hR : AEStronglyMeasurable (fun k => (coordinateMonomial β k : ℂ) *
      (physicalFourier ℝ³ ℂ) u k) volume :=
    (Complex.continuous_ofReal.comp (continuous_coordinateMonomial β)).aestronglyMeasurable.mul
      (Lp.stronglyMeasurable ((physicalFourier ℝ³ ℂ) u)).aestronglyMeasurable
  have hI : AEStronglyMeasurable (fun k => fourierMonomial β k *
      (physicalFourier ℝ³ ℂ) u k) volume :=
    (continuous_fourierMonomial β).aestronglyMeasurable.mul
      (Lp.stronglyMeasurable ((physicalFourier ℝ³ ℂ) u)).aestronglyMeasurable
  have hn : ∀ᵐ k ∂volume,
      ‖fourierMonomial β k * (physicalFourier ℝ³ ℂ) u k‖ =
        ‖(coordinateMonomial β k : ℂ) * (physicalFourier ℝ³ ℂ) u k‖ :=
    Eventually.of_forall (fun k => by rw [norm_mul, norm_mul, norm_fourierMonomial])
  exact ⟨fun h => h.congr_norm hI (Filter.EventuallyEq.symm hn), fun h => h.congr_norm hR hn⟩

/-- The L² coordinate-moment criterion with the phase removed. -/
theorem exists_weakSpace_iff_coordinate_moments (m : ℕ) (u : L²₃) :
    (∃ g : WeakSpace m, g.val (MultiIndex.zero m) = u) ↔
      ∀ β : MultiIndex m,
        MemLp (fun k => (coordinateMonomial β k : ℂ) * (physicalFourier ℝ³ ℂ) u k) 2 volume := by
  rw [exists_weakSpace_iff_fourier_moments]
  exact forall_congr' (fun β => (memLp_coordinateMonomial_iff β u).symm)

end StrongCoupling.Analysis.Sobolev

end
