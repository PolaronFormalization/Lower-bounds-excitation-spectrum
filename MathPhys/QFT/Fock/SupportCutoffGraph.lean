module

public import MathPhys.QFT.Fock.SupportCutoff
public import MathPhys.QFT.Fock.NumberCoordinates

/-!
# Support cutoffs on maximal number and multiplier graphs

The support projection restricts to every number-power domain and to
every maximal real multiplication domain. The corresponding operator
actions commute exactly. In particular it commutes with the complete
shifted-number-root coordinates used for field convergence.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace Fock

theorem supportCutoff_shiftedNumberPower_graph (s : Set Momentum) (hs : MeasurableSet s) (r : ℝ)
    {u v : Space} (hu : (u, v) ∈ (shiftedNumberPower r).graph) :
    (supportCutoff s hs u, supportCutoff s hs v) ∈ (shiftedNumberPower r).graph :=
  boundedMultiplier_shiftedNumberPower_graph _ _ _ _ _ r hu

def supportCutoffPowerInput (s : Set Momentum) (hs : MeasurableSet s) (r : ℝ) :
    (numberPower r).domain →ₗ[ℂ] (numberPower r).domain where
  toFun u := ⟨supportCutoff s hs (u : Space), by
    have h := supportCutoff_numberPower_graph s hs r ((numberPower r).mem_graph u)
    obtain ⟨v, hv, _⟩ := (numberPower r).mem_graph_iff.mp h
    change (v : Space) = supportCutoff s hs (u : Space) at hv
    rw [← hv]
    exact v.property⟩
  map_add' u v := Subtype.ext ((supportCutoff s hs).map_add (u : Space) (v : Space))
  map_smul' c u := Subtype.ext ((supportCutoff s hs).map_smul c (u : Space))

@[simp] theorem supportCutoffPowerInput_coe (s : Set Momentum) (hs : MeasurableSet s)
    (r : ℝ) (u : (numberPower r).domain) :
    (supportCutoffPowerInput s hs r u : Space) = supportCutoff s hs (u : Space) := rfl

theorem supportCutoffPowerInput_action (s : Set Momentum) (hs : MeasurableSet s)
    (r : ℝ) (u : (numberPower r).domain) :
    numberPower r (supportCutoffPowerInput s hs r u) = supportCutoff s hs (numberPower r u) :=
  (numberPower r).mem_graph_snd_inj ((numberPower r).mem_graph (supportCutoffPowerInput s hs r u))
    (supportCutoff_numberPower_graph s hs r ((numberPower r).mem_graph u)) rfl

def supportCutoffRoot (s : Set Momentum) (hs : MeasurableSet s) : NumberRoot →ₗ[ℂ] NumberRoot :=
  supportCutoffPowerInput s hs (1 / 2)

@[simp] theorem supportCutoffRoot_coe (s : Set Momentum) (hs : MeasurableSet s) (u : NumberRoot) :
    (supportCutoffRoot s hs u : Space) = supportCutoff s hs (u : Space) := rfl

theorem supportCutoffRoot_action (s : Set Momentum) (hs : MeasurableSet s) (u : NumberRoot) :
    numberPower (1 / 2) (supportCutoffRoot s hs u) = supportCutoff s hs (numberPower (1 / 2) u) :=
  supportCutoffPowerInput_action s hs (1 / 2) u

theorem supportCutoffRoot_coordinates (s : Set Momentum) (hs : MeasurableSet s) (u : NumberRoot) :
    numberRootCoordinates (supportCutoffRoot s hs u) = supportCutoff s hs (numberRootCoordinates u) :=
  (shiftedNumberPower (1 / 2)).mem_graph_snd_inj
    ((shiftedNumberPower (1 / 2)).mem_graph (shiftedRootInput (supportCutoffRoot s hs u)))
    (supportCutoff_shiftedNumberPower_graph s hs (1 / 2)
      ((shiftedNumberPower (1 / 2)).mem_graph (shiftedRootInput u))) rfl

def supportCutoffMultiplierInput (s : Set Momentum) (hs : MeasurableSet s)
    (m : ∀ n, Configuration n → ℝ) (hm : ∀ n, Measurable (m n))
    (hms : ∀ n (τ : Equiv.Perm (Fin n)) k, m n (fun i => k (τ i)) = m n k) :
    (realMultiplier m hm hms).domain →ₗ[ℂ] (realMultiplier m hm hms).domain where
  toFun u := ⟨supportCutoff s hs (u : Space), by
    have h := supportCutoff_realMultiplier_graph s hs m hm hms ((realMultiplier m hm hms).mem_graph u)
    obtain ⟨v, hv, _⟩ := (realMultiplier m hm hms).mem_graph_iff.mp h
    change (v : Space) = supportCutoff s hs (u : Space) at hv
    rw [← hv]
    exact v.property⟩
  map_add' u v := Subtype.ext ((supportCutoff s hs).map_add (u : Space) (v : Space))
  map_smul' c u := Subtype.ext ((supportCutoff s hs).map_smul c (u : Space))

@[simp] theorem supportCutoffMultiplierInput_coe (s : Set Momentum) (hs : MeasurableSet s)
    (m : ∀ n, Configuration n → ℝ) (hm : ∀ n, Measurable (m n))
    (hms : ∀ n (τ : Equiv.Perm (Fin n)) k, m n (fun i => k (τ i)) = m n k)
    (u : (realMultiplier m hm hms).domain) :
    (supportCutoffMultiplierInput s hs m hm hms u : Space) = supportCutoff s hs (u : Space) := rfl

theorem supportCutoffMultiplierInput_action (s : Set Momentum) (hs : MeasurableSet s)
    (m : ∀ n, Configuration n → ℝ) (hm : ∀ n, Measurable (m n))
    (hms : ∀ n (τ : Equiv.Perm (Fin n)) k, m n (fun i => k (τ i)) = m n k)
    (u : (realMultiplier m hm hms).domain) :
    realMultiplier m hm hms (supportCutoffMultiplierInput s hs m hm hms u) =
      supportCutoff s hs (realMultiplier m hm hms u) :=
  (realMultiplier m hm hms).mem_graph_snd_inj
    ((realMultiplier m hm hms).mem_graph (supportCutoffMultiplierInput s hs m hm hms u))
    (supportCutoff_realMultiplier_graph s hs m hm hms ((realMultiplier m hm hms).mem_graph u)) rfl

end Fock
