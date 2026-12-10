module

public import MathPhys.QFT.Fock.Operators
public import MathPhys.Analysis.Operators.BlockShiftAdjoint

/-!
# The full creation and annihilation adjoints

The maximal creation and annihilation operators are mutual Hilbert-space
adjoints. Consequently both are closed. The identities include their
whole maximal domains; they strengthen the pairing on the common
square-root number domain.
-/

@[expose] public section

noncomputable section

namespace Fock

theorem creation_adjoint (f : OneParticleSpace) : (creation f).adjoint = annihilation f :=
  lp.raise_adjoint _ _ (creationSector_pairing f)

theorem annihilation_adjoint (f : OneParticleSpace) : (annihilation f).adjoint = creation f :=
  lp.lower_adjoint _ _ (creationSector_pairing f)

theorem creation_isClosed (f : OneParticleSpace) : (creation f).IsClosed := by
  rw [← annihilation_adjoint]
  exact LinearPMap.adjoint_isClosed (annihilation_dense f)

theorem annihilation_isClosed (f : OneParticleSpace) : (annihilation f).IsClosed := by
  rw [← creation_adjoint]
  exact LinearPMap.adjoint_isClosed (creation_dense f)

end Fock
