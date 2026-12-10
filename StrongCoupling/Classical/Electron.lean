module

public import StrongCoupling.Classical.Electron.SquareCompletion

/-!
# The electron form at a Pekar minimizer

For any normalized minimizer with a smooth positive representative, the
ground state transform identifies the nullspace of the electron form.
On the L²-orthogonal complement of the minimizer, the form is positive
and its norm is equivalent to the H¹ norm. Riesz representation on this
Hilbert space constructs the reduced inverse and gives the energy identity
used in the second variation.

The main results in `StrongCoupling.Pekar` are `electronForm_null`,
`exists_electronForm_l2_gap`, `exists_electronForm_h1_equivalence`,
`reducedInverseH1_spec`, and `electron_square_completion`.
-/
