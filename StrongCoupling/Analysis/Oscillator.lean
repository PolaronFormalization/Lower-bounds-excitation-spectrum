module

public import StrongCoupling.Analysis.Oscillator.FiniteMode.Profiles
public import StrongCoupling.Analysis.Oscillator.OneMode.Transform
public import StrongCoupling.Analysis.Oscillator.OneMode.Vacuum

/-!
# Harmonic oscillators and finite squeezing

The Hermite basis identifies the graph of weak differentiation and multiplication by
position with a weighted sequence space via `mem_domain_iff_weighted_summable`.
The one-mode dilation diagonalizes the quadratic form on its full form domain
(`oneModeForm_dilation`). The ladder transformation gives the matrix recurrence
`oneModeDilation_recurrence`. Joint occupation coordinates include an arbitrary residual
space with a nonnegative integer weight. This permits the same finite-mode construction
in every sector of the remaining modes.
-/
