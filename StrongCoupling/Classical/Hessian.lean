module

public import StrongCoupling.Classical.Hessian.Operator
public import StrongCoupling.Classical.Hessian.Radial
public import StrongCoupling.Classical.Hessian.Modes
public import StrongCoupling.Classical.Hessian.Trace

/-!
# Hessian of the Pekar field energy

The field Hessian `hessian` is I − K, where `responseOperator` is the positive
compact operator K. The kernel of I − K consists of the three translation
directions. The gap on their orthogonal complement gives positive internal
frequencies. The square root and the trace correction are defined before
any choice of Fock representation.
-/
