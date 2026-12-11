module

public import StrongCoupling.Classical.Hessian.Operator.Injectivity
public import StrongCoupling.Classical.Hessian.Operator.ZeroModes

/-!
# The real Pekar Hessian

At the centered minimizer, `responseOperator` is the positive response K
on real L² and `hessian` is the field Hessian I − K. The response operator
is injective. The Hessian vanishes on the translation space.

The kernel estimates give a summable diagonal bound for K on orthonormal
families. The response factorization then gives positivity, compactness and
finite trace. Differentiating the orbit identifies three independent
translation directions on which K acts as the identity.
-/
