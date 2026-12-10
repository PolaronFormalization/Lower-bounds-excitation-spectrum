module

public import StrongCoupling.Classical.Hessian.Operator.Injectivity
public import StrongCoupling.Classical.Hessian.Operator.ZeroModes

/-!
# The real Pekar Hessian

`StrongCoupling.Pekar.hessian` is the positive response operator K on real
L² at the centered minimizer. The quadratic term in the field energy is
given by I − K. In particular, `hessian_injective` concerns K, whereas
`hessianTranslationSpace_le_kernel` concerns I − K.

The kernel estimates give a summable diagonal bound for K on orthonormal
families. The response factorization then gives positivity, compactness and
finite trace. Differentiating the orbit identifies three independent
translation directions on which K acts as the identity.
-/
