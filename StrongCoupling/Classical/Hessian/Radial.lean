module

public import StrongCoupling.Classical.Hessian.Radial.Kernel

/-!
# Nondegeneracy in the radial sector

After rescaling the centered minimizer to the unit Choquard equation, a
Wronskian comparison excludes nonzero homogeneous solutions. Subtracting
the infinitesimal dilation removes the rank-one term from the linearization.
Elliptic regularity and testing with real and imaginary parts then give
`StrongCoupling.Pekar.unitLinearized_real_form_radial_kernel_trivial` on H¹.
-/
