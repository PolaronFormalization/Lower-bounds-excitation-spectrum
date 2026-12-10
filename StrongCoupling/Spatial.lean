import StrongCoupling.Spatial.Analysis.BoundedMultiplierCongruence
import StrongCoupling.Spatial.Analysis.MatrixNeumannInverse
import StrongCoupling.Spatial.Coordinates.Comparison
import StrongCoupling.Spatial.Interaction.GrossTransform.FormRepresentation
import StrongCoupling.Spatial.Probability.DensityKernelProducts
import StrongCoupling.Spatial.Probability.TwoTestOrbitDetection
import StrongCoupling.Spatial.Regularity.SectorFourier

/-!
# Spatial coordinates for bosonic states

Sectorwise representations, coherent states, empirical measures, and the
coordinate change on the Fröhlich form domain. For the fiber in the original
normalization, use the statements in `Froehlich.Fiber`. For the rescaled
momentum-space form, see `StrongCoupling.Hamiltonian`.
-/
