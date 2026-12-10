# Spatial coordinates and the two trial maps

Start with [`ExcitationLowerBound.Trial`](../ExcitationLowerBound/Trial.lean).
It constructs two linear maps through the same tube domain
`CenterTubeJointDomain b α δ` with energy form `tubeForm b α δ ha`.
The auxiliary basis `b` can be any orthonormal basis of the one-phonon
space. [`Main`](../ExcitationLowerBound/Main.lean) chooses the Hessian basis
for both maps.

```lean
import ExcitationLowerBound.Trial

#check Spatial.Coordinates.physical_form_eq
#check Spatial.Coordinates.physical_value_eq_fiberLevel
#check ExcitationLowerBound.fixed_tube_cutoff
#check ExcitationLowerBound.fixed_tube_lift
#check ExcitationLowerBound.quadratic_fiberTransport
```

## From momentum fibers to spatial coordinates

[`StrongCoupling.Hamiltonian.Fiber`](../StrongCoupling/Hamiltonian/Fiber.lean)
defines the rescaled Hamiltonian by conjugating the signed PolaronLibrary
fiber at momentum $\alpha P$ with the Fock dilation and multiplying the
energy by $\alpha^{-2}$. The [scaling convention](../StrongCoupling/Hamiltonian/Scaling.lean)
uses $g=-\sqrt{\alpha}(2\pi)^{-3/2}$. The theorem `fiberLevel_eq_canonical`
relates the resulting levels to the library's nonnegative coupling $g^2$.

At zero momentum and $\alpha\ge 1$, the
[Fourier comparison](../StrongCoupling/Spatial/Coordinates/Comparison.lean)
allows the proof to use spatial configurations for support conditions,
empirical measures and Gaussian integrals. In `Spatial.Coordinates`,
`domainFourier` identifies the energy domains and preserves the ambient
norm. The theorem `domain_diagonal_eq` identifies the energies,
`physical_form_eq` identifies the forms by polarization and
`physical_value_eq_fiberLevel` identifies every min–max value.
The inverse map preserves a hard number cutoff by
`ExcitationLowerBound.cutoff_domainFourier_symm`.

## Reusable spatial theory

Import [`StrongCoupling.Spatial`](../StrongCoupling/Spatial.lean) for the
spatial construction. Many auxiliary results are in `Spatial.Bosons` and
`Spatial.Analysis`. The paper's trial maps are in `ExcitationLowerBound`.

| Component under `StrongCoupling.Spatial` | Mathematical role |
| --- | --- |
| [Fock](../StrongCoupling/Spatial/Fock) and [Occupation](../StrongCoupling/Spatial/Occupation) | Symmetric sectors, number operators, fields and finite families of modes |
| [Fourier](../StrongCoupling/Spatial/Fourier) | Second quantization, changes of variables, total momentum and number graphs |
| [Interaction](../StrongCoupling/Spatial/Interaction) and [Energy](../StrongCoupling/Spatial/Energy) | Weighted forms, their domains and removal of the ultraviolet cutoff |
| [Coherent](../StrongCoupling/Spatial/Coherent) | Coherent-state moments and resolutions on finite sets of modes |
| [Probability](../StrongCoupling/Spatial/Probability) | Sampling, empirical polynomial kernels and tests for a translation orbit |
| [Coordinates](../StrongCoupling/Spatial/Coordinates) | Transport of the spatial form and its levels to the scaled momentum fiber |

To copy this theory and its local dependencies into a new Lake project,
run [`scripts/export.py`](../scripts/export.py) from the repository root.

```bash
python3 scripts/export.py ../spatial-theory StrongCoupling.Spatial
```

## Localizing in a tube with the first map

Write $E$ for the Pekar minimum `massEnergy 1`. Fix a positive radius
$\delta$, number cutoff constant $C_0$ and energy parameter $D$.
For sufficiently large $\alpha$, `fixed_tube_cutoff` acts on unit vectors
supported in sectors $n\le C_0\alpha^2$ with energy at most
$E+D\alpha^{-2}$. The image retains at least half the squared norm.
Its Rayleigh quotient exceeds the input energy by at most $C\alpha^{-4}$.

1. [Number localization](../StrongCoupling/Localization.lean) imposes
   the number window on the entire low-energy trial space with one linear map.
2. [Electron localization](../ExcitationLowerBound/Electron/Localization)
   and [coherent-state estimates](../ExcitationLowerBound/Coherent)
   control invariant density polynomials and field displacement. The
   [orbit test](../ExcitationLowerBound/Moments/SingleOrbitDetection.lean)
   combines two centered tests on independent blocks. A separate mass test
   handles finite empirical measures, including the zero measure.
3. The [concentration estimates](../ExcitationLowerBound/Concentration/FiberOrbitConcentration.lean)
   bound the probability outside a fixed neighborhood of the translation
   orbit by $C(\sqrt{\varepsilon}+\alpha^{-2/29})$ for states with energy
   at most $E+\varepsilon$ and the given number cutoff.
   `quantitativeFullOrbitConcentration` holds for $\alpha\ge 1$ and
   $0\le\varepsilon\le 1$. A broad electron envelope transfers the estimate
   to the fiber. `quantitativeFiberOrbitConcentration` holds for sufficiently
   large $\alpha$ and $0\le\varepsilon\le 1/2$.
4. The [exterior gap](../ExcitationLowerBound/Tube/Gap), [coarse lower bound](../ExcitationLowerBound/Ground)
   and [smooth partition](../ExcitationLowerBound/Tube/Partition) yield
   [`fixedTubeCutoff`](../ExcitationLowerBound/Tube/FixedTubeCutoff.lean).
   Composing with the inverse Fourier map gives `fixed_tube_cutoff`.

## Gaussian lifting and projection with the second map

For a given energy window, `fixed_tube_lift` selects a sufficiently small
positive radius. For a nonzero tube vector $v$ with Rayleigh quotient
$R_{\mathrm{tube}}(v)\le E+D\alpha^{-2}$, the lift $S$ satisfies

$$
\lVert Sv\rVert^2\ge \tfrac12\lVert v\rVert^2,\qquad
R_{\mathbb B_0}(Sv)\le
\alpha^2\bigl(R_{\mathrm{tube}}(v)-E\bigr)+\tfrac32+C\alpha^{-1/58}.
$$

The [collective center](../ExcitationLowerBound/Center) fixes the translation
of a configuration. [`centeredTubeDensity`](../ExcitationLowerBound/Tube/Support/CenteredDensity.lean)
uses the centered Pekar reference measure outside the tube, so the
centering and distance bounds hold pointwise in every sector.

[Gaussian averaging](../ExcitationLowerBound/Gaussian/Kernel/GaussianAveraging.lean)
gives integral identities for nonnegative observables and for bounded
measurable complex observables. The [energy estimates](../ExcitationLowerBound/Gaussian/Energy)
compare the lifted state with the full-space energy. The
[centered comparison](../ExcitationLowerBound/Comparison/CenteredComparisonTransport.lean)
uses the shifted number cutoff fraction $\theta=\alpha^{-1/29}$. Its
square root gives the error rate $\alpha^{-1/58}$.

The [homogeneous estimate](../ExcitationLowerBound/Lift/SharpLiftedTrialHomogeneity.lean)
applies to the Gaussian lift followed by the shifted ground-state projection.
Finally, [`quadraticMap`](../ExcitationLowerBound/Projection/ResidualElectronH1ReconstructionNorm.lean)
preserves the ambient norm and the quadratic diagonal when passing from
spatial coordinates to `Fock.NumberRoot`.

## Uniformity in the level index

[`NumberPreparation`](../ExcitationLowerBound/NumberPreparation.lean)
composes number localization with the two maps. The resulting map retains
at least $1/8$ of the squared norm in the energy window.
[`UniformComparison`](../ExcitationLowerBound/UniformComparison.lean)
chooses the window and constants before the trial dimension. Any trial
space leaving this window already has a sufficiently large energy supremum.

[`Reduction`](../ExcitationLowerBound/Reduction.lean) inserts the
[quadratic min–max formula](BOGOLIUBOV.md). The two $3/2$ terms cancel.
Dividing the quotient error by $\alpha^2$ gives the exponent $-2-1/58$
in strong-coupling units. The [original units](../ExcitationLowerBound/Units.lean)
give the exponent $-1/58$.
