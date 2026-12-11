# Reusing the Pekar theory

[`StrongCoupling.Classical`](../StrongCoupling/Classical.lean) contains the
classical theory and has no Fock space dependencies. Its main declarations
live in `StrongCoupling.Pekar`. The Sobolev spaces and translations live
in `StrongCoupling.Analysis.Sobolev`.

```lean
import StrongCoupling.Classical

open StrongCoupling.Pekar

#check joint_minimizer_iff
#check global_electron_stability
#check responseOperator
#check hessian
#check hessian_electron_square
#check hessian_kernel_eq_translationSpace
#check bogoliubovCorrection_eq_series
```

## Ground states and compactness

[`StrongCoupling.Classical.GroundState`](../StrongCoupling/Classical/GroundState.lean)
covers the electron, field and joint minimization problems. For an electron
`u : WeakSpace 1`, the wave function is `u.val (MultiIndex.zero 1)`. Its
squared $L^2$ norm is the mass. Write $E$ for `massEnergy 1`. For any
complex $L^2$ field `η`, `jointEnergy_eq_add_sq` gives the identity
`jointEnergy u η = electronEnergy u + ‖η - optimalField u‖ ^ 2`.

- `joint_minimizing_sequence_compactness` applies to a sequence of unit-mass
  electrons and fields whose joint energies tend to $E$. Along a subsequence,
  translating both components by the same sequence of shifts gives strong
  convergence in $H^1 \times L^2$. Translation by $a$ sends $f(x)$ to $f(x-a)$.
- `joint_minimizer_iff` classifies minimizing pairs as common translates of
  `centeredMinimizer` and `centeredField` with a free phase on the electron.
  For one component use `minimizer_iff_translate_centered` or
  `field_minimizer_iff_translate`.
- `centeredRepresentative_exponential_decay` bounds each iterated coordinate
  derivative of `centeredRepresentative` by a constant times $e^{-a|x|}$
  for $0<a<\sqrt{-3E}$. It also gives all polynomial moments of the density.

## Electron variations and stability

[`StrongCoupling.Classical.Electron`](../StrongCoupling/Classical/Electron.lean)
works with a unit-mass minimizer `u` that has a smooth, strictly positive
real representative. On `electronOrthogonal u`, defined by complex $L^2$
orthogonality in $H^1$, `exists_electronForm_h1_equivalence` bounds
`electronForm u` above and below by positive multiples of the squared
$H^1$ norm. The theorem `reducedInverseH1_spec` gives the weak equation
for any complex $L^2$ source.

[`StrongCoupling.Classical.Stability`](../StrongCoupling/Classical/Stability.lean)
includes three estimates useful for trial states.

| Theorem | Hypotheses and conclusion |
| --- | --- |
| `quartic_cubic_remainder` | For $z$ orthogonal to `centeredMinimizer` in the **real** $L^2$ inner product with $\lVert z\rVert_{H^1}\le 1$, the energy of `normalizedTangent centeredMinimizer z 1` differs from $E$ plus `quadraticForm z` by at most `quarticRemainderConstant * ‖z‖ ^ 3`. |
| `global_electron_stability` | For unit mass and electron energy at most $E+1$, the excess energy controls the squared $H^1$ distance to the phase and translation orbit. |
| `global_field_stability` | For any field, the excess field energy controls the squared $L^2$ distance to the translation orbit. |

## Hessian and internal modes

In [`StrongCoupling.Classical.Hessian`](../StrongCoupling/Classical/Hessian.lean),
`responseOperator` is the positive compact response operator $K$ on real
$L^2$ and `hessian` is the Pekar field Hessian $I-K$.
For a real field direction $\eta$ and an electron variation
`h ∈ electronOrthogonal centeredMinimizer`, `hessian_electron_square`
splits the joint quadratic coefficient into
`electronForm centeredMinimizer (h + electronResponse η)` and
$\langle\eta,(I-K)\eta\rangle$. Taking `h = -electronResponse η` cancels
the first term. The lemma `electronResponse_mem` gives the required orthogonality.

The theorem `hessian_kernel_eq_translationSpace` identifies the kernel of
$I-K$ with the three translation directions. On their orthogonal complement,
`internalFieldSpace`, the restriction of $K$ is `internalResponseOperator`.
The basis `internalHessianBasis` diagonalizes both $K$ and $I-K$ on this space.
The eigenvalues $\kappa_j$ of $K$ (`internalResponseEigenvalue j`) are nonincreasing.
The frequencies $\nu_j=\sqrt{1-\kappa_j}$ (`internalModeFrequency j`) start at
index zero.

The identities `bogoliubovCorrection_realTrace` and `bogoliubovCorrection_eq_series` give

$$
c_{\mathrm{Bog}}
= -\tfrac12 \operatorname{Tr}(I-\sqrt{I-K})
= -\tfrac32 + \tfrac12\sum_{j\ge 0}(\nu_j-1).
$$

The three translations contribute $-3/2$. Use `internalModeFrequency_shift_summable`
for convergence of the series.

## From frequencies to trial spaces

[`StrongCoupling.Bogoliubov.Occupations`](../StrongCoupling/Bogoliubov/Occupations.lean)
orders the internal occupations below energy one without importing Fock space.
In `StrongCoupling.Bogoliubov`, `orderedOccupationLevels_spec` counts these
occupations with multiplicity. The value `occupationLevel n` is $\Lambda_{n+1}$.
The vacuum has index zero and index one gives the lowest internal frequency.

For dimension $n$, `occupationLevels_finite_mode_stabilization n` supplies
a common mode cutoff for the first $n$ occupations. At any larger cutoff,
every other occupation supported below it has energy at least `occupationLevel n`.
See the [Bogoliubov guide](BOGOLIUBOV.md) for the additive correction and
the min–max identity.

## Export a standalone project

Run [`scripts/export.py`](../scripts/export.py) from the repository root with
a new destination. The default export includes the entire classical theory.
To select a smaller set of modules, give one or more entry points.

```bash
python3 scripts/export.py ../pekar-theory
python3 scripts/export.py ../ground-states StrongCoupling.Classical.GroundState
python3 scripts/export.py ../field-response StrongCoupling.Classical.Hessian
```

Each export includes the local imports, a `StrongCoupling.lean` entry point,
the license and the pinned build configuration. Inside the exported directory,
run `lake exe cache get` and `lake build`. In a project with the same
PolaronLibrary revision, you can copy the exported `StrongCoupling/` tree and
import the selected modules directly. Keep the target project's existing
`StrongCoupling.lean` if it has one.
