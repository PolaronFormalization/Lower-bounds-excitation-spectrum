# Lower bounds on the excitation spectrum of the strongly coupled polaron

[![Lean verification](https://github.com/PolaronFormalization/Lower-bounds-excitation-spectrum/actions/workflows/verify.yml/badge.svg?branch=main)](https://github.com/PolaronFormalization/Lower-bounds-excitation-spectrum/actions/workflows/verify.yml)

A Lean 4 / Mathlib formalization of lower bounds on the min–max values of
the Fröhlich fiber Hamiltonian at zero total momentum in the strong-coupling
limit. The mathematical arguments are based on

> D. Mitrouskas, *The excitation spectrum of the strongly coupled polaron* (manuscript).

## Main theorem

We consider the Fröhlich fiber Hamiltonian for $P\in\mathbb R^3$

$$
H_\alpha(P)=(P-P_f)^2+\alpha^{-2}N-\alpha^{-1}\Phi(v),
\qquad v(y)=\frac{1}{2\pi^2|y|^2},\qquad \alpha>0.
$$

Here the phonons are represented in position space. The Hamiltonian is
obtained by rescaling the fiber Hamiltonian constructed in
[PolaronLibrary](https://github.com/PolaronFormalization/PolaronLibrary).
The singular interaction is understood in the quadratic-form sense.

In [`ExcitationLowerBound.excitation_lower_bound`](ExcitationLowerBound/Main.lean), we prove the following theorem:

There exist constants $C>0$ and $\alpha_0\geq1$ such that, for every
$n\geq1$ and $\alpha\geq\alpha_0$,

$$
\mu_n(H_\alpha(0))\geq e^{\mathrm{Pek}}+\alpha^{-2}(c_{\mathrm{Bog}}+\Lambda_n)
-C\alpha^{-(2+1/58)}.
$$

Here $\mu_n$ denotes the $n$th min–max value, $e^{\mathrm{Pek}}$ the Pekar
energy, $c_{\mathrm{Bog}}$ the Bogoliubov correction and $\Lambda_n$ the
internal quadratic excitation energies below one, counted with multiplicity.

The present formalization does **not** establish:

- The matching upper bounds and the resulting two-term asymptotic expansion.
- The identification of the min–max values of $H_\alpha(0)$ with discrete eigenvalues below its essential spectrum.

## Selected formalized results

Besides the main theorem, the repository contains the following results. The links point to the corresponding Lean declarations.

| Result | Lean declarations |
| --- | --- |
| Existence and uniqueness of Pekar minimizers, modulo translations and the electron phase | [`joint_minimizer_iff`](StrongCoupling/Classical/GroundState.lean#L51); [`field_minimizer_iff_translate`](StrongCoupling/Classical/GroundState.lean#L40) |
| Compactness of minimizing sequences modulo translations; regularity and decay of the centered minimizer | [`joint_minimizing_sequence_compactness`](StrongCoupling/Classical/Minimizers/Existence.lean#L83); [`centeredRepresentative_exponential_decay`](StrongCoupling/Classical/Minimizers/Centered.lean#L230) |
| Quantitative stability of the Pekar–Choquard and field functionals | [`global_electron_stability`](StrongCoupling/Classical/Stability/Global.lean#L64); [`global_field_stability`](StrongCoupling/Classical/Stability/Field.lean#L236) |
| Electronic spectral gap and reduced inverse | [`exists_electronForm_l2_gap`](StrongCoupling/Classical/Electron/Gap.lean#L183); [`reducedInverseH1_spec`](StrongCoupling/Classical/Electron/Response.lean#L76) |
| Pekar Hessian: positivity and trace estimate for $K$, the translation kernel of $I-K$, and the gap on its orthogonal complement | [`hessian_traceEstimate`](StrongCoupling/Classical/Hessian/Operator/Definition.lean#L112); [`hessian_kernel_eq_translationSpace`](StrongCoupling/Classical/Hessian/Gap.lean#L204); [`hessian_complement_gap`](StrongCoupling/Classical/Hessian/Gap.lean#L316) |
| Bogoliubov transformation and unitary diagonalization of the coercive quadratic Hamiltonian | [`bogoliubov_transformation`](StrongCoupling/Bogoliubov/Canonical.lean#L52); [`diagonalization`](StrongCoupling/Bogoliubov/Diagonalization.lean#L78) |
| Ordering of the internal occupation energies with multiplicity and identification of the quadratic min–max values | [`orderedOccupationLevels_spec`](StrongCoupling/Bogoliubov/Occupations.lean#L289); [`quadratic_levels`](StrongCoupling/Bogoliubov/Levels.lean#L40) |
| Quantitative concentration of low-energy fiber states near the Pekar orbit, under a phonon number cutoff | [`quantitativeFiberOrbitConcentration`](ExcitationLowerBound/Concentration/FiberOrbitConcentration.lean#L300) |
| Gaussian averaging and the sharp energy cost of the Gaussian lift | [`gaussian_averaging_complex`](ExcitationLowerBound/Gaussian/Kernel/GaussianAveraging.lean#L151); [`sharpGaussianLiftBound`](ExcitationLowerBound/Gaussian/Energy/SharpGaussianLiftBound.lean#L315) |
| Tube localization, lift to the quadratic problem and variational comparison | [`fixed_tube_cutoff`](ExcitationLowerBound/Trial.lean#L49); [`fixed_tube_lift`](ExcitationLowerBound/Trial.lean#L65); [`uniform_lower_bound_of_transport`](ExcitationLowerBound/UniformComparison.lean#L28) |

## The main theorem in Lean

The main result is formalized in
[`ExcitationLowerBound.excitation_lower_bound`](ExcitationLowerBound/Main.lean):

```lean
open StrongCoupling.Hamiltonian StrongCoupling.MinMax

theorem excitation_lower_bound :
    ∃ C A : ℝ, 0 < C ∧ 1 ≤ A ∧ ∀ n : ℕ, 1 ≤ n → ∀ (α : ℝ) (hα : 0 < α), A ≤ α →
      StrongCoupling.Pekar.massEnergy 1 + α ^ (-2 : ℝ) *
          (StrongCoupling.Pekar.bogoliubovCorrection +
            StrongCoupling.Bogoliubov.occupationLevel (n - 1)) -
        C * α ^ (-2 - (1 / 58 : ℝ)) ≤ fiberLevel α hα 0 n
```

To facilitate mathematical inspection of this statement, we briefly
explain the relevant definitions. The quantifiers specify a single pair
of constants `C` and `A`, independent of `n` and `α`. The hypothesis
`hα : 0 < α` is required in the definition of the rescaled Hamiltonian.
The declaration [`library_excitation_lower_bound`](ExcitationLowerBound/Main.lean)
gives the equivalent statement in the original energy and coupling
normalization of PolaronLibrary.

### Hamiltonian

The declaration `fiberLevel` uses the rescaled fiber form in
[`StrongCoupling/Hamiltonian/Fiber.lean`](StrongCoupling/Hamiltonian/Fiber.lean).
The corresponding self-adjoint operator is defined by

```lean
def fiber : Fock.Space →ₗ.[ℂ] Fock.Space :=
  ((α⁻¹ ^ 2 : ℝ) : ℂ) •
    (Froehlich.Signed.Fiber.hamiltonian (signedCoupling α) (α • P)).unitaryConj
      (Fock.dilation α hα)
```

Here [`Fock.Momentum`](MathPhys/QFT/Fock/Configuration.lean) is the
three-dimensional Euclidean space and
[`Fock.Space`](MathPhys/QFT/Fock/Basic.lean) is the bosonic Fock space over
$L^2(\mathbb R^3;\mathbb C)$. The notation `→ₗ.[ℂ]` denotes a complex-linear
operator with a specified domain.

The declaration [`Froehlich.Signed.Fiber.hamiltonian`](Froehlich/Coupling/Fiber.lean)
represents the library Hamiltonian

$$
H_g^{\mathrm{lib}}(P)=(P-P_f)^2+N+\Phi(g/|k|).
$$

The [signed coupling](StrongCoupling/Hamiltonian/Scaling.lean) and
[second-quantized dilation](StrongCoupling/Fock/Dilation.lean) implement

$$
g_\alpha=-\frac{\sqrt\alpha}{(2\pi)^{3/2}},
\qquad (D_\alpha f)(k)=\alpha^{3/2}f(\alpha k).
$$

Thus `fiber α hα P` represents

$$
\alpha^{-2}\Gamma(D_\alpha)H_{g_\alpha}^{\mathrm{lib}}(\alpha P)
\Gamma(D_\alpha)^*.
$$

Its quadratic form is

```lean
def fiberForm : CoerciveForm (Froehlich.Fiber.EnergySpace (α • P)) Fock.Space :=
  scaleEnergy ((Froehlich.Signed.Fiber.form (signedCoupling α) (α • P)).unitaryTransport
    (Fock.dilation α hα)) (α⁻¹ ^ 2) (by positivity)
```

The theorem [`fiberForm_operator`](StrongCoupling/Hamiltonian/Fiber.lean)
identifies its associated operator with `fiber`. The free and singular
interaction terms in the rescaled form are identified in
[`FiberIdentity.lean`](StrongCoupling/Hamiltonian/FiberIdentity.lean).
The second-quantized inverse Fourier transform gives the phonon
position-space form in [`PositionForm.lean`](StrongCoupling/Hamiltonian/PositionForm.lean),
without a separate construction of the self-adjoint Hamiltonian.
A guide to the original Hamiltonian construction is provided in the
README of [PolaronLibrary](https://github.com/PolaronFormalization/PolaronLibrary).

### Min–max values

The min–max levels are defined in
[`Fiber.lean`](StrongCoupling/Hamiltonian/Fiber.lean) by

```lean
def fiberLevel (n : ℕ) : ℝ := embeddedValue (fiberForm α hα P) n
```

The declaration [`embeddedValue`](StrongCoupling/Analysis/MinMax/Embedded.lean)
applies the variational definition to the form on its embedded domain
in the ambient Hilbert space, with the inherited norm. The relevant
definitions in [`MinMax/Basic.lean`](StrongCoupling/Analysis/MinMax/Basic.lean) are

```lean
def unitEnergySet (q : Form E) (V : Submodule ℂ E) : Set ℝ :=
  (fun u : V => diagonal q (u : E)) '' sphere (0 : V) 1

noncomputable def rayleighSup (q : Form E)
    (V : Submodule ℂ E) : ℝ := sSup (unitEnergySet q V)

def trialSubspaces (n : ℕ) : Set (Submodule ℂ E) :=
  {V | FiniteDimensional ℂ V ∧ Module.finrank ℂ V = n}

noncomputable def value (q : Form E) (n : ℕ) : ℝ :=
  sInf (rayleighSup q '' trialSubspaces (E := E) n)
```

Here `diagonal q u` denotes the real part of $q(u,u)$. For the forms
in the theorem, these definitions give

$$
\mu_n(H)=\inf_{\substack{V\subset Q(H)\\\dim_{\mathbb C}V=n}}
\sup_{\substack{u\in V\\\|u\|=1}}q_H[u].
$$

In particular, the norm in the variational definition is the Fock-space
norm, not the energy-space norm. The theorem
[`fiberLevel_eq_canonical`](StrongCoupling/Hamiltonian/Fiber.lean) proves
invariance of these values under the dilation, with the overall energy
factor $\alpha^{-2}$.

### Pekar energy

The definitions of the Pekar functionals are given in
[`Classical/Functional/Basic.lean`](StrongCoupling/Classical/Functional/Basic.lean):

```lean
def optimalField (u : WeakSpace 1) : L²₃ :=
  densityField (u.val (MultiIndex.zero 1)) (memLp_six u)

def electronEnergy (u : WeakSpace 1) : ℝ :=
  gradientNorm u ^ 2 - ‖optimalField u‖ ^ 2

def massEnergy (m : ℝ) : ℝ :=
  sInf (electronEnergy '' {u : WeakSpace 1 | ‖u.val (MultiIndex.zero 1)‖ ^ 2 = m})
```

The type [`WeakSpace`](StrongCoupling/Analysis/Sobolev/WeakGraph.lean) `1`
represents $H^1(\mathbb R^3)$ as the closed graph of the weak derivatives.
The zeroth coordinate is the electron wave function. The optimal field
is $v*|u|^2$, and the theorem
[`electronEnergy_eq_coulomb`](StrongCoupling/Classical/Functional/Basic.lean)
identifies the electron functional with

$$
\mathcal K(u)=\int|\nabla u(x)|^2\,dx
-\frac{1}{4\pi}\iint\frac{|u(x)|^2|u(y)|^2}{|x-y|}\,dx\,dy.
$$

Thus `massEnergy 1` is the infimum of $\mathcal K(u)$ over normalized
electron wave functions. The joint functional `jointEnergy` is

$$
\mathcal G(u,\eta)=\|\nabla u\|_2^2
-2\operatorname{Re}\langle\eta,v*|u|^2\rangle+\|\eta\|_2^2.
$$

The identity [`jointEnergy_eq_add_sq`](StrongCoupling/Classical/Functional/Basic.lean)
shows that minimizing over the field gives $\mathcal K(u)$. Minimizing
instead over normalized electrons gives the
[field functional](StrongCoupling/Classical/Functional/FieldEnergy.lean).
The centered positive Pekar minimizer $\psi$ and the associated field
$\phi=v*\psi^2$ are defined as `centeredMinimizer` and `centeredField` in
[`Minimizers/Centered.lean`](StrongCoupling/Classical/Minimizers/Centered.lean).

### Hessian and Bogoliubov correction

Let $V_\eta(x)=-2(v*\eta)(x)$ for a real field direction $\eta$, let $Q=I-|\psi\rangle\langle\psi|$, and let $A_{\mathrm{el}}=-\Delta+V_\phi-3e^{\mathrm{Pek}}$ be the shifted electronic Hamiltonian. Write $R=(QA_{\mathrm{el}}Q)^{-1}$ on $Q L^2$ and extend it by zero on $\psi$. The paper defines the response operator $K$ on real $L^2$ by

$$
\langle\eta,K\zeta\rangle=\langle Q(V_\eta\psi),R Q(V_\zeta\psi)\rangle.
$$

The corresponding construction in Lean uses the following declarations:

- [`electronForm`](StrongCoupling/Classical/Electron/GroundState.lean#L29) is the quadratic form of $A_{\mathrm{el}}$ at the minimizer. The electronic gap gives a coercive form on the orthogonal complement of $\psi$.
- [`reducedInverseH1`](StrongCoupling/Classical/Electron/Response.lean#L46) is the reduced inverse, taking an $L^2$ source into $H^1\cap\{\psi\}^\perp$; its defining weak equation is [`reducedInverseH1_spec`](StrongCoupling/Classical/Electron/Response.lean#L76).
- [`electronResponse`](StrongCoupling/Classical/Hessian/Operator/Definition.lean#L72) applies this inverse to $V_\eta\psi$. The Gram form identity [`hessian_gram`](StrongCoupling/Classical/Hessian/Operator/Definition.lean#L94) defines the corresponding pairings of $K$. In the Lean code [`hessian`](StrongCoupling/Classical/Hessian/Operator/Definition.lean#L88) denotes **$K$**, not $I-K$.

The connection with the classical energy is made explicit by [`hessian_electron_square`](StrongCoupling/Classical/Hessian/Operator/Definition.lean#L196): the joint quadratic variation splits into an electronic square evaluated at the shifted variation $h+R Q(V_\eta\psi)$ and the field quadratic form $\langle\eta,(I-K)\eta\rangle$. Minimizing the quadratic coefficient over the electronic variation leaves the field Hessian $I-K$.

The square root of the complexification of $I-K$ is [`complexHessianSquareRoot`](StrongCoupling/Classical/Hessian/SquareRoot.lean#L167). Its square and positivity are verified in [`complexHessianSquareRoot_sq`](StrongCoupling/Classical/Hessian/SquareRoot.lean#L231) and [`complexHessianSquareRoot_positive`](StrongCoupling/Classical/Hessian/SquareRoot.lean#L246). The correction is defined in [`Hessian/Trace.lean`](StrongCoupling/Classical/Hessian/Trace.lean) by

```lean
def bogoliubovCorrection : ℝ :=
  -(1/2 : ℝ) * ((ContinuousLinearMap.id ℂ _-complexHessianSquareRoot).orthonormalTrace).toReal
```

It is minus one half of the trace of the positive defect $I-\sqrt{I-K}$, i.e.

$$
c_{\mathrm{Bog}}=\tfrac12\operatorname{Tr}(\sqrt{I-K}-I).
$$

The trace is finite. The three translation modes contribute $-3/2$; [`bogoliubovCorrection_eq_series`](StrongCoupling/Classical/Hessian/Trace.lean#L201) gives the equivalent convergent series over the internal frequencies.

### Internal excitation energies

Let $\Pi$ denote the orthogonal projection onto the kernel of $I-K$,
which is the span of $\partial_1\phi,\partial_2\phi,\partial_3\phi$.
The internal one-particle space is the orthogonal complement of this kernel.
The operator governing the internal excitations is

$$
S_{\mathrm{int}}=\sqrt{(I-K)|_{\operatorname{Ran}(I-\Pi)}},
\qquad \mathbb D_{\mathrm{int}}=\mathrm d\Gamma(S_{\mathrm{int}}).
$$

On [`internalFieldSpace`](StrongCoupling/Classical/Hessian/Eigenbasis.lean),
`internalHessianBasis` is an eigenbasis of $K$ with eigenvalues
`internalHessianEigenvalue j`. The frequencies of $S_{\mathrm{int}}$ are
$\nu_j=\sqrt{1-\kappa_j}$, where $\kappa_j$ are the internal eigenvalues of $K$
in nonincreasing order. They are defined by
[`internalModeFrequency`](StrongCoupling/Classical/Hessian/SquareRoot.lean).
The occupation energies are defined in
[`Bogoliubov/Occupations.lean`](StrongCoupling/Bogoliubov/Occupations.lean) by

```lean
def occupationEnergy (m : Occupation) : ℝ :=
  m.sum (fun j k => internalModeFrequency j * k)

def occupationLevel (n : ℕ) : ℝ := occupationEnergy (orderedOccupation n)
```

The type `Occupation` consists of finitely supported sequences of natural
numbers. Thus `occupationEnergy m` represents $\sum_j m_j\nu_j$.
The theorem [`orderedOccupationLevels_spec`](StrongCoupling/Bogoliubov/Occupations.lean)
shows that `orderedOccupation` enumerates exactly those occupations with
energy below one, in nondecreasing order. Different occupations of equal
energy are counted separately. In particular, `occupationLevel (n - 1)`
is $\Lambda_n$ in the paper, since the vacuum has index zero in Lean
and $\Lambda_1=0$ in the paper.

### Bogoliubov Hamiltonian

In the proof, the quadratic field operator associated with the Pekar
Hessian has the formal expression $\mathbb B=N-\frac14\Phi K\Phi$.
The translation modes give rise to free kinetic operators. To obtain
the internal excitation levels in the min–max comparison, the paper uses
instead the coercive operator

$$
\mathbb B_0=\mathbb B+\tfrac14\Phi\Pi\Phi
=N-\tfrac14\Phi(K-\Pi)\Phi.
$$

In [`Bogoliubov/QuadraticForm.lean`](StrongCoupling/Bogoliubov/QuadraticForm.lean),
`quadraticForm` represents its form on $D(N^{1/2})$. More explicitly,
[`quadraticForm_diagonal_eq_series`](StrongCoupling/Bogoliubov/QuadraticForm.lean)
identifies the diagonal with

$$
b_0[u]=\|N^{1/2}u\|^2-\frac14\sum_i w_i\|\Phi(e_i)u\|^2,
$$

where $(e_i)$ is the Hessian basis and $w_i$ equals zero on the
three translation modes and $\kappa_i$ on the internal modes. Its
closed form is `quadraticCoerciveForm`, and the associated self-adjoint
operator is `quadraticHamiltonian`.

The theorem [`diagonalization`](StrongCoupling/Bogoliubov/Diagonalization.lean)
constructs the unitary equivalence, including the operator domains,

$$
\mathbb U\mathbb B_0\mathbb U^*
=\mathrm d\Gamma(S_0)+c_{\mathrm{Bog}}+\tfrac32,
\qquad S_0=\sqrt{I-K+\Pi}=\sqrt{I-K}+\Pi.
$$

The frequencies of $S_0$ are one on the translation modes and $\nu_j$
on the internal modes. The same unitary implements the canonical
transformation

$$
\mathbb U a(f)\mathbb U^*=a(Af)+a^*(C\bar f),
\quad A=\tfrac12(S_0^{-1/2}+S_0^{1/2}),
\quad C=\tfrac12(S_0^{-1/2}-S_0^{1/2}),
$$

on the square-root number domain, as proved in
[`bogoliubov_transformation`](StrongCoupling/Bogoliubov/Canonical.lean).
In the code these coefficients are `normalCoefficient` and
`pairingCoefficient`. Since a translation excitation costs one,
only internal occupations contribute below the one-phonon threshold.
The corresponding variational identity is proved in
[`Bogoliubov/Levels.lean`](StrongCoupling/Bogoliubov/Levels.lean):

```lean
theorem quadratic_levels (n : ℕ) (hn : 1 ≤ n) :
    embeddedValue quadraticCoerciveForm n =
      bogoliubovCorrection + 3 / 2 + occupationLevel (n - 1)
```

In the notation of the paper this gives $\mu_n(\mathbb B_0)=c_{\mathrm{Bog}}+3/2+\Lambda_n$.
The shift $3/2$ cancels in the final lower-bound comparison.

## Source structure

The source files are organized into four main directories:

| Directory | Mathematical content |
| --- | --- |
| [`MathPhys/`](MathPhys) | General analysis and mathematical quantum field theory. |
| [`Froehlich/`](Froehlich) | Construction and properties of the Fröhlich Hamiltonians. |
| [`StrongCoupling/`](StrongCoupling) | Additional general analysis and reusable classical and quantum strong-coupling theory. |
| [`ExcitationLowerBound/`](ExcitationLowerBound) | Additional estimates and the proof of the lower-bound theorem. |

The first two directories contain a fixed copy of the corresponding
sources from [PolaronLibrary](https://github.com/PolaronFormalization/PolaronLibrary).
The `StrongCoupling` library is independent of `ExcitationLowerBound`.

<details>
<summary><strong>Mathematical contents of MathPhys/</strong></summary>

| Subdirectories | Mathematical content |
| --- | --- |
| [Operators](MathPhys/Analysis/Operators) | Unbounded operators, adjoints, self-adjointness and resolvents. |
| [Forms](MathPhys/Analysis/Forms) | Quadratic forms, representation theorems and associated operators. |
| [Spectral](MathPhys/Analysis/Spectral) | Spectra, eigenvalues, spectral bounds and ground-state energies. |
| [Fourier](MathPhys/Analysis/Fourier), [Measure](MathPhys/Analysis/Measure), [Series](MathPhys/Analysis/Series), [Spaces](MathPhys/Analysis/Spaces) | Auxiliary results in functional analysis and integration theory. |
| [Fock](MathPhys/QFT/Fock) | Bosonic Fock space, creation and annihilation operators, fields, second quantization and Weyl operators. |
| [ParticleField](MathPhys/QFT/ParticleField) | Particle-field Hilbert spaces, kinetic energies and the Lee–Low–Pines transformation. |

</details>

<details>
<summary><strong>Mathematical contents of Froehlich/</strong></summary>

| Subdirectories | Mathematical content |
| --- | --- |
| [FormFactor](Froehlich/FormFactor), [Interaction](Froehlich/Interaction) | Fröhlich form factors, ultraviolet cutoffs and interaction estimates. |
| [Full](Froehlich/Full) | Construction of the full Hamiltonian in position and momentum space, operator domains and cutoff convergence. |
| [Fiber](Froehlich/Fiber) | Construction of the fiber Hamiltonians, operator domains, spectral properties and cutoff convergence. |
| [Gross](Froehlich/Gross) | Estimates and identities for the Gross transformation. |
| [Decomposition](Froehlich/Decomposition), [DirectIntegral](Froehlich/DirectIntegral) | Fiber decomposition of the full Hamiltonian. |
| [Coupling](Froehlich/Coupling) | Nonnegative and signed coupling conventions and their equivalence. |

</details>

<details>
<summary><strong>Mathematical contents of StrongCoupling/</strong></summary>

| Subdirectories | Mathematical content |
| --- | --- |
| [Analysis](StrongCoupling/Analysis) | Sobolev spaces, Riesz potentials, compactness, spectral theory, harmonic oscillators and min–max principles. |
| [Classical](StrongCoupling/Classical) | Pekar functionals, minimizers, regularity, uniqueness, stability, electronic spectral theory and Hessian. |
| [Fock](StrongCoupling/Fock), [Hamiltonian](StrongCoupling/Hamiltonian) | Fock-space dilations, occupation representations, quadratic forms and strong-coupling Hamiltonians. |
| [Bogoliubov](StrongCoupling/Bogoliubov) | Quadratic Hamiltonian, canonical transformation, unitary diagonalization and occupation energies. |
| [Localization](StrongCoupling/Localization), [Spatial](StrongCoupling/Spatial) | Number localization, Fourier representations, spatial Fock-space and configuration-space estimates. |

</details>

<details>
<summary><strong>Mathematical contents of ExcitationLowerBound/</strong></summary>

| Subdirectories | Mathematical content |
| --- | --- |
| [Center](ExcitationLowerBound/Center), [Concentration](ExcitationLowerBound/Concentration), [Moments](ExcitationLowerBound/Moments) | Collective center, empirical observables and concentration near the Pekar orbit. |
| [Coherent](ExcitationLowerBound/Coherent), [Tube](ExcitationLowerBound/Tube), [Envelope](ExcitationLowerBound/Envelope) | Coherent-state estimates and configuration-space localization. |
| [Gaussian](ExcitationLowerBound/Gaussian), [Lift](ExcitationLowerBound/Lift), [Response](ExcitationLowerBound/Response) | Gaussian lift, its sharp energy cost and center-response estimates. |
| [Ground](ExcitationLowerBound/Ground), [Electron](ExcitationLowerBound/Electron), [Fluctuation](ExcitationLowerBound/Fluctuation), [Projection](ExcitationLowerBound/Projection), [Comparison](ExcitationLowerBound/Comparison) | Centered condensation, fluctuation cutoff, electronic projection and quadratic comparison. |
| [Trial.lean](ExcitationLowerBound/Trial.lean), [Reduction.lean](ExcitationLowerBound/Reduction.lean), [Main.lean](ExcitationLowerBound/Main.lean) | Trial-space maps, uniform variational reduction and main theorems. |

</details>

The reusable theory can be imported separately; in particular,
`import StrongCoupling.Classical` does not import Fock space.
Further reading guides are provided for the
[classical theory](docs/CLASSICAL.md), [Bogoliubov theory](docs/BOGOLIUBOV.md)
and [spatial theory](docs/SPATIAL.md). The script
[`scripts/export.py`](scripts/export.py) exports selected branches and their
local dependencies into standalone Lake projects.

## Build and verification

The entire formalization compiles without `sorry` or additional axioms.
The versions of Lean and Mathlib are specified in
[`lean-toolchain`](lean-toolchain) and
[`lake-manifest.json`](lake-manifest.json), respectively, to ensure reproducibility.

The verification checks every source module and audits every declaration
for its transitive axiom dependencies. Only `propext`, `Classical.choice`
and `Quot.sound` are permitted.

To verify the formalization locally, install Lean using
[elan](https://github.com/leanprover/elan) and ensure that Python 3 is installed.
Clone the repository and enter its directory:

```sh
git clone https://github.com/PolaronFormalization/Lower-bounds-excitation-spectrum.git
cd Lower-bounds-excitation-spectrum
```

Then run:

```sh
lake exe cache get
python3 scripts/verify.py --clean
```

The results of the automated verification, including the build log
and axiom audit, are available through
[GitHub Actions](https://github.com/PolaronFormalization/Lower-bounds-excitation-spectrum/actions).

## License

[Apache 2.0](LICENSE).
