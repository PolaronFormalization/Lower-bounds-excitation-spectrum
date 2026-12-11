# Lower bounds on the excitation spectrum of the strongly coupled polaron

[![Lean verification](https://github.com/PolaronFormalization/Lower-bounds-excitation-spectrum/actions/workflows/verify.yml/badge.svg?branch=main)](https://github.com/PolaronFormalization/Lower-bounds-excitation-spectrum/actions/workflows/verify.yml)

A Lean 4 / Mathlib formalization of lower bounds on the min–max values of
the Fröhlich fiber Hamiltonian at zero total momentum in the strong-coupling
limit. The mathematical arguments are based on

> D. Mitrouskas, *The excitation spectrum of the strongly coupled polaron* (manuscript).

The formalization also includes results from the following papers:

> E. H. Lieb, *Existence and Uniqueness of the Minimizing Solution of Choquard's Nonlinear Equation*, [doi:10.1002/sapm197757293](https://doi.org/10.1002/sapm197757293), Stud. Appl. Math. **57** (1977), 93–105.

> M. Brooks and R. Seiringer, *The Fröhlich Polaron at Strong Coupling: Part I—The Quantum Correction to the Classical Energy*, [arXiv:2207.03156](https://arxiv.org/abs/2207.03156), Commun. Math. Phys. **404** (2023), 287–337.

> E. Lenzmann, *Uniqueness of Ground States for Pseudorelativistic Hartree Equations*, [arXiv:0801.3976](https://arxiv.org/abs/0801.3976), Analysis & PDE **2** (2009), [doi:10.2140/apde.2009.2.1](https://doi.org/10.2140/apde.2009.2.1).

The results used here are the existence and uniqueness of Pekar minimizers
(Lieb), the semiclassical description of low-energy states
(Brooks–Seiringer, Theorem 3.2, in the form needed in the present paper),
and nondegeneracy of the nonrelativistic Choquard linearization
(Lenzmann, Theorem 4, in its normalized real weak-form version).
The full ground-state energy asymptotics of Brooks–Seiringer and the
pseudorelativistic results of Lenzmann are not claimed here.

## Main theorem

We consider the Fröhlich fiber Hamiltonian for $P\in\mathbb R^3$

$$
H_\alpha(P)=(P-P_f)^2+\alpha^{-2}N-\alpha^{-1}\Phi(\widehat v),
\qquad \widehat v(k)=\frac{1}{(2\pi)^{3/2}|k|},\qquad \alpha>0.
$$

Here the phonons are represented in momentum space. The Hamiltonian is
obtained by rescaling the fiber Hamiltonian constructed in
[PolaronLibrary](https://github.com/PolaronFormalization/PolaronLibrary).
The Hamiltonian is defined as a self-adjoint operator through its
quadratic form. For the localization and Gaussian lift arguments, we use
its unitarily equivalent phonon position-space representation, with
$v(y)=1/(2\pi^2|y|^2)$.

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

In comparison to the manuscript, the present formalization does **not** establish:

- The matching upper bounds and the resulting two-term asymptotic expansion.
- The identification of the min–max values of $H_\alpha(0)$ with discrete eigenvalues below its essential spectrum.

## Selected formalized results

Besides the main theorem, the following mathematical results are formalized:

| Result | Lean declarations |
| --- | --- |
| Existence and uniqueness of Pekar minimizers, modulo translations and the electron phase (Lieb) | [`joint_minimizer_iff`](StrongCoupling/Classical/GroundState.lean#L51); [`field_minimizer_iff_translate`](StrongCoupling/Classical/GroundState.lean#L40) |
| Compactness of minimizing sequences modulo translations; regularity and decay of the centered minimizer | [`joint_minimizing_sequence_compactness`](StrongCoupling/Classical/Minimizers/Existence.lean#L83); [`centeredRepresentative_exponential_decay`](StrongCoupling/Classical/Minimizers/Centered.lean#L230) |
| Quantitative stability of the Pekar–Choquard and field functionals | [`global_electron_stability`](StrongCoupling/Classical/Stability/Global.lean#L64); [`global_field_stability`](StrongCoupling/Classical/Stability/Field.lean#L236) |
| Electronic spectral gap and reduced inverse | [`exists_electronForm_l2_gap`](StrongCoupling/Classical/Electron/Gap.lean#L183); [`reducedInverseH1_spec`](StrongCoupling/Classical/Electron/Response.lean#L76) |
| Nondegeneracy of the normalized real Choquard linearization in weak form (Lenzmann) | [`unitLinearizedForm_kernel_iff`](StrongCoupling/Classical/Hessian/UnitKernel.lean#L200); [`physicalTranslationKernel_characterization`](StrongCoupling/Classical/Hessian/Scaling.lean#L384) |
| Positivity and trace estimate for the response operator $K$, the translation kernel of the Pekar Hessian $I-K$, and the gap on its orthogonal complement | [`responseOperator_traceEstimate`](StrongCoupling/Classical/Hessian/Operator/Definition.lean#L121); [`hessian_kernel_eq_translationSpace`](StrongCoupling/Classical/Hessian/Gap.lean#L204); [`hessian_complement_gap`](StrongCoupling/Classical/Hessian/Gap.lean#L314) |
| Bogoliubov transformation and unitary diagonalization of the coercive quadratic Hamiltonian | [`bogoliubov_transformation`](StrongCoupling/Bogoliubov/Canonical.lean#L52); [`diagonalization`](StrongCoupling/Bogoliubov/Diagonalization.lean#L78) |
| Ordering of the internal occupation energies with multiplicity and identification of the quadratic min–max values | [`orderedOccupationLevels_spec`](StrongCoupling/Bogoliubov/Occupations.lean#L289); [`quadratic_levels`](StrongCoupling/Bogoliubov/Levels.lean#L40) |
| Semiclassical estimates for finite-body observables and the Weyl-shifted number, with a common probability measure on Pekar translates (Brooks–Seiringer) | [`simultaneousPekarConcentration_cutoff`](ExcitationLowerBound/Moments/ProbabilityQuadraticBounds.lean#L174) |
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
of constants `C` and `A`, independent of `n` and `α`. The argument
`hα : 0 < α` supplies a proof of positivity for the dilation; it is
not an independent parameter, since `A ≤ α` and `1 ≤ A` imply it.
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

The [signed coupling](StrongCoupling/Hamiltonian/Scaling.lean) is defined by

```lean
def signedCoupling (α : ℝ) : ℝ := -(Real.sqrt α * fourierConstant)
```

where [`fourierConstant_eq`](StrongCoupling/Hamiltonian/Scaling.lean)
identifies `fourierConstant` with $(2\pi)^{-3/2}$. The one-phonon dilation
in [`Scaling.lean`](StrongCoupling/Hamiltonian/Scaling.lean) and its
[second quantization](StrongCoupling/Fock/Dilation.lean) implement

$$
g_\alpha=-\frac{\sqrt\alpha}{(2\pi)^{3/2}},
\qquad (D_\alpha f)(k)=\alpha^{3/2}f(\alpha k).
$$

Thus `fiber α hα P` represents

$$
\alpha^{-2}\Gamma(D_\alpha)H_{g_\alpha}^{\mathrm{lib}}(\alpha P)
\Gamma(D_\alpha)^*.
$$

In particular, $\alpha^2 H_\alpha(P)$ is unitarily equivalent to
$H_{g_\alpha}^{\mathrm{lib}}(\alpha P)$; the additional factor $\alpha^{-2}$
changes the energy units. The constant in the interaction is incorporated
in the choice of $g_\alpha$, not through a second dilation.

Its quadratic form is

```lean
def fiberForm : CoerciveForm (Froehlich.Fiber.EnergySpace (α • P)) Fock.Space :=
  scaleEnergy ((Froehlich.Signed.Fiber.form (signedCoupling α) (α • P)).unitaryTransport
    (Fock.dilation α hα)) (α⁻¹ ^ 2) (by positivity)
```

The theorem [`fiberForm_operator`](StrongCoupling/Hamiltonian/Fiber.lean)
identifies its associated operator with `fiber`. The form domain is identified in
[`fiberForm_domain_eq_energyDomain`](StrongCoupling/Hamiltonian/FiberIdentity.lean),
and the free and singular interaction terms are identified in
[`fiberForm_diagonal`](StrongCoupling/Hamiltonian/FiberIdentity.lean).
The cutoff interaction is transformed before removal of the cutoff.
The second-quantized inverse Fourier transform gives the phonon
position-space form in [`PositionForm.lean`](StrongCoupling/Hamiltonian/PositionForm.lean),
without a separate construction of the self-adjoint Hamiltonian.
The theorem `positionForm_level` in that file proves equality of the
min–max values in the two representations.
A guide to the original Hamiltonian construction is provided in the
README of [PolaronLibrary](https://github.com/PolaronFormalization/PolaronLibrary).

### Min–max values

The min–max levels are defined in
[`Fiber.lean`](StrongCoupling/Hamiltonian/Fiber.lean) by

```lean
def fiberLevel (n : ℕ) : ℝ := embeddedValue (fiberForm α hα P) n
```

The type `CoerciveForm Q H` describes a closed form in energy coordinates
`Q` with a continuous injective embedding into the ambient Hilbert space
`H`. The physical form domain is defined in
[`Forms/Coercive.lean`](MathPhys/Analysis/Forms/Coercive.lean) by

```lean
def domain (q : CoerciveForm Q H) : Submodule ℂ H := q.embedding.toLinearMap.range
```

In [`MinMax/Embedded.lean`](StrongCoupling/Analysis/MinMax/Embedded.lean),
`ambientForm q` transfers the form to this subspace via the inverse of
the embedding (see `ambientForm_apply`). Consequently, its norm is the
one inherited from `H`, not the energy-space norm. The min–max value is

```lean
def embeddedValue (q : CoerciveForm Q H) (n : ℕ) : ℝ := value (ambientForm q) n
```

The variational construction in
[`MinMax/Basic.lean`](StrongCoupling/Analysis/MinMax/Basic.lean) is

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
[`fiberLevel_eq_signed`](StrongCoupling/Hamiltonian/Fiber.lean) proves
for $n\geq1$ the exact scaling identity

$$
\mu_n(H_\alpha(P))=\alpha^{-2}\mu_n(H_{g_\alpha}^{\mathrm{lib}}(\alpha P)).
$$

The corresponding identity in the canonical nonnegative coupling
convention is `fiberLevel_eq_canonical`.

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
The zeroth coordinate is the electron wave function, and
[`gradientNorm`](StrongCoupling/Analysis/Sobolev/Embedding.lean) is the
$L^2$ norm of its gradient. The theorem `optimalField_ae` in the same
functional file identifies the optimal field almost everywhere with
$v*|u|^2$, where
[`rieszKernel`](StrongCoupling/Analysis/Riesz/Kernels.lean) is
$v(x)=1/(2\pi^2|x|^2)$. The theorem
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
expresses $\mathcal G(u,\eta)=\mathcal K(u)+\|\eta-v*|u|^2\|_2^2$.
Minimizing over the field thus gives $\mathcal K(u)$; minimizing instead
over normalized electrons gives the
[field functional](StrongCoupling/Classical/Functional/FieldEnergy.lean).
Its infimum is identified with the Pekar energy by

```lean
theorem sInf_fieldEnergy : sInf (Set.range fieldEnergy) = massEnergy 1
```

The centered positive Pekar minimizer $\psi$ and the associated field
$\phi=v*\psi^2$ are defined as `centeredMinimizer` and `centeredField` in
[`Minimizers/Centered.lean`](StrongCoupling/Classical/Minimizers/Centered.lean).

### Hessian and Bogoliubov correction

Let $\psi$ and $\phi=v*\psi^2$ be the centered Pekar electron and field
minimizers, respectively. For a real field direction $\eta$, set
$V_\eta=-2v*\eta$. The shifted electronic Hamiltonian is

$$
A_{\mathrm{el}}=-\Delta+V_\phi-3e^{\mathrm{Pek}},
\qquad Q=I-|\psi\rangle\langle\psi|.
$$

The factor $2$ comes from the joint functional, and the factor $3$
from the virial identity: the electronic eigenvalue is $3e^{\mathrm{Pek}}$,
as shown by [`minimizer_multiplier`](StrongCoupling/Classical/Functional/Virial.lean).
At the centered minimizer, the declaration
[`electronForm`](StrongCoupling/Classical/Electron/GroundState.lean)
represents the quadratic form of $A_{\mathrm{el}}$:

```lean
def electronForm (u h : WeakSpace 1) : ℝ :=
  gradientNorm h ^ 2 - 3 * massEnergy 1 * ‖h.val (MultiIndex.zero 1)‖ ^ 2 -
    2 * ⟪optimalField u, optimalField h⟫_ℝ
```

The electronic spectral gap gives a coercive form on $\psi^\perp$.
The reduced inverse $R=Q(A_{\mathrm{el}}|_{\psi^\perp})^{-1}Q$
is constructed variationally as
[`reducedInverseH1`](StrongCoupling/Classical/Electron/Response.lean),
with its defining weak equation proved in `reducedInverseH1_spec`.
The electronic response `electronResponse η` is $R Q(V_\eta\psi)$
(see [`electronResponse_apply`](StrongCoupling/Classical/Hessian/Operator/Definition.lean#L78)).

The response operator $K$ on real $L^2$ is characterized by

$$
\langle\eta,K\zeta\rangle=\langle Q(V_\eta\psi),R Q(V_\zeta\psi)\rangle.
$$

In [`Hessian/Operator/Definition.lean`](StrongCoupling/Classical/Hessian/Operator/Definition.lean),
`responseOperator` denotes $K$. Its Gram form identity reads

```lean
lemma responseOperator_gram (η ζ : F) :
    ⟪η, responseOperator ζ⟫_ℝ =
      (electronSesq centeredMinimizer centeredMinimizer_mass centeredMinimizer_energy
        (electronResponse η) (electronResponse ζ)).re
```

Here `F` denotes real $L^2(\mathbb R^3)$ and `electronSesq` is the
sesquilinear electronic form. This identity expresses the same pairing
through the electronic responses. The theorem
[`hessian_electron_square`](StrongCoupling/Classical/Hessian/Operator/Definition.lean#L204)
splits the joint quadratic variation into the electronic square at
$h+R Q(V_\eta\psi)$ and the field term $\langle\eta,(I-K)\eta\rangle$.
Minimizing over the orthogonal electronic variation leaves the field
Hessian $I-K$, defined in the same file by

```lean
def hessian : F →L[ℝ] F :=
  ContinuousLinearMap.id ℝ F - responseOperator
```

In [`Hessian/SquareRoot.lean`](StrongCoupling/Classical/Hessian/SquareRoot.lean),
`complexResponseOperator` denotes the complexification of $K$. The lemma
[`hessian_complexification`](StrongCoupling/Classical/Hessian/SquareRoot.lean#L327)
identifies `complexHessian` with the complexification of $I-K$.
Its positive square root is defined by

```lean
def complexHessianSquareRoot : L²₃ →L[ℂ] L²₃ :=
  hessianComplexBasis.weightedDiagonal (hessianRootWeights ℂ)
```

Its defining properties are established by

```lean
theorem complexHessianSquareRoot_sq :
    complexHessianSquareRoot.comp complexHessianSquareRoot = complexHessian

lemma complexHessianSquareRoot_positive : complexHessianSquareRoot.IsPositive
```

The Bogoliubov correction is defined in
[`Hessian/Trace.lean`](StrongCoupling/Classical/Hessian/Trace.lean) by

```lean
def bogoliubovCorrection : ℝ :=
  -(1/2 : ℝ) * ((ContinuousLinearMap.id ℂ _-complexHessianSquareRoot).orthonormalTrace).toReal
```

This is minus one half of the trace of the positive defect
$I-\sqrt{I-K}$, i.e.

$$
c_{\mathrm{Bog}}=\tfrac12\operatorname{Tr}(\sqrt{I-K}-I).
$$

The trace is finite. The three translation modes contribute $-3/2$;
[`bogoliubovCorrection_eq_series`](StrongCoupling/Classical/Hessian/Trace.lean#L201)
identifies the correction with $-3/2+\tfrac12\sum_{j\geq0}(\nu_j-1)$,
where the internal frequencies $\nu_j$ are defined below.

### Internal excitation energies

Let $\Pi$ denote the orthogonal projection onto
$\ker(I-K)=\operatorname{span}\{\partial_i\phi:i=1,2,3\}$.
The kernel identity is proved in
[`hessian_kernel_eq_translationSpace`](StrongCoupling/Classical/Hessian/Gap.lean#L204).
The one-particle operator governing the internal excitations is

$$
S_{\mathrm{int}}=\sqrt{(I-K)|_{\operatorname{Ran}(I-\Pi)}},
\qquad \mathbb D_{\mathrm{int}}=\mathrm d\Gamma(S_{\mathrm{int}}).
$$

In [`Hessian/Eigenbasis.lean`](StrongCoupling/Classical/Hessian/Eigenbasis.lean),
we restrict the response operator $K$ to the orthogonal complement of
the three translation modes of the Hessian.

```lean
abbrev internalFieldSpace := hessianTranslationSpaceᗮ

def internalResponseOperator : internalFieldSpace →L[ℝ] internalFieldSpace :=
  responseOperator.restrict internalFieldSpace_invariant

def internalResponseEigenvalue : ℕ → ℝ :=
  PositiveCompactEigenfamily.valueSequence
    internalResponseOperator_positive internalResponseOperator_compact
    internalResponseOperator_injective internalFieldSpace_not_finiteDimensional
```

The general spectral construction in
[`Spectral/OrderedEigenbasis.lean`](StrongCoupling/Analysis/Spectral/OrderedEigenbasis.lean)
selects a complete orthonormal eigenbasis with eigenvalues in nonincreasing
order. The eigenvector relation
[`internalResponseOperator_basis`](StrongCoupling/Classical/Hessian/Eigenbasis.lean#L107)
identifies `internalResponseEigenvalue j` with the internal eigenvalue
$\kappa_j$ of $K$. These eigenvalues satisfy
$1>\kappa_0\geq\kappa_1\geq\cdots>0$ and tend to zero.
In [`Hessian/SquareRoot.lean`](StrongCoupling/Classical/Hessian/SquareRoot.lean),

```lean
def internalModeFrequency (n : ℕ) : ℝ := Real.sqrt (1-internalResponseEigenvalue n)
```

therefore defines the eigenvalues $\nu_j=\sqrt{1-\kappa_j}$ of
$S_{\mathrm{int}}$. The occupation energies are defined in
[`Bogoliubov/Occupations.lean`](StrongCoupling/Bogoliubov/Occupations.lean) by

```lean
abbrev Occupation := ℕ →₀ ℕ

def occupationEnergy (m : Occupation) : ℝ :=
  m.sum (fun j k => internalModeFrequency j * k)

def occupationLevel (n : ℕ) : ℝ := occupationEnergy (orderedOccupation n)
```

The type `Occupation` consists of finitely supported sequences of natural
numbers; the energy of an occupation is $\sum_{j\geq0}m_j\nu_j$.
The recursive definition `orderedOccupation` successively selects an
occupation of least energy below one among the unused occupations.
The correctness of this enumeration is established by
[`orderedOccupationLevels_spec`](StrongCoupling/Bogoliubov/Occupations.lean):

```lean
theorem orderedOccupationLevels_spec :
    Function.Injective orderedOccupation ∧
    (∀ m, occupationEnergy m < 1 ↔
      ∃ n, orderedOccupation n = m) ∧
    Monotone occupationLevel ∧ occupationLevel 0 = 0 ∧
    occupationLevel 1 = internalHessianFrequency ∧
    (∀ n, occupationLevel n < 1) ∧
    Tendsto occupationLevel atTop (nhds 1)
```

Thus every occupation of energy below one is enumerated exactly once,
including different occupations of equal energy. The energies are
nondecreasing, start at zero, and tend to one. In particular,
`occupationLevel (n - 1)` is $\Lambda_n$ in the paper. The recursion
starts at zero, while the min–max index is a trial-space dimension
starting at one. Their spectral interpretation is established separately
by the quadratic min–max identity below.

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
closed form is `quadraticCoerciveForm`. The associated self-adjoint
operator is defined in
[`Bogoliubov/Diagonalization.lean`](StrongCoupling/Bogoliubov/Diagonalization.lean) by

```lean
def quadraticHamiltonian : Space →ₗ.[ℂ] Space :=
  quadraticCoerciveForm.associatedOperator
```

The theorem [`diagonalization`](StrongCoupling/Bogoliubov/Diagonalization.lean)
constructs the unitary equivalence, including the operator domains,

$$
\mathbb U\mathbb B_0\mathbb U^*
=\mathrm d\Gamma(S_0)+c_{\mathrm{Bog}}+\tfrac32,
\qquad S_0=\sqrt{I-K+\Pi}=\sqrt{I-K}+\Pi.
$$

The Lean statement of the operator identity is

```lean
theorem diagonalization :
    quadraticHamiltonian.unitaryConj diagonalizingUnitary =
      (occupationSecondQuantization hessianComplexBasis fullModeFrequency).shift
        (-((bogoliubovCorrection + 3 / 2 : ℝ) : ℂ))
```

Here `occupationSecondQuantization` is the occupation-diagonal realization
of second quantization, and the library convention is `A.shift z = A - z`.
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
This identifies the explicitly defined occupation energies with the
min–max levels of the coercive Bogoliubov Hamiltonian after subtracting
its ground-state energy. The shift $3/2$ cancels in the final lower-bound
comparison.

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

GitHub Actions runs the same clean build and axiom audit.
The verification records (`result.json` and `build.log`) are available
through the workflow artifact `lean-verification` in
[GitHub Actions](https://github.com/PolaronFormalization/Lower-bounds-excitation-spectrum/actions).

## License

[Apache 2.0](LICENSE).
