# Lower bounds on the excitation spectrum of the strongly coupled polaron

This Lean 4 / Mathlib project proves a uniform lower bound on the min–max
levels of the Fröhlich polaron at zero total momentum. The result is the
main theorem of David Mitrouskas, *The excitation spectrum of the strongly
coupled polaron*.

## Main theorem

In strong-coupling units, the Fröhlich fiber Hamiltonian at total momentum
$P\in\mathbb R^3$ has the quadratic form expression

$$
H_\alpha(P)=(P-P_f)^2+\alpha^{-2}N-\alpha^{-1}\Phi(v),
\qquad v(y)=\frac{1}{2\pi^2|y|^2}.
$$

Here $P_f$ and $N$ are the phonon momentum and number operators, and
$\Phi(f)=a^*(f)+a(f)$. The singular field is understood as a limit of
cutoff forms. Write $\mu_n$ for the $n$th min–max value, starting at $n=1$.

[**`ExcitationLowerBound.excitation_lower_bound`**](ExcitationLowerBound/Main.lean)
proves that there are constants $C>0$ and $A\geq 1$ such that for **every**
$n\geq 1$ and $\alpha\geq A$,

$$
\mu_n(H_\alpha(0))
\geq e^{\mathrm{Pek}}
+\alpha^{-2}\bigl(c_{\mathrm{Bog}}+\Lambda_n\bigr)
-C\alpha^{-(2+1/58)}.
$$

The same constants work for all levels, including multiplicities. The first
level gives the ground-state lower bound since $\Lambda_1=0$. A matching
upper bound and the identification of individual levels as discrete
eigenvalues require separate results.

## Reading the Lean statement

The proof in [`Main.lean`](ExcitationLowerBound/Main.lean) combines two
estimates on trial states with a variational argument.

```lean
import ExcitationLowerBound.Trial
import ExcitationLowerBound.Reduction

open StrongCoupling.Hamiltonian StrongCoupling.MinMax
open StrongCoupling.Pekar (hessianComplexBasis)

namespace ExcitationLowerBound

theorem excitation_lower_bound :
    ∃ C A : ℝ, 0 < C ∧ 1 ≤ A ∧ ∀ n : ℕ, 1 ≤ n → ∀ (α : ℝ) (hα : 0 < α), A ≤ α →
      StrongCoupling.Pekar.massEnergy 1 + α ^ (-2 : ℝ) *
          (StrongCoupling.Pekar.bogoliubovCorrection +
            StrongCoupling.Bogoliubov.occupationLevel (n - 1)) -
        C * α ^ (-2 - (1 / 58 : ℝ)) ≤ fiberLevel α hα 0 n :=
  excitation_lower_bound_of_tube _ _
    (fixed_tube_cutoff hessianComplexBasis) (fixed_tube_lift hessianComplexBasis)

end ExcitationLowerBound
```

### The variational level

[`fiberLevel α hα P n`](StrongCoupling/Hamiltonian/Fiber.lean) uses the
closed form $q$ of $H_\alpha(P)$. The argument `hα` supplies the positivity
of $\alpha$ needed for dilation, which follows from $1\leq A\leq\alpha$.
The [min–max definition](StrongCoupling/Analysis/MinMax/Basic.lean) is

$$
\mu_n(H_\alpha(P)) =
\inf_{\substack{V\subseteq Q(q)\\ \dim_{\mathbb C} V=n}}
\ \sup_{\substack{u\in V\\ \lVert u\rVert=1}} q[u].
$$

The trial spaces lie in the form domain $Q(q)$. The
[embedding](StrongCoupling/Analysis/MinMax/Embedded.lean) gives them the
ambient Fock norm.

### The Pekar energy and the excitation levels

[`massEnergy 1`](StrongCoupling/Classical/Functional/Basic.lean) is the
infimum of the Pekar–Choquard functional over $u\in H^1(\mathbb R^3)$ with
$\lVert u\rVert_2^2=1$,

$$
e^{\mathrm{Pek}}=\inf_{\lVert u\rVert_2=1}
\left(\int |\nabla u(x)|^2\,dx
-\frac{1}{4\pi}\iint\frac{|u(x)|^2|u(y)|^2}{|x-y|}\,dx\,dy\right).
$$

In the field formulation, [`StrongCoupling.Pekar.hessian`](StrongCoupling/Classical/Hessian/Operator/Definition.lean)
denotes the compact operator $K$. The Hessian in the paper is $I-K$.
Its kernel consists of the three translation modes. These modes contribute
$-3/2$ to the [Bogoliubov correction](StrongCoupling/Classical/Hessian/Trace.lean),

$$
c_{\mathrm{Bog}}=\tfrac12\operatorname{Tr}\bigl(\sqrt{I-K}-I\bigr)
=-\tfrac32+\tfrac12\sum_j(\nu_j-1).
$$

Here $\nu_j$ are the eigenvalues of $\sqrt{I-K}$ strictly between zero
and one, counted with multiplicity. Order the sums $\sum_j m_j\nu_j<1$
over finitely supported sequences of nonnegative integers $m_j$. Each
occupation sequence contributes once, so equal energies can recur.
[`occupationLevel (n - 1)`](StrongCoupling/Bogoliubov/Occupations.lean)
is the $n$th entry $\Lambda_n$ of this nondecreasing list. The vacuum
occupies index zero in Lean.

## Relation to PolaronLibrary

[`MathPhys/`](MathPhys) and [`Froehlich/`](Froehlich) contain a
[fixed revision](verification/library.json) of
[PolaronLibrary](https://github.com/PolaronFormalization/PolaronLibrary).
The starting point is its [signed fiber Hamiltonian](Froehlich/Coupling/Fiber.lean)
with interaction $\Phi(g/|k|)$ in momentum space. With the unitary Fourier
convention, the [signed coefficient](StrongCoupling/Hamiltonian/Scaling.lean)
is $g=-\sqrt{\alpha}(2\pi)^{-3/2}$. The [canonical nonnegative parameter](Froehlich/Coupling.lean)
of the library is $\lambda=g^2=\alpha/(2\pi)^3$.

The [fiber construction](StrongCoupling/Hamiltonian/Fiber.lean) applies
the second quantization of $D_\alpha f(k)=\alpha^{3/2}f(\alpha k)$ and
rescales the energy. The theorem `fiberLevel_eq_canonical` gives

$$
\mu_n(H_\alpha(P))=\alpha^{-2}\mu_n(H^{\mathrm{lib}}_\lambda(\alpha P)).
$$

For estimates in phonon position variables, the
[inverse Fourier transform](StrongCoupling/Hamiltonian/PositionForm.lean)
transports the same closed form and preserves every min–max value.

In library units, [`ExcitationLowerBound.library_excitation_lower_bound`](ExcitationLowerBound/Main.lean)
therefore reads

$$
\mu_n(H^{\mathrm{lib}}_\lambda(0))\geq
\alpha^2 e^{\mathrm{Pek}}+c_{\mathrm{Bog}}+\Lambda_n-C\alpha^{-1/58}.
$$

[`lower_bound_iff_library`](ExcitationLowerBound/Units.lean) proves the
equivalence with the same constants.

## How the proof works

1. [`Trial.lean`](ExcitationLowerBound/Trial.lean) proves `fixed_tube_cutoff`
   and `fixed_tube_lift`. The first localizes states near translates of
   the Pekar minimizer. The second uses Gaussian averaging and a shifted
   ground-state projection to map localized states to the domain of the
   quadratic Bogoliubov form. See the [spatial estimates](docs/SPATIAL.md).
2. [`NumberPreparation.lean`](ExcitationLowerBound/NumberPreparation.lean)
   combines both maps with a phonon number cutoff. For each sufficiently
   large $\alpha$, one linear map works on the entire low-energy window.
   On each unit vector in that window its output has squared norm at least
   $1/8$, so the map preserves the dimension of any trial space in the window.
3. [`UniformComparison.lean`](ExcitationLowerBound/UniformComparison.lean)
   chooses the upper edge $e^{\mathrm{Pek}}+(|c_{\mathrm{Bog}}|+2)\alpha^{-2}$.
   Since $\Lambda_n<1$ for every $n$, any trial space containing a unit
   vector above this edge already has a large enough Rayleigh supremum.
   All remaining trial spaces admit the same comparison. This is why
   neither constant depends on $n$.
4. [`Reduction.lean`](ExcitationLowerBound/Reduction.lean) inserts the
   [exact quadratic min–max value](StrongCoupling/Bogoliubov/MinMax.lean)
   $c_{\mathrm{Bog}}+3/2+\Lambda_n$. The $3/2$ cancels the shift in the
   comparison, and division by $\alpha^2$ gives the claimed error.

## Reusing the theory

The modules in [`StrongCoupling/`](StrongCoupling) can be imported
independently of the lower-bound proof in
[`ExcitationLowerBound/`](ExcitationLowerBound). In particular, an upper-bound
argument can use the same Pekar minimizer, Hessian and occupation levels.

| Lean import | Contents |
| --- | --- |
| [`StrongCoupling.Classical`](StrongCoupling/Classical.lean) | [Pekar theory](docs/CLASSICAL.md), including minimizers, stability, the reduced electronic inverse and the Hessian. This branch is independent of Fock space. |
| [`StrongCoupling.Bogoliubov`](StrongCoupling/Bogoliubov.lean) | [Quadratic theory](docs/BOGOLIUBOV.md), including the canonical transformation, unitary diagonalization and `quadratic_levels`. |
| [`StrongCoupling.Hamiltonian.PositionForm`](StrongCoupling/Hamiltonian/PositionForm.lean) | Fiber dilation, the closed form in position variables and invariance of the variational levels. |

To extract just the Hessian theory and its local dependencies into a new
directory, use [`scripts/export.py`](scripts/export.py).

```sh
python3 scripts/export.py ../pekar-hessian StrongCoupling.Classical.Hessian
```

## Build and verification

Install [elan](https://github.com/leanprover/elan), Git and Python 3.10 or later. The
[toolchain](lean-toolchain) and [Lake manifest](lake-manifest.json) pin
Lean and Mathlib. From the repository root, fetch the Mathlib cache and
build all four libraries.

```sh
lake exe cache get
lake build
```

Run the [verification script](scripts/check.sh) to perform the build and proof checks together.

```sh
bash scripts/check.sh
```

The script verifies the pinned PolaronLibrary sources, checks the import
boundaries and builds all four libraries. It then runs three Lean checks.

- [Examples](verification/Examples.lean) checks the names of the main reusable results and prints their types.
- [Main](verification/Main.lean) restates both bounds with explicit quantifiers and error terms.
- [Axioms](verification/Axioms.lean) follows both proofs through the variational, localization and trial map estimates, and checks every local declaration, including private and generated ones. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

The [GitHub workflow](.github/workflows/verify.yml) runs
`python3 scripts/verify.py --clean`. This removes the local project build
outputs under `.lake/build`, keeps dependency caches and writes
`verification/result.json` and `verification/build.log`. To produce the
same records locally with incremental builds, omit `--clean`.
Run `python3 scripts/verify.py --check-report` to compare the recorded hashes
with the current sources and build log. The report records compiler warnings.
Errors and disallowed axioms fail verification.

## License

[Apache License 2.0](LICENSE).
