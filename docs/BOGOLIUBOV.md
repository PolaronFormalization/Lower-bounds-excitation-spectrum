# Reusing the quadratic Hamiltonian

[`StrongCoupling.Bogoliubov`](../StrongCoupling/Bogoliubov.lean) provides
the diagonalization of the internal quadratic Hamiltonian and its min–max
levels. Both results are independent of the fiber localization and trial maps.

```lean
import StrongCoupling.Bogoliubov

open StrongCoupling.Bogoliubov

#check quadraticForm_diagonal_eq_series
#check bogoliubov_transformation
#check diagonalization
#check quadraticHamiltonian_domain_iff
#check quadratic_levels
```

## Select an import

For the variational formula alone, import `StrongCoupling.Bogoliubov.Levels`.
Its proof uses finite-mode truncation and requires no infinite product of
unitaries. For the global operator identity, use `StrongCoupling.Bogoliubov.Diagonalization`.

| Module under `StrongCoupling` | Main use |
| --- | --- |
| [`Analysis.Oscillator`](../StrongCoupling/Analysis/Oscillator.lean) | Hermite basis, oscillator graph, dilation and one-mode recurrence |
| [`Analysis.Spectral.FormLimit`](../StrongCoupling/Analysis/Spectral/FormLimit.lean) | Pass eigenvector equations to a limit under a form bound on a common domain |
| [`Analysis.Spectral.DiagonalGraph`](../StrongCoupling/Analysis/Spectral/DiagonalGraph.lean) | Recover the graph of a self-adjoint operator from a complete eigenbasis |
| [`Fock.Occupation`](../StrongCoupling/Fock/Occupation.lean) | Occupation bases, sector factorization, ladder operators and second quantization |
| [`Fock.Quadratic.Variational`](../StrongCoupling/Fock/Quadratic/Variational.lean) | Control the min–max error from truncating a weighted sum of squared fields |
| [`Fock.FiniteMode.Squeezing`](../StrongCoupling/Fock/FiniteMode/Squeezing.lean) | Diagonalize finitely many modes while retaining the complementary Fock space |
| [`Bogoliubov.Canonical`](../StrongCoupling/Bogoliubov/Canonical.lean) | Transform annihilators for complex one-particle vectors |

## Form domain and normalization

The [quadratic form](../StrongCoupling/Bogoliubov/QuadraticForm.lean)
`quadraticForm` has domain `Fock.NumberRoot`, the library's $D(N^{1/2})$.
Normalize variational states using the ambient Fock norm. Let $e_i$ be
the [Hessian basis](CLASSICAL.md), with weights $w_i$ equal to zero on
the translations and $\kappa_i$ on internal modes. The diagonal is

$$
b_0[u]=\lVert N^{1/2}u\rVert^2-\tfrac14\sum_i w_i\lVert\phi(e_i)u\rVert^2.
$$

For the graph norm, [`Fock.numberEmbedding`](../MathPhys/QFT/Fock/NumberEnergy.lean)
maps $v$ in `Fock.Space` to $(N+1)^{-1/2}v$. In these coordinates the
form `quadraticCoerciveForm` represents the self-adjoint operator
`quadraticHamiltonian`. The theorem
[`quadratic_embeddedValue_eq`](../StrongCoupling/Bogoliubov/Levels.lean)
identifies its embedded min–max values with those of `quadraticForm`.

## Variational levels

[`quadratic_levels`](../StrongCoupling/Bogoliubov/Levels.lean) gives, for $n\ge 1$,

$$
\mu_n(\mathbb B_0)=c_{\mathrm{Bog}}+\tfrac32+\Lambda_n.
$$

Here $\Lambda_n$ is `occupationLevel (n - 1)`. The list begins with the
vacuum. Distinct configurations with equal energies count separately.
Each listed energy is below one. A residual particle costs at least one
in a finite truncation, so a sufficiently large block captures the required
occupations at any fixed index. The [min–max proof](../StrongCoupling/Bogoliubov/MinMax.lean)
combines this stabilization with the truncation estimates.

## Squeezing and the operator identity

Write $D$ for `squeezing`. It maps the ordinary occupation basis to
eigenvectors. The diagonalizing unitary `diagonalizingUnitary` is $D^{-1}$.
The [strong limit](../StrongCoupling/Bogoliubov/SqueezingLimit.lean) uses
vacuum overlaps to control the product outside a fixed support. Convergence
of the inverse products gives surjectivity. The [number domain argument](../StrongCoupling/Bogoliubov/NumberDomain.lean)
proves invariance of $D(N^{1/2})$ and continuity in both directions for the graph norm.

With $\Pi$ the projection onto translations, the
[frequency operator](../StrongCoupling/Bogoliubov/DiagonalEnergy.lean) is
$S_0=\sqrt{I-K+\Pi}=\sqrt{I-K}+\Pi$. The theorem
`sqrt_complexHessian_add_translationProjection` proves this identity for
the positive square root of `complexHessian + complexTranslationProjection`.
The theorem `sqrt_complexHessian_add_translationProjection_basis` gives the
frequencies $\omega_i$ on each basis vector. They are one on the three
translations and $\sqrt{1-\kappa_i}$ on internal modes.

For any complex one-particle vector $f$ and every $u\in D(N^{1/2})$,
[`bogoliubov_transformation`](../StrongCoupling/Bogoliubov/Canonical.lean) gives

$$
D^{-1}a(f)Du=a(Af)u+a^*(C\bar f)u.
$$

Writing $t_i=\sqrt{\omega_i}$, the diagonal coefficients of $A$ and $C$
are $(t_i^{-1}+t_i)/2$ and $(t_i^{-1}-t_i)/2$, respectively. The
[coefficient estimates](../StrongCoupling/Bogoliubov/Coefficients.lean)
identify conjugation almost everywhere and prove `pairingCoefficient_hilbertSchmidt`.

[`diagonalization`](../StrongCoupling/Bogoliubov/Diagonalization.lean)
is an equality of unbounded operators, including their domains.

$$
D^{-1}\mathbb B_0D=\mathrm d\Gamma(S_0)+c_{\mathrm{Bog}}+\tfrac32.
$$

The library uses `A.shift z = A - z`, so the shift has a negative argument.
For an occupation $m$, `occupationSecondQuantization` multiplies its
coefficient by $\sum_i m_i\omega_i$. The theorem `quadraticHamiltonian_domain_iff`
characterizes membership in the operator domain by square summability of
the coefficients of $D^{-1}u$ weighted by the full shifted energies.

## Export a standalone project

Run [`scripts/export.py`](../scripts/export.py) from the repository root.
Each destination must be new.

```bash
python3 scripts/export.py ../quadratic-theory StrongCoupling.Bogoliubov
python3 scripts/export.py ../occupation-theory StrongCoupling.Fock.Occupation
python3 scripts/export.py ../oscillator-theory StrongCoupling.Analysis.Oscillator
python3 scripts/export.py ../number-localization StrongCoupling.Localization
```

The first export includes the classical prerequisites. The other three
are independent of the Pekar theory. Each export includes its local
dependencies and pinned build configuration. Run `lake exe cache get`
and `lake build` in the exported directory.
