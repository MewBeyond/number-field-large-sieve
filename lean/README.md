# IdealSieve

A Lean 4.24.0 formalization of the [paper](../paper/main.pdf) with Mathlib v4.24.0. The proofs work over an arbitrary fixed number field $K$. The elementary lower bounds and the unrestricted sieve have no Diophantine hypothesis.

## Logical boundary

The only conjectural parameter of the upper bounds is `IdealSieve.NumberFieldJointRadical K`, defined in [Exceptional.lean](IdealSieve/Exceptional.lean). The parameter is a proposition taken as an argument. The deduction of this proposition from Vojta's conjecture is the geometric argument of Section 2 of the paper. The Lean development starts at the displayed affine hypothesis.

For each positive integer $m$ and each positive real $\tau$, it requests a nonzero polynomial $P\in K[X_1,\ldots,X_m]$ and a positive real $C$ such that, for every tuple in $(K\setminus\lbrace 0,1\rbrace)^m$ off $P=0$,

$$
\prod_i H_K(z_i)\le C\mathrm N\left(\mathrm{rad}\left(
\prod_i A_{z_i}D_{z_i}A_{1-z_i}\right)\right)\prod_i H_K(z_i)^\tau.
$$

Here $D_z$ is the denominator ideal relative to $\mathcal O_K$ and $A_z=zD_z$. The conductor annihilates a class modulo the trace dual $\mathfrak D^{-1}$. The field and the three marks are fixed. Coordinates may repeat. The same polynomial and constant apply to every eligible tuple.

- [FiniteHeight.lean](IdealSieve/FiniteHeight.lean) verifies the finite product and the full multiplicative height using Mathlib's finite and infinite places.
- [FiniteContact.lean](IdealSieve/FiniteContact.lean) charges $\log\mathrm N\mathfrak p$ once when any coordinate meets any mark. [LocalValues.lean](IdealSieve/LocalValues.lean) identifies the product of distinct prime factors with `Ideal.radical` on nonzero ideals.
- [LogHeight.lean](IdealSieve/LogHeight.lean) proves $h(z)=\log H_K(z)/[K : \mathbb Q]$ for nonzero $z$ with infinite-place multiplicities. [Hypothesis.lean](IdealSieve/Hypothesis.lean) gives the equivalence `jr_places_iff` and a separate implication from rational coefficients with a fixed-field additive constant.

No assumption on the ideal class group, ramification, a lattice basis chosen to fit the data, or the number of real places is required for Theorem 1. The element version assumes a quadratic extension of $\mathbb Q$ with no real places. The proofs use the Mathlib instances and their theorems directly.

## Results and definitions

[Conventions.lean](Conventions.lean) imports the entire proof graph. The [standard definitions](IdealSieve/Standard.lean) and [sums](IdealSieve/StandardSums.lean) give set-based statements with `FractionalIdeal.dual`, `Ideal.absNorm`, `Ideal.radical`, `InfinitePlace`, `Algebra.trace` and `Complex.exp`. They allow every choice of lifts. The sets are identified with explicit finite sums before the estimates are applied. The two equivalences for Theorem 1 are `local_statement_iff` and `global_statement_iff`. [Translation.lean](IdealSieve/Translation.lean) also proves equivalences for fixed coefficients and constants.

| Result | Proof declaration in `IdealSieve` | Standard formulation |
| --- | --- | --- |
| Theorem 1, local count | `critical_balls` | `standard_theorem_one` |
| Theorem 1, large sieve | `radical_sieve` | `standard_theorem_one` |
| Corollary 2(a), powers | `power_sieve` | `standard_power` |
| Corollary 2(b), full ideals | `full_sieve` | `standard_full` |
| Corollary 3, elements | `element_sieve` | `standard_elements` |
| Corollary 4, unequal radii | `rectangle_radical`, `rectangle_power`, `rectangle_full` | `standard_rectangle_radical`, `standard_rectangle_power`, `standard_rectangle_full` |

The local proof in [Pair.lean](IdealSieve/Pair.lean) through [Cluster.lean](IdealSieve/Cluster.lean) fixes one nonzero lift $y$ and sends $x$ to $x/(x-y)$. All bounds are ideal identities or inequalities. The exceptional polynomial is handled by the finite grid bound. The proof does not need a successive-minima or a shearing assumption. [Sieve.lean](IdealSieve/Sieve.lean) includes `budget_sieve` for subfamilies with a common upper bound for $\mathrm N\mathfrak b\cdot\mathrm N(\mathrm{rad}(\mathfrak b))$. The sampling proof uses finite differences and finite grid orthogonality.

Further checks include the following.

- `traceEquiv_project` gives trace coordinates on the quotient by the codifferent. `killed_card` and `primitive_card` prove the exact counts, including nonprincipal ideals.
- `exists_sqrt_discr` and `codifferent_eq_line` justify the discriminant root. `element_identity` sums over principal root ideals with the exact unit multiplicity. `imaginary_unit_order` gives the three possible multiplicities. `Standard.unit_criterion` relates invertibility modulo $q^h$ to $(r,q)=\mathcal O_K$.
- `balance` uses Mathlib's Dirichlet unit lattice. `conductor_unit` and `transform_unit` justify the change of variables.
- [Baseline.lean](IdealSieve/Baseline.lean) proves the unrestricted $N+B^2$ estimate. [Sharpness.lean](IdealSieve/Sharpness.lean) proves `power_lower`, `full_lower` and `element_lower` with positive energy. The tests use centred boxes. The Lean count of principal ideals uses Mathlib's asymptotic for a fixed ideal class. Section 7 gives a direct lattice proof of the estimates needed in the paper.

## Reproducible verification

Use PowerShell with the Lean 4.24.0 binary on the command search path. Supply compiled Mathlib v4.24.0 and its dependencies in `LEAN_PATH`, or pass that same platform-separated list to `-MathlibPath`. These must be library directories containing the compiled library modules. Omit any previously built copies of IdealSieve or Conventions. The script accepts an explicit compiler via `-Lean`. It does not fetch packages.

Run the following commands from this directory.

```powershell
./verify.ps1 -HashesOnly
./verify.ps1
```

The first command compares the [relative SHA-256 inventory](certs/files.sha256) with every other file in this directory tree, including the [reference log](logs/verify.log). The second performs the full check. It starts in a new empty directory under the sibling `work` directory, compiles 52 library modules followed by `Conventions.lean`, and runs [Check.lean](Check.lean) and [Kernel.lean](Kernel.lean). The temporary build is removed after the run. Compiler flags are `--trust=0 -DwarningAsError=true`. The default mode compares the UTF-8, LF-normalized report byte for byte and checks the inventory again. `-Refresh` regenerates the log and inventory after successful checks. Use it only when intentionally updating the release.

The report displays 50 definitions and 80 signatures. It checks all 466 explicitly named declarations, comprising 361 theorems and 105 other entries. Each dependency list is contained in `propext`, `Classical.choice` and `Quot.sound`. The separate replay imports the external libraries into a fresh environment at trust level zero, rejects name collisions with those libraries, and verifies the project declarations with `Lean.Environment.replay`. The 53 proof modules contribute 685 distinct declarations, including generated declarations. The 575 theorem entries include one identical repeat whose type, universe parameters and proof term are checked for equality. The union of dependencies is checked over all replayed declarations.

The library imports and Lean kernel form the verification base. A successful replay checks the conditional implications. It does not settle the affine hypothesis or Vojta's conjecture.
