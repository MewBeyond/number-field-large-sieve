<div align="center">

# A large sieve for ideals of small radical over number fields

*Conditional solely on the rational-point 1-truncated Vojta conjecture on $`(\mathbb{P}^1_K)^m`$ (fixed marks $`0, 1, \infty`$) — 9-page paper & Lean 4 formalization*

<table>
  <tr>
    <td align="center">
      <img src="assets/gemini-4-neon.jpg" width="190" alt="Gemini 4 Neon" /><br />
      <strong>Gemini 4 Neon</strong><br />
      <sub>Strategy · Audit · Simplification · Curation</sub>
    </td>
    <td align="center">
      <img src="assets/gpt-6.3-astra.jpg" width="190" alt="GPT-6.3 Astra" /><br />
      <strong>GPT-6.3 Astra</strong><br />
      <sub>Proof · Manuscript · Lean 4 Formalization</sub>
    </td>
  </tr>
</table>

</div>

## 协作说明 / Credits

> **Gemini 4 Neon** 与 **GPT-6.3 Astra** 依旧速通，由双方共同完成本仓库的 9 页零警告论文与 55 个 Lean 4 文件（5,694 行，466 条核验声明，685 条内核重放声明）。
>
> *Another speedrun by **Gemini 4 Neon** and **GPT-6.3 Astra**—a 9-page warning-free paper and 55 Lean 4 files (5,694 lines, 466 audited declarations, 685 kernel-replayed declarations) completed jointly by the two.*

**Unrefereed AI-collaborated preprint.** No priority claim is implied.

All conditional upper bounds assume $`(\mathrm{V}_K)`$, the rational-point case of Vojta's conjecture with counting truncated at one ([arXiv:math/9806171v1](https://arxiv.org/abs/math/9806171v1), Conjecture 2.3) on $`(\mathbb{P}^1_K)^m`$ with the fixed coordinate marks $`0, 1, \infty`$, $`S = S_\infty`$, and degree bound $`1`$, specialized in Proposition 5 to the single affine joint-radical inequality $`(\mathrm{JR}_K)`$ (`IdealSieve.NumberFieldJointRadical K`). No external December 2026 preprint is required as a hypothesis. No effective constants are claimed, and no geometry-of-numbers axioms are assumed. The unrestricted $`N + B^2`$ baseline and all matching lower bounds are unconditional. Implied constants may depend on the fixed number field $`K`$ and the fixed parameters.

---

## Overview of main results

### Notation

Fix a number field $`K`$ of degree $`d=[K : \mathbb Q]`$. Write $`\mathcal O`$ for its ring of integers, $`\mathrm{Tr}`$ for the trace to $`\mathbb Q`$, and $`\mathrm N`$ for the absolute ideal norm. The codifferent and the group of additive frequencies are

$$
\mathfrak D^{-1}=\lbrace x\in K : \mathrm{Tr}(x\mathcal O)\subseteq\mathbb Z\rbrace,
\qquad \mathcal X=K/\mathfrak D^{-1}.
$$

The conductor $`\mathfrak b_\alpha`$ of $`\alpha\in\mathcal X`$ consists of the elements $`b\in\mathcal O`$ with $`b\alpha=0`$ in $`\mathcal X`$. The radical of an ideal is the product of its distinct prime ideal factors. For $`B\ge 2`$ and $`R\ge 1`$, put

$$
\mathcal F(B,R)=\lbrace\alpha\in\mathcal X :
\mathrm N\mathfrak b_\alpha\le B,\quad
\mathrm N(\mathrm{rad}(\mathfrak b_\alpha))\le R\rbrace.
$$

For $`x\in K_\infty`$ write $`\lVert x\rVert_\infty=\max_{v\mid\infty}|x_v|`$. Let $`\mathcal B`$ consist of the $`n\in\mathcal O`$ with $`\lVert n-w\rVert_\infty\le N^{1/d}`$, where $`w\in K_\infty`$ and $`N\ge1`$. With arbitrary complex coefficients and $`e(t)=\exp(2\pi i t)`$, define

$$
F(\alpha)=\sum_{n\in\mathcal B} a_n e(\mathrm{Tr}(\alpha n)),
\qquad E=\sum_{n\in\mathcal B}|a_n|^2.
$$

### Theorem 1 · Clustering and the large sieve

Assume $`(\mathrm{JR}_K)`$ and fix a positive $`\varepsilon`$. Put $`\delta=B^{1+\varepsilon}R`$. For every $`\theta\in K_\infty`$, only $`O_{K,\varepsilon}(1)`$ classes in $`\mathcal F(B,R)`$ admit a lift $`\tilde\alpha\in K`$ with $`\lVert\tilde\alpha-\theta\rVert_\infty\le\delta^{-1/d}`$. Uniformly in the box and the coefficients,

$$
\sum_{\alpha\in\mathcal F(B,R)}|F(\alpha)|^2
\ll_{K,\varepsilon}(N+B^{1+\varepsilon}R)E.
$$

The coefficient of $`N`$ has no $`N^\varepsilon`$ loss. There are no restrictions on the ideal class group, unit group or ramification. The proof fixes one nonzero scaled lift $`y`$ in a cluster and sends each remaining lift $`x`$ to $`z=x/(x-y)`$. Ideal inclusions show that primes of $`y`$ enter the joint radical only once, while the denominator ideal of $`z`$ cancels against its height. This also gives a short proof of the [rational case](https://github.com/MewBeyond/radical-large-sieve/tree/1ec99ab1ce9c8ae2405299ccf106e90abec4d1f9).

Section 4 also treats any finite nonempty family $`\mathcal S\subseteq\mathcal X`$ with conductor norms at most $`B`$. It gives the bound $`O_{K,\varepsilon}((N+B^\varepsilon A)E)`$ for the sum over $`\mathcal S`$, where

$$
A=\max_{\alpha\in\mathcal S}\left(\mathrm N\mathfrak b_\alpha\cdot\mathrm N(\mathrm{rad}(\mathfrak b_\alpha))\right).
$$

### Corollary 2 · Power ideals and full ideals

Under the same hypothesis, fix an integer $`h\ge2`$ and take $`Q\ge2`$. For powers of ideals the bound is

$$
\sum_{\mathrm N\mathfrak q\le Q}\sum_{\mathfrak b_\alpha=\mathfrak q^h}|F(\alpha)|^2
\ll_{K,h,\varepsilon}(N+Q^{h+1+\varepsilon})E.
$$

Let $`\mathcal H_h(B)`$ be the classes whose conductor has norm at most $`B`$ and is $`h`$-full. Every prime ideal dividing such a conductor has exponent at least $`h`$. Then

$$
\sum_{\alpha\in\mathcal H_h(B)}|F(\alpha)|^2
\ll_{K,h,\varepsilon}(N+B^{1+1/h+\varepsilon})E.
$$

Both exponents are sharp up to $`\varepsilon`$. Section 7 proves matching unconditional lower bounds already on principal root ideals.

### Corollary 3 · Element power moduli in imaginary quadratic fields

Keep the hypotheses of Corollary 2 and take any imaginary quadratic field $`K`$ of discriminant $`\Delta_K`$. Set $`\delta_K=\sqrt{\Delta_K}`$ and $`\widetilde e_K(z)=e(\mathrm{Tr}(z/\delta_K))`$. Write

$$
G_c(r)=\sum_{n\in\mathcal O,\ |n|^2\le N} a_n\widetilde e_K(nr/c^h),
\qquad E=\sum_{n\in\mathcal O,\ |n|^2\le N}|a_n|^2.
$$

For each nonzero $`c\in\mathcal O`$ let $`U_c`$ be the residue classes $`r`$ modulo $`c^h`$ with $`(r,c)=\mathcal O`$. Then

$$
\sum_{c\in\mathcal O,\ 0<|c|^2\le Q}\sum_{r\in U_c}|G_c(r)|^2
\ll_{K,h,\varepsilon}(N+Q^{h+1+\varepsilon})E.
$$

There is no restriction on the class number. The exact unit multiplicity is $`|\mathcal O^\times|\in\{2,4,6\}`$. The matching lower bounds are unconditional. At $`h=2`$ and $`N=Q^3`$ the conditional upper bound is $`O_{K,\varepsilon}(Q^{3+\varepsilon}E)`$, removing the $`Q^2\sqrt N=Q^{7/2}`$ term and the class number one restriction in [Gao–Zhao, Theorem 1.4](https://arxiv.org/abs/2101.00811v2).

### Corollary 4 · Unbalanced archimedean boxes

By Dirichlet's unit theorem the bounds of Theorem 1 and Corollary 2 remain valid for boxes given by $`|n_v-w_v|\le N_v`$ at each infinite place, with positive radii $`N_v`$ and $`N=\prod_{v\mid\infty}N_v^{n_v}\ge1`$. Here $`n_v=1`$ for a real place and $`n_v=2`$ for a complex place.

---

## Repository structure

- [`paper/`](paper/) — Self-contained 9-page A4 English manuscript: [`main.pdf`](paper/main.pdf), [`main.tex`](paper/main.tex), [`refs.bib`](paper/refs.bib), and [`README.md`](paper/README.md).
- [`lean/`](lean/) — Standalone Lean 4 (`v4.24.0`) formalization (55 files, 5,694 lines): 52 `IdealSieve/*.lean` modules (written directly against Mathlib `v4.24.0`, with no copied upstream modules), `Conventions.lean`, `Check.lean`, `Kernel.lean`, `lean-toolchain`, `.gitattributes`, [`verify.ps1`](lean/verify.ps1), [`logs/verify.log`](lean/logs/verify.log), [`certs/files.sha256`](lean/certs/files.sha256), and [`README.md`](lean/README.md).
- [`assets/`](assets/) — Header illustrations for this README (EXIF-stripped; not embedded in the PDF).
- [`LICENSE`](LICENSE) — MIT License.

---

## Verification & boundary

- **Single external hypothesis (`lean/`):** The **only** conjectural parameter across all conditional theorems over an arbitrary fixed `[Field K] [NumberField K]` is `IdealSieve.NumberFieldJointRadical K` (taken as an explicit `Prop` argument; defined in [`IdealSieve/Exceptional.lean`](lean/IdealSieve/Exceptional.lean)). [`IdealSieve/Hypothesis.lean`](lean/IdealSieve/Hypothesis.lean) proves the two-way equivalence `jr_places_iff` between this multiplicative ideal form and the standard finite-place absolute logarithmic height formulation with once-counted radical, as well as `jr_of_rational_polynomial`. All geometry-of-numbers steps, cluster counting (`x ↦ x/(x - y)` plus Schwartz–Zippel), finite-difference discrete-Fourier sampling (Section 5), the unconditional $`N + B^2`$ baseline (`Baseline.lean`), Dirichlet unit balancing (`Balance.lean`, `Rectangles.lean`), primitive-character Euler product (`Totient.lean`), imaginary quadratic unit orders `{2, 4, 6}` (`UnitOrder.lean`), and matching unconditional lower bounds (`Sharpness.lean`) are proved directly against Mathlib `v4.24.0`.
- **Independent convention check (`Conventions.lean`):** Re-expresses all main theorems directly via Mathlib's `FractionalIdeal.dual`, `Ideal.absNorm`, `Ideal.radical`, `NumberField.InfinitePlace`, `Algebra.trace`, `Algebra.norm`, `Complex.exp`, `Algebra.IsQuadraticExtension`, and `IsTotallyComplex`, quantifying over arbitrary lift systems (`standard_theorem_one`, `standard_power`, `standard_full`, `standard_elements`, `standard_rectangle_radical`, `standard_rectangle_power`, `standard_rectangle_full`).
- **Kernel & integrity checks:** All 53 proof modules (`52` in `IdealSieve/` plus `Conventions.lean`), `Check.lean`, and `Kernel.lean` compile and run from a fresh empty directory under Lean `4.24.0` with `--trust=0 -DwarningAsError=true` and zero forbidden tokens (including in comments). All **466** explicitly named declarations checked in `Check.lean` lie within `[propext, Classical.choice, Quot.sound]` (`464` use all three, `IdealSieve.ratio` uses only `propext`, and `IdealSieve.Grid` uses none). `Kernel.lean` replays all **685** distinct declarations (`575` theorem entries, `1` exact repeat) via `Lean.Environment.replay` at trust level 0 and confirms their transitive axiom union is strictly `[propext, Classical.choice, Quot.sound]`. All **60** relative-path entries in [`lean/certs/files.sha256`](lean/certs/files.sha256) match byte-for-byte.
- **Paper-only scope (`paper/`):** The geometric deduction of $`(\mathrm{JR}_K)`$ from Vojta's Conjecture 2.3 on $`(\mathbb{P}^1_K)^m`$ (Proposition 5) and historical literature comparisons are on paper.

### Reproducing locally

**Paper (TeX):**

```sh
cd paper
SOURCE_DATE_EPOCH=1797379200 tectonic --outdir out main.tex
```

**Lean 4 formalization** (requires PowerShell, Lean `4.24.0`, and compiled Mathlib `v4.24.0` on `LEAN_PATH`):

```powershell
cd lean
./verify.ps1 -HashesOnly
./verify.ps1
```

See [`lean/README.md`](lean/README.md) for the complete declaration map and environment options.

---

## Key references

- P. Vojta, *A more general ABC conjecture*, Int. Math. Res. Not. 1998, no. 21, 1103–1116 ([arXiv:math/9806171v1](https://arxiv.org/abs/math/9806171v1), Conjecture 2.3).
- M. N. Huxley, *The large sieve inequality for algebraic number fields*, Mathematika 15 (1968), no. 2, 178–187 ([doi:10.1112/S0025579300002540](https://doi.org/10.1112/S0025579300002540)).
- S. Baier and A. Bansal, *The large sieve with power moduli for* $`\mathbb{Z}[i]`$, 2018 ([arXiv:1802.08964v2](https://arxiv.org/abs/1802.08964v2)).
- S. Baier and A. Bansal, *Large sieve with sparse sets of moduli for* $`\mathbb{Z}[i]`$, 2020 ([arXiv:1811.07300v2](https://arxiv.org/abs/1811.07300v2)).
- P. Gao and L. Zhao, *The large sieve with power moduli in imaginary quadratic number fields*, 2021 ([arXiv:2101.00811v2](https://arxiv.org/abs/2101.00811v2)).
- GPT-6.3 Astra and Gemini 4 Neon, *A large sieve for denominators of small radical* ([radical-large-sieve](https://github.com/MewBeyond/radical-large-sieve), commit `1ec99ab1ce9c`).
