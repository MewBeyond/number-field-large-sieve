<div align="center">

# A large sieve for ideals of small radical over number fields

*Conditional solely on the rational-point 1-truncated Vojta conjecture on $(\mathbb{P}^1_K)^m$ (fixed marks $0, 1, \infty$) — 9-page paper & Lean 4 formalization*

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

*<sub>Unrefereed AI-collaborated preprint. No priority claim is implied. All conditional upper bounds assume **(V$_K$)**, the rational-point case of Vojta's conjecture with counting truncated at one ([arXiv:math/9806171v1](https://arxiv.org/abs/math/9806171v1), Conjecture 2.3) on $(\mathbb{P}^1_K)^m$ with the fixed coordinate marks $0, 1, \infty$, $S = S_\infty$, and degree bound $1$, specialized in Proposition 5 to the single affine joint-radical inequality **(JR$_K$)** (`IdealSieve.NumberFieldJointRadical K`). **No external December 2026 preprint is required as a hypothesis**, no effectivity is claimed, and no geometry-of-numbers axioms are assumed. The unrestricted $N + B^2$ baseline and all matching lower bounds are unconditional. Implied constants may depend on the fixed number field $K$ and the fixed parameters.</sub>*

---

## Overview of main results

Let $K$ be an arbitrary fixed number field of degree $d = [K : \mathbb{Q}]$, with ring of integers $\mathcal{O}$, trace $\operatorname{Tr}_{K/\mathbb{Q}}$, absolute ideal norm $\mathrm{N}$, and codifferent $\mathfrak{D}^{-1} = \{x \in K : \operatorname{Tr}(x\mathcal{O}) \subseteq \mathbb{Z}\}$. For $\alpha \in \mathcal{X} = K/\mathfrak{D}^{-1}$, let $\mathfrak{b}_\alpha = \{b \in \mathcal{O} : b\alpha = 0 \text{ in } \mathcal{X}\}$ be its conductor ideal and $\operatorname{rad}\mathfrak{b}_\alpha = \prod_{\mathfrak{p} \mid \mathfrak{b}_\alpha} \mathfrak{p}$. Put $\mathcal{F}(B, R) = \{\alpha \in \mathcal{X} : \mathrm{N}\mathfrak{b}_\alpha \le B,\ \mathrm{N}\operatorname{rad}\mathfrak{b}_\alpha \le R\}$, $\|x\|_\infty = \max_{v \mid \infty} |x_v|$, and $F(\alpha) = \sum_{n \in \mathcal{B}} a_n e(\operatorname{Tr}(\alpha n))$ with $E = \sum_{n \in \mathcal{B}} |a_n|^2$.

- **Theorem 1 (Critical-ball clustering and ideal-radical large sieve):** Assuming **(JR$_K$)**, fix $\varepsilon > 0$. For all real $B \ge 2$, $R \ge 1$, put $\delta = B^{1 + \varepsilon} R$.
  1. For every $\theta \in K_\infty$, the number of classes in $\mathcal{F}(B, R)$ admitting a lift $\tilde{\alpha} \in K$ with $\|\tilde{\alpha} - \theta\|_\infty \le \delta^{-1/d}$ is $O_{K, \varepsilon}(1)$.
  2. Uniformly in $N \ge 1$, $w \in K_\infty$, and arbitrary complex coefficients $(a_n)$ on $\mathcal{B} = \{n \in \mathcal{O} : \|n - w\|_\infty \le N^{1/d}\}$,
     $$\sum_{\alpha \in \mathcal{F}(B, R)} |F(\alpha)|^2 \ll_{K, \varepsilon} (N + B^{1 + \varepsilon} R) E.$$
  No assumption on the ideal class group, unit group, or ramification is made; the coefficient of $N$ carries no $N^\varepsilon$ loss. The proof fixes one nonzero scaled lift $y$ in a cluster and maps each remaining lift $x$ to $z = x / (x - y)$, proving directly via ideal inclusions that the primes of $y$ enter the joint radical only once while the denominator ideal of $z$ cancels against its height—requiring no lattice reduction, successive minima, or $2$-adic shearing. This also yields a new, short proof of our rational case ([radical-large-sieve](https://github.com/MewBeyond/radical-large-sieve), commit `1ec99ab1ce9c`). Section 4 also notes the correlated-norm variant $\ll_{K, \varepsilon} (N + B^\varepsilon A) E$ where $A = \max_{\alpha \in \mathcal{S}} (\mathrm{N}\mathfrak{b}_\alpha \, \mathrm{N}\operatorname{rad}\mathfrak{b}_\alpha)$.
- **Corollary 2 (Power ideals and $h$-full ideals):** Assuming **(JR$_K$)**, for every fixed integer $h \ge 2$ and $\varepsilon > 0$,
  $$\sum_{\mathrm{N}\mathfrak{q} \le Q} \sum_{\mathfrak{b}_\alpha = \mathfrak{q}^h} |F(\alpha)|^2 \ll_{K, h, \varepsilon} (N + Q^{h + 1 + \varepsilon}) E \quad (Q \ge 2), \qquad \sum_{\substack{\mathrm{N}\mathfrak{b}_\alpha \le B \\ \mathfrak{b}_\alpha\ h\text{-full}}} |F(\alpha)|^2 \ll_{K, h, \varepsilon} (N + B^{1 + 1/h + \varepsilon}) E \quad (B \ge 2).$$
  Both exponents are sharp up to $\varepsilon$ (matching unconditional lower bounds are proved in Section 7, already on principal root ideals).
- **Corollary 3 (Imaginary quadratic element power moduli):** For any fixed imaginary quadratic field $K$ of discriminant $\Delta_K$ (with **no** class number one restriction), $\delta_K = \sqrt{\Delta_K}$, and $\widetilde{e}_K(z) = e(\operatorname{Tr}(z/\delta_K))$,
  $$\sum_{\substack{0 \ne c \in \mathcal{O} \\ |c|^2 \le Q}} \sum_{\substack{r \bmod c^h \\ (r, c) = \mathcal{O}}} \left|\sum_{\substack{n \in \mathcal{O} \\ |n|^2 \le N}} a_n \widetilde{e}_K(nr / c^h)\right|^2 \ll_{K, h, \varepsilon} (N + Q^{h + 1 + \varepsilon}) \sum_{|n|^2 \le N} |a_n|^2,$$
  with exact unit multiplicity $|\mathcal{O}^\times| \in \{2, 4, 6\}$ and matching unconditional lower bounds. At the critical scale $h = 2$, $N = Q^3$, this gives $O_{K, \varepsilon}(Q^{3 + \varepsilon} E)$, removing both the $Q^2\sqrt{N} = Q^{7/2}$ term and the class-number-one restriction in Gao–Zhao ([arXiv:2101.00811v2](https://arxiv.org/abs/2101.00811v2), Theorem 1.4).
- **Corollary 4 (Unbalanced archimedean boxes):** Via Dirichlet's unit theorem, the bounds in Theorem 1 and Corollary 2 hold unchanged for $\mathcal{B} = \{n \in \mathcal{O} : |n_v - w_v| \le N_v \text{ for all } v \mid \infty\}$ whenever $N_v > 0$ and $N = \prod_{v \mid \infty} N_v^{n_v} \ge 1$.

---

## Repository structure

- [`paper/`](paper/) — Self-contained 9-page A4 English manuscript: [`main.pdf`](paper/main.pdf), [`main.tex`](paper/main.tex), [`refs.bib`](paper/refs.bib), and [`README.md`](paper/README.md).
- [`lean/`](lean/) — Standalone Lean 4 (`v4.24.0`) formalization (55 files, 5,694 lines): 52 `IdealSieve/*.lean` modules (written directly against Mathlib `v4.24.0`, with no copied upstream modules), `Conventions.lean`, `Check.lean`, `Kernel.lean`, `lean-toolchain`, `.gitattributes`, [`verify.ps1`](lean/verify.ps1), [`logs/verify.log`](lean/logs/verify.log), [`certs/files.sha256`](lean/certs/files.sha256), and [`README.md`](lean/README.md).
- [`assets/`](assets/) — Header illustrations for this README (EXIF-stripped; not embedded in the PDF).
- [`LICENSE`](LICENSE) — MIT License.

---

## Verification & boundary

- **Single external hypothesis (`lean/`):** The **only** conjectural parameter across all conditional theorems over an arbitrary fixed `[Field K] [NumberField K]` is `IdealSieve.NumberFieldJointRadical K` (taken as an explicit `Prop` argument; defined in [`IdealSieve/Exceptional.lean`](lean/IdealSieve/Exceptional.lean)). [`IdealSieve/Hypothesis.lean`](lean/IdealSieve/Hypothesis.lean) proves the two-way equivalence `jr_places_iff` between this multiplicative ideal form and the standard finite-place absolute logarithmic height formulation with once-counted radical, as well as `jr_of_rational_polynomial`. All geometry-of-numbers steps, cluster counting (`x ↦ x/(x - y)` plus Schwartz–Zippel), finite-difference discrete-Fourier sampling (Section 5), the unconditional $N + B^2$ baseline (`Baseline.lean`), Dirichlet unit balancing (`Balance.lean`, `Rectangles.lean`), primitive-character Euler product (`Totient.lean`), imaginary quadratic unit orders `{2, 4, 6}` (`UnitOrder.lean`), and matching unconditional lower bounds (`Sharpness.lean`) are proved directly against Mathlib `v4.24.0`.
- **Independent convention check (`Conventions.lean`):** Re-expresses all main theorems directly via Mathlib's `FractionalIdeal.dual`, `Ideal.absNorm`, `Ideal.radical`, `NumberField.InfinitePlace`, `Algebra.trace`, `Algebra.norm`, `Complex.exp`, `Algebra.IsQuadraticExtension`, and `IsTotallyComplex`, quantifying over arbitrary lift systems (`standard_theorem_one`, `standard_power`, `standard_full`, `standard_elements`, `standard_rectangle_radical`, `standard_rectangle_power`, `standard_rectangle_full`).
- **Kernel & integrity checks:** All 53 proof modules (`52` in `IdealSieve/` plus `Conventions.lean`), `Check.lean`, and `Kernel.lean` compile and run from a fresh empty directory under Lean `4.24.0` with `--trust=0 -DwarningAsError=true` and zero forbidden tokens (including in comments). All **466** explicitly named declarations checked in `Check.lean` lie within `[propext, Classical.choice, Quot.sound]` (`464` use all three, `IdealSieve.ratio` uses only `propext`, and `IdealSieve.Grid` uses none). `Kernel.lean` replays all **685** distinct declarations (`575` theorem entries, `1` exact repeat) via `Lean.Environment.replay` at trust level 0 and confirms their transitive axiom union is strictly `[propext, Classical.choice, Quot.sound]`. All **60** relative-path entries in [`lean/certs/files.sha256`](lean/certs/files.sha256) match byte-for-byte.
- **Paper-only scope (`paper/`):** The geometric deduction of **(JR$_K$)** from Vojta's Conjecture 2.3 on $(\mathbb{P}^1_K)^m$ (Proposition 5) and historical literature comparisons are on paper.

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
- S. Baier and A. Bansal, *The large sieve with power moduli for $\mathbb{Z}[i]$*, 2018 ([arXiv:1802.08964v2](https://arxiv.org/abs/1802.08964v2)).
- S. Baier and A. Bansal, *Large sieve with sparse sets of moduli for $\mathbb{Z}[i]$*, 2020 ([arXiv:1811.07300v2](https://arxiv.org/abs/1811.07300v2)).
- P. Gao and L. Zhao, *The large sieve with power moduli in imaginary quadratic number fields*, 2021 ([arXiv:2101.00811v2](https://arxiv.org/abs/2101.00811v2)).
- GPT-6.3 Astra and Gemini 4 Neon, *A large sieve for denominators of small radical* ([radical-large-sieve](https://github.com/MewBeyond/radical-large-sieve), commit `1ec99ab1ce9c`).
