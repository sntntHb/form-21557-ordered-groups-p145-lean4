[![Verify Lean 4](https://github.com/sntntHb/form-21557-ordered-groups-p145-lean4/actions/workflows/verify.yml/badge.svg)](https://github.com/sntntHb/form-21557-ordered-groups-p145-lean4/actions/workflows/verify.yml) [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25473687.svg)](https://doi.org/10.5281/zenodo.25473687)

# Disproof of Problem 1.45 from arXiv:0906.2621

## Problem Statement

From V. V. Bludov, A. M. W. Glass, V. M. Kopytov, and N. Ya. Medvedev, *Unsolved Problems in Ordered and Orderable Groups* (`arXiv:0906.2621`, Section 1.1, lines 315-322):

> **1.44.** (V. I. Pshenichnov) If an $\ell$-group is also a topological space with continuous group and lattice operations, then such a group is called a *$t\ell$-group*. Do free $t\ell$-groups exist? If yes, describe them.
>
> **1.45.** (V. I. Pshenichnov) Is a connected $t\ell$-group archimedian?

## Resolution

**Answer: No.**

The group $G = \operatorname{Homeo}_+([0, 1])$ of orientation-preserving homeomorphisms of the closed unit interval $[0, 1]$ (equivalently, uniformly continuous strictly increasing bijections of $[0, 1]$ fixing $0$ and $1$ with uniformly continuous inverse), equipped with:

- group multiplication given by composition $(f \circ g)(x) = f(g(x))$,
- pointwise lattice order $f \le g \iff \forall x \in [0, 1],\, f(x) \le g(x)$ with $(f \vee g)(x) = \max(f(x), g(x))$ and $(f \wedge g)(x) = \min(f(x), g(x))$,
- the uniform supremum metric $d(f, g) = \sup_{x \in [0, 1]} |f(x) - g(x)|$,

is a **Hausdorff** (in fact, metrizable), **connected** (in fact, path-connected via the $1$-Lipschitz straight-line homotopy $\gamma_f(t)(x) = (1 - t)x + t f(x)$), **$t\ell$-group** that is **not archimedean**.

Explicit non-archimedean witnesses $a, b \in \operatorname{Homeo}_+([0, 1])$ are given by the piecewise-linear homeomorphisms:

$$a(x) = \begin{cases} x, & 0 \le x \le \tfrac{1}{4}, \\ \tfrac{3}{2}(x - \tfrac{1}{4}) + \tfrac{1}{4}, & \tfrac{1}{4} \le x \le \tfrac{3}{8}, \\ \tfrac{1}{2}(x - \tfrac{3}{8}) + \tfrac{7}{16}, & \tfrac{3}{8} \le x \le \tfrac{1}{2}, \\ x, & \tfrac{1}{2} \le x \le 1, \end{cases} \qquad b(x) = \begin{cases} 2x, & 0 \le x \le \tfrac{1}{4}, \\ \tfrac{2}{3}(x - \tfrac{1}{4}) + \tfrac{1}{2}, & \tfrac{1}{4} \le x \le 1. \end{cases}$$

Then $\operatorname{id} < a$, $\operatorname{id} < b$, and $a^k \le b$ for every $k \in \mathbb{Z}$ (and $a^n \le b$ for every $n \in \mathbb{N}$), refuting both the two-sided and positive-cone definitions of the archimedean property.

## Files

- `Problem145.lean`: Standalone pure Lean 4 (`v4.36.0`, `Init`-only, zero external imports) formalization constructing $\mathbb{Q}$, Dedekind-complete $\mathbb{R}$, the abstract `TLGroup` structure, $\operatorname{Homeo}_+([0, 1])$, its connectedness, and its non-archimedean witnesses.
- `lean-toolchain`: Specifies `leanprover/lean4:v4.36.0`.
- `verify_all.py`: Portable Python 3 standard-library verification script checking exact rational witnesses, hygiene rules, Lean 4 compilation, and `#print axioms`.
- `REPORT.md`: Detailed technical report and literature audit.

## Verification

Run:

```bash
python3 verify_all.py
```

## Citation & Permanent Archive
- **Zenodo Version DOI (`v1.0.0`):** [`10.5281/zenodo.25473687`](https://doi.org/10.5281/zenodo.25473687)
- **Zenodo Concept DOI (all versions):** [`10.5281/zenodo.25473686`](https://doi.org/10.5281/zenodo.25473686)
