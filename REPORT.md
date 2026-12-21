# Technical Report: Disproof of Problem 1.45 (arXiv:0906.2621)

## 1. Source Problem & Literature Audit

- **Target Paper:** V. V. Bludov, A. M. W. Glass, V. M. Kopytov, and N. Ya. Medvedev, *Unsolved Problems in Ordered and Orderable Groups*, `arXiv:0906.2621` (`https://doi.org/10.48550/arxiv.0906.2621`).
- **Problem Number & Verbatim Statement** (Section 1.1, lines 315-322):
  > **1.44.** (V. I. Pshenichnov) If an $\ell$-group is also a topological space with continuous group and lattice operations, then such a group is called a *$t\ell$-group*. Do free $t\ell$-groups exist? If yes, describe them.
  >
  > **1.45.** (V. I. Pshenichnov) Is a connected $t\ell$-group archimedian?
- **Literature Audit (through December 2026):**
  - V. I. Pshenichnov studied locally compact (locally bicompact) $t\ell$-groups and showed that under local compactness the connected component is isomorphic to $\mathbb{R}^n$ (hence abelian and archimedean). Similarly, every Hausdorff topological vector lattice is archimedean because $0 \le na \le b$ implies $0 \le a \le \frac{1}{n}b \to 0$ and the positive cone is closed.
  - Problem 1.45 asks whether connectedness *alone* (without local compactness or vector-lattice scalar multiplication) forces a $t\ell$-group to be archimedean.
  - Literature searches across English and Russian sources through December 2026 confirm Problem 1.45 remained listed as open in `arXiv:0906.2621` and subsequent references, and it is not among the excluded problems (2.31* and 3.26 / Kokorin 28).

## 2. Mathematical Construction & Proof Summary

We resolve **Problem 1.45** in the **negative** via a non-abelian, Hausdorff, metrizable, path-connected $t\ell$-group:

$$G = \operatorname{Homeo}_+([0, 1]).$$

1. **$\ell$-Group Structure:**
   - Carrier: uniformly continuous strictly increasing bijections $f : [0, 1] \to [0, 1]$ with $f(0) = 0$, $f(1) = 1$, and uniformly continuous inverse $f^{-1}$. (By Heine-Borel on the compact interval $[0, 1]$, this coincides with all orientation-preserving homeomorphisms of $[0, 1]$.)
   - Multiplication: composition $(f \circ g)(x) = f(g(x))$; identity $\operatorname{id}(x) = x$; inverse $f^{-1}$.
   - Lattice order: pointwise $f \le g \iff \forall x \in [0, 1],\, f(x) \le g(x)$, with $(f \vee g)(x) = \max(f(x), g(x))$ and $(f \wedge g)(x) = \min(f(x), g(x))$.
   - Exact inverse identities: $(f \vee g)^{-1} = f^{-1} \wedge g^{-1}$ and $(f \wedge g)^{-1} = f^{-1} \vee g^{-1}$.
   - Both left and right translation invariance hold directly from monotonicity of elements of $G$.

2. **Hausdorff Metric $t\ell$-Group Structure:**
   - Metric: $d(f, g) = \sup_{x \in [0, 1]} |f(x) - g(x)| \in [0, 1]$.
   - Separation: metric topology is Hausdorff ($T_2$).
   - Joint continuity of composition $(f, g) \mapsto f \circ g$: for $d(f, f_0) < \varepsilon/2$ and $d(g, g_0) < \delta$ (chosen from uniform continuity of $f_0$ at $\varepsilon/2$), $|f(g(x)) - f_0(g_0(x))| \le |f(g(x)) - f_0(g(x))| + |f_0(g(x)) - f_0(g_0(x))| < \varepsilon$.
   - Continuity of inversion $f \mapsto f^{-1}$: given $\varepsilon > 0$, choose $\delta > 0$ from uniform continuity of $f_0^{-1}$ at $\varepsilon/2$. If $d(f, f_0) < \delta$, then for any $y \in [0, 1]$ with $x = f^{-1}(y)$, $|f_0(x) - y| = |f_0(x) - f(x)| < \delta$, so $|f^{-1}(y) - f_0^{-1}(y)| = |f_0^{-1}(f_0(x)) - f_0^{-1}(y)| < \varepsilon/2$.
   - Joint continuity of $\vee$ and $\wedge$: both are $1$-Lipschitz in the uniform metric via $|\max(u, v) - \max(u', v')| \le \max(|u - u'|, |v - v'|)$ and the analogous inequality for $\min$.

3. **Connectedness:**
   - For any $f \in G$, define the straight-line homotopy $\gamma_f : [0, 1] \to G$ by $\gamma_f(t)(x) = (1 - t)x + t f(x)$.
   - For $0 < t < 1$, $\gamma_f(t)$ is strictly increasing, uniformly continuous, fixes $0$ and $1$, surjective by the Intermediate Value Theorem on $[0, 1]$, and satisfies $\gamma_f(t)(v) - \gamma_f(t)(u) \ge (1 - t)(v - u)$ for $u \le v$, making $\gamma_f(t)^{-1}$ Lipschitz with constant $(1 - t)^{-1}$ (hence uniformly continuous).
   - $\gamma_f$ is $1$-Lipschitz in $t$: $d(\gamma_f(t), \gamma_f(s)) \le |t - s|$, with $\gamma_f(0) = \operatorname{id}$ and $\gamma_f(1) = f$.
   - Pulling back any clopen partition of $G$ along $\gamma_f$ contradicts the connectedness of $[0, 1]$.

4. **Non-Archimedeanness:**
   - Explicit $2$-Lipschitz piecewise-linear homeomorphisms $a, b \in G$:
     - $a$ is supported on $[1/4, 1/2]$ with $a(3/8) = 7/16 > 3/8$ and $a(x) \ge x$ everywhere, so $\operatorname{id} < a$.
     - $b$ maps $0 \mapsto 0$, $1/4 \mapsto 1/2$, $1 \mapsto 1$ linearly on each piece, with $b(x) \ge x$ everywhere and $b(1/4) = 1/2 > 1/4$, so $\operatorname{id} < b$.
   - By induction on $n \in \mathbb{N}$, $a^n$ fixes $[0, 1/4]$ and $[1/2, 1]$ pointwise and maps $[1/4, 1/2]$ into $[1/4, 1/2]$. Since $b$ is increasing with $b(1/4) = 1/2$ and $b \ge \operatorname{id}$, $a^n(x) \le b(x)$ for all $x \in [0, 1]$ and all $n \in \mathbb{N}$.
   - For negative powers $k = -(n + 1)$, $\operatorname{id} \le a^{n+1}$ implies $a^k \le \operatorname{id} \le b$.
   - Thus $a^k \le b$ for all $k \in \mathbb{Z}$ despite $a \neq \operatorname{id}$, refuting both the two-sided (`IsArchimedean`) and positive-cone (`IsArchimedeanPos`) archimedean properties.

## 3. Lean 4 Formalization Summary

- **File:** `Problem145.lean` (standalone pure Lean 4 `v4.36.0`, `Init`-only, zero external imports).
- **Main Formalized Declarations:**
  - `Problem145.TLGroup`: Complete abstract structure of a Hausdorff topological lattice-ordered group (group axioms, lattice-order axioms, left/right translation invariance, topology axioms, $T_2$ separation, continuity of `mul`, `inv`, `sup`, `inf`).
  - `Problem145.TLGroup.IsConnected`, `Problem145.TLGroup.IsArchimedean`, `Problem145.TLGroup.IsArchimedeanPos`.
  - `Problem145.Homeo01.toTLGroup`: Full `TLGroup` instance on $\operatorname{Homeo}_+([0, 1])$.
  - `Problem145.Homeo01.connected`: Proof that `Homeo01.toTLGroup.IsConnected`.
  - `Problem145.Homeo01.not_archimedean` and `Problem145.Homeo01.not_archimedean_pos`: Disproof of both archimedean properties.
  - `Problem145.problem_1_45_disproved`:
    ```lean
    theorem problem_1_45_disproved :
        ∃ (G : Type) (S : TLGroup G),
          S.IsConnected ∧ ¬ S.IsArchimedean ∧ ¬ S.IsArchimedeanPos
    ```
- **Axiom Audit (`#print axioms Problem145.problem_1_45_disproved`):**
  ```text
  'Problem145.problem_1_45_disproved' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```
- **Verification:** Verified end-to-end by `verify_all.py` (exact rational witness checks, hygiene scan, standalone Lean 4 compilation, and axiom verification).
