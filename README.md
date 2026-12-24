# Almost sure escape of resistance and sharp concentration of its logarithm in critical series-parallel graphs

Lean 4 formalization of the paper by **Zheyuan Kong**.

**Theorem 1 (`Critical.Main.theorem_main`) and Theorem 2 (`Critical.Main.theorem_general`) are fully unconditional under their stated model hypotheses.** Neither assumes an external weak limit. The proof derives the $\mathrm{Beta}(2,2)$ marginal approximation from first principles in Lean, including the $O(n^{-1/3}\log n)$ Kolmogorov bound used in Theorem 1.

Among the paper's results, only the ordered Hipster coupling in Section 7 takes an external weak limit as an explicit hypothesis. Its `marginal` argument concerns the Hipster walk alone. The resistance estimate and the fixed-preference counterexample do not need that input.

## Proof architecture

Start from one unit-resistance edge and repeatedly replace every edge independently by two in series or two in parallel with probability $1/2$. The argument splits into two parallel tracks—reading an intrinsic uniform threshold $U$ from the tree, and proving sharp spread and $\mathrm{Beta}(2,2)$ convergence from first principles—before merging them into the pathwise $O_\omega(\log n)$ limit:

![Proof architecture](docs/proof-architecture.svg)

**How the pieces fit together (in plain terms):**
1. **Graph $\leftrightarrow$ Tree** (`Pathwise`, `Network`): Exact equivalence between the effective resistance $R_n$ of the growing multigraph and the log-resistance recursion $X_n = \log R_n$ on one infinite labelled binary tree.
2. **Intrinsic threshold $U$** (`Pathwise`): Boolean percolation polynomials polarize to a single tree-measurable uniform variable $U \in [0,1]$ that governs which way the network escapes.
3. **Basic to sharp spread** (`General`, `Sharp`): Three-sample spread gives $Q_n(r) = O(n^{-1/6})$, $O(n^{-2/9})$, and the lower bound $\Omega(n^{-1/3})$; a concave envelope with a long/short window dichotomy upgrades the upper bound to the optimal $Q_n(r) \le C(1+r)n^{-1/3}$.
4. **Rank tracking & escape** (`SharpRank`): A fixed-cut drift estimate plus a truncated exponential test turns any $Q_m(1) = O(m^{-\alpha})$ into $|F_n(X_n) - U| = O(n^{-\alpha}\log n)$ almost surely and $R_n \to \infty$ (if $U > 1/2$) or $0$ (if $U < 1/2$).
5. **Unconditional $\mathrm{Beta}(2,2)$ rate** (`BetaRate`): Comparing $F_n$ directly to the $\mathrm{Beta}(2,2)$ profile $G_n$ via a Lebesgue-preserving kernel and its $L^2$ variance dissipation yields $\|F_n - G_n\|_\infty = O(n^{-1/3}\log n)$ with **no external weak limit input**.
6. **Pathwise $O_\omega(\log n)$ & extensions** (`BetaRate`, `Examples`): Combining rank tracking with the $\mathrm{Beta}(2,2)$ error and inverting $L$ gives $X_n = a_n(2L^{-1}(U)-1) + O_\omega(\log n)$ a.s. (Theorem 1), extends to general perturbed max/min recursions (Theorem 2), and settles the $f_\theta$, algebraic, and Hipster walk examples (Section 7).

## Reproduce the verification

With elan installed, run from the repository root (Lean and mathlib v4.19.0):

```sh
lake exe cache get && lake build && lake env lean Audit.lean
```

[Audit.lean](Audit.lean) prints the types and logical dependencies of 47 declarations. The two default build targets are `CriticalResistance` and `Audit`.

## Paper result ↔ Lean declaration and file

The table follows the paper's shared theorem counter (Theorem 1, Theorem 2, Lemma 3, Proposition 4, Theorem 5, Lemma 6, Lemma 7).

| Paper result | Lean declaration | File and line |
|---|---|---|
| Theorem 1: resistance on the labelled graph | `Critical.Main.theorem_main` | [BetaRate.lean:3568](CriticalResistance/BetaRate.lean#L3568) |
| Theorem 1: full conclusion | `Critical.Main.GraphResults` | [BetaRate.lean:3404](CriticalResistance/BetaRate.lean#L3404) |
| Theorem 2: general recursion | `Critical.Main.theorem_general` | [BetaRate.lean:81](CriticalResistance/BetaRate.lean#L81) |
| Section 2, Lemma 3: tree threshold | `Critical.History.polar` | [Pathwise.lean:336](CriticalResistance/Pathwise.lean#L336) |
| Section 2: uniform law | `Critical.History.uniform` | [Pathwise.lean:491](CriticalResistance/Pathwise.lean#L491) |
| Section 3: concentration and lower bound | `Critical.General.concentration_two_ninths_and_lower` | [General.lean:1098](CriticalResistance/General.lean#L1098) |
| Section 4, Proposition 4: sharp concentration | `Critical.Sharp.sharpbound` | [Sharp.lean:1820](CriticalResistance/Sharp.lean#L1820) |
| Section 5: truncated exponential | `Critical.SharpRank.trunc_exp_step` | [SharpRank.lean:531](CriticalResistance/SharpRank.lean#L531) |
| Section 5: rank tracking and escape | `Critical.SharpRank.rank_tracking_of_concentration` | [SharpRank.lean:871](CriticalResistance/SharpRank.lean#L871) |
| Section 6, Theorem 5: marginal and pathwise rates | `Critical.BetaRate.rate` | [BetaRate.lean:3547](CriticalResistance/BetaRate.lean#L3547) |
| Section 6, Lemma 6: profile defect | `Critical.BetaRate.defect` | [BetaRate.lean:3085](CriticalResistance/BetaRate.lean#L3085) |
| Section 6, Lemma 7: oscillation | `Critical.BetaRate.osc` | [BetaRate.lean:3230](CriticalResistance/BetaRate.lean#L3230) |
| Section 6: resistance integral | `Critical.BetaRate.I_res` | [BetaRate.lean:233](CriticalResistance/BetaRate.lean#L233) |
| Section 6: resistance scale | `Critical.BetaRate.a_res` | [BetaRate.lean:273](CriticalResistance/BetaRate.lean#L273) |
| Section 7: varying displacement | `Critical.Examples.theta_rate` | [Examples.lean:793](CriticalResistance/Examples.lean#L793) |
| Section 7: common coupling | `Critical.Examples.theta_coupling` | [Examples.lean:829](CriticalResistance/Examples.lean#L829) |
| Section 7: pair comparison | `Critical.Examples.theta_pair` | [Examples.lean:861](CriticalResistance/Examples.lean#L861) |
| Section 7: algebraic decay | `Critical.Examples.algebraic_tracking` | [Examples.lean:771](CriticalResistance/Examples.lean#L771) |
| Section 7: finite first moment | `Critical.Examples.algebraic_tracking_finite` | [Examples.lean:776](CriticalResistance/Examples.lean#L776) |
| Section 7: ordered Hipster coupling | `Critical.Examples.hipster_resistance_coupling` | [Examples.lean:894](CriticalResistance/Examples.lean#L894) |
| Section 7: equality of marginal laws | `Critical.Examples.Preferred.same_law` | [Examples.lean:1190](CriticalResistance/Examples.lean#L1190) |
| Section 7: fixed preference, no limit in probability | `Critical.Examples.Preferred.fixed_preference_no_limit` | [Examples.lean:1606](CriticalResistance/Examples.lean#L1606) |

## Proof structure

- **Tree and network.** `Pathwise.lean` constructs the uniform variable from the tree labels. `Network.lean` identifies the recursion with effective resistance on the growing graph.
- **Auxiliary foundations.** `Rank.lean` develops the initial rank estimates. `Scale.lean` supplies the shared definitions `zetaThree`, `L` and `invL`. Its auxiliary scaling lemma accepts marginal convergence as an argument; the final proof establishes the stronger quantitative estimate internally.
- **General and sharp bounds.** `General.lean` treats perturbed max/min recursions. `Sharp.lean` proves the sharp concentration bound, and `SharpRank.lean` converts concentration into almost sure rank tracking and escape.
- **Quantitative limit and applications.** `BetaRate.lean` proves the unconditional marginal and pathwise rates and assembles both main theorems. `Examples.lean` treats the three families in Section 7.

## AI assistance disclosure

AI tools were used for assistance with formal verification in Lean. All statements and proofs are machine-checked by the Lean 4 kernel with standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).
