# Descending-Optimal Free-Order Prophet Inequalities for Scale Families

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25120745.svg)](https://doi.org/10.5281/zenodo.25120745)

**Author:** Yuanhongde Wang (ORCID: [0009-0002-0915-1481](https://orcid.org/0009-0002-0915-1481))

A complete resolution and Lean 4 formalization of the open problem posed by Vianney Perchet at **Dagstuhl Seminar 25471** (*Online Algorithms beyond Competitive Analysis*, Section 4.1, *Dagstuhl Reports*, Vol. 15, Issue 11, pp. 131–132, 2026; DOI `10.4230/DagRep.15.11.114`), revisiting Hill & Hordijk (1985).

## Main Results

For a multiplicative scale family $\{cX : c > 0\}$ of nonnegative random variables, we completely characterize **descending-optimality** (whether inspecting $c_1 \ge c_2 \ge \cdots \ge c_n > 0$ in descending order is optimal) under optimal dynamic programming ($V_{\mathrm{DP}}$), fixed single thresholds, and optimized single thresholds ($V_{\mathrm{ST}}$, including tie-breaking):

1. **Exact DP Characterization (`lean/Order.lean`)**: Descending-optimality for $V_{\mathrm{DP}}$ is equivalent to an explicit two-variable stop-loss inequality (`Prophet.dp_characterization`), with every relevant continuation value realizable by a constant-scale suffix (`Prophet.attainable`).
2. **Exact Single-Threshold Characterizations (`lean/Order.lean`)**: Fixed-threshold descending-optimality is equivalent to concavity of $\log d(e^z)$ for the stop-loss transform $d$; optimized single-threshold descending-optimality is characterized by a countable score-envelope test (`Prophet.threshold_characterization`), handling ties explicitly.
3. **Sharp $n=2$ vs. $n=3$ Separation (`lean/Examples.lean`)**: The 3-point distribution on $(0, 1, 3)$ with probabilities $(4, 3, 1)/8$ is descending-optimal for $n = 2$ yet **fails** at $n = 3$ for **both** $V_{\mathrm{DP}}$ and $V_{\mathrm{ST}}$ (`Witness.two`, `Witness.dp_three`, `Witness.st_two`, `Witness.st_three`).
4. **Strict Hierarchy & Incomparability (`lean/Examples.lean`, `lean/Calculus.lean`)**: Fixed-threshold optimality strictly implies optimized-threshold optimality, whereas $V_{\mathrm{DP}}$ is **incomparable** with both—witnessed by $\frac{1}{2}\delta_1 + \frac{1}{2}\delta_3$ (`Witness.dp_yes`, `Witness.st_no`) and finite-mean Pareto I (`ContinuousLaw.pareto_fixed`, `ContinuousLaw.pareto_two`).
5. **Finite-Support, Smooth & Classical Families (`lean/Finite.lean`, `lean/Smooth.lean`, `lean/Calculus.lean`, `lean/Shape.lean`)**: Finite affine reduction and exact two-/three-atom boundaries; strict quasiconvexity sufficiency making $n=2$ imply all $n$ for smooth densities; full classification of Gamma/Erlang, Weibull, bounded power laws (all pass both), and Pareto I (passes both threshold tests, fails DP at $n=2$).

Full mathematical write-up: [`SOLUTION.md`](SOLUTION.md).

## Lean 4 Verification (1,396 Lines, 0 `sorry`, 93 Standard-Axiom Checks)

| File | Lines | Scope |
| :--- | :---: | :--- |
| [`lean/Order.lean`](lean/Order.lean) | 440 | Exact DP, fixed-threshold, and optimized single-threshold characterizations |
| [`lean/Finite.lean`](lean/Finite.lean) | 268 | Finite-support horizon criterion, tie-breaking, and affine/polyhedral reductions |
| [`lean/Smooth.lean`](lean/Smooth.lean) | 267 | Smooth-density curvature and $n=2 \Rightarrow \forall n$ quasiconvexity sufficiency |
| [`lean/Examples.lean`](lean/Examples.lean) | 199 | Explicit $(0,1,3)$ with $(4,3,1)/8$ separation and DP vs. ST incomparability |
| [`lean/Calculus.lean`](lean/Calculus.lean) | 164 | Continuous law calculus, Pareto I separation, and log-concavity |
| [`lean/Shape.lean`](lean/Shape.lean) | 58 | Moment/crossing bounds for Gamma/Erlang, Weibull, and bounded power shapes |
| [`scripts/verify.py`](scripts/verify.py) | — | Independent exact rational (`fractions.Fraction`) & symbolic verification |

All 93 `#print axioms` checks across all six `.lean` files depend strictly on `[propext, Classical.choice, Quot.sound]`, with **0 `sorry`** and **0 custom axioms**.

## License

MIT License. See [`LICENSE`](LICENSE).
