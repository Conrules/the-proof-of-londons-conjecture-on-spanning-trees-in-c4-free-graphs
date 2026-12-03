# The Proof of London's Conjecture on Spanning Trees in C4-Free Graphs

Chengshuo Qiao, Zhijun Lu, and Qirui Ying

## Paper

- [Authors' revised PDF](paper.pdf)
- [Editable LaTeX source](paper.tex)

The LaTeX was reconstructed from the revised PDF, including the proof, figure, acknowledgements, and references. A fresh build may differ in line breaks or figure placement.

From the repository root, compile the LaTeX with TeX Live or MiKTeX.

```sh
latexmk -pdf -outdir=build paper.tex
```

## Lean formalization

For every prime power \(q\) and \(n=q^2+q+1\), the main theorem proves an upper bound of \(n^{(n-3)/2}\) for the spanning-tree count of every \(n\)-vertex \(C_4\)-free graph. It also proves attainment and characterizes equality by orthogonal polarity graphs.

- [Precise statement](lean/LondonC4/Contract.lean)
- [Main theorem](lean/LondonC4/Main.lean)
- [Audit](lean/Audit.lean)
- [Matrix-tree theorem upstream attribution](lean/LondonC4/MatrixTree/UPSTREAM.md)

Build and audit the formalization with the Lean toolchain selected by [lean-toolchain](lean/lean-toolchain). The project pins Mathlib and the [companion Erdős repository](https://github.com/Conrules/the-proof-of-the-erdos-conjecture-on-quadrilateral-free-graphs-of-projective-plane-order) at [commit 3ceca8bca132](https://github.com/Conrules/the-proof-of-the-erdos-conjecture-on-quadrilateral-free-graphs-of-projective-plane-order/commit/3ceca8bca13276d9f3284bd05bf27c73d6a524ed). The dependency runs from its `lean/` subdirectory. See [Lake configuration](lean/lakefile.toml) and [dependency manifest](lean/lake-manifest.json).

```sh
cd lean
lake exe cache get
lake build
lake env lean Audit.lean
```

The audit expands the three claims of the main theorem, including the connected graph version and its geometric equality condition, and checks the axioms used by the main declarations. The recorded audit uses only Lean's standard axioms `propext`, `Classical.choice`, and `Quot.sound`. The vendored matrix-tree modules retain their upstream [Apache 2.0 license](lean/LondonC4/MatrixTree/LICENSE).
