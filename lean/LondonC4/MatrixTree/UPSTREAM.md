# Matrix-tree theorem source

The five Lean modules listed below adapt Carles Marín’s
[`formalizations` at commit `0c598a787c93a382e0bbc8b6d78baf8af36d9f9e`](https://github.com/karlesmarin/formalizations/tree/0c598a787c93a382e0bbc8b6d78baf8af36d9f9e).
The copyright headers and [Apache 2.0 license](LICENSE) come from that source.

| Local module | Upstream path under `Formalizations/` |
| --- | --- |
| `CauchyBinet.lean` | `LinearAlgebra/Matrix/CauchyBinet.lean` |
| `OrientedIncMatrix.lean` | `Combinatorics/SimpleGraph/OrientedIncMatrix.lean` |
| `Basic.lean` | `Combinatorics/SimpleGraph/MatrixTree/Basic.lean` |
| `SpanningTreeMinor.lean` | `Combinatorics/SimpleGraph/MatrixTree/SpanningTreeMinor.lean` |
| `Kirchhoff.lean` | `Combinatorics/SimpleGraph/MatrixTree/Kirchhoff.lean` |

Local changes adapt imports and compatibility details to Lean 4.33.1 and mathlib
`0df444a360eaa60ab8c11dca51a86af692955474`.
