import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.LinearAlgebra.Matrix.Trace

/-! An incidence-matrix encoding of the orthogonal polarity in Conjecture 1.1. -/

open Finset Matrix

namespace LondonC4

/-- A symmetric incidence matrix whose distinct rows intersect once. The diagonal
counts absolute points and the off-diagonal entries give the graph. -/
structure OrthogonalIncidence {V : Type*} [Fintype V] [DecidableEq V]
    (q : ℕ) (G : SimpleGraph V) where
  matrix : Matrix V V ℤ
  symm : matrix.IsSymm
  binary : ∀ x y, matrix x y = 0 ∨ matrix x y = 1
  row_sum : ∀ x, ∑ y, matrix x y = (q : ℤ) + 1
  square : matrix * matrix = (q : ℤ) • (1 : Matrix V V ℤ) + Matrix.of (fun _ _ => 1)
  trace_eq : matrix.trace = (q : ℤ) + 1
  adj_iff : ∀ {x y}, x ≠ y → (G.Adj x y ↔ matrix x y = 1)

def IsOrthogonalPolarityGraph {V : Type*} [Fintype V] [DecidableEq V]
    (q : ℕ) (G : SimpleGraph V) : Prop :=
  Nonempty (OrthogonalIncidence q G)

end LondonC4
