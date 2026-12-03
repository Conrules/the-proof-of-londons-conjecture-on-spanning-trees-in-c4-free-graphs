import ErdosC4.Contract
import LondonC4.MatrixTree.SpanningTrees
import LondonC4.PolarityDefs

/-! Locked statement of the revised London manuscript's Conjecture 1.1. -/

namespace LondonC4

/-- At plane order n the conjectured extremal tree count is n^((n−3)/2). -/
def spanningTarget (q : ℕ) : ℕ :=
  (ErdosC4.planeOrder q)^((ErdosC4.planeOrder q-3)/2)

/-- The optimum is attained and the optimal graphs are precisely the orthogonal
polarity graphs. Freeness here means forbidden as a subgraph. -/
def LondonConjecture : Prop :=
  ∀ q : ℕ, IsPrimePow q →
    (∀ G : SimpleGraph (Fin (ErdosC4.planeOrder q)), (SimpleGraph.cycleGraph 4).Free G →
        G.spanningTreeFinset.card ≤ spanningTarget q) ∧
      (∃ G : SimpleGraph (Fin (ErdosC4.planeOrder q)), (SimpleGraph.cycleGraph 4).Free G ∧
        G.spanningTreeFinset.card = spanningTarget q) ∧
      (∀ G : SimpleGraph (Fin (ErdosC4.planeOrder q)), (SimpleGraph.cycleGraph 4).Free G →
        (G.spanningTreeFinset.card = spanningTarget q ↔ IsOrthogonalPolarityGraph q G))

end LondonC4
