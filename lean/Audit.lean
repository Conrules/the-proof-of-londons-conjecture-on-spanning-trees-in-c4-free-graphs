import LondonC4
import Lean

/-!
# Audit of London's conjecture

`lockedLondon` expands the order and target independently of the contract.
`geometricLondon` also uses connected graphs, counts tree subgraphs directly,
and spells out the equality condition with the finite projective polarity.
-/

namespace LondonC4Audit

open LondonC4 SimpleGraph

universe u

private def lockedLondon : Prop :=
  ∀ q : ℕ, IsPrimePow q →
    let n := q ^ 2 + q + 1
    let target := n ^ ((n - 3) / 2)
    (∀ G : SimpleGraph (Fin n), (cycleGraph 4).Free G → G.spanningTreeFinset.card ≤ target) ∧
    (∃ G : SimpleGraph (Fin n), (cycleGraph 4).Free G ∧ G.spanningTreeFinset.card = target) ∧
    (∀ G : SimpleGraph (Fin n), (cycleGraph 4).Free G →
      (G.spanningTreeFinset.card = target ↔ IsOrthogonalPolarityGraph q G))

private def lockedEdgeBridge : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (q : ℕ), 2 ≤ q → Fintype.card V = q ^ 2 + q + 1 → ErdosC4.CodegreeOne G →
      G.edgeFinset.card ≤ q * (q + 1) ^ 2 / 2 →
      let n := q ^ 2 + q + 1
      let target := n ^ ((n - 3) / 2)
      G.spanningTreeFinset.card ≤ target ∧
        (G.spanningTreeFinset.card = target ↔ IsOrthogonalPolarityGraph q G)

example : LondonConjecture = lockedLondon := rfl

#check (london_c4_free_spanning_tree : lockedLondon)
#check (spanningTree_bound_of_edge_bound : lockedEdgeBridge)
#check (orthogonalPolarityGraph_iff_finiteProjectivePolarity :
  ∀ {V : Type u} [Fintype V] [DecidableEq V] (q : ℕ) (G : SimpleGraph V),
    2 ≤ q → Fintype.card V = q ^ 2 + q + 1 →
    (IsOrthogonalPolarityGraph q G ↔ Nonempty (FiniteOrthogonalProjectivePolarity q G)))
#check (spanningTreeFinset_card_eq_natCard :
  ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
    G.spanningTreeFinset.card = Nat.card {T : SimpleGraph V // T ≤ G ∧ T.IsTree})

private def geometricLondon : Prop :=
  ∀ q : ℕ, IsPrimePow q →
    let n := q ^ 2 + q + 1
    let target := n ^ ((n - 3) / 2)
    let trees := fun G : SimpleGraph (Fin n) => Nat.card {T : SimpleGraph (Fin n) // T ≤ G ∧ T.IsTree}
    (∀ G : SimpleGraph (Fin n), G.Connected → (cycleGraph 4).Free G → trees G ≤ target) ∧
    (∃ G : SimpleGraph (Fin n), G.Connected ∧ (cycleGraph 4).Free G ∧ trees G = target) ∧
    (∀ G : SimpleGraph (Fin n), G.Connected → (cycleGraph 4).Free G →
      (trees G = target ↔ Nonempty (FiniteOrthogonalProjectivePolarity q G)))

private theorem geometricLondon_verified : geometricLondon := by
  intro q hq
  dsimp only
  obtain ⟨hbound, ⟨G, hfree, hcount⟩, heq⟩ := london_c4_free_spanning_tree q hq
  have hconn : G.Connected := by
    apply (spanningTreeFinset_card_pos_iff G).mp
    rw [hcount]
    unfold spanningTarget ErdosC4.planeOrder
    positivity
  refine ⟨?_, ⟨G, hconn, hfree, ?_⟩, ?_⟩
  · intro H _ hH
    rw [← spanningTreeFinset_card_eq_natCard H]
    exact hbound H hH
  · exact (spanningTreeFinset_card_eq_natCard G).symm.trans hcount
  · intro H _ hH
    rw [← spanningTreeFinset_card_eq_natCard H]
    exact (heq H hH).trans
      (orthogonalPolarityGraph_iff_finiteProjectivePolarity q H hq.two_le (Fintype.card_fin _))

#print axioms LondonConjecture
#print axioms london_c4_free_spanning_tree
#print axioms spanningTree_bound_of_edge_bound
#print axioms orthogonalPolarityGraph_iff_finiteProjectivePolarity
#print axioms spanningTreeFinset_card_eq_natCard
#print axioms geometricLondon_verified

open Lean Elab Command in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for decl in [``LondonConjecture, ``london_c4_free_spanning_tree, ``spanningTree_bound_of_edge_bound,
      ``orthogonalPolarityGraph_iff_finiteProjectivePolarity, ``spanningTreeFinset_card_eq_natCard,
      ``geometricLondon_verified] do
    for axiomName in ← collectAxioms decl do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom {axiomName} in {decl}"

private theorem attainable (q : ℕ) (hq : IsPrimePow q) :
    ∃ G : SimpleGraph (Fin (ErdosC4.planeOrder q)),
      (cycleGraph 4).Free G ∧ G.spanningTreeFinset.card = spanningTarget q :=
  (london_c4_free_spanning_tree q hq).2.1

example : ∃ G : SimpleGraph (Fin 57), (cycleGraph 4).Free G ∧ G.spanningTreeFinset.card = 57 ^ 27 :=
  attainable 7 (by decide : Nat.Prime 7).isPrimePow

example : ∃ G : SimpleGraph (Fin 91), (cycleGraph 4).Free G ∧ G.spanningTreeFinset.card = 91 ^ 44 :=
  attainable 9 ((isPrimePow_nat_iff 9).mpr ⟨3, 2, by decide, by decide, by decide⟩)

example : ∃ G : SimpleGraph (Fin 133), (cycleGraph 4).Free G ∧ G.spanningTreeFinset.card = 133 ^ 65 :=
  attainable 11 (by decide : Nat.Prime 11).isPrimePow

example : ∃ G : SimpleGraph (Fin 183), (cycleGraph 4).Free G ∧ G.spanningTreeFinset.card = 183 ^ 90 :=
  attainable 13 (by decide : Nat.Prime 13).isPrimePow

end LondonC4Audit
