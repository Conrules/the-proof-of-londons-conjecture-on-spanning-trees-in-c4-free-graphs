import LondonC4.MatrixTree.Kirchhoff

/-!
# Spanning-tree counts

The count is defined on the graph alone. The cofactor formula uses the same
count, with the cardinality constraint on the selected edges supplied by
the tree property.
-/

namespace SimpleGraph

open Finset

variable {V : Type*} [Fintype V]

open scoped Classical in
/-- All edge sets of spanning trees of `G`. The graph `fromEdgeSet S` has vertex type `V`. -/
noncomputable def spanningTreeFinset (G : SimpleGraph V) : Finset (Finset (Sym2 V)) :=
  univ.filter fun S => (↑S : Set (Sym2 V)) ⊆ G.edgeSet ∧ (fromEdgeSet (↑S : Set (Sym2 V))).IsTree

@[simp] theorem mem_spanningTreeFinset {G : SimpleGraph V} {S : Finset (Sym2 V)} :
    S ∈ G.spanningTreeFinset ↔
      (↑S : Set (Sym2 V)) ⊆ G.edgeSet ∧ (fromEdgeSet (↑S : Set (Sym2 V))).IsTree := by
  classical
  simp [spanningTreeFinset]

omit [Fintype V] in
private theorem edgeSet_from_genuine_edges {G : SimpleGraph V} {S : Finset (Sym2 V)}
    (hS : (↑S : Set (Sym2 V)) ⊆ G.edgeSet) :
    (fromEdgeSet (↑S : Set (Sym2 V))).edgeSet = ↑S := by
  rw [edgeSet_fromEdgeSet]
  exact sdiff_eq_left.mpr
    (Set.disjoint_left.mpr fun _ heS heDiag => G.not_isDiag_of_mem_edgeSet (hS heS) heDiag)

/-- A selected edge set is equivalent to a spanning subgraph that is a tree. -/
noncomputable def spanningTreeFinsetEquiv (G : SimpleGraph V) :
    ↥(G.spanningTreeFinset) ≃ {T : SimpleGraph V // T ≤ G ∧ T.IsTree} := by
  classical
  refine {
    toFun := fun S =>
      ⟨fromEdgeSet (↑S.val : Set (Sym2 V)),
        G.fromEdgeSet_le.mpr (Set.sdiff_subset.trans (mem_spanningTreeFinset.mp S.property).1),
        (mem_spanningTreeFinset.mp S.property).2⟩
    invFun := fun T => ⟨T.val.edgeFinset, mem_spanningTreeFinset.mpr ?_⟩
    left_inv := ?_
    right_inv := ?_ }
  · rw [coe_edgeFinset, fromEdgeSet_edgeSet]
    exact ⟨edgeSet_mono T.property.1, T.property.2⟩
  · intro S
    apply Subtype.ext
    apply Finset.coe_injective
    simp only [coe_edgeFinset, edgeSet_from_genuine_edges (mem_spanningTreeFinset.mp S.property).1]
  · intro T
    apply Subtype.ext
    simp only [coe_edgeFinset, fromEdgeSet_edgeSet]

theorem spanningTreeFinset_card_eq_natCard (G : SimpleGraph V) :
    G.spanningTreeFinset.card = Nat.card {T : SimpleGraph V // T ≤ G ∧ T.IsTree} := by
  calc
    _ = Nat.card ↥(G.spanningTreeFinset) := (Nat.card_eq_finsetCard _).symm
    _ = _ := Nat.card_congr (spanningTreeFinsetEquiv G)

theorem spanningTreeFinset_card_pos_iff (G : SimpleGraph V) :
    0 < G.spanningTreeFinset.card ↔ G.Connected := by
  rw [Finset.card_pos]
  constructor
  · rintro ⟨S, hS⟩
    let T := spanningTreeFinsetEquiv G ⟨S, hS⟩
    exact T.property.2.connected.mono T.property.1
  · intro hG
    obtain ⟨T, hT, htree⟩ := hG.exists_isTree_le
    let S := (spanningTreeFinsetEquiv G).symm ⟨T, hT, htree⟩
    exact ⟨S.val, S.property⟩

/-- Kirchhoff's formula for the root-independent count of spanning trees. -/
theorem det_reducedLapMatrix_eq_spanningTreeFinset_card (R : Type*) [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v₀ : V) [CommRing R] [IsDomain R] :
    (G.reducedLapMatrix R v₀).det = (G.spanningTreeFinset.card : R) := by
  classical
  rw [det_reducedLapMatrix_eq_card_spanningTrees]
  apply congrArg (fun n : ℕ => (n : R))
  apply Finset.card_bij (fun S _ => S.val)
  · intro S hS
    exact mem_spanningTreeFinset.mpr (mem_filter.mp hS).2
  · intro S _ T _ h
    exact Subtype.ext h
  · intro S hS
    have h := mem_spanningTreeFinset.mp hS
    have hcard : Nat.card (fromEdgeSet (↑S : Set (Sym2 V))).edgeSet = S.card := by
      rw [edgeSet_from_genuine_edges h.1, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    have hsize : S.card = Fintype.card {v : V // v ≠ v₀} := by
      have htree := (isTree_iff_connected_and_card.mp h.2).2
      rw [hcard, Nat.card_eq_fintype_card] at htree
      have hroot := card_ne_root_add_one v₀
      omega
    exact ⟨⟨S, hsize⟩, mem_filter.mpr ⟨mem_univ _, h⟩, rfl⟩

end SimpleGraph

#print axioms SimpleGraph.spanningTreeFinset_card_eq_natCard
#print axioms SimpleGraph.spanningTreeFinset_card_pos_iff
#print axioms SimpleGraph.det_reducedLapMatrix_eq_spanningTreeFinset_card
