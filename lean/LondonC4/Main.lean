import ErdosC4.Main
import LondonC4.LogSum
import LondonC4.PolarityBridge
import LondonC4.PolarityGeometry
import LondonC4.PolarityTreeCount
import LondonC4.SpectralSums

/-! Theorem 2.1 of the revised paper is proved here, then combined with the
verified Erdős edge bound to prove the exact London conjecture. -/

open Finset

namespace LondonC4

private theorem planeOrder_ge_three (q : ℕ) (hq : 2 ≤ q) :
    3 ≤ ErdosC4.planeOrder q := by
  unfold ErdosC4.planeOrder
  omega

private theorem spanningTarget_pos (q : ℕ) : 0 < spanningTarget q := by
  unfold spanningTarget ErdosC4.planeOrder
  positivity

private theorem planeOrder_odd (q : ℕ) : Odd (ErdosC4.planeOrder q) := by
  obtain ⟨w, hw⟩ := Nat.even_mul_succ_self q
  use w
  unfold ErdosC4.planeOrder
  nlinarith only [hw]

private theorem log_target_product {V : Type*} [Fintype V] [DecidableEq V]
    (q : ℕ) (hq : 2 ≤ q) (horder : Fintype.card V = ErdosC4.planeOrder q) (root : V) :
    Real.log ((Fintype.card V : ℝ) * (spanningTarget q : ℝ)) =
      ((Finset.univ.erase root).card : ℝ) * (Real.log (logOrder q)/2) := by
  let n := ErdosC4.planeOrder q
  have hnr : (n:ℝ) = logOrder q := by simp [n,ErdosC4.planeOrder,logOrder]
  have hprod : (Fintype.card V : ℝ) * (spanningTarget q : ℝ) =
      logOrder q ^ ((n-3)/2+1) := by
    rw [horder, pow_succ]
    unfold spanningTarget
    change (n:ℝ) * (↑(n ^ ((n-3)/2)):ℝ) = logOrder q ^ ((n-3)/2)*logOrder q
    rw [Nat.cast_pow, hnr, mul_comm]
  have hcount : (Finset.univ.erase root).card = n-1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ root), Finset.card_univ, horder]
  have hcounts : n-1 = 2*((n-3)/2+1) := by
    obtain ⟨m, hm⟩ := planeOrder_odd q
    have hlarge : 3 ≤ n := planeOrder_ge_three q hq
    change n = 2*m+1 at hm
    omega
  rw [hprod, Real.log_pow, hcount, hcounts]
  push_cast
  ring

/-- Xu–Dong–Xu Corollary 1.5, with a genuine graph spanning tree count.
The edge upper bound is an explicit hypothesis at this stage. -/
theorem spanningTree_bound_of_edge_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (hq : 2 ≤ q)
    (horder : Fintype.card V = ErdosC4.planeOrder q) (hcodeg : ErdosC4.CodegreeOne G)
    (hedges : G.edgeFinset.card ≤ ErdosC4.edgeTarget q) :
    G.spanningTreeFinset.card ≤ spanningTarget q ∧
      (G.spanningTreeFinset.card = spanningTarget q ↔ IsOrthogonalPolarityGraph q G) := by
  have htpos := spanningTarget_pos q
  have hreverse (h : IsOrthogonalPolarityGraph q G) :
      G.spanningTreeFinset.card = spanningTarget q := by
    obtain ⟨hsq,htrace,hconn⟩ := shiftedEquality_of_isOrthogonalPolarityGraph G q h
    let sp := spectralData G q hconn
    exact sp.spanningTreeFinset_card_eq_spanningTarget hq horder htrace
      ((sp.shifted_sq_iff_eigenvalues_sq horder).mp hsq)
  by_cases hconn : G.Connected
  · let sp := spectralData G q hconn
    let s := Finset.univ.erase sp.root
    let r : V → ℤ := fun v => (q:ℤ)+1-(G.degree v:ℤ)
    have hr (v : V) : 1-(q:ℤ)^2 ≤ r v := by
      have hv := G.degree_lt_card_verts v
      rw [horder] at hv
      unfold ErdosC4.planeOrder at hv
      have hv' : (G.degree v:ℤ) < (q:ℤ)^2+q+1 := by exact_mod_cast hv
      dsimp [r]
      omega
    have hc (v : V) : (r v:ℝ) = deficit G q v := by simp [r,deficit]
    have hm : ∀ i ∈ s, sp.eigenvalues i < (q:ℝ)+1 :=
      fun i hi => sp.other_lt i (Finset.mem_erase.mp hi).1
    have hs1 := sp.sum_nonprincipal_eq_shortfall horder
    have hs2 := sp.sum_nonprincipal_sq_sub_eq horder
    have hs3 := sp.sum_nonprincipal_cube_sub_ge horder hcodeg
    have hj := sp.sum_logBarrier_le_sum_logGap hq
    have hbound := log_sum_with_equality q hq s sp.eigenvalues r (twiceEdgeShortfall G q)
      hm hr hs1 (by simpa only [hc] using hs2) (by simpa only [hc] using hs3)
      (by simpa only [hc] using hj)
    dsimp only at hbound
    obtain ⟨hle, heq⟩ := hbound
    have hlog :
        ∑ i ∈ s, Real.log ((q:ℝ)+1-sp.eigenvalues i) =
          Real.log ((Fintype.card V:ℝ)*(G.spanningTreeFinset.card:ℝ)) := by
      rw [← sp.spectral_tree_product]
      exact (Real.log_prod (fun i hi => (sub_pos.mpr (hm i hi)).ne')).symm
    have hbase := log_target_product q hq horder sp.root
    have hsf : 0 ≤ twiceEdgeShortfall G q := by
      unfold ErdosC4.edgeTarget at hedges
      have hNat : 2*G.edgeFinset.card ≤ q*(q+1)^2 := by omega
      unfold twiceEdgeShortfall
      exact sub_nonneg.mpr (by exact_mod_cast hNat)
    have ha := logCoeffA_pos q hq
    have hmul := mul_nonneg ha.le hsf
    have hlogs :
        Real.log ((Fintype.card V:ℝ)*(G.spanningTreeFinset.card:ℝ)) ≤
          Real.log ((Fintype.card V:ℝ)*(spanningTarget q:ℝ)) := by
      rw [←hlog,hbase]
      exact hle.trans (sub_le_self _ hmul)
    have hnc : 0 < (Fintype.card V:ℝ) := by
      exact_mod_cast ((by decide : 0 < 3).trans_le (horder ▸ planeOrder_ge_three q hq))
    have hgpos : 0 < G.spanningTreeFinset.card :=
      (SimpleGraph.spanningTreeFinset_card_pos_iff G).mpr hconn
    have hreal :
        (Fintype.card V:ℝ)*(G.spanningTreeFinset.card:ℝ) ≤
          (Fintype.card V:ℝ)*(spanningTarget q:ℝ) :=
      (Real.log_le_log_iff (mul_pos hnc (by exact_mod_cast hgpos))
        (mul_pos hnc (by exact_mod_cast htpos))).mp hlogs
    have hcount_le : G.spanningTreeFinset.card ≤ spanningTarget q := by
      exact_mod_cast (le_of_mul_le_mul_left hreal hnc)
    refine ⟨hcount_le, ⟨?_, hreverse⟩⟩
    intro hcount_eq
    have hactual : ∑ i ∈ s, Real.log ((q:ℝ)+1-sp.eigenvalues i) =
        (s.card:ℝ)*(Real.log (logOrder q)/2) := by
      rw [hlog,hcount_eq]
      exact hbase
    have hsf0 : twiceEdgeShortfall G q = 0 := by
      rw [hactual] at hle
      by_contra hh
      linarith only [hle, mul_pos ha (lt_of_le_of_ne hsf (Ne.symm hh))]
    obtain ⟨hbin, heigensq⟩ := heq (by rw [hsf0, mul_zero, sub_zero]; exact hactual)
    have hsq := (sp.shifted_sq_iff_eigenvalues_sq horder).mpr
      (fun i hi => heigensq i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩))
    exact isOrthogonalPolarityGraph_of_shiftedEquality G q horder hsq hbin hsf0
  · have hz : G.spanningTreeFinset.card = 0 := by
      have hn : ¬ 0 < G.spanningTreeFinset.card := fun hp =>
        hconn ((SimpleGraph.spanningTreeFinset_card_pos_iff G).mp hp)
      omega
    exact ⟨by omega, ⟨fun h => by omega, hreverse⟩⟩

/-- The full original conjecture, including all equality graphs. -/
theorem london_c4_free_spanning_tree : LondonConjecture := by
  classical
  intro q hq
  have hq2 : 2 ≤ q := by
    have h0 := hq.ne_zero
    have h1 := hq.ne_one
    omega
  have hb (G : SimpleGraph (Fin (ErdosC4.planeOrder q)))
      (hfree : (SimpleGraph.cycleGraph 4).Free G) :
      G.spanningTreeFinset.card ≤ spanningTarget q ∧
        (G.spanningTreeFinset.card = spanningTarget q ↔ IsOrthogonalPolarityGraph q G) := by
    have hcodeg : ErdosC4.CodegreeOne G := (ErdosC4.codegreeOne_iff_free_cycleGraph_four G).mpr hfree
    have he := ErdosC4.card_edges_le_of_codegreeOne G q hq2 (Fintype.card_fin _) hcodeg
    exact spanningTree_bound_of_edge_bound G q hq2 (Fintype.card_fin _) hcodeg he
  obtain ⟨G, hG, hPolarity, _⟩ := exists_orthogonalPolarityGraph_on_fin_of_primePow q hq
  exact ⟨fun H hH => (hb H hH).1, ⟨G, hG, (hb G hG).2.mpr hPolarity⟩, fun H hH => (hb H hH).2⟩

end LondonC4
