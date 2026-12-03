import LondonC4.Contract
import LondonC4.Spectral
import Mathlib.Analysis.Real.Sqrt

/-!
# The spanning-tree count at the polarity spectrum

The nonprincipal eigenvalues are ±√q. Their sum is zero when the trace
is q + 1, so the two signs have the same multiplicity.
-/

namespace LondonC4

open Finset Matrix
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ}

/-- A polarity spectrum of order `q` yields the exact spanning-tree count. -/
theorem SpectralData.spanningTreeFinset_card_eq_plane_order_power (sp : SpectralData G q)
    (hq : 2 ≤ q) (horder : Fintype.card V = ErdosC4.planeOrder q)
    (htrace : (shiftedLaplacian G q).trace = (q : ℝ) + 1)
    (hsq : ∀ i, i ≠ sp.root → (sp.eigenvalues i) ^ 2 = (q : ℝ)) :
    G.spanningTreeFinset.card =
      ErdosC4.planeOrder q ^ ((ErdosC4.planeOrder q - 3) / 2) := by
  classical
  let n := ErdosC4.planeOrder q
  let k : ℝ := (q : ℝ) + 1
  let r : ℝ := Real.sqrt (q : ℝ)
  let D := (Finset.univ : Finset V).erase sp.root
  let isPos (i : V) : Prop := sp.eigenvalues i = r
  let P := D.filter isPos
  let N := D.filter fun i => ¬ isPos i
  change Fintype.card V = n at horder
  have hnlarge : 3 ≤ n := by
    dsimp only [n, ErdosC4.planeOrder]
    omega
  have hr2 : r ^ 2 = (q : ℝ) := Real.sq_sqrt (Nat.cast_nonneg q)
  have hrne : r ≠ 0 := by
    intro hz
    have hqpos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    rw [hz, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hr2
    exact (ne_of_gt hqpos) hr2.symm
  have hpos {i : V} (hi : i ∈ P) : sp.eigenvalues i = r := (mem_filter.mp hi).2
  have hneg {i : V} (hi : i ∈ N) : sp.eigenvalues i = -r := by
    obtain ⟨hi, hnot⟩ := mem_filter.mp hi
    have heq := (hsq i (mem_erase.mp hi).1).trans hr2.symm
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp heq).resolve_left hnot
  have hsumAll : (∑ i, sp.eigenvalues i) = k := by
    simpa [k, htrace] using (sp.trace_pow_eq_sum 1).symm
  have hsumD : (∑ i ∈ D, sp.eigenvalues i) = 0 := by
    have he := sum_erase_add Finset.univ sp.eigenvalues (mem_univ sp.root)
    change (∑ i ∈ D, sp.eigenvalues i) + sp.eigenvalues sp.root = _ at he
    rw [sp.principal_value, hsumAll] at he
    dsimp only [k] at he
    linarith only [he]
  have hsumPos : (∑ i ∈ P, sp.eigenvalues i) = (P.card : ℝ) * r := by
    calc
      _ = ∑ _ ∈ P, r := sum_congr rfl fun _ hi => hpos hi
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  have hsumNeg : (∑ i ∈ N, sp.eigenvalues i) = (N.card : ℝ) * (-r) := by
    calc
      _ = ∑ _ ∈ N, -r := sum_congr rfl fun _ hi => hneg hi
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  have hsame : P.card = N.card := by
    have he := sum_filter_add_sum_filter_not D isPos sp.eigenvalues
    change (∑ i ∈ P, sp.eigenvalues i) + (∑ i ∈ N, sp.eigenvalues i) = _ at he
    rw [hsumPos, hsumNeg, hsumD] at he
    have hz : ((P.card : ℝ) - (N.card : ℝ)) * r = 0 := by nlinarith only [he]
    exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hrne)
  have hcardD : D.card + 1 = n := by
    rw [← horder]
    exact card_erase_add_one (mem_univ sp.root)
  have hcardParts : P.card + N.card = D.card := card_filter_add_card_filter_not _
  have hpow : P.card = (n - 3) / 2 + 1 := by omega
  have hprodPos : (∏ i ∈ P, (k - sp.eigenvalues i)) = (k - r) ^ P.card := by
    exact prod_eq_pow_card (fun _ hi => by rw [hpos hi])
  have hprodNeg : (∏ i ∈ N, (k - sp.eigenvalues i)) = (k + r) ^ N.card := by
    exact prod_eq_pow_card (fun _ hi => by rw [hneg hi, sub_neg_eq_add])
  have hpair : (k - r) * (k + r) = (n : ℝ) := by
    have hn : (n : ℝ) = (q : ℝ) ^ 2 + q + 1 := by simp [n, ErdosC4.planeOrder]
    rw [hn]
    dsimp only [k]
    nlinarith only [hr2]
  have hprod : (n : ℝ) * G.spanningTreeFinset.card = (n : ℝ) ^ P.card := by
    have hk := sp.spectral_tree_product
    change (∏ i ∈ D, (k - sp.eigenvalues i)) = _ at hk
    rw [horder] at hk
    have he := prod_filter_mul_prod_filter_not D isPos (fun i => k - sp.eigenvalues i)
    change (∏ i ∈ P, (k - sp.eigenvalues i)) * (∏ i ∈ N, (k - sp.eigenvalues i)) = _ at he
    calc
      _ = ∏ i ∈ D, (k - sp.eigenvalues i) := hk.symm
      _ = (∏ i ∈ P, (k - sp.eigenvalues i)) * (∏ i ∈ N, (k - sp.eigenvalues i)) := he.symm
      _ = _ := by rw [hprodPos, hprodNeg, ← hsame, ← mul_pow, hpair]
  have hnne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hrCount : (G.spanningTreeFinset.card : ℝ) = (n : ℝ) ^ ((n - 3) / 2) := by
    apply mul_left_cancel₀ hnne
    rw [hprod, hpow, pow_succ']
  exact_mod_cast hrCount

/-- The polarity spectrum attains the locked London target. -/
theorem SpectralData.spanningTreeFinset_card_eq_spanningTarget (sp : SpectralData G q)
    (hq : 2 ≤ q) (horder : Fintype.card V = ErdosC4.planeOrder q)
    (htrace : (shiftedLaplacian G q).trace = (q : ℝ) + 1)
    (hsq : ∀ i, i ≠ sp.root → (sp.eigenvalues i) ^ 2 = (q : ℝ)) :
    G.spanningTreeFinset.card = spanningTarget q :=
  sp.spanningTreeFinset_card_eq_plane_order_power hq horder htrace hsq

end LondonC4

#print axioms LondonC4.SpectralData.spanningTreeFinset_card_eq_spanningTarget
