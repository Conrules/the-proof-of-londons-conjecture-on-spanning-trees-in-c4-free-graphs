import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.Data.Real.Star
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The adjacency and shifted-Laplacian moments

The ordered-pair count is equation (2.1) of Xu–Dong–Xu, arXiv:2609.34616v1, expressed as
the trace of the cube of the adjacency matrix. The shifted-Laplacian identities are the
trace versions of Lemma 2.3, before choosing an enumeration of eigenvalues.
-/

open Finset Matrix
open scoped BigOperators Matrix

namespace LondonC4

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The shift of the Laplacian whose eigenvalue on the constant vector is `q + 1`. -/
def shiftedLaplacian (q : ℕ) : Matrix V V ℝ :=
  ((q : ℝ) + 1) • (1 : Matrix V V ℝ) - G.lapMatrix ℝ

/-- Degree deficit, allowed to be negative. -/
def deficit (q : ℕ) (v : V) : ℝ := (q : ℝ) + 1 - G.degree v

/-- Twice the difference between the orthogonal polarity edge count and the graph edge count. -/
def twiceEdgeShortfall (q : ℕ) : ℝ := (q : ℝ) * ((q : ℝ) + 1) ^ 2 - 2 * G.edgeFinset.card

theorem shiftedLaplacian_eq_adj_add_diag (q : ℕ) :
    shiftedLaplacian G q = G.adjMatrix ℝ + Matrix.diagonal (deficit G q) := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp [shiftedLaplacian, deficit, SimpleGraph.lapMatrix, SimpleGraph.degMatrix]
  · simp [shiftedLaplacian, SimpleGraph.lapMatrix, SimpleGraph.degMatrix, hij]

theorem shiftedLaplacian_isHermitian (q : ℕ) : (shiftedLaplacian G q).IsHermitian := by
  rw [shiftedLaplacian_eq_adj_add_diag]
  exact (G.isHermitian_adjMatrix ℝ).add (Matrix.isHermitian_diagonal _)

theorem shiftedLaplacian_mulVec_one (q : ℕ) :
    shiftedLaplacian G q *ᵥ (fun _ => 1) = ((q : ℝ) + 1) • (fun _ => 1) := by
  rw [shiftedLaplacian, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    G.lapMatrix_mulVec_const_eq_zero, sub_zero]

omit [Fintype V] [DecidableEq V] in
private theorem adj_entry_symm (i j : V) : G.adjMatrix ℝ i j = G.adjMatrix ℝ j i := by
  simp only [SimpleGraph.adjMatrix_apply, show G.Adj i j ↔ G.Adj j i from G.adj_comm i j]

omit [DecidableEq V] in
private theorem adj_row_sum (i : V) : (∑ j, G.adjMatrix ℝ i j) = (G.degree i : ℝ) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter]
  simp [SimpleGraph.adjMatrix_apply]

private theorem adj_sq_entry (i j : V) :
    (G.adjMatrix ℝ * G.adjMatrix ℝ) i j =
      ((G.neighborFinset i ∩ G.neighborFinset j).card : ℝ) := by
  rw [Matrix.mul_apply]
  have hterm (x : V) : G.adjMatrix ℝ i x * G.adjMatrix ℝ x j =
      if G.Adj i x ∧ G.Adj j x then 1 else 0 := by
    rw [adj_entry_symm G x j]
    by_cases hix : G.Adj i x <;> by_cases hjx : G.Adj j x <;>
      simp [SimpleGraph.adjMatrix_apply, hix, hjx]
  simp_rw [hterm]
  rw [Finset.sum_boole]
  have heq : (Finset.univ.filter fun x => G.Adj i x ∧ G.Adj j x) =
      G.neighborFinset i ∩ G.neighborFinset j := by
    ext x
    simp
  rw [heq]

omit [DecidableEq V] in
private theorem adj_sq_sum_entries :
    (∑ i, ∑ j, (G.adjMatrix ℝ * G.adjMatrix ℝ) i j) = ∑ i, (G.degree i : ℝ) ^ 2 := by
  let A := G.adjMatrix ℝ
  change (∑ i, ∑ j, (A * A) i j) = _
  calc
    _ = ∑ i, ∑ j, A i j * (G.degree j : ℝ) := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [Matrix.mul_apply]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.mul_sum, adj_row_sum G]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.sum_mul]
      have hcol : (∑ i, A i j) = (G.degree j : ℝ) := by
        simp_rw [A, adj_entry_symm G _ j]
        exact adj_row_sum G j
      rw [hcol, pow_two]

/-- The trace form of equation (2.1), without a separate triangle-count definition. -/
theorem trace_adj_cube_ge_sum_degree_sq_sub
    (hcodeg : ∀ {x y z w : V}, x ≠ y → G.Adj x z → G.Adj y z →
      G.Adj x w → G.Adj y w → z = w) :
    (∑ v, (G.degree v : ℝ) ^ 2) - (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)
      ≤ Matrix.trace ((G.adjMatrix ℝ) ^ 3) := by
  let A := G.adjMatrix ℝ
  let S := A * A
  have hentry (i j : V) : S i j + A i j ≤
      1 + (if j = i then (G.degree i : ℝ) - 1 else 0) + S i j * A j i := by
    by_cases hij : i = j
    · subst j
      simp [A, S, G.adjMatrix_mul_self_apply_self]
    · have hne : j ≠ i := Ne.symm hij
      by_cases hadj : G.Adj i j
      · have hji : G.Adj j i := (G.adj_comm i j).mp hadj
        simp [A, SimpleGraph.adjMatrix_apply, hne, hadj, hji, add_comm]
      · have hji : ¬ G.Adj j i := fun hj => hadj ((G.adj_comm j i).mp hj)
        have hcard : (G.neighborFinset i ∩ G.neighborFinset j).card ≤ 1 := by
          rw [Finset.card_le_one]
          intro z hz w hw
          simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hz hw
          exact hcodeg hij hz.1 hz.2 hw.1 hw.2
        have hle : S i j ≤ 1 := by
          dsimp [S, A]
          rw [adj_sq_entry G]
          exact_mod_cast hcard
        simpa [A, SimpleGraph.adjMatrix_apply, hne, hadj, hji] using hle
  have hsum : (∑ i, ∑ j, (S i j + A i j)) ≤
      ∑ i, ∑ j, (1 + (if j = i then (G.degree i : ℝ) - 1 else 0) + S i j * A j i) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hentry i j
  have htrace : (∑ i, ∑ j, S i j * A j i) = Matrix.trace (A ^ 3) := by
    rw [pow_succ, pow_two, Matrix.trace]
    apply Finset.sum_congr rfl
    intro i _
    change (∑ j, S i j * A j i) = (S * A) i i
    rw [Matrix.mul_apply]
  have hsumDiag : (∑ i, ∑ j : V, (1 + if j = i then (G.degree i : ℝ) - 1 else 0)) =
      (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) + ∑ i, (G.degree i : ℝ) := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    ring
  have hleft : (∑ i, ∑ j, (S i j + A i j)) = (∑ i, ∑ j, S i j) + (∑ i, ∑ j, A i j) := by
    simp only [Finset.sum_add_distrib]
  have hright : (∑ i, ∑ j, (1 + (if j = i then (G.degree i : ℝ) - 1 else 0) +
      S i j * A j i)) = (∑ i, ∑ j : V, (1 + if j = i then (G.degree i : ℝ) - 1 else 0)) +
        (∑ i, ∑ j, S i j * A j i) := by
    simp only [Finset.sum_add_distrib]
  have hadjSum : (∑ i, ∑ j, A i j) = ∑ i, (G.degree i : ℝ) := by
    simp_rw [A, adj_row_sum G]
  have hsquare : (∑ i, ∑ j, S i j) = ∑ i, (G.degree i : ℝ) ^ 2 := adj_sq_sum_entries G
  rw [hleft, hright, hsquare, hadjSum, hsumDiag, htrace] at hsum
  linarith only [hsum]

private theorem trace_add_cube (A D : Matrix V V ℝ) :
    Matrix.trace ((A + D) ^ 3) = Matrix.trace (A ^ 3) +
      3 * Matrix.trace (A * A * D) + 3 * Matrix.trace (A * D * D) + Matrix.trace (D ^ 3) := by
  have hA₁ : Matrix.trace (A * D * A) = Matrix.trace (A * A * D) :=
    Matrix.trace_mul_cycle A D A
  have hA₂ : Matrix.trace (D * A * A) = Matrix.trace (A * A * D) :=
    (Matrix.trace_mul_cycle D A A).trans hA₁
  have hD₁ : Matrix.trace (D * A * D) = Matrix.trace (A * D * D) :=
    (Matrix.trace_mul_cycle A D D).symm
  have hD₂ : Matrix.trace (D * D * A) = Matrix.trace (A * D * D) :=
    Matrix.trace_mul_cycle D D A
  have hpow (M : Matrix V V ℝ) : M ^ 3 = M * M * M := by rw [pow_succ, pow_two]
  simp only [hpow, add_mul, mul_add, Matrix.trace_add, hA₁, hA₂, hD₁, hD₂]
  ring

theorem trace_shifted_eq_sum_deficit (q : ℕ) :
    Matrix.trace (shiftedLaplacian G q) = ∑ v, deficit G q v := by
  rw [shiftedLaplacian_eq_adj_add_diag, Matrix.trace_add, G.trace_adjMatrix ℝ, zero_add,
    Matrix.trace_diagonal]

private theorem trace_shifted_sq (q : ℕ) :
    Matrix.trace (shiftedLaplacian G q ^ 2) = ∑ v, ((G.degree v : ℝ) + deficit G q v ^ 2) := by
  let A := G.adjMatrix ℝ
  let D := Matrix.diagonal (deficit G q)
  rw [shiftedLaplacian_eq_adj_add_diag]
  change Matrix.trace ((A + D) ^ 2) = _
  have hA : Matrix.trace (A * A) = ∑ v, (G.degree v : ℝ) := by
    simp only [A, Matrix.trace, Matrix.diag_apply, G.adjMatrix_mul_self_apply_self]
  have hD : Matrix.trace (D * D) = ∑ v, deficit G q v ^ 2 := by
    simp [D, Matrix.diagonal_mul_diagonal, pow_two]
  have hcross : Matrix.trace (A * D) = 0 := by
    simp [A, D, Matrix.trace, Matrix.mul_diagonal]
  rw [pow_two, add_mul, mul_add, mul_add, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
    Matrix.trace_mul_comm D A, hA, hD, hcross]
  simp [Finset.sum_add_distrib]

private theorem trace_shifted_cube (q : ℕ) :
    Matrix.trace (shiftedLaplacian G q ^ 3) = Matrix.trace ((G.adjMatrix ℝ) ^ 3) +
      ∑ v, (3 * (G.degree v : ℝ) * deficit G q v + deficit G q v ^ 3) := by
  let A := G.adjMatrix ℝ
  let D := Matrix.diagonal (deficit G q)
  rw [shiftedLaplacian_eq_adj_add_diag]
  change Matrix.trace ((A + D) ^ 3) = _
  have hA : Matrix.trace (A * A * D) = ∑ v, (G.degree v : ℝ) * deficit G q v := by
    simp only [A, D, Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal,
      G.adjMatrix_mul_self_apply_self]
  have hD : Matrix.trace (D ^ 3) = ∑ v, deficit G q v ^ 3 := by
    rw [pow_succ, pow_two]
    simp [D, Matrix.diagonal_mul_diagonal, pow_succ]
  have hcross : Matrix.trace (A * D * D) = 0 := by
    simp [A, D, Matrix.trace, Matrix.mul_diagonal]
  rw [trace_add_cube, hA, hD, hcross, mul_zero, add_zero, Finset.mul_sum,
    Finset.sum_add_distrib]
  simp only [A, mul_assoc, add_assoc]

omit [DecidableEq V] in
theorem sum_deficit_eq_principal_add_shortfall (q : ℕ) (hcard : Fintype.card V = q ^ 2 + q + 1) :
    (∑ v, deficit G q v) = (q : ℝ) + 1 + twiceEdgeShortfall G q := by
  have hdegree : (∑ v, (G.degree v : ℝ)) = 2 * (G.edgeFinset.card : ℝ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  have hcardR : (Fintype.card V : ℝ) = (q : ℝ) ^ 2 + (q : ℝ) + 1 := by exact_mod_cast hcard
  simp only [deficit, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, hdegree, hcardR, twiceEdgeShortfall]
  ring

/-- First moment, omitting the eigenvalue on the constant vector. -/
theorem trace_shifted_sub_principal (q : ℕ) (hcard : Fintype.card V = q ^ 2 + q + 1) :
    Matrix.trace (shiftedLaplacian G q) - ((q : ℝ) + 1) = twiceEdgeShortfall G q := by
  rw [trace_shifted_eq_sum_deficit, sum_deficit_eq_principal_add_shortfall G q hcard]
  ring

/-- Second moment, also subtracting `q` for each nonprincipal eigenvalue. -/
theorem trace_shifted_sq_centered (q : ℕ) (hcard : Fintype.card V = q ^ 2 + q + 1) :
    Matrix.trace (shiftedLaplacian G q ^ 2) - ((q : ℝ) + 1) ^ 2 -
        (q : ℝ) * ((Fintype.card V : ℝ) - 1) =
      ∑ v, deficit G q v * (deficit G q v - 1) := by
  have hcardR : (Fintype.card V : ℝ) = (q : ℝ) ^ 2 + (q : ℝ) + 1 := by exact_mod_cast hcard
  have hterm (v : V) : (G.degree v : ℝ) + deficit G q v ^ 2 =
      ((q : ℝ) + 1) + deficit G q v * (deficit G q v - 1) := by
    unfold deficit
    ring
  rw [trace_shifted_sq]
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, hcardR]
  ring

/-- The exact cubic excess over the deficit expression is the slack in the pair count. -/
theorem trace_shifted_cube_centered_eq (q : ℕ) (hcard : Fintype.card V = q ^ 2 + q + 1) :
    Matrix.trace (shiftedLaplacian G q ^ 3) - ((q : ℝ) + 1) ^ 3 -
        (q : ℝ) * (Matrix.trace (shiftedLaplacian G q) - ((q : ℝ) + 1)) -
        (∑ v, deficit G q v * (deficit G q v - 1) ^ 2) =
      Matrix.trace ((G.adjMatrix ℝ) ^ 3) - (∑ v, (G.degree v : ℝ) ^ 2) +
        (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) := by
  have hcardR : (Fintype.card V : ℝ) = (q : ℝ) ^ 2 + (q : ℝ) + 1 := by exact_mod_cast hcard
  have hterm (v : V) : (3 * (G.degree v : ℝ) * deficit G q v + deficit G q v ^ 3) -
      (q : ℝ) * deficit G q v - deficit G q v * (deficit G q v - 1) ^ 2 =
      ((q : ℝ) + 1) ^ 2 - (G.degree v : ℝ) ^ 2 := by
    unfold deficit
    ring
  have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset V)) rfl (fun v _ => hterm v)
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at hsum
  rw [trace_shifted_cube, trace_shifted_eq_sum_deficit, hcardR]
  rw [hcardR] at hsum
  linarith only [hsum]

/-- Third moment with the principal eigenvalue and the linear contribution removed. -/
theorem trace_shifted_cube_centered_ge (q : ℕ) (hcard : Fintype.card V = q ^ 2 + q + 1)
    (hcodeg : ∀ {x y z w : V}, x ≠ y → G.Adj x z → G.Adj y z →
      G.Adj x w → G.Adj y w → z = w) :
    (∑ v, deficit G q v * (deficit G q v - 1) ^ 2) ≤
      Matrix.trace (shiftedLaplacian G q ^ 3) - ((q : ℝ) + 1) ^ 3 -
        (q : ℝ) * (Matrix.trace (shiftedLaplacian G q) - ((q : ℝ) + 1)) := by
  have hslack := trace_shifted_cube_centered_eq G q hcard
  have htriangle := trace_adj_cube_ge_sum_degree_sq_sub G hcodeg
  linarith only [hslack, htriangle]

end LondonC4
