import LondonC4.Moments
import LondonC4.PolarityDefs
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.LinearAlgebra.Matrix.Integer

/-!
# The spectral equality certificate

The shifted Laplacian encodes an orthogonal polarity when its square and
degree deficits satisfy the equality conditions. Conversely the loop-deleted
graph determines the diagonal of its polarity matrix from the degrees.
-/

namespace LondonC4

open Finset
open scoped BigOperators Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

section Shifted

variable (G : SimpleGraph V) [DecidableRel G.Adj]

private def integralShift (q : ℕ) : Matrix V V ℤ :=
  G.adjMatrix ℤ + Matrix.diagonal (fun v => (q : ℤ) + 1 - (G.degree v : ℤ))

private theorem integralShift_real (q : ℕ) :
    (integralShift G q).map (fun x : ℤ => (x : ℝ)) = shiftedLaplacian G q := by
  rw [shiftedLaplacian_eq_adj_add_diag]
  ext i j
  by_cases hij : i = j
  · subst j
    simp [integralShift, deficit, SimpleGraph.adjMatrix_apply]
  · simp [integralShift, SimpleGraph.adjMatrix_apply, hij]

private theorem integralShift_row_sum (q : ℕ) (i : V) :
    ∑ j, integralShift G q i j = (q : ℤ) + 1 := by
  have hcast (j : V) : (integralShift G q i j : ℝ) = shiftedLaplacian G q i j :=
    congrFun₂ (integralShift_real G q) i j
  have hs := congrFun (shiftedLaplacian_mulVec_one G q) i
  have hrow : ∑ j, (integralShift G q i j : ℝ) = (q : ℝ) + 1 := by
    simp_rw [hcast]
    simpa [Matrix.mulVec, dotProduct] using hs
  exact_mod_cast hrow

omit [DecidableEq V] in
private theorem trace_cast (M : Matrix V V ℤ) :
    (M.trace : ℝ) = (M.map (fun x : ℤ => (x : ℝ))).trace := by
  simp [Matrix.trace, Matrix.diag_apply]

omit [Fintype V] in
private theorem square_target_cast (q : ℕ) :
    (((q : ℤ) • (1 : Matrix V V ℤ) + Matrix.of (fun _ _ => (1 : ℤ))).map
      (fun x : ℤ => (x : ℝ))) =
    (q : ℝ) • (1 : Matrix V V ℝ) + Matrix.of (fun _ _ => (1 : ℝ)) := by
  ext i j
  rw [Matrix.map_apply, Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply]
  by_cases hij : i = j
  · subst j
    simp
  · simp [Matrix.one_apply_ne hij]

/-- The exact integer incidence matrix obtained from spectral equality and
binary degree deficits. The vanishing edge shortfall gives its trace. -/
noncomputable def orthogonalIncidenceOfShiftedEquality (q : ℕ)
    (hcard : Fintype.card V = q ^ 2 + q + 1)
    (hSq : shiftedLaplacian G q ^ 2 =
      (q : ℝ) • (1 : Matrix V V ℝ) + Matrix.of (fun _ _ => (1 : ℝ)))
    (hBinary : ∀ v, (q : ℤ) + 1 - (G.degree v : ℤ) = 0 ∨
      (q : ℤ) + 1 - (G.degree v : ℤ) = 1)
    (hShort : twiceEdgeShortfall G q = 0) : OrthogonalIncidence q G := by
  classical
  let M := integralShift G q
  have hmap : M.map (fun x : ℤ => (x : ℝ)) = shiftedLaplacian G q := integralShift_real G q
  have hMSq : M * M = (q : ℤ) • 1 + Matrix.of (fun _ _ => (1 : ℤ)) := by
    have hCast :
        (M * M).map (fun x : ℤ => (x : ℝ)) =
        (((q : ℤ) • (1 : Matrix V V ℤ) + Matrix.of (fun _ _ => (1 : ℤ))).map
          (fun x : ℤ => (x : ℝ))) := by
      rw [Matrix.map_mul_intCast, hmap, square_target_cast, ← pow_two, hSq]
    ext i j
    have hi := congrFun₂ hCast i j
    simp only [Matrix.map_apply] at hi
    exact_mod_cast hi
  have hMTrace : M.trace = (q : ℤ) + 1 := by
    have hReal : (M.trace : ℝ) = (q : ℝ) + 1 := by
      rw [trace_cast, hmap, trace_shifted_eq_sum_deficit,
        sum_deficit_eq_principal_add_shortfall G q hcard, hShort, add_zero]
    exact_mod_cast hReal
  refine ⟨M, ?_, ?_, integralShift_row_sum G q, hMSq, hMTrace, ?_⟩
  · exact (G.isSymm_adjMatrix (α := ℤ)).add (Matrix.isSymm_diagonal _)
  · intro i j
    by_cases hij : i = j
    · subst j
      simpa [M, integralShift, SimpleGraph.adjMatrix_apply] using hBinary i
    · by_cases ha : G.Adj i j <;>
        simp [M, integralShift, SimpleGraph.adjMatrix_apply, hij, ha]
  · intro i j hij
    simp [M, integralShift, SimpleGraph.adjMatrix_apply, hij]

/-- The graph at spectral equality is an orthogonal polarity graph. -/
theorem isOrthogonalPolarityGraph_of_shiftedEquality (q : ℕ)
    (hcard : Fintype.card V = q ^ 2 + q + 1)
    (hSq : shiftedLaplacian G q ^ 2 =
      (q : ℝ) • (1 : Matrix V V ℝ) + Matrix.of (fun _ _ => (1 : ℝ)))
    (hBinary : ∀ v, (q : ℤ) + 1 - (G.degree v : ℤ) = 0 ∨
      (q : ℤ) + 1 - (G.degree v : ℤ) = 1)
    (hShort : twiceEdgeShortfall G q = 0) : IsOrthogonalPolarityGraph q G :=
  ⟨orthogonalIncidenceOfShiftedEquality G q hcard hSq hBinary hShort⟩

end Shifted

namespace OrthogonalIncidence

variable {G : SimpleGraph V} {q : ℕ}

/-- Off the diagonal, the incidence entry vanishes precisely at a nonedge. -/
private theorem offdiag_eq_zero (P : OrthogonalIncidence q G) {i j : V}
    (hij : i ≠ j) (h : ¬G.Adj i j) : P.matrix i j = 0 :=
  (P.binary i j).resolve_right (fun he => h ((P.adj_iff hij).mpr he))

/-- Distinct nonadjacent points are joined by a two-edge walk through their
common incidence point. Thus deleting the absolute loops leaves a connected
graph. -/
theorem connected (P : OrthogonalIncidence q G) : G.Connected := by
  classical
  have hn : Nonempty V := by
    rcases isEmpty_or_nonempty V with h | h
    · let _ : IsEmpty V := h
      have ht := P.trace_eq
      simp [Matrix.trace] at ht
      omega
    · exact h
  rw [SimpleGraph.connected_iff]
  refine ⟨?_, hn⟩
  intro i j
  by_cases hij : i = j
  · subst j
    exact .rfl
  by_cases hAdj : G.Adj i j
  · exact hAdj.reachable
  have hZero := offdiag_eq_zero P hij hAdj
  have hsum : (∑ k, P.matrix i k * P.matrix k j) = 1 := by
    calc
      _ = (P.matrix * P.matrix) i j := (Matrix.mul_apply ..).symm
      _ = 1 := by
        rw [P.square, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hij]
        simp
  have hex : ∃ k, P.matrix i k * P.matrix k j ≠ 0 := by
    by_contra! h
    simp [h] at hsum
  obtain ⟨k, hk⟩ := hex
  have hik : i ≠ k := by
    intro h
    subst k
    simp [hZero] at hk
  have hkj : k ≠ j := by
    intro h
    subst k
    simp [hZero] at hk
  have hOne₁ : P.matrix i k = 1 := (P.binary i k).resolve_left fun h => hk (by simp [h])
  have hOne₂ : P.matrix k j = 1 := (P.binary k j).resolve_left fun h => hk (by simp [h])
  exact ((P.adj_iff hik).mpr hOne₁).reachable.trans ((P.adj_iff hkj).mpr hOne₂).reachable

section Shifted

variable [DecidableRel G.Adj]

private theorem offdiag_eq_adj (P : OrthogonalIncidence q G) {i j : V} (hij : i ≠ j) :
    P.matrix i j = G.adjMatrix ℤ i j := by
  by_cases ha : G.Adj i j
  · simp [SimpleGraph.adjMatrix_apply, ha, (P.adj_iff hij).mp ha]
  · simp [SimpleGraph.adjMatrix_apply, ha, offdiag_eq_zero P hij ha]

private theorem matrix_eq_integralShift (P : OrthogonalIncidence q G) :
    P.matrix = integralShift G q := by
  ext i j
  have hoff (j : V) (hj : j ≠ i) : P.matrix i j = integralShift G q i j := by
    rw [offdiag_eq_adj P hj.symm]
    simp [integralShift, hj.symm]
  by_cases hij : i = j
  · subst j
    have hsum : ∑ j ∈ (univ : Finset V).erase i, P.matrix i j =
        ∑ j ∈ (univ : Finset V).erase i, integralShift G q i j := by
      exact Finset.sum_congr rfl fun j hj => hoff j (Finset.mem_erase.mp hj).1
    have hm := Finset.sum_erase_add (s := (univ : Finset V))
      (f := fun j => P.matrix i j) (Finset.mem_univ i)
    have hn := Finset.sum_erase_add (s := (univ : Finset V))
      (f := fun j => integralShift G q i j) (Finset.mem_univ i)
    rw [P.row_sum i, hsum] at hm
    rw [integralShift_row_sum G q i] at hn
    omega
  · exact hoff j (Ne.symm hij)

/-- Casting the incidence certificate recovers the real shifted Laplacian. -/
theorem matrix_real_eq_shiftedLaplacian (P : OrthogonalIncidence q G) :
    P.matrix.map (fun x : ℤ => (x : ℝ)) = shiftedLaplacian G q :=
  (congrArg (fun X : Matrix V V ℤ => X.map (fun x : ℤ => (x : ℝ)))
      (matrix_eq_integralShift P)).trans (integralShift_real G q)

/-- The square of an orthogonal polarity's shifted Laplacian. -/
theorem shiftedLaplacian_sq (P : OrthogonalIncidence q G) :
    shiftedLaplacian G q ^ 2 = (q : ℝ) • (1 : Matrix V V ℝ) +
      Matrix.of (fun _ _ => (1 : ℝ)) := by
  rw [← matrix_real_eq_shiftedLaplacian P, pow_two, ← Matrix.map_mul_intCast,
    P.square, square_target_cast]

/-- The trace is the absolute-point count. -/
theorem trace_shiftedLaplacian (P : OrthogonalIncidence q G) :
    (shiftedLaplacian G q).trace = (q : ℝ) + 1 := by
  rw [← matrix_real_eq_shiftedLaplacian P, ← trace_cast, P.trace_eq]
  simp

end Shifted

end OrthogonalIncidence

/-- An orthogonal polarity graph is connected and satisfies the two spectral
equalities used to compute its spanning tree count. -/
theorem shiftedEquality_of_isOrthogonalPolarityGraph
    (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) (h : IsOrthogonalPolarityGraph q G) :
    shiftedLaplacian G q ^ 2 = (q : ℝ) • (1 : Matrix V V ℝ) +
      Matrix.of (fun _ _ => (1 : ℝ)) ∧
    (shiftedLaplacian G q).trace = (q : ℝ) + 1 ∧ G.Connected := by
  obtain ⟨P⟩ := h
  exact ⟨P.shiftedLaplacian_sq, P.trace_shiftedLaplacian, P.connected⟩

end LondonC4
