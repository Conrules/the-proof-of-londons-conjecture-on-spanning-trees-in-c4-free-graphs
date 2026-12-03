import LondonC4.Spectral
import LondonC4.Hermite
import Mathlib.Analysis.Convex.Jensen

/-!
# Nonprincipal spectral sums

The trace formulas give the moments with the principal index erased.
Jensen's inequality transfers the diagonal deficit barrier to the spectrum
using the squares of the orthogonal eigenvector matrix as weights.
-/

namespace LondonC4

open Matrix Finset
open scoped BigOperators Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {q : ℕ}

private theorem trace_pow_erase_add_principal (sp : SpectralData G q) (k : ℕ) :
    ((shiftedLaplacian G q) ^ k).trace =
      (∑ i ∈ Finset.univ.erase sp.root, sp.eigenvalues i ^ k) + ((q : ℝ) + 1) ^ k := by
  rw [sp.trace_pow_eq_sum]
  simpa only [sp.principal_value] using
    (Finset.sum_erase_add Finset.univ (fun i => sp.eigenvalues i ^ k)
      (Finset.mem_univ sp.root)).symm

/-- The nonprincipal first moment is twice the edge shortfall. -/
theorem SpectralData.sum_nonprincipal_eq_shortfall (sp : SpectralData G q)
    (horder : Fintype.card V = ErdosC4.planeOrder q) :
    (∑ i ∈ Finset.univ.erase sp.root, sp.eigenvalues i) = twiceEdgeShortfall G q := by
  have h := trace_pow_erase_add_principal sp 1
  simp only [pow_one] at h
  rw [← trace_shifted_sub_principal G q horder, h, add_sub_cancel_right]

/-- The nonprincipal second moment with `q` subtracted at each index. -/
theorem SpectralData.sum_nonprincipal_sq_sub_eq (sp : SpectralData G q)
    (horder : Fintype.card V = ErdosC4.planeOrder q) :
    (∑ i ∈ Finset.univ.erase sp.root, (sp.eigenvalues i ^ 2 - (q : ℝ))) =
      ∑ v, deficit G q v * (deficit G q v - 1) := by
  have hcard' : ((Finset.univ.erase sp.root).card : ℝ) + 1 = (Fintype.card V : ℝ) := by
    exact_mod_cast Finset.card_erase_add_one (Finset.mem_univ sp.root)
  have hcard : ((Finset.univ.erase sp.root).card : ℝ) = (Fintype.card V : ℝ) - 1 := by
    linarith only [hcard']
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard,
    ← trace_shifted_sq_centered G q horder, trace_pow_erase_add_principal sp 2]
  ring

/-- The cubic and linear spectrum terms bound the cubic deficit expression. -/
theorem SpectralData.sum_nonprincipal_cube_sub_ge (sp : SpectralData G q)
    (horder : Fintype.card V = ErdosC4.planeOrder q) (hcodeg : ErdosC4.CodegreeOne G) :
    (∑ v, deficit G q v * (deficit G q v - 1) ^ 2) ≤
      ∑ i ∈ Finset.univ.erase sp.root, (sp.eigenvalues i ^ 3 - (q : ℝ) * sp.eigenvalues i) := by
  have h := trace_pow_erase_add_principal sp 1
  simp only [pow_one] at h
  calc
    _ ≤ _ := trace_shifted_cube_centered_ge G q horder hcodeg
    _ = _ := by
      rw [trace_pow_erase_add_principal sp 3, h, Finset.sum_sub_distrib, ← Finset.mul_sum]
      ring

/-- The sum of the cutoff log gap on the diagonal deficits is bounded
by the interpolation gaps at the nonprincipal eigenvalues. -/
theorem SpectralData.sum_logBarrier_le_sum_logGap (sp : SpectralData G q) (hq : 2 ≤ q) :
    (∑ v, logBarrier q (deficit G q v)) ≤
      ∑ i ∈ Finset.univ.erase sp.root, logGap q (sp.eigenvalues i) := by
  let w (v i : V) : ℝ := sp.U v i ^ 2
  have hrows (v : V) : (∑ i, w v i) = 1 := by
    have h := congrFun (congrFun sp.ortho_right v) v
    simpa only [w, pow_two, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] using h
  have hcols (i : V) : (∑ v, w v i) = 1 := by
    have h := congrFun (congrFun sp.ortho_left i) i
    simpa only [w, pow_two, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] using h
  have hdeficit (v : V) : deficit G q v = ∑ i, w v i * sp.eigenvalues i := by
    have hd : shiftedLaplacian G q v v = deficit G q v := by
      rw [shiftedLaplacian_eq_adj_add_diag]
      simp
    have h := congrFun (congrFun sp.diagonalizes v) v
    rw [hd, Matrix.mul_apply] at h
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply] at h
    refine h.trans (Finset.sum_congr rfl (fun i _ => ?_))
    dsimp only [w]
    ring
  have hJensen (v : V) : logBarrier q (deficit G q v) ≤
      ∑ i, w v i * logBarrier q (sp.eigenvalues i) := by
    have h := (convexOn_logBarrier q hq).map_sum_le (t := Finset.univ) (w := w v)
      (p := sp.eigenvalues) (fun i _ => sq_nonneg (sp.U v i)) (hrows v)
      (fun i _ => Set.mem_univ (sp.eigenvalues i))
    simpa only [smul_eq_mul, ← hdeficit v] using h
  have hprincipal : logBarrier q (sp.eigenvalues sp.root) = 0 := by
    rw [sp.principal_value, logBarrier, if_neg]
    have hs := Real.sqrt_nonneg (q : ℝ)
    have hq' : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    linarith
  have herase := Finset.sum_erase_add Finset.univ (fun i => logBarrier q (sp.eigenvalues i))
    (Finset.mem_univ sp.root)
  rw [hprincipal, add_zero] at herase
  calc
    _ ≤ ∑ v, ∑ i, w v i * logBarrier q (sp.eigenvalues i) :=
      Finset.sum_le_sum (fun v _ => hJensen v)
    _ = ∑ i, ∑ v, w v i * logBarrier q (sp.eigenvalues i) := Finset.sum_comm
    _ = ∑ i, logBarrier q (sp.eigenvalues i) := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← Finset.sum_mul, hcols i, one_mul]
    _ = ∑ i ∈ Finset.univ.erase sp.root, logBarrier q (sp.eigenvalues i) := herase.symm
    _ ≤ _ := Finset.sum_le_sum (fun i hi => logBarrier_le_logGap q hq
      (sp.other_lt i (Finset.mem_erase.mp hi).1))

end LondonC4

#print axioms LondonC4.SpectralData.sum_nonprincipal_eq_shortfall
#print axioms LondonC4.SpectralData.sum_nonprincipal_sq_sub_eq
#print axioms LondonC4.SpectralData.sum_nonprincipal_cube_sub_ge
#print axioms LondonC4.SpectralData.sum_logBarrier_le_sum_logGap
