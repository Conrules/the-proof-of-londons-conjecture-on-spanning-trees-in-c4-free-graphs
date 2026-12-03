import ErdosC4.Contract
import LondonC4.Moments
import LondonC4.MatrixTree.SpanningTrees
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# The shifted Laplacian of a connected graph

The real orthogonal diagonalization singles out the constant Laplacian mode.
The index of that mode is a vertex label used to index the eigenvectors.
-/

namespace LondonC4

open Matrix Finset
open scoped Matrix BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- An orthogonal diagonalization of the shifted Laplacian with its constant mode. -/
structure SpectralData (q : ℕ) where
  eigenvalues : V → ℝ
  U : Matrix V V ℝ
  root : V
  ortho_left : Uᵀ * U = 1
  ortho_right : U * Uᵀ = 1
  diagonalizes : shiftedLaplacian G q = U * diagonal eigenvalues * Uᵀ
  principal_value : eigenvalues root = (q : ℝ) + 1
  other_lt : ∀ i, i ≠ root → eigenvalues i < (q : ℝ) + 1
  principal_col : ∃ c : ℝ, (∀ x, U x root = c) ∧ (Fintype.card V : ℝ) * c ^ 2 = 1

private theorem conjugate_diagonal_shift (U : Matrix V V ℝ) (hU : U * Uᵀ = 1)
    (a : ℝ) (d : V → ℝ) :
    U * diagonal (fun i => a - d i) * Uᵀ = a • (1 : Matrix V V ℝ) - U * diagonal d * Uᵀ :=
  by
    have hdiag : diagonal (fun i => a - d i) = a • (1 : Matrix V V ℝ) - diagonal d := by
      ext i j
      by_cases hij : i = j
      · subst j
        simp
      · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
    rw [hdiag, mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, hU]

/-- The graph Laplacian has one zero mode on a connected graph. -/
theorem spectralData_nonempty (q : ℕ) (hconn : G.Connected) : Nonempty (SpectralData G q) := by
  classical
  let _ : Nonempty V := hconn.nonempty
  let hL := G.isHermitian_lapMatrix (R := ℝ)
  let μ := hL.eigenvalues
  let U : Matrix V V ℝ := hL.eigenvectorUnitary
  have hleft : Uᵀ * U = 1 := by
    simpa only [U, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hL.eigenvectorUnitary
  have hright : U * Uᵀ = 1 := by
    simpa only [U, Unitary.coe_star, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hL.eigenvectorUnitary
  have hspec : G.lapMatrix ℝ = U * diagonal μ * Uᵀ := by
    simpa [μ, U, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, Function.comp_def] using hL.spectral_theorem
  have hprod : ∏ i, μ i = 0 := by
    simpa [μ] using hL.det_eq_prod_eigenvalues.symm.trans G.det_lapMatrix_eq_zero
  obtain ⟨root, _, hroot⟩ := Finset.prod_eq_zero_iff.mp hprod
  have hzeroCol (i : V) (hi : μ i = 0) : ∀ x, U x i = U root i := by
    have heig := hL.mulVec_eigenvectorBasis i
    rw [show hL.eigenvalues i = 0 from hi, zero_smul] at heig
    have hker : G.lapMatrix ℝ *ᵥ (fun x => U x i) = 0 := by
      simpa only [U, IsHermitian.eigenvectorUnitary_apply] using heig
    exact fun x => (G.lapMatrix_mulVec_eq_zero_iff_forall_reachable.mp hker) x root (hconn x root)
  have hcolProduct (i j : V) : ∑ x, U x i * U x j = (1 : Matrix V V ℝ) i j := by
    simpa only [mul_apply, transpose_apply] using congrFun (congrFun hleft i) j
  have hcolNorm (i : V) (hi : μ i = 0) : (Fintype.card V : ℝ) * (U root i) ^ 2 = 1 := by
    have h := hcolProduct i i
    simp_rw [hzeroCol i hi] at h
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, one_apply_eq, pow_two] using h
  have hother (i : V) (hi : i ≠ root) : 0 < μ i := by
    have hnonneg : 0 ≤ μ i := (G.posSemidef_lapMatrix ℝ).eigenvalues_nonneg i
    by_contra! hnonpos
    have hz : μ i = 0 := le_antisymm hnonpos hnonneg
    have h := hcolProduct root i
    simp_rw [hzeroCol root hroot, hzeroCol i hz] at h
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, one_apply_ne hi.symm] at h
    have hn : (Fintype.card V : ℝ) ≠ 0 := by
      exact Nat.cast_ne_zero.mpr (Fintype.card_ne_zero)
    have hne (j : V) (hj : μ j = 0) : U root j ≠ 0 := by
      intro hzero
      have hh := hcolNorm j hj
      simp [hzero] at hh
    exact mul_ne_zero hn (mul_ne_zero (hne root hroot) (hne i hz)) h
  let eigenvalues : V → ℝ := fun i => (q : ℝ) + 1 - μ i
  have hQ : shiftedLaplacian G q = U * diagonal eigenvalues * Uᵀ := by
    change shiftedLaplacian G q = U * diagonal (fun i => (q : ℝ) + 1 - μ i) * Uᵀ
    rw [conjugate_diagonal_shift U hright, ← hspec]
    rfl
  exact ⟨{
    eigenvalues := eigenvalues
    U := U
    root := root
    ortho_left := hleft
    ortho_right := hright
    diagonalizes := hQ
    principal_value := by simp [eigenvalues, hroot]
    other_lt := fun i hi => sub_lt_self _ (hother i hi)
    principal_col := ⟨U root root, hzeroCol root hroot, hcolNorm root hroot⟩ }⟩

noncomputable def spectralData (q : ℕ) (hconn : G.Connected) : SpectralData G q :=
  Classical.choice (spectralData_nonempty G q hconn)

variable {G} {q : ℕ}

/-- The same orthogonal basis diagonalizes the unshifted Laplacian. -/
theorem SpectralData.lap_diagonalizes (sp : SpectralData G q) :
    G.lapMatrix ℝ = sp.U * diagonal (fun i => (q : ℝ) + 1 - sp.eigenvalues i) * sp.Uᵀ := by
  rw [conjugate_diagonal_shift sp.U sp.ortho_right, ← sp.diagonalizes,
    shiftedLaplacian, sub_sub_cancel]

/-- Powers of the shifted Laplacian in the same orthogonal basis. -/
theorem SpectralData.pow_diagonalizes (sp : SpectralData G q) (k : ℕ) :
    (shiftedLaplacian G q) ^ k =
      sp.U * diagonal (fun i => sp.eigenvalues i ^ k) * sp.Uᵀ := by
  have hpow (m : ℕ) :
      (shiftedLaplacian G q) ^ m = sp.U * (diagonal sp.eigenvalues) ^ m * sp.Uᵀ := by
    induction m with
    | zero => simp [sp.ortho_right]
    | succ m hm =>
      rw [pow_succ, hm, sp.diagonalizes, pow_succ]
      calc
        _ = sp.U * (diagonal sp.eigenvalues) ^ m * (sp.Uᵀ * sp.U) *
            diagonal sp.eigenvalues * sp.Uᵀ := by simp only [mul_assoc]
        _ = _ := by rw [sp.ortho_left, mul_one]; simp only [mul_assoc]
  rw [hpow, Matrix.diagonal_pow]
  rfl

/-- A shifted-Laplacian trace moment is the corresponding sum of eigenvalue powers. -/
theorem SpectralData.trace_pow_eq_sum (sp : SpectralData G q) (k : ℕ) :
    ((shiftedLaplacian G q) ^ k).trace = ∑ i, sp.eigenvalues i ^ k := by
  rw [sp.pow_diagonalizes, Matrix.trace_mul_cycle, sp.ortho_left, one_mul]
  simp

/-- At projective-plane order, the incidence square identity is equivalent
to every nonprincipal eigenvalue having square `q`. -/
theorem SpectralData.shifted_sq_iff_eigenvalues_sq (sp : SpectralData G q)
    (horder : Fintype.card V = ErdosC4.planeOrder q) :
    (shiftedLaplacian G q) ^ 2 =
        (q : ℝ) • (1 : Matrix V V ℝ) + Matrix.of (fun _ _ => (1 : ℝ)) ↔
      ∀ i, i ≠ sp.root → (sp.eigenvalues i) ^ 2 = (q : ℝ) := by
  unfold ErdosC4.planeOrder at horder
  have horder' : (Fintype.card V : ℝ) = (q : ℝ) ^ 2 + q + 1 := by
    exact_mod_cast horder
  obtain ⟨c, hcol, hnorm⟩ := sp.principal_col
  let d : V → ℝ := fun i => if i = sp.root then (Fintype.card V : ℝ) else 0
  have hJ : sp.U * diagonal d * sp.Uᵀ = Matrix.of (fun _ _ => (1 : ℝ)) := by
    ext x y
    rw [Matrix.mul_apply, Finset.sum_eq_single sp.root]
    · simp [Matrix.mul_diagonal, d, hcol]
      nlinarith only [hnorm]
    · intro i _ hi
      simp [Matrix.mul_diagonal, d, hi]
    · simp
  have hdiag : diagonal (fun i => (q : ℝ) + d i) =
      (q : ℝ) • (1 : Matrix V V ℝ) + diagonal d := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp
    · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  have htarget : (q : ℝ) • (1 : Matrix V V ℝ) + Matrix.of (fun _ _ => (1 : ℝ)) =
      sp.U * diagonal (fun i => (q : ℝ) + d i) * sp.Uᵀ := by
    rw [hdiag, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul,
      mul_one, sp.ortho_right, hJ]
  rw [sp.pow_diagonalizes, htarget]
  constructor
  · intro h i hi
    have cancel (M : Matrix V V ℝ) :
        sp.Uᵀ * (sp.U * M * sp.Uᵀ) * sp.U = M := by
      calc
        _ = (sp.Uᵀ * sp.U) * M * (sp.Uᵀ * sp.U) := by simp only [mul_assoc]
        _ = _ := by simp [sp.ortho_left]
    have h' := congrArg (fun M : Matrix V V ℝ => sp.Uᵀ * M * sp.U) h
    have heq : diagonal (fun i => sp.eigenvalues i ^ 2) =
        diagonal (fun i => (q : ℝ) + d i) := by
      simpa only [cancel] using h'
    simpa [d, hi] using congrFun (congrFun heq i) i
  · intro h
    have heq : (fun i => sp.eigenvalues i ^ 2) = fun i => (q : ℝ) + d i := by
      funext i
      by_cases hi : i = sp.root
      · subst i
        rw [sp.principal_value]
        simp only [d, if_pos rfl, horder']
        ring
      · simpa [d, hi] using h i hi
    rw [heq]

-- Moving the chosen index into a singleton block makes the updated row
-- the lower row of a block triangular matrix.
private theorem diagonal_adjugate_eq_principal_minor (A : Matrix V V ℝ) (v : V) :
    A.adjugate v v = (A.submatrix (Subtype.val : {x : V // x ≠ v} → V) Subtype.val).det := by
  let e : {x : V // x ≠ v} ⊕ PUnit.{1} ≃ V := Equiv.subtypeNeSumPUnit v
  have he₁ (i : {x : V // x ≠ v}) : e (.inl i) = i.val := rfl
  have he₂ (i : PUnit.{1}) : e (.inr i) = v := by cases i; rfl
  let D : Matrix {x : V // x ≠ v} {x : V // x ≠ v} ℝ :=
    A.submatrix Subtype.val Subtype.val
  let C : Matrix {x : V // x ≠ v} PUnit.{1} ℝ := Matrix.of fun i _ => A i v
  have hblock : (A.updateRow v (Pi.single v 1)).submatrix e e =
      Matrix.fromBlocks D C 0 1 := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · simp [he₁, D, Matrix.updateRow_ne i.property]
    · simp [he₁, he₂, C, Matrix.updateRow_ne i.property]
    · simp [he₁, he₂, Pi.single_eq_of_ne j.property]
    · simp [he₂]
  rw [Matrix.adjugate_apply, ← Matrix.det_submatrix_equiv_self e, hblock,
    Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]

/-- The product of nonzero Laplacian eigenvalues is the vertex count times the
number of spanning trees. Both sides are computed from the same graph. -/
theorem SpectralData.spectral_tree_product (sp : SpectralData G q) :
    (∏ i ∈ Finset.univ.erase sp.root, ((q : ℝ) + 1 - sp.eigenvalues i)) =
      (Fintype.card V : ℝ) * G.spanningTreeFinset.card := by
  classical
  let μ : V → ℝ := fun i => (q : ℝ) + 1 - sp.eigenvalues i
  have hzero : μ sp.root = 0 := by simp [μ, sp.principal_value]
  have htrace :
      (G.lapMatrix ℝ).adjugate.trace = (diagonal μ).adjugate.trace := by
    rw [sp.lap_diagonalizes, Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib,
      ← mul_assoc, Matrix.trace_mul_cycle, ← Matrix.adjugate_mul_distrib,
      sp.ortho_left, Matrix.adjugate_one, one_mul]
  have hproduct :
      (diagonal μ).adjugate.trace = ∏ i ∈ Finset.univ.erase sp.root, μ i := by
    rw [Matrix.adjugate_diagonal, Matrix.trace_diagonal]
    refine Finset.sum_eq_single sp.root (fun i _ hi => ?_) (by simp)
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hi.symm, Finset.mem_univ _⟩) hzero
  have hcofactor (v : V) : (G.lapMatrix ℝ).adjugate v v = (G.spanningTreeFinset.card : ℝ) := by
    rw [diagonal_adjugate_eq_principal_minor]
    let decEq : DecidableEq V := inferInstance
    let minorFintype : Fintype {x : V // x ≠ v} := inferInstance
    let _ : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
    have h := G.det_reducedLapMatrix_eq_spanningTreeFinset_card ℝ v
    unfold SimpleGraph.reducedLapMatrix at h
    have hdec : (fun a b : V => LinearOrder.toDecidableEq a b) = decEq := Subsingleton.elim _ _
    rw [hdec] at h
    have hfin :
        @Subtype.fintype V (fun x => x ≠ v)
          (fun x => @instDecidableNot (x = v) (LinearOrder.toDecidableEq x v)) inferInstance =
          minorFintype := Subsingleton.elim _ _
    rw [hfin] at h
    exact h
  calc
    _ = (diagonal μ).adjugate.trace := hproduct.symm
    _ = (G.lapMatrix ℝ).adjugate.trace := htrace.symm
    _ = _ := by simp [Matrix.trace, Matrix.diag, hcofactor]

end LondonC4

#print axioms LondonC4.spectralData_nonempty
#print axioms LondonC4.SpectralData.trace_pow_eq_sum
#print axioms LondonC4.SpectralData.shifted_sq_iff_eigenvalues_sq
#print axioms LondonC4.SpectralData.spectral_tree_product
