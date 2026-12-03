import ErdosC4.Construction
import ErdosC4.Contract
import LondonC4.PolarityDefs
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Geometric interpretation of the equality graphs

This module relates the symmetric incidence matrix to a finite projective
plane with a polarity. The quadrangle is obtained by counting the three
sides of a triangle and choosing a point outside their union.
-/

namespace LondonC4

open Finset
open scoped BigOperators Matrix

universe u v

variable {V : Type u}

/-- Three specified points do not lie on a common line. -/
def IncidenceNoncollinear {L : Type v} (I : V → L → Prop) (a b c : V) : Prop :=
  ¬ ∃ l, I a l ∧ I b l ∧ I c l

/-- A quadrangle has four distinct points, with none of the four triples
lying on a common line. -/
def HasProjectiveQuadrangle {L : Type v} (I : V → L → Prop) : Prop :=
  ∃ a b c d : V,
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    IncidenceNoncollinear I a b c ∧ IncidenceNoncollinear I a b d ∧
    IncidenceNoncollinear I a c d ∧ IncidenceNoncollinear I b c d

/-- A projective plane of order q on the graph's points, with a
point-to-line polarity, q+1 absolute points, and the given simple graph
as its loop-deleted polarity graph. The line type is finite because it
is in bijection with the finite point type. -/
structure FiniteOrthogonalProjectivePolarity (q : ℕ) (G : SimpleGraph V) where
  Line : Type u
  polar : V ≃ Line
  incident : V → Line → Prop
  reversal : ∀ p l, incident p l ↔ incident (polar.symm l) (polar p)
  lineSize : ∀ l, Nat.card {p // incident p l} = q + 1
  pointSize : ∀ p, Nat.card {l // incident p l} = q + 1
  uniqueLine : ∀ ⦃a b : V⦄, a ≠ b → ∃! l, incident a l ∧ incident b l
  uniquePoint : ∀ ⦃l m : Line⦄, l ≠ m → ∃! p, incident p l ∧ incident p m
  quadrangle : HasProjectiveQuadrangle incident
  absoluteSize : Nat.card {p // incident p (polar p)} = q + 1
  adj_iff : ∀ a b, G.Adj a b ↔ a ≠ b ∧ incident b (polar a)

/-- Polar lines of distinct vertices intersect in only one point. In the
loop-deleted graph this proves that distinct vertices have at most one common
neighbor, including when one of the two poles is an absolute point. -/
theorem FiniteOrthogonalProjectivePolarity.common_neighbor_unique {q : ℕ} {G : SimpleGraph V}
    (P : FiniteOrthogonalProjectivePolarity q G) {x y z w : V} (hxy : x ≠ y)
    (hxz : G.Adj x z) (hyz : G.Adj y z) (hxw : G.Adj x w) (hyw : G.Adj y w) :
    z = w :=
  (P.uniquePoint (P.polar.injective.ne hxy)).unique
    ⟨((P.adj_iff x z).mp hxz).2, ((P.adj_iff y z).mp hyz).2⟩
    ⟨((P.adj_iff x w).mp hxw).2, ((P.adj_iff y w).mp hyw).2⟩

private theorem card_filter_eq_natCard [Fintype V] (P : V → Prop) [DecidablePred P] :
    (univ.filter P).card = Nat.card {p // P p} := by
  let e : {p // P p} ≃ {p // p ∈ univ.filter P} :=
    { toFun := fun p => ⟨p, mem_filter.mpr ⟨mem_univ _, p.property⟩⟩
      invFun := fun p => ⟨p, (mem_filter.mp p.property).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using (Nat.card_congr e).symm

private theorem projective_quadrangle_of_line_axioms [Fintype V] {L : Type v}
    (q : ℕ) (hq : 2 ≤ q) (hcard : Fintype.card V = q ^ 2 + q + 1)
    (I : V → L → Prop) (l : L)
    (hSize : ∀ l, Nat.card {p // I p l} = q + 1)
    (hLine : ∀ ⦃a b : V⦄, a ≠ b → ∃! l, I a l ∧ I b l) :
    HasProjectiveQuadrangle I := by
  classical
  let P : L → Finset V := fun l => univ.filter fun p => I p l
  have hm (p : V) (t : L) : p ∈ P t ↔ I p t := by simp [P]
  have hc (t : L) : (P t).card = q + 1 :=
    (card_filter_eq_natCard (fun p => I p t)).trans (hSize t)
  have htwo : 1 < (P l).card := by rw [hc]; omega
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < (P l).card by omega)
  obtain ⟨b, hb, hba⟩ := Finset.exists_mem_ne htwo a
  have hsmall : 3 * (q + 1) - 3 < Fintype.card V := by
    rw [hcard]
    have hmul : 2 * q ≤ q ^ 2 := by simpa [pow_two] using Nat.mul_le_mul_right q hq
    omega
  have hsmallAB : (P l).card < (univ : Finset V).card := by
    rw [hc, card_univ]
    omega
  obtain ⟨c, _, hcl⟩ := Finset.exists_mem_notMem_of_card_lt_card hsmallAB
  have hab : a ≠ b := hba.symm
  have hac : a ≠ c := fun h => hcl (h ▸ ha)
  have hbc : b ≠ c := fun h => hcl (h ▸ hb)
  obtain ⟨m, hmAC, _⟩ := hLine hac
  obtain ⟨n, hnBC, _⟩ := hLine hbc
  have ham : a ∈ P m := (hm a m).2 hmAC.1
  have hcm : c ∈ P m := (hm c m).2 hmAC.2
  have hbn : b ∈ P n := (hm b n).2 hnBC.1
  have hcn : c ∈ P n := (hm c n).2 hnBC.2
  have hcap₁ : 1 ≤ (P l ∩ P m).card :=
    card_pos.mpr ⟨a, mem_inter.mpr ⟨ha, ham⟩⟩
  have hcap₂ : 2 ≤ ((P l ∪ P m) ∩ P n).card := by
    have hsub : ({b, c} : Finset V) ⊆ (P l ∪ P m) ∩ P n := by
      intro p hp
      simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact mem_inter.mpr ⟨mem_union_left _ hb, hbn⟩
      · exact mem_inter.mpr ⟨mem_union_right _ hcm, hcn⟩
    simpa [hbc] using Finset.card_le_card hsub
  have hsum₁ := card_union_add_card_inter (P l) (P m)
  have hsum₂ := card_union_add_card_inter (P l ∪ P m) (P n)
  rw [hc l, hc m] at hsum₁
  rw [hc n] at hsum₂
  have hsmall_union : (P l ∪ P m ∪ P n).card < (univ : Finset V).card := by
    rw [card_univ]
    omega
  obtain ⟨d, _, hd⟩ := Finset.exists_mem_notMem_of_card_lt_card hsmall_union
  have hdn : ¬ I d n := fun h => hd (mem_union_right _ ((hm d n).2 h))
  have hdm : ¬ I d m := fun h => hd (mem_union_left _ (mem_union_right _ ((hm d m).2 h)))
  have hdl : ¬ I d l := fun h => hd (mem_union_left _ (mem_union_left _ ((hm d l).2 h)))
  have hal : I a l := (hm a l).1 ha
  have hbl : I b l := (hm b l).1 hb
  have huniqueAB (t : L) (ha' : I a t) (hb' : I b t) : t = l :=
    (hLine hab).unique ⟨ha', hb'⟩ ⟨hal, hbl⟩
  refine ⟨a, b, c, d, hab, hac, ?_, hbc, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    exact hdl (h ▸ hal)
  · intro h
    exact hdl (h ▸ hbl)
  · intro h
    exact hdm (h ▸ hmAC.2)
  · rintro ⟨t, hat, hbt, hct⟩
    exact hcl ((hm c l).2 (huniqueAB t hat hbt ▸ hct))
  · rintro ⟨t, hat, hbt, hdt⟩
    exact hdl (huniqueAB t hat hbt ▸ hdt)
  · rintro ⟨t, hat, hct, hdt⟩
    exact hdm ((hLine hac).unique ⟨hat, hct⟩ hmAC ▸ hdt)
  · rintro ⟨t, hbt, hct, hdt⟩
    exact hdn ((hLine hbc).unique ⟨hbt, hct⟩ hnBC ▸ hdt)

/-- Interpret a symmetric incidence relation indexed by the polar points as
a full projective plane and polarity. The indexed relation I p l means
that the point p lies on the line whose pole is l. -/
noncomputable def finiteProjectivePolarityOfIndexed [Fintype V] (q : ℕ) (G : SimpleGraph V)
    (hq : 2 ≤ q) (hcard : Fintype.card V = q ^ 2 + q + 1)
    (I : V → V → Prop) (hI : ∀ p l, I p l ↔ I l p)
    (hSize : ∀ l, Nat.card {p // I p l} = q + 1)
    (hInter : ∀ ⦃l m : V⦄, l ≠ m → ∃! p, I p l ∧ I p m)
    (hAbs : Nat.card {p // I p p} = q + 1)
    (hAdj : ∀ a b, G.Adj a b ↔ a ≠ b ∧ I b a) :
    FiniteOrthogonalProjectivePolarity q G := by
  have hThrough : ∀ ⦃p p' : V⦄, p ≠ p' → ∃! l, I p l ∧ I p' l := by
    intro p p' hp
    simpa only [hI p, hI p'] using hInter hp
  have hNonempty : Nonempty V := Fintype.card_pos_iff.mp (by rw [hcard]; omega)
  exact
    { Line := V
      polar := Equiv.refl V
      incident := I
      reversal := hI
      lineSize := hSize
      pointSize := fun p => by
        have heq : (fun l => I p l) = fun l => I l p :=
          funext fun l => propext (hI p l)
        exact (congrArg (fun P : V → Prop => Nat.card (Subtype P)) heq).trans (hSize p)
      uniqueLine := fun ⦃_ _⦄ h => hThrough h
      uniquePoint := fun ⦃_ _⦄ h => hInter h
      quadrangle := projective_quadrangle_of_line_axioms q hq hcard I
        (Classical.choice hNonempty) hSize (fun ⦃_ _⦄ h => hThrough h)
      absoluteSize := hAbs
      adj_iff := hAdj }

private theorem sum_indicator [Fintype V] (P : V → Prop) [DecidablePred P] :
    (∑ i, if P i then (1 : ℤ) else 0) = (Nat.card {p // P p} : ℤ) := by
  rw [← card_filter_eq_natCard P, ← Finset.sum_filter]
  simp

private theorem card_one_of_existsUnique [Fintype V] (P : V → Prop) [DecidablePred P]
    (h : ∃! p, P p) : Nat.card {p // P p} = 1 := by
  rw [← card_filter_eq_natCard P, Finset.card_eq_one_iff_existsUnique]
  simpa using h

private theorem existsUnique_of_card_one [Fintype V] (P : V → Prop) [DecidablePred P]
    (h : Nat.card {p // P p} = 1) : ∃! p, P p := by
  rw [← card_filter_eq_natCard P, Finset.card_eq_one_iff_existsUnique] at h
  simpa using h

private theorem entry_eq_indicator {b : ℤ} (hb : b = 0 ∨ b = 1) :
    b = if b = 1 then 1 else 0 := by
  rcases hb with rfl | rfl <;> simp

private noncomputable def finiteProjectivePolarityOfMatrix [Fintype V] [DecidableEq V]
    (q : ℕ) (G : SimpleGraph V) (hq : 2 ≤ q)
    (hcard : Fintype.card V = q ^ 2 + q + 1) (M : Matrix V V ℤ)
    (hSymm : M.IsSymm) (hZeroOne : ∀ i j, M i j = 0 ∨ M i j = 1)
    (hRows : ∀ i, ∑ j, M i j = (q : ℤ) + 1)
    (hSq : M * M = (q : ℤ) • 1 + Matrix.of (fun _ _ => (1 : ℤ)))
    (hTrace : M.trace = (q : ℤ) + 1)
    (hAdj : ∀ a b, a ≠ b → (G.Adj a b ↔ M a b = 1)) :
    FiniteOrthogonalProjectivePolarity q G := by
  classical
  let I : V → V → Prop := fun p l => M l p = 1
  have hI (p l : V) : I p l ↔ I l p := by
    change M l p = 1 ↔ M p l = 1
    rw [hSymm.apply p l]
  have hsum (i : V) : (∑ j, M i j) = (Nat.card {p // I p i} : ℤ) := by
    rw [← sum_indicator (fun p => I p i)]
    apply Finset.sum_congr rfl
    intro j _
    exact entry_eq_indicator (hZeroOne i j)
  have hSize (i : V) : Nat.card {p // I p i} = q + 1 := by
    have h := (hsum i).symm.trans (hRows i)
    exact_mod_cast h
  have hGram (i j : V) (hij : i ≠ j) :
      (∑ t, M i t * M j t) = (Nat.card {p // I p i ∧ I p j} : ℤ) := by
    rw [← sum_indicator (fun p => I p i ∧ I p j)]
    apply Finset.sum_congr rfl
    intro t _
    change M i t * M j t = if M i t = 1 ∧ M j t = 1 then 1 else 0
    rcases hZeroOne i t with hi | hi <;> rcases hZeroOne j t with hj | hj <;> simp [hi, hj]
  have hInter (i j : V) (hij : i ≠ j) : ∃! p, I p i ∧ I p j := by
    have hSq' : (∑ t, M i t * M j t) = 1 := by
      calc
        _ = (M * M) i j := by
          rw [Matrix.mul_apply]
          apply Finset.sum_congr rfl
          intro t _
          rw [hSymm.apply j t]
        _ = 1 := by
          rw [hSq, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hij]
          simp
    have h := (hGram i j hij).symm.trans hSq'
    exact existsUnique_of_card_one (fun p => I p i ∧ I p j) (by exact_mod_cast h)
  have hAbs : Nat.card {p // I p p} = q + 1 := by
    have hTrace' : M.trace = (Nat.card {p // I p p} : ℤ) := by
      rw [Matrix.trace, ← sum_indicator (fun p => I p p)]
      apply Finset.sum_congr rfl
      intro j _
      exact entry_eq_indicator (hZeroOne j j)
    exact_mod_cast hTrace'.symm.trans hTrace
  apply finiteProjectivePolarityOfIndexed q G hq hcard I hI hSize
    (fun ⦃i j⦄ h => hInter i j h) hAbs
  intro a b
  by_cases hab : a = b
  · subst b
    simp
  · simpa [I, hab] using hAdj a b hab

private theorem matrix_of_finiteProjectivePolarity [Fintype V] [DecidableEq V]
    {q : ℕ} {G : SimpleGraph V} (P : FiniteOrthogonalProjectivePolarity q G) :
    ∃ M : Matrix V V ℤ,
      M.IsSymm ∧
      (∀ i j, M i j = 0 ∨ M i j = 1) ∧
      (∀ i, ∑ j, M i j = (q : ℤ) + 1) ∧
      M * M = (q : ℤ) • 1 + Matrix.of (fun _ _ => (1 : ℤ)) ∧
      M.trace = (q : ℤ) + 1 ∧
      (∀ a b, a ≠ b → (G.Adj a b ↔ M a b = 1)) := by
  classical
  let I : V → V → Prop := fun i j => P.incident j (P.polar i)
  let M : Matrix V V ℤ := Matrix.of (fun i j => if I i j then 1 else 0)
  have hI (i j : V) : I i j ↔ I j i := by
    simpa [I] using P.reversal j (P.polar i)
  have hSize (i : V) : Nat.card {p // I i p} = q + 1 := P.lineSize (P.polar i)
  have hSymm : M.IsSymm := by
    apply Matrix.IsSymm.ext
    intro i j
    change (if I j i then (1 : ℤ) else 0) = (if I i j then 1 else 0)
    rw [hI j i]
  have hZeroOne (i j : V) : M i j = 0 ∨ M i j = 1 := by
    change (if I i j then (1 : ℤ) else 0) = 0 ∨ (if I i j then 1 else 0) = 1
    split <;> simp
  have hRows (i : V) : ∑ j, M i j = (q : ℤ) + 1 := by
    change (∑ j, if I i j then (1 : ℤ) else 0) = (q : ℤ) + 1
    rw [sum_indicator, hSize]
    simp
  have hSq : M * M = (q : ℤ) • 1 + Matrix.of (fun _ _ => (1 : ℤ)) := by
    ext i j
    rw [Matrix.mul_apply]
    have hterm (t : V) : M i t * M t j = if I i t ∧ I j t then 1 else 0 := by
      rw [hSymm.apply j t]
      change (if I i t then (1 : ℤ) else 0) * (if I j t then 1 else 0) =
        if I i t ∧ I j t then 1 else 0
      by_cases hi : I i t <;> by_cases hj : I j t <;> simp [hi, hj]
    simp_rw [hterm]
    rw [sum_indicator]
    by_cases hij : i = j
    · subst j
      have hc : Nat.card {p // I i p ∧ I i p} = q + 1 := by simpa using hSize i
      rw [hc, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq]
      simp
    · have hc : Nat.card {p // I i p ∧ I j p} = 1 :=
        card_one_of_existsUnique _ (P.uniquePoint (P.polar.injective.ne hij))
      rw [hc, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hij]
      simp
  have hTrace : M.trace = (q : ℤ) + 1 := by
    rw [Matrix.trace]
    change (∑ j, if I j j then (1 : ℤ) else 0) = (q : ℤ) + 1
    have hAbs : Nat.card {p // I p p} = q + 1 := P.absoluteSize
    rw [sum_indicator, hAbs]
    simp
  refine ⟨M, hSymm, hZeroOne, hRows, hSq, hTrace, ?_⟩
  intro a b hab
  rw [P.adj_iff a b]
  change (a ≠ b ∧ I a b) ↔ (if I a b then (1 : ℤ) else 0) = 1
  by_cases h : I a b <;> simp [hab, h]

/-- The incidence equations and adjacency condition are equivalent to the
finite projective-plane polarity description. -/
theorem exists_incidenceMatrix_iff_finiteProjectivePolarity [Fintype V] [DecidableEq V]
    (q : ℕ) (G : SimpleGraph V) (hq : 2 ≤ q)
    (hcard : Fintype.card V = q ^ 2 + q + 1) :
    (∃ M : Matrix V V ℤ,
      M.IsSymm ∧
      (∀ i j, M i j = 0 ∨ M i j = 1) ∧
      (∀ i, ∑ j, M i j = (q : ℤ) + 1) ∧
      M * M = (q : ℤ) • 1 + Matrix.of (fun _ _ => (1 : ℤ)) ∧
      M.trace = (q : ℤ) + 1 ∧
      (∀ a b, a ≠ b → (G.Adj a b ↔ M a b = 1))) ↔
      Nonempty (FiniteOrthogonalProjectivePolarity q G) := by
  constructor
  · rintro ⟨M, hSymm, hZeroOne, hRows, hSq, hTrace, hAdj⟩
    exact ⟨finiteProjectivePolarityOfMatrix q G hq hcard M hSymm hZeroOne hRows
      hSq hTrace hAdj⟩
  · rintro ⟨P⟩
    exact matrix_of_finiteProjectivePolarity P

private theorem card_subtype_comp_equiv {W : Type v} (e : V ≃ W) (P : W → Prop) :
    Nat.card {p // P (e p)} = Nat.card {p // P p} := by
  let e' : {p // P (e p)} ≃ {p // P p} :=
    { toFun := fun p => ⟨e p, p.property⟩
      invFun := fun p => ⟨e.symm p, by simpa using p.property⟩
      left_inv := fun p => Subtype.ext (e.symm_apply_apply p)
      right_inv := fun p => Subtype.ext (e.apply_symm_apply p) }
  exact Nat.card_congr e'

/-- The normalized projective-point construction gives a geometric polarity
witness on any equivalent finite vertex type. -/
noncomputable def finiteProjectivePolarityOfFieldComap
    {K : Type v} [Field K] [Fintype K] [DecidableEq K] [Fintype V]
    (e : V ≃ ErdosC4.Polarity.Point K) :
    FiniteOrthogonalProjectivePolarity (Fintype.card K) ((ErdosC4.Polarity.graph K).comap e) := by
  classical
  open ErdosC4.Polarity in
  let I : V → V → Prop := fun p l => inc (e l) (e p)
  have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have hcard : Fintype.card V = Fintype.card K ^ 2 + Fintype.card K + 1 :=
    (Fintype.card_congr e).trans ErdosC4.Polarity.Point.card
  refine finiteProjectivePolarityOfIndexed (Fintype.card K) _ hq hcard I ?_ ?_ ?_ ?_ ?_
  · intro p l
    exact ⟨ErdosC4.Polarity.inc_symm, ErdosC4.Polarity.inc_symm⟩
  · intro l
    change Nat.card {p // ErdosC4.Polarity.inc (e l) (e p)} = _
    rw [card_subtype_comp_equiv e (ErdosC4.Polarity.inc (e l)), ← card_filter_eq_natCard]
    have h : univ.filter (ErdosC4.Polarity.inc (e l)) = ErdosC4.Polarity.row (e l) := by
      ext p
      simp
    rw [h, ErdosC4.Polarity.card_row]
  · intro l m hlm
    obtain ⟨z, hz, huniq⟩ := ErdosC4.Polarity.existsUnique_common_inc (e.injective.ne hlm)
    refine ⟨e.symm z, ?_, ?_⟩
    · simpa [I] using hz
    · intro p hp
      apply e.injective
      rw [e.apply_symm_apply]
      exact huniq (e p) hp
  · change Nat.card {p // ErdosC4.Polarity.inc (e p) (e p)} = _
    rw [card_subtype_comp_equiv e (fun p => ErdosC4.Polarity.inc p p), ← card_filter_eq_natCard]
    exact ErdosC4.Polarity.card_absolutePoints
  · intro a b
    change (e a ≠ e b ∧ ErdosC4.Polarity.inc (e a) (e b)) ↔ (a ≠ b ∧ I b a)
    simp [I, e.apply_eq_iff_eq]

/-- Every prime-power order has a geometric orthogonal polarity graph on the
standard finite vertex type, with the expected extremal edge count. -/
theorem exists_finiteProjectivePolarity_on_fin_of_primePow (q : ℕ) (hq : IsPrimePow q) :
    ∃ G : SimpleGraph (Fin (q ^ 2 + q + 1)),
      Nonempty (FiniteOrthogonalProjectivePolarity q G) ∧
      2 * Nat.card G.edgeSet = q * (q + 1) ^ 2 := by
  classical
  obtain ⟨p, a, hp, ha, rfl⟩ := (isPrimePow_nat_iff q).mp hq
  let _ : Fact p.Prime := ⟨hp⟩
  let K := GaloisField p a
  let _ : Fintype K := Fintype.ofFinite K
  have hc : Fintype.card K = p ^ a := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p a ha.ne'
  let e : Fin ((p ^ a) ^ 2 + p ^ a + 1) ≃ ErdosC4.Polarity.Point K :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, ErdosC4.Polarity.Point.card, hc])
  let G := (ErdosC4.Polarity.graph K).comap e
  have hP : FiniteOrthogonalProjectivePolarity (Fintype.card K) G :=
    finiteProjectivePolarityOfFieldComap e
  rw [hc] at hP
  refine ⟨G, ⟨hP⟩, ?_⟩
  let i : G ≃g ErdosC4.Polarity.graph K :=
    SimpleGraph.Iso.comap e (ErdosC4.Polarity.graph K)
  rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card, i.card_edgeFinset_eq,
    ErdosC4.Polarity.twice_card_edges, hc]

/-- The certificate used by the London conjecture describes exactly the
geometric orthogonal polarity graphs on n points. -/
theorem orthogonalPolarityGraph_iff_finiteProjectivePolarity [Fintype V] [DecidableEq V]
    (q : ℕ) (G : SimpleGraph V) (hq : 2 ≤ q)
    (hcard : Fintype.card V = q ^ 2 + q + 1) :
    IsOrthogonalPolarityGraph q G ↔ Nonempty (FiniteOrthogonalProjectivePolarity q G) := by
  rw [← exists_incidenceMatrix_iff_finiteProjectivePolarity q G hq hcard]
  constructor
  · rintro ⟨P⟩
    exact ⟨P.matrix, P.symm, P.binary, P.row_sum, P.square, P.trace_eq,
      fun _ _ h => P.adj_iff h⟩
  · rintro ⟨M, hSymm, hBinary, hRows, hSq, hTrace, hAdj⟩
    exact ⟨⟨M, hSymm, hBinary, hRows, hSq, hTrace, fun {a b} h => hAdj a b h⟩⟩

/-- There is an admissible graph meeting the orthogonal-polarity criterion at
every prime-power order. It also attains the projective-plane edge count. -/
theorem exists_orthogonalPolarityGraph_on_fin_of_primePow (q : ℕ) (hq : IsPrimePow q) :
    ∃ G : SimpleGraph (Fin (ErdosC4.planeOrder q)),
      (SimpleGraph.cycleGraph 4).Free G ∧ IsOrthogonalPolarityGraph q G ∧
      2 * Nat.card G.edgeSet = q * (q + 1) ^ 2 := by
  obtain ⟨G, hP, hEdges⟩ := exists_finiteProjectivePolarity_on_fin_of_primePow q hq
  refine ⟨G, ?_, ?_, hEdges⟩
  · obtain ⟨P⟩ := hP
    apply (ErdosC4.codegreeOne_iff_free_cycleGraph_four G).mp
    exact fun {_ _ _ _} hxy hxz hyz hxw hyw => P.common_neighbor_unique hxy hxz hyz hxw hyw
  · exact (orthogonalPolarityGraph_iff_finiteProjectivePolarity q G hq.two_le (Fintype.card_fin _)).mpr hP

end LondonC4
