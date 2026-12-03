import LondonC4.DegreePenalty
import LondonC4.Hermite
import LondonC4.LogCoefficients
import Mathlib.Tactic

/-! Finite summation of the Hermite and deficit inequalities, including the
strict equality requirements in equations (5.3) and (5.4). -/

open Finset

namespace LondonC4

theorem log_sum_with_equality {I V : Type*} [Fintype V]
    (q : ℕ) (hq : 2 ≤ q) (s : Finset I) (μ : I → ℝ) (r : V → ℤ) (shortfall : ℝ)
    (hμ : ∀ i ∈ s, μ i < (q : ℝ) + 1) (hr : ∀ v, 1-(q:ℤ)^2 ≤ r v)
    (hfirst : ∑ i ∈ s, μ i = shortfall)
    (hsecond : ∑ i ∈ s, (μ i^2-q) = ∑ v, (r v:ℝ)*((r v:ℝ)-1))
    (hthird : ∑ v, (r v:ℝ)*((r v:ℝ)-1)^2 ≤ ∑ i ∈ s, (μ i^3-q*μ i))
    (hJensen : ∑ v, logBarrier q (r v:ℝ) ≤ ∑ i ∈ s, logGap q (μ i)) :
    let comparison := (s.card:ℝ)*(Real.log (logOrder q)/2) - logCoeffA q*shortfall
    let actual := ∑ i ∈ s, Real.log ((q:ℝ)+1-μ i)
    actual ≤ comparison ∧
      (actual = comparison → (∀ v, r v = 0 ∨ r v = 1) ∧ ∀ i ∈ s, μ i^2 = (q:ℝ)) := by
  dsimp only
  let n := logOrder q
  let B := logCoeffB q
  let R₂ := ∑ v, (r v:ℝ)*((r v:ℝ)-1)
  let R₃ := ∑ v, (r v:ℝ)*((r v:ℝ)-1)^2
  let C₃ := ∑ i ∈ s, (μ i^3-q*μ i)
  let g := ∑ i ∈ s, logGap q (μ i)
  let p := ∑ v, logBarrier q (r v:ℝ)
  let penalty := ∑ v, degreePenalty q (r v:ℝ)
  let target := (s.card:ℝ)*(Real.log n/2)-logCoeffA q*shortfall
  let L := ∑ i ∈ s, Real.log ((q:ℝ)+1-μ i)
  have hx (i : I) : Real.log ((q:ℝ)+1-μ i) = logCubic q (μ i)-logGap q (μ i) := by
    unfold logGap
    ring
  have hc3 : C₃ = (∑ i ∈ s, μ i^3) - (q:ℝ)*shortfall := by
    dsimp [C₃]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hfirst]
  have hexact : L = target - R₂/(2*n)-B*C₃-g := by
    simp only [L, hx, logCubic, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.mul_sum, ← Finset.sum_div, hfirst, hsecond, hc3]
    rfl
  have hpen (v : V) :
      degreePenalty q (r v:ℝ) = -((r v:ℝ)*((r v:ℝ)-1))/(2*n)-B*((r v:ℝ)*((r v:ℝ)-1)^2) := by
    dsimp [n,B,degreePenalty]
    ring
  have hpe : penalty = -R₂/(2*n)-B*R₃ := by
    simp only [penalty,hpen,Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.sum_div,
      Finset.sum_neg_distrib]
    rfl
  have hpl : penalty ≤ p := Finset.sum_le_sum (fun v _ => degree_penalty_le_barrier q hq _ (hr v))
  have hpg : p ≤ g := hJensen
  have hb : 0 < B := (logCoeffB_bounds q hq).1
  have hb3 : B*R₃ ≤ B*C₃ := mul_le_mul_of_nonneg_left hthird hb.le
  let penaltyGap := B*C₃-B*R₃
  have hgap : 0 ≤ penaltyGap := sub_nonneg.mpr hb3
  have hexact' : L = target + penalty - g - penaltyGap := by
    rw [hexact,hpe,neg_div]
    dsimp [penaltyGap]
    ring
  change L ≤ target ∧ (L=target → _)
  refine ⟨by linarith only [hexact',hpl,hpg,hgap], ?_⟩
  intro heq
  have hpe' : penalty = p := by linarith only [hexact',hpl,hpg,hgap,heq]
  have hrows : ∀ v, r v=0 ∨ r v=1 := by
    intro v
    have he : degreePenalty q (r v:ℝ) = logBarrier q (r v:ℝ) := by
      have hs0 : ∑ w, (logBarrier q (r w:ℝ)-degreePenalty q (r w:ℝ)) = 0 := by
        rw [Finset.sum_sub_distrib]
        change p - penalty = 0
        rw [hpe', sub_self]
      have hh := Finset.single_le_sum
        (f := fun w => logBarrier q (r w:ℝ)-degreePenalty q (r w:ℝ))
        (fun w _ => sub_nonneg.mpr (degree_penalty_le_barrier q hq _ (hr w))) (Finset.mem_univ v)
      rw [hs0] at hh
      have hl := degree_penalty_le_barrier q hq _ (hr v)
      linarith only [hh, hl]
    exact (degree_penalty_eq_barrier_iff q hq _ (hr v)).mp he
  have hR₂ : R₂ = 0 := by
    apply Finset.sum_eq_zero
    intro v _
    rcases hrows v with hv | hv <;> simp [hv]
  have hR₃ : R₃ = 0 := by
    apply Finset.sum_eq_zero
    intro v _
    rcases hrows v with hv | hv <;> simp [hv]
  have hbc : 0 ≤ B*C₃ := by simpa only [hR₃, mul_zero] using hb3
  have hgn : 0 ≤ g := Finset.sum_nonneg (fun i hi => logGap_nonneg q hq (hμ i hi))
  have hzero : g = 0 := by
    rw [hR₂, zero_div, sub_zero] at hexact
    linarith only [hbc,hgn,hexact,heq]
  refine ⟨hrows, fun i hi => ?_⟩
  have hle : logGap q (μ i) ≤ g :=
    Finset.single_le_sum (f := fun j => logGap q (μ j))
      (fun j hj => logGap_nonneg q hq (hμ j hj)) hi
  have hzeroi : logGap q (μ i) = 0 :=
    le_antisymm (hle.trans_eq hzero) (logGap_nonneg q hq (hμ i hi))
  rcases (logGap_eq_zero_iff q hq (hμ i hi)).mp hzeroi with hh | hh
  · rw [hh, neg_sq, Real.sq_sqrt (Nat.cast_nonneg q)]
  · rw [hh, Real.sq_sqrt (Nat.cast_nonneg q)]

end LondonC4
