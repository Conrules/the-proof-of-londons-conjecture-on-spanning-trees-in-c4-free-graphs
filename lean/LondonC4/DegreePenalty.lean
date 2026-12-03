import LondonC4.Hermite
import LondonC4.LogCoefficients
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The degree penalty inequality

Lemma 4.3 of Xu–Dong–Xu, arXiv:2609.34616v1. On the left interval the
penalty minus the logarithmic barrier is the smooth function in (4.8).
-/

namespace LondonC4

open Set

noncomputable section

/-- The polynomial contribution of the degree deficit in (4.7). -/
def degreePenalty (q : ℕ) (r : ℝ) : ℝ :=
  r * (r - 1) * (logCoeffB q * (1 - r) - 1 / (2 * logOrder q))

private def penaltyGap (q : ℕ) (r : ℝ) : ℝ :=
  Real.log ((q : ℝ) + 1 - r) - Real.log (logOrder q) / 2 - (q : ℝ) / (2 * logOrder q) +
    2 * logCoeffB q * r ^ 2 +
    (logCoeffA q + 1 / (2 * logOrder q) - logCoeffB q * ((q : ℝ) + 1)) * r

private def penaltyGapDeriv (q : ℕ) (r : ℝ) : ℝ :=
  -(((q : ℝ) + 1 - r)⁻¹) + 4 * logCoeffB q * r + logCoeffA q +
    1 / (2 * logOrder q) - logCoeffB q * ((q : ℝ) + 1)

private def penaltyGapDeriv2 (q : ℕ) (r : ℝ) : ℝ :=
  4 * logCoeffB q - 1 / ((q : ℝ) + 1 - r) ^ 2

private theorem degreePenalty_sub_barrier (q : ℕ) {r : ℝ} (hr : r ≤ -Real.sqrt q) :
    degreePenalty q r - logBarrier q r = penaltyGap q r := by
  rw [logBarrier, if_pos hr]
  unfold degreePenalty logGap logCubic penaltyGap
  ring

private theorem hasDerivAt_penaltyGap (q : ℕ) {r : ℝ} (hr : r < (q : ℝ) + 1) :
    HasDerivAt (penaltyGap q) (penaltyGapDeriv q r) r := by
  have h := hasDerivAt_id r
  have hlog := (h.const_sub ((q : ℝ) + 1)).log (sub_pos.mpr hr).ne'
  have hquad := (h.pow 2).const_mul (2 * logCoeffB q)
  have hlin := h.const_mul (logCoeffA q + 1 / (2 * logOrder q) - logCoeffB q * ((q : ℝ) + 1))
  convert ((((hlog.sub_const (Real.log (logOrder q) / 2)).sub_const
      ((q : ℝ) / (2 * logOrder q))).add hquad).add hlin) using 1 <;> try rfl
  unfold penaltyGapDeriv
  simp only [id]
  ring

private theorem hasDerivAt_penaltyGapDeriv (q : ℕ) {r : ℝ} (hr : r < (q : ℝ) + 1) :
    HasDerivAt (penaltyGapDeriv q) (penaltyGapDeriv2 q r) r := by
  have h := hasDerivAt_id r
  have hinv := ((h.const_sub ((q : ℝ) + 1)).inv (sub_pos.mpr hr).ne').neg
  have hlin := h.const_mul (4 * logCoeffB q)
  convert ((((hinv.add hlin).add_const (logCoeffA q)).add_const
      (1 / (2 * logOrder q))).sub_const (logCoeffB q * ((q : ℝ) + 1))) using 1 <;> try rfl
  simp [penaltyGapDeriv2, one_div]
  ring

private theorem penaltyGapDeriv2_antitone (q : ℕ) :
    AntitoneOn (penaltyGapDeriv2 q) (Iio ((q : ℝ) + 1)) := by
  intro x hx y hy hxy
  have hypos : 0 < (q : ℝ) + 1 - y := sub_pos.mpr hy
  have hsq : ((q : ℝ) + 1 - y) ^ 2 ≤ ((q : ℝ) + 1 - x) ^ 2 :=
    pow_le_pow_left₀ hypos.le (sub_le_sub_left hxy _) 2
  exact sub_le_sub_left (one_div_le_one_div_of_le (by positivity) hsq) _

private theorem interval_mvt {a b : ℝ} {f D : ℝ → ℝ} (hab : a < b)
    (hD : ∀ x ∈ Icc a b, HasDerivAt f (D x) x) :
    ∃ x ∈ Ioo a b, D x = (f b - f a) / (b - a) :=
  exists_hasDerivAt_eq_slope f D hab
    (fun x hx => (hD x hx).continuousAt.continuousWithinAt)
    (fun x hx => hD x ⟨hx.1.le, hx.2.le⟩)

/-- A derivative with decreasing derivative cannot be positive, then negative, then positive. -/
private theorem negative_of_endpoint_data {a b x : ℝ} {f D E : ℝ → ℝ}
    (hD : ∀ y ∈ Icc a b, HasDerivAt f (D y) y)
    (hE : ∀ y ∈ Icc a b, HasDerivAt D (E y) y) (hanti : AntitoneOn E (Icc a b))
    (hfa : f a < 0) (hfb : f b < 0) (hDb : 0 < D b) (hx : x ∈ Icc a b) : f x < 0 := by
  obtain ⟨hax, hxb⟩ := hx
  rcases hax.eq_or_lt with rfl | hax
  · exact hfa
  rcases hxb.eq_or_lt with rfl | hxb
  · exact hfb
  by_contra! hfx
  obtain ⟨u, hu, huD⟩ := interval_mvt hax (fun y hy => hD y ⟨hy.1, hy.2.trans hxb.le⟩)
  obtain ⟨v, hv, hvD⟩ := interval_mvt hxb (fun y hy => hD y ⟨hax.le.trans hy.1, hy.2⟩)
  have huPos : 0 < D u := by rw [huD]; exact div_pos (by linarith) (sub_pos.mpr hax)
  have hvNeg : D v < 0 := by rw [hvD]; exact div_neg_of_neg_of_pos (by linarith) (sub_pos.mpr hxb)
  have huv : u < v := hu.2.trans hv.1
  obtain ⟨s, hs, hsE⟩ := interval_mvt huv
    (fun y hy => hE y ⟨hu.1.le.trans hy.1, hy.2.trans hv.2.le⟩)
  obtain ⟨t, ht, htE⟩ := interval_mvt hv.2
    (fun y hy => hE y ⟨hax.le.trans (hv.1.le.trans hy.1), hy.2⟩)
  have hsNeg : E s < 0 := by rw [hsE]; exact div_neg_of_neg_of_pos (by linarith) (sub_pos.mpr huv)
  have htPos : 0 < E t := by rw [htE]; exact div_pos (by linarith) (sub_pos.mpr hv.2)
  have hle := hanti ⟨hu.1.le.trans hs.1.le, hs.2.le.trans hv.2.le⟩
    ⟨hax.le.trans (hv.1.le.trans ht.1.le), ht.2.le⟩ (hs.2.trans ht.1).le
  linarith

private theorem log_le_endpoint_rational {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ≤ (x - 1) * (x + 4) / (4 * x) := by
  rcases hx.eq_or_lt with rfl | hx
  · simp
  let f (y : ℝ) := y / 4 + 3 / 4 - y⁻¹ - Real.log y
  have hf (y : ℝ) (hy : 0 < y) : HasDerivAt f ((y - 2) ^ 2 / (4 * y ^ 2)) y := by
    have h := hasDerivAt_id y
    convert (((h.div_const 4).add_const (3 / 4)).sub (h.inv hy.ne')).sub
      (Real.hasDerivAt_log hy.ne') using 1 <;> try rfl
    simp only [id]
    field_simp
    ring
  obtain ⟨y, _, hDy⟩ := interval_mvt hx (fun z hz => hf z (zero_lt_one.trans_le hz.1))
  have hf₁ : f 1 = 0 := by norm_num [f]
  have hn : 0 ≤ (y - 2) ^ 2 / (4 * y ^ 2) := by positivity
  rw [hDy, hf₁, sub_zero] at hn
  have hfx : 0 ≤ f x := by
    have h := mul_nonneg hn (sub_pos.mpr hx).le
    rwa [div_mul_cancel₀ _ (sub_pos.mpr hx).ne'] at h
  have hid : x / 4 + 3 / 4 - x⁻¹ = (x - 1) * (x + 4) / (4 * x) := by
    field_simp
    ring
  dsimp [f] at hfx
  linarith

private theorem sqrt_lt_shift (q : ℕ) : Real.sqrt q < (q : ℝ) + 1 := by
  rw [Real.sqrt_lt' (by positivity : 0 < (q : ℝ) + 1)]
  nlinarith [sq_nonneg (q : ℝ), Nat.cast_nonneg (α := ℝ) q]

private theorem degreePenalty_neg_of_near (q : ℕ) {r : ℝ} (hr : -Real.sqrt q ≤ r)
    (hprod : 0 < r * (r - 1)) (hBpos : 0 < logCoeffB q)
    (hBscaled : logCoeffB q * ((q : ℝ) + 2) < 1 / (2 * logOrder q)) :
    degreePenalty q r < 0 := by
  have hnear : 1 - r < (q : ℝ) + 2 := by linarith only [hr, sqrt_lt_shift q]
  have hscaled := lt_trans (mul_lt_mul_of_pos_left hnear hBpos) hBscaled
  exact mul_neg_of_pos_of_neg hprod (sub_neg.mpr hscaled)

private theorem penaltyGap_right_neg (q : ℕ) (hq : 2 ≤ q)
    (hBpos : 0 < logCoeffB q)
    (hBscaled : logCoeffB q * ((q : ℝ) + 2) < 1 / (2 * logOrder q))
    (hnode : logGap q (-Real.sqrt q) = 0) : penaltyGap q (-Real.sqrt q) < 0 := by
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hs : 0 < Real.sqrt q := Real.sqrt_pos.2 (by linarith)
  have hprod : 0 < (-Real.sqrt q) * (-Real.sqrt q - 1) :=
    mul_pos_of_neg_of_neg (by linarith) (by linarith)
  rw [← degreePenalty_sub_barrier q (le_refl (-Real.sqrt q)), logBarrier, if_pos le_rfl, hnode, sub_zero]
  exact degreePenalty_neg_of_near q le_rfl hprod hBpos hBscaled

private theorem penaltyGapDeriv_right_pos (q : ℕ) (hq : 2 ≤ q)
    (hBpos : 0 < logCoeffB q)
    (hBscaled : logCoeffB q * ((q : ℝ) + 2) < 1 / (2 * logOrder q)) :
    0 < penaltyGapDeriv q (-Real.sqrt q) := by
  let s : ℝ := Real.sqrt q
  let k : ℝ := (q : ℝ) + 1
  let n : ℝ := logOrder q
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hqpos : 0 < (q : ℝ) := by linarith
  have hspos : 0 < s := Real.sqrt_pos.2 hqpos
  have hs2 : s ^ 2 = (q : ℝ) := Real.sq_sqrt hqpos.le
  have hs1 : 1 ≤ s := by
    by_contra! h
    have hprod := mul_nonneg (sub_nonneg.mpr h.le) (show 0 ≤ 1 + s by linarith)
    nlinarith only [hprod, hs2, hqR]
  have hk : 0 < k := by dsimp [k]; positivity
  have hn : 0 < n := by dsimp [n, logOrder]; positivity
  have hfactor : n = (k + s) * (k - s) := by
    dsimp only [n, logOrder, k]
    nlinarith only [hs2]
  have hrecip : (k + s)⁻¹ = (k - s) / n := by
    apply (eq_div_iff hn.ne').mpr
    rw [hfactor, ← mul_assoc, inv_mul_cancel₀ (add_pos hk hspos).ne', one_mul]
  have hA : logCoeffA q = k / n - 2 * (q : ℝ) * logCoeffB q := by
    change logCoeffA q = k / n - 2 * (q : ℝ) * ((k / n - logCoeffA q) / (2 * (q : ℝ)))
    have htwo : 2 * (q : ℝ) ≠ 0 := (mul_pos (by norm_num : (0 : ℝ) < 2) hqpos).ne'
    rw [mul_comm (2 * (q : ℝ)), div_mul_cancel₀ _ htwo]
    ring
  have hform : penaltyGapDeriv q (-s) = (2 * s + 1) / (2 * n) -
      logCoeffB q * (3 * (q : ℝ) + 4 * s + 1) := by
    unfold penaltyGapDeriv
    change -((k - -s)⁻¹) + 4 * logCoeffB q * (-s) + logCoeffA q + 1 / (2 * n) -
      logCoeffB q * k = _
    rw [sub_neg_eq_add, hrecip, hA]
    dsimp only [k]
    field_simp
    ring
  have hmult : 3 * (q : ℝ) + 4 * s + 1 < ((q : ℝ) + 2) * (2 * s + 1) := by
    nlinarith only [mul_nonneg hqpos.le (sub_nonneg.mpr hs1)]
  have hprod : logCoeffB q * (3 * (q : ℝ) + 4 * s + 1) < (2 * s + 1) / (2 * n) := by
    calc
      _ < logCoeffB q * (((q : ℝ) + 2) * (2 * s + 1)) :=
        mul_lt_mul_of_pos_left hmult hBpos
      _ = (logCoeffB q * ((q : ℝ) + 2)) * (2 * s + 1) := by ring
      _ < (1 / (2 * n)) * (2 * s + 1) := mul_lt_mul_of_pos_right hBscaled (by positivity)
      _ = _ := by ring
  rw [hform]
  exact sub_pos.mpr hprod

private theorem endpoint_coeff_arithmetic {x : ℝ} (hx : 2 ≤ x) :
    let k := x + 1
    let n := x ^ 2 + x + 1
    (x + 4) / (4 * x) <
      k * (1 / k + x / (3 * k ^ 3) + 1 / (2 * n) -
        (2 * k ^ 2 + x) / (6 * n * k ^ 3) * k * (2 * x - 1)) := by
  let k := x + 1
  let n := x ^ 2 + x + 1
  have hx0 : 0 < x := by linarith
  have hk : 0 < k := by dsimp [k]; positivity
  have hn : 0 < n := by dsimp [n]; positivity
  let c := k * (1 / k + x / (3 * k ^ 3) + 1 / (2 * n) -
    (2 * k ^ 2 + x) / (6 * n * k ^ 3) * k * (2 * x - 1))
  let p := x ^ 5 + x ^ 4 + 8 * x ^ 3 + 7 * x ^ 2 - 17 * x - 12
  have hident : c - (x + 4) / (4 * x) = p / (12 * x * k ^ 2 * n) := by
    dsimp only [c, p, k, n]
    field_simp
    ring
  have hpoly : 0 < p := by
    have h : 0 ≤ (x - 2) * (x ^ 4 + 3 * x ^ 3 + 14 * x ^ 2 + 35 * x + 53) :=
      mul_nonneg (sub_nonneg.mpr hx) (by positivity)
    dsimp only [p]
    nlinarith only [h]
  change (x + 4) / (4 * x) < c
  apply sub_pos.mp
  rw [hident]
  exact div_pos hpoly (by positivity)

private theorem endpoint_coeff_lower (q : ℕ) (hq : 2 ≤ q)
    (hA : 1 / ((q : ℝ) + 1) + (q : ℝ) / (3 * ((q : ℝ) + 1) ^ 3) < logCoeffA q)
    (hB : logCoeffB q < (2 * ((q : ℝ) + 1) ^ 2 + q) /
      (6 * logOrder q * ((q : ℝ) + 1) ^ 3)) :
    ((q : ℝ) + 4) / (4 * q) < ((q : ℝ) + 1) * (logCoeffA q +
      1 / (2 * logOrder q) - logCoeffB q * ((q : ℝ) + 1) * (2 * (q : ℝ) - 1)) := by
  let x : ℝ := q
  let k := x + 1
  let n := logOrder q
  let L := 1 / k + x / (3 * k ^ 3)
  let U := (2 * k ^ 2 + x) / (6 * n * k ^ 3)
  have hx : 2 ≤ x := by dsimp only [x]; exact_mod_cast hq
  have hk : 0 < k := by dsimp [k, x]; positivity
  have hfactor : 0 < k * (2 * x - 1) := mul_pos hk (by linarith)
  have hdiff := mul_lt_mul_of_pos_right (show logCoeffB q < U from hB) hfactor
  change (x + 4) / (4 * x) < k * (logCoeffA q + 1 / (2 * n) - logCoeffB q * k * (2 * x - 1))
  calc
    _ < k * (L + 1 / (2 * n) - U * k * (2 * x - 1)) := endpoint_coeff_arithmetic hx
    _ < _ := by
      apply mul_lt_mul_of_pos_left _ hk
      change L < logCoeffA q at hA
      nlinarith only [hA, hdiff]

private theorem penaltyGap_left_neg (q : ℕ) (hq : 2 ≤ q)
    (hA : 1 / ((q : ℝ) + 1) + (q : ℝ) / (3 * ((q : ℝ) + 1) ^ 3) < logCoeffA q)
    (hB : logCoeffB q < (2 * ((q : ℝ) + 1) ^ 2 + q) /
      (6 * logOrder q * ((q : ℝ) + 1) ^ 3)) :
    penaltyGap q (1 - (q : ℝ) ^ 2) < 0 := by
  let x : ℝ := q
  let k := x + 1
  let n := logOrder q
  let c := k * (logCoeffA q + 1 / (2 * n) - logCoeffB q * k * (2 * x - 1))
  have hx : 2 ≤ x := by dsimp only [x]; exact_mod_cast hq
  have hx0 : 0 < x := by linarith
  have hk : 0 < k := by dsimp [k]; positivity
  have hn : 0 < n := by dsimp [n, logOrder]; positivity
  have hratio : 1 + x / n = k ^ 2 / n := by
    field_simp
    dsimp [k, x, n, logOrder]
    ring
  have hlogRatio : Real.log (1 + x / n) = 2 * Real.log k - Real.log n := by
    rw [hratio, Real.log_div (pow_ne_zero _ hk.ne') hn.ne', Real.log_pow]
    norm_num
  have harg : x + 1 - (1 - x ^ 2) = x * k := by dsimp only [k]; ring
  have heval : penaltyGap q (1 - x ^ 2) = Real.log x + Real.log (1 + x / n) / 2 -
      x / (2 * n) - (x - 1) * c := by
    unfold penaltyGap
    change Real.log (x + 1 - (1 - x ^ 2)) - Real.log n / 2 - x / (2 * n) +
      2 * logCoeffB q * (1 - x ^ 2) ^ 2 +
      (logCoeffA q + 1 / (2 * n) - logCoeffB q * k) * (1 - x ^ 2) = _
    rw [harg, Real.log_mul hx0.ne' hk.ne', hlogRatio]
    dsimp only [c, k]
    ring
  have hlogOne : Real.log (1 + x / n) ≤ x / n := by
    have h := Real.log_le_sub_one_of_pos (show 0 < 1 + x / n by positivity)
    linarith only [h]
  have hlogTerm : Real.log (1 + x / n) / 2 - x / (2 * n) ≤ 0 := by
    rw [show x / (2 * n) = x / n / 2 by rw [div_div, mul_comm n 2]]
    linarith only [hlogOne]
  have hc : (x + 4) / (4 * x) < c := endpoint_coeff_lower q hq hA hB
  have hprod : (x - 1) * (x + 4) / (4 * x) < (x - 1) * c := by
    rw [mul_div_assoc]
    exact mul_lt_mul_of_pos_left hc (by linarith)
  have hlogx := log_le_endpoint_rational (show 1 ≤ x by linarith)
  rw [heval]
  linarith only [hlogTerm, hprod, hlogx]

/-- The degree bound with its analytic inputs written as explicit hypotheses. -/
theorem degree_penalty_bound_from_coefficients (q : ℕ) (hq : 2 ≤ q)
    (hA : 1 / ((q : ℝ) + 1) + (q : ℝ) / (3 * ((q : ℝ) + 1) ^ 3) < logCoeffA q)
    (hBpos : 0 < logCoeffB q)
    (hBupper : logCoeffB q < (2 * ((q : ℝ) + 1) ^ 2 + q) /
      (6 * logOrder q * ((q : ℝ) + 1) ^ 3))
    (hBscaled : logCoeffB q * ((q : ℝ) + 2) < 1 / (2 * logOrder q))
    (hnode : logGap q (-Real.sqrt q) = 0)
    (r : ℤ) (hr : 1 - (q : ℤ) ^ 2 ≤ r) :
    degreePenalty q (r : ℝ) ≤ logBarrier q (r : ℝ) ∧
      (degreePenalty q (r : ℝ) = logBarrier q (r : ℝ) ↔ r = 0 ∨ r = 1) := by
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hspos : 0 < Real.sqrt q := Real.sqrt_pos.2 (by linarith)
  have heq (h : r = 0 ∨ r = 1) : degreePenalty q (r : ℝ) = logBarrier q (r : ℝ) := by
    rcases h with rfl | rfl
    · have h₀ : ¬ (0 : ℝ) ≤ -Real.sqrt q := by linarith
      simp [degreePenalty, logBarrier, h₀]
    · have h₁ : ¬ (1 : ℝ) ≤ -Real.sqrt q := by linarith
      simp [degreePenalty, logBarrier, h₁]
  by_cases heither : r = 0 ∨ r = 1
  · exact ⟨(heq heither).le, ⟨fun _ => heither, heq⟩⟩
  have hprod : 0 < (r : ℝ) * ((r : ℝ) - 1) := by
    have hh : r ≤ -1 ∨ 2 ≤ r := by omega
    rcases hh with hn | hp
    · have hR : (r : ℝ) ≤ -1 := by exact_mod_cast hn
      exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
    · have hR : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hp
      exact mul_pos (by linarith) (by linarith)
  have hlt : degreePenalty q (r : ℝ) < logBarrier q (r : ℝ) := by
    by_cases hleft : (r : ℝ) ≤ -Real.sqrt q
    · have hLower : 1 - (q : ℝ) ^ 2 ≤ (r : ℝ) := by exact_mod_cast hr
      have hdomain {x : ℝ} (hx : x ∈ Icc (1 - (q : ℝ) ^ 2) (-Real.sqrt q)) : x < (q : ℝ) + 1 :=
        hx.2.trans_lt (by linarith only [hspos, hqR])
      have hneg := negative_of_endpoint_data
        (fun x hx => hasDerivAt_penaltyGap q (hdomain (x := x) hx))
        (fun x hx => hasDerivAt_penaltyGapDeriv q (hdomain (x := x) hx))
        ((penaltyGapDeriv2_antitone q).mono (fun _ hx => hdomain hx))
        (penaltyGap_left_neg q hq hA hBupper) (penaltyGap_right_neg q hq hBpos hBscaled hnode)
        (penaltyGapDeriv_right_pos q hq hBpos hBscaled) (show (r : ℝ) ∈ _ from ⟨hLower, hleft⟩)
      apply sub_neg.mp
      rwa [degreePenalty_sub_barrier q hleft]
    · rw [logBarrier, if_neg hleft]
      exact degreePenalty_neg_of_near q (lt_of_not_ge hleft).le hprod hBpos hBscaled
  exact ⟨hlt.le, ⟨fun h => (hlt.ne h).elim, heq⟩⟩

/-- Xu–Dong–Xu Lemma 4.3, including the equality condition. -/
theorem degree_penalty_bound (q : ℕ) (hq : 2 ≤ q) (r : ℤ) (hr : 1 - (q : ℤ) ^ 2 ≤ r) :
    degreePenalty q (r : ℝ) ≤ logBarrier q (r : ℝ) ∧
      (degreePenalty q (r : ℝ) = logBarrier q (r : ℝ) ↔ r = 0 ∨ r = 1) := by
  obtain ⟨hBpos, hBupper, hBscaled⟩ := logCoeffB_bounds q hq
  exact degree_penalty_bound_from_coefficients q hq (logCoeffA_bounds q hq).1
    hBpos hBupper hBscaled (logGap_at_nodes q hq).1 r hr

theorem degree_penalty_le_barrier (q : ℕ) (hq : 2 ≤ q) (r : ℤ) (hr : 1 - (q : ℤ) ^ 2 ≤ r) :
    degreePenalty q (r : ℝ) ≤ logBarrier q (r : ℝ) :=
  (degree_penalty_bound q hq r hr).1

theorem degree_penalty_eq_barrier_iff (q : ℕ) (hq : 2 ≤ q) (r : ℤ)
    (hr : 1 - (q : ℤ) ^ 2 ≤ r) :
    degreePenalty q (r : ℝ) = logBarrier q (r : ℝ) ↔ r = 0 ∨ r = 1 :=
  (degree_penalty_bound q hq r hr).2

end

end LondonC4
