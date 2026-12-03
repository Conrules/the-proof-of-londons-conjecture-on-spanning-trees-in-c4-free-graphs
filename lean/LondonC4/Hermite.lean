import LondonC4.LogDefs
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Hermite bound for the logarithm

Xu–Dong–Xu, Lemma 4.2. Repeated Rolle applications give the sign of the
remainder. The convex cutoff follows by composing the gap on the left interval
with the concave map taking the minimum with the left interpolation node.
-/

namespace LondonC4

open Set

noncomputable section

private theorem sqrt_lt_order_add_one (q : ℕ) :
    Real.sqrt q < (q : ℝ) + 1 := by
  rw [Real.sqrt_lt' (by positivity : 0 < (q : ℝ) + 1)]
  nlinarith [sq_nonneg (q : ℝ), Nat.cast_nonneg (α := ℝ) q]

private theorem order_factor (q : ℕ) (x : ℝ) (hx : x ^ 2 = (q : ℝ)) :
    logOrder q = ((q : ℝ) + 1 - x) * ((q : ℝ) + 1 + x) := by
  unfold logOrder
  nlinarith

private def gapInv (q : ℕ) (x : ℝ) : ℝ := ((q : ℝ) + 1 - x)⁻¹

/-- The first derivative of the interpolation gap on the logarithm domain. -/
def logGapDeriv (q : ℕ) (x : ℝ) : ℝ :=
  -logCoeffA q - x / logOrder q - logCoeffB q * (3 * x ^ 2 - q) + gapInv q x

/-- The second derivative of the interpolation gap on the logarithm domain. -/
def logGapDeriv2 (q : ℕ) (x : ℝ) : ℝ :=
  -1 / logOrder q - 6 * logCoeffB q * x + gapInv q x ^ 2

private def gapDeriv3 (q : ℕ) (x : ℝ) : ℝ := -6 * logCoeffB q + 2 * gapInv q x ^ 3

private def gapDeriv4 (q : ℕ) (x : ℝ) : ℝ := 6 * gapInv q x ^ 4

private theorem hasDerivAt_gapInv (q : ℕ) {x : ℝ} (hx : x < (q : ℝ) + 1) :
    HasDerivAt (gapInv q) (gapInv q x ^ 2) x := by
  have h := ((hasDerivAt_id x).const_sub ((q : ℝ) + 1)).inv (sub_pos.mpr hx).ne'
  convert h using 1 <;> first | rfl | simp [gapInv, inv_pow, one_div]

theorem hasDerivAt_logGap (q : ℕ) {x : ℝ} (hx : x < (q : ℝ) + 1) :
    HasDerivAt (logGap q) (logGapDeriv q x) x := by
  have h := hasDerivAt_id x
  have hd₀ := hasDerivAt_const x (Real.log (logOrder q) / 2)
  have hd₁ := h.const_mul (logCoeffA q)
  have hd₂ := ((h.pow 2).sub_const (q : ℝ)).div_const (2 * logOrder q)
  have hd₃ := ((h.pow 3).sub (h.const_mul (q : ℝ))).const_mul (logCoeffB q)
  have hd₄ := ((hasDerivAt_id x).const_sub ((q : ℝ) + 1)).log (sub_pos.mpr hx).ne'
  convert (((hd₀.sub hd₁).sub hd₂).sub hd₃).sub hd₄ using 1 <;> try rfl
  unfold logGapDeriv gapInv
  simp only [id]
  have hN : logOrder q ≠ 0 := by unfold logOrder; positivity
  field_simp
  ring

theorem hasDerivAt_logGapDeriv (q : ℕ) {x : ℝ} (hx : x < (q : ℝ) + 1) :
    HasDerivAt (logGapDeriv q) (logGapDeriv2 q x) x := by
  have h := hasDerivAt_id x
  have h₀ := (hasDerivAt_const x (-logCoeffA q)).sub (h.div_const (logOrder q))
  have h₁ := (((h.pow 2).const_mul 3).sub_const (q : ℝ)).const_mul (logCoeffB q)
  convert (h₀.sub h₁).add (hasDerivAt_gapInv q hx) using 1 <;> try rfl
  unfold logGapDeriv2
  simp only [id]
  ring

private theorem hasDerivAt_logGapDeriv2 (q : ℕ) {x : ℝ} (hx : x < (q : ℝ) + 1) :
    HasDerivAt (logGapDeriv2 q) (gapDeriv3 q x) x := by
  have h := (hasDerivAt_const x (-1 / logOrder q)).sub
    ((hasDerivAt_id x).const_mul (6 * logCoeffB q))
  convert h.add ((hasDerivAt_gapInv q hx).pow 2) using 1 <;> try rfl
  unfold gapDeriv3
  ring

private theorem hasDerivAt_gapDeriv3 (q : ℕ) {x : ℝ} (hx : x < (q : ℝ) + 1) :
    HasDerivAt (gapDeriv3 q) (gapDeriv4 q x) x := by
  convert (hasDerivAt_const x (-6 * logCoeffB q)).add
    (((hasDerivAt_gapInv q hx).pow 3).const_mul 2) using 1 <;> try rfl
  unfold gapDeriv4
  ring

private theorem gapDeriv4_pos (q : ℕ) {x : ℝ} (hx : x < (q : ℝ) + 1) :
    0 < gapDeriv4 q x := by
  unfold gapDeriv4 gapInv
  have hp : 0 < (q : ℝ) + 1 - x := sub_pos.mpr hx
  positivity

/-- The interpolant agrees with the logarithm at the two prescribed nodes. -/
theorem logGap_at_nodes (q : ℕ) (hq : 2 ≤ q) :
    logGap q (-Real.sqrt q) = 0 ∧ logGap q (Real.sqrt q) = 0 := by
  let k : ℝ := (q : ℝ) + 1
  let s : ℝ := Real.sqrt q
  have hqpos : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hspos : 0 < s := Real.sqrt_pos.2 hqpos
  have hsq : s ^ 2 = (q : ℝ) := Real.sq_sqrt hqpos.le
  have hkm : 0 < k - s := sub_pos.mpr (sqrt_lt_order_add_one q)
  have hkp : 0 < k + s := by dsimp [k]; positivity
  have hN : Real.log (logOrder q) = Real.log (k - s) + Real.log (k + s) := by
    rw [order_factor q s hsq, Real.log_mul hkm.ne' hkp.ne']
  have hA : logCoeffA q * s = (Real.log (k + s) - Real.log (k - s)) / 2 := by
    change Real.log ((k + s) / (k - s)) / (2 * s) * s = _
    rw [Real.log_div hkp.ne' hkm.ne']
    field_simp
  have hzero (t : ℝ) (ht : t ^ 2 = (q : ℝ)) : t ^ 3 - (q : ℝ) * t = 0 := by
    rw [pow_succ, ht, sub_self]
  change logGap q (-s) = 0 ∧ logGap q s = 0
  constructor
  · have hnsq : (-s) ^ 2 = (q : ℝ) := by simpa using hsq
    change Real.log (logOrder q) / 2 - logCoeffA q * (-s) -
      ((-s) ^ 2 - q) / (2 * logOrder q) - logCoeffB q * ((-s)^3 - q*(-s)) -
      Real.log (k - -s) = 0
    rw [hzero _ hnsq, hnsq, sub_self, zero_div, mul_zero, sub_zero, sub_zero,
      mul_neg, sub_neg_eq_add, hA, hN, sub_neg_eq_add]
    ring
  · change Real.log (logOrder q) / 2 - logCoeffA q * s -
      (s ^ 2 - q) / (2 * logOrder q) - logCoeffB q * (s^3 - q*s) -
      Real.log (k - s) = 0
    rw [hzero _ hsq, hsq, sub_self, zero_div, mul_zero, sub_zero, sub_zero, hA, hN]
    ring

private theorem logGapDeriv_at_sq_eq (q : ℕ) (hq : 2 ≤ q) {x : ℝ}
    (hx : x < (q : ℝ) + 1) (hxsq : x ^ 2 = (q : ℝ)) : logGapDeriv q x = 0 := by
  let k : ℝ := (q : ℝ) + 1
  have hqpos : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hcoef : logCoeffA q + logCoeffB q * (2 * (q : ℝ)) = k / logOrder q := by
    change logCoeffA q + ((k / logOrder q - logCoeffA q) / (2 * q)) * (2 * q) =
      k / logOrder q
    rw [div_mul_cancel₀ _ (by positivity)]
    ring
  have hn : logOrder q ≠ 0 := by unfold logOrder; positivity
  have hxpos : 0 < k - x := sub_pos.mpr hx
  have hinv : gapInv q x = (k + x) / logOrder q := by
    apply (eq_div_iff hn).2
    rw [order_factor q x hxsq]
    change (k - x)⁻¹ * ((k - x) * (k + x)) = k + x
    rw [← mul_assoc, inv_mul_cancel₀ hxpos.ne', one_mul]
  unfold logGapDeriv
  rw [hxsq, hinv, show 3 * (q : ℝ) - q = 2 * q by ring, add_div]
  linarith

/-- The derivative agrees with the logarithm derivative at both nodes. -/
theorem logGapDeriv_at_nodes (q : ℕ) (hq : 2 ≤ q) :
    logGapDeriv q (-Real.sqrt q) = 0 ∧ logGapDeriv q (Real.sqrt q) = 0 := by
  have hs := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) q)
  exact ⟨logGapDeriv_at_sq_eq q hq
    (lt_of_le_of_lt (neg_le_self (Real.sqrt_nonneg _)) (sqrt_lt_order_add_one q))
    (by simp [hs]),
    logGapDeriv_at_sq_eq q hq (sqrt_lt_order_add_one q) hs⟩

private theorem rolle_zero {k : ℝ} {f f' : ℝ → ℝ}
    (hf : ∀ x < k, HasDerivAt f (f' x) x) {a b : ℝ}
    (hab : a < b) (hbk : b < k) (ha : f a = 0) (hb : f b = 0) :
    ∃ z ∈ Ioo a b, f' z = 0 := by
  refine exists_hasDerivAt_eq_zero hab ?_ (ha.trans hb.symm) ?_
  · exact fun t ht => (hf t (lt_of_le_of_lt ht.2 hbk)).continuousAt.continuousWithinAt
  · exact fun t ht => hf t (ht.2.trans hbk)

private theorem four_derivative_roots {k : ℝ} {f f' : ℝ → ℝ}
    (hf : ∀ x < k, HasDerivAt f (f' x) x) {a b x : ℝ}
    (hab : a < b) (hbk : b < k) (hxk : x < k)
    (hxa : x ≠ a) (hxb : x ≠ b)
    (ha : f a = 0) (hb : f b = 0) (hx : f x = 0)
    (hda : f' a = 0) (hdb : f' b = 0) :
    ∃ t₀ t₁ t₂ t₃ : ℝ, t₀ < t₁ ∧ t₁ < t₂ ∧ t₂ < t₃ ∧ t₃ < k ∧
      f' t₀ = 0 ∧ f' t₁ = 0 ∧ f' t₂ = 0 ∧ f' t₃ = 0 := by
  by_cases h₁ : x < a
  · obtain ⟨u, hu, hdu⟩ := rolle_zero hf h₁ (hab.trans hbk) hx ha
    obtain ⟨v, hv, hdv⟩ := rolle_zero hf hab hbk ha hb
    exact ⟨u, a, v, b, hu.2, hv.1, hv.2, hbk, hdu, hda, hdv, hdb⟩
  · have hax : a < x := lt_of_le_of_ne (le_of_not_gt h₁) hxa.symm
    by_cases h₂ : x < b
    · obtain ⟨u, hu, hdu⟩ := rolle_zero hf hax hxk ha hx
      obtain ⟨v, hv, hdv⟩ := rolle_zero hf h₂ hbk hx hb
      exact ⟨a, u, v, b, hu.1, hu.2.trans hv.1, hv.2, hbk, hda, hdu, hdv, hdb⟩
    · have hbx : b < x := lt_of_le_of_ne (le_of_not_gt h₂) hxb.symm
      obtain ⟨u, hu, hdu⟩ := rolle_zero hf hab hbk ha hb
      obtain ⟨v, hv, hdv⟩ := rolle_zero hf hbx hxk hb hx
      exact ⟨a, u, b, v, hu.1, hu.2, hv.1, hv.2.trans hxk, hda, hdu, hdb, hdv⟩

private theorem rolle_three_times {k : ℝ} {f₁ f₂ f₃ f₄ : ℝ → ℝ}
    (hd₁ : ∀ x < k, HasDerivAt f₁ (f₂ x) x)
    (hd₂ : ∀ x < k, HasDerivAt f₂ (f₃ x) x)
    (hd₃ : ∀ x < k, HasDerivAt f₃ (f₄ x) x)
    {t₀ t₁ t₂ t₃ : ℝ} (h₀₁ : t₀ < t₁) (h₁₂ : t₁ < t₂)
    (h₂₃ : t₂ < t₃) (h₃k : t₃ < k)
    (hz₀ : f₁ t₀ = 0) (hz₁ : f₁ t₁ = 0) (hz₂ : f₁ t₂ = 0) (hz₃ : f₁ t₃ = 0) :
    ∃ x < k, f₄ x = 0 := by
  obtain ⟨u, hu, hzu⟩ := rolle_zero hd₁ h₀₁ (h₁₂.trans (h₂₃.trans h₃k)) hz₀ hz₁
  obtain ⟨v, hv, hzv⟩ := rolle_zero hd₁ h₁₂ (h₂₃.trans h₃k) hz₁ hz₂
  obtain ⟨w, hw, hzw⟩ := rolle_zero hd₁ h₂₃ h₃k hz₂ hz₃
  obtain ⟨p, hp, hzp⟩ := rolle_zero hd₂ (hu.2.trans hv.1)
    (hv.2.trans (h₂₃.trans h₃k)) hzu hzv
  obtain ⟨r, hr, hzr⟩ := rolle_zero hd₂ (hv.2.trans hw.1) (hw.2.trans h₃k) hzv hzw
  obtain ⟨z, hz, hzz⟩ := rolle_zero hd₃ (hp.2.trans hr.1)
    (hr.2.trans (hw.2.trans h₃k)) hzp hzr
  exact ⟨z, hz.2.trans (hr.2.trans (hw.2.trans h₃k)), hzz⟩

/-- The Hermite remainder is strictly positive away from the two nodes. -/
theorem logGap_pos_of_not_nodes (q : ℕ) (hq : 2 ≤ q) {x : ℝ} (hx : x < (q : ℝ) + 1)
    (hneg : x ≠ -Real.sqrt q) (hpos : x ≠ Real.sqrt q) :
    0 < logGap q x := by
  let s : ℝ := Real.sqrt q
  let k : ℝ := (q : ℝ) + 1
  have hspos : 0 < s := Real.sqrt_pos.2 (by exact_mod_cast (show 0 < q by omega))
  have hs : s ^ 2 = (q : ℝ) := Real.sq_sqrt (Nat.cast_nonneg q)
  have hsq : (-s) ^ 2 = (q : ℝ) := by simp [hs]
  have hsk : s < k := sqrt_lt_order_add_one q
  have hden : x ^ 2 - (q : ℝ) ≠ 0 := by
    intro h
    have hfac : (x - s) * (x + s) = 0 := by nlinarith
    rcases mul_eq_zero.mp hfac with h | h
    · exact hpos (sub_eq_zero.mp h)
    · exact hneg (by linarith)
  let c := logGap q x / (x ^ 2 - (q : ℝ)) ^ 2
  let F₀ : ℝ → ℝ := fun t => logGap q t - c * (t ^ 2 - q) ^ 2
  let F₁ : ℝ → ℝ := fun t => logGapDeriv q t - c * (4 * t * (t ^ 2 - q))
  let F₂ : ℝ → ℝ := fun t => logGapDeriv2 q t - c * (12 * t ^ 2 - 4 * q)
  let F₃ : ℝ → ℝ := fun t => gapDeriv3 q t - c * (24 * t)
  let F₄ : ℝ → ℝ := fun t => gapDeriv4 q t - 24 * c
  have d₀ (y : ℝ) (hy : y < k) : HasDerivAt F₀ (F₁ y) y := by
    have h := ((((hasDerivAt_id y).pow 2).sub_const (q : ℝ)).pow 2).const_mul c
    convert (hasDerivAt_logGap q hy).sub h using 1 <;> try rfl
    dsimp [F₁]
    ring
  have d₁ (y : ℝ) (hy : y < k) : HasDerivAt F₁ (F₂ y) y := by
    have h := (((hasDerivAt_id y).const_mul 4).mul
      (((hasDerivAt_id y).pow 2).sub_const (q : ℝ))).const_mul c
    convert (hasDerivAt_logGapDeriv q hy).sub h using 1 <;> try rfl
    dsimp [F₂]
    ring
  have d₂ (y : ℝ) (hy : y < k) : HasDerivAt F₂ (F₃ y) y := by
    have h := ((((hasDerivAt_id y).pow 2).const_mul 12).sub_const (4 * (q : ℝ))).const_mul c
    convert (hasDerivAt_logGapDeriv2 q hy).sub h using 1 <;> try rfl
    dsimp [F₃]
    ring
  have d₃ (y : ℝ) (hy : y < k) : HasDerivAt F₃ (F₄ y) y := by
    have h := ((hasDerivAt_id y).const_mul 24).const_mul c
    convert (hasDerivAt_gapDeriv3 q hy).sub h using 1 <;> try rfl
    dsimp [F₄]
    ring
  have hGa : logGap q (-s) = 0 := (logGap_at_nodes q hq).1
  have hGb : logGap q s = 0 := (logGap_at_nodes q hq).2
  have hDa : logGapDeriv q (-s) = 0 := (logGapDeriv_at_nodes q hq).1
  have hDb : logGapDeriv q s = 0 := (logGapDeriv_at_nodes q hq).2
  have hFa : F₀ (-s) = 0 := by simp [F₀, hsq, hGa]
  have hFb : F₀ s = 0 := by simp [F₀, hs, hGb]
  have hFx : F₀ x = 0 := by
    dsimp only [F₀, c]
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 hden), sub_self]
  have hFda : F₁ (-s) = 0 := by simp [F₁, hsq, hDa]
  have hFdb : F₁ s = 0 := by simp [F₁, hs, hDb]
  obtain ⟨t₀, t₁, t₂, t₃, ht₀₁, ht₁₂, ht₂₃, ht₃k, hz₀, hz₁, hz₂, hz₃⟩ :=
    four_derivative_roots d₀ (neg_lt_self hspos) hsk hx hneg hpos hFa hFb hFx hFda hFdb
  obtain ⟨z, hzk, hz⟩ := rolle_three_times d₁ d₂ d₃ ht₀₁ ht₁₂ ht₂₃ ht₃k hz₀ hz₁ hz₂ hz₃
  change gapDeriv4 q z - 24 * c = 0 at hz
  have hc : 0 < c := by linarith [gapDeriv4_pos q hzk]
  by_contra! h
  exact hc.not_ge (div_nonpos_of_nonpos_of_nonneg h (sq_nonneg _))

/-- The log cubic is a majorant throughout the domain of the logarithm. -/
theorem logGap_nonneg (q : ℕ) (hq : 2 ≤ q) {x : ℝ} (hx : x < (q : ℝ) + 1) :
    0 ≤ logGap q x := by
  by_cases h₁ : x = -Real.sqrt q
  · exact (h₁ ▸ (logGap_at_nodes q hq).1).symm.le
  by_cases h₂ : x = Real.sqrt q
  · exact (h₂ ▸ (logGap_at_nodes q hq).2).symm.le
  exact (logGap_pos_of_not_nodes q hq hx h₁ h₂).le

/-- Equality in the majorant is confined to the Hermite nodes. -/
theorem logGap_eq_zero_iff (q : ℕ) (hq : 2 ≤ q) {x : ℝ} (hx : x < (q : ℝ) + 1) :
    logGap q x = 0 ↔ x = -Real.sqrt q ∨ x = Real.sqrt q := by
  constructor
  · intro h
    by_contra! hn
    exact (logGap_pos_of_not_nodes q hq hx hn.1 hn.2).ne' h
  · rintro (rfl | rfl)
    · exact (logGap_at_nodes q hq).1
    · exact (logGap_at_nodes q hq).2

private theorem logGap_on_left (q : ℕ) (hq : 2 ≤ q) :
    ConvexOn ℝ (Iic (-Real.sqrt q)) (logGap q) ∧
      AntitoneOn (logGap q) (Iic (-Real.sqrt q)) := by
  let a : ℝ := -Real.sqrt q
  let b : ℝ := Real.sqrt q
  let k : ℝ := (q : ℝ) + 1
  have hbpos : 0 < b := Real.sqrt_pos.2 (by exact_mod_cast (show 0 < q by omega))
  have hab : a < b := neg_lt_self hbpos
  have hbk : b < k := sqrt_lt_order_add_one q
  have d₀ (x : ℝ) (hx : x < k) := hasDerivAt_logGap q hx
  have d₁ (x : ℝ) (hx : x < k) := hasDerivAt_logGapDeriv q hx
  have d₂ (x : ℝ) (hx : x < k) := hasDerivAt_logGapDeriv2 q hx
  have d₃ (x : ℝ) (hx : x < k) := hasDerivAt_gapDeriv3 q hx
  obtain ⟨hGa, hGb⟩ := logGap_at_nodes q hq
  obtain ⟨hDa, hDb⟩ := logGapDeriv_at_nodes q hq
  obtain ⟨c, hc, hcz⟩ := rolle_zero d₀ hab hbk hGa hGb
  obtain ⟨u, hu, huz⟩ := rolle_zero d₁ hc.1 (hc.2.trans hbk) hDa hcz
  obtain ⟨v, hv, hvz⟩ := rolle_zero d₁ hc.2 hbk hcz hDb
  obtain ⟨η, hη, hηz⟩ := rolle_zero d₂ (hu.2.trans hv.1) (hv.2.trans hbk) huz hvz
  have hηk : η < k := hη.2.trans (hv.2.trans hbk)
  have huk : u < k := hη.1.trans hηk
  have hmono₃ : StrictMonoOn (gapDeriv3 q) (Iio k) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (f' := gapDeriv4 q) (convex_Iio k) ?_ ?_ ?_
    · exact fun x hx => (d₃ x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (d₃ x (show x ∈ Iio k from interior_subset hx)).hasDerivWithinAt
    · exact fun x hx => gapDeriv4_pos q (show x ∈ Iio k from interior_subset hx)
  have hant₂ : AntitoneOn (logGapDeriv2 q) (Iic u) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := gapDeriv3 q) (convex_Iic u) ?_ ?_ ?_
    · exact fun x hx => (d₂ x (lt_of_le_of_lt hx huk)).continuousAt.continuousWithinAt
    · intro x hx
      have hxu : x ∈ Iic u := interior_subset hx
      exact (d₂ x (lt_of_le_of_lt hxu huk)).hasDerivWithinAt
    · intro x hx
      have hxu : x ∈ Iic u := interior_subset hx
      have hxη : x < η := lt_of_le_of_lt hxu hη.1
      exact (hmono₃ (hxη.trans hηk) hηk hxη).le.trans (le_of_eq hηz)
  have hleftk (x : ℝ) (hx : x ∈ Iic a) : x < k := lt_of_le_of_lt hx (hab.trans hbk)
  have h₂ (x : ℝ) (hx : x ∈ Iic a) : 0 ≤ logGapDeriv2 q x := by
    have hxu : x ≤ u := le_trans hx hu.1.le
    simpa only [huz] using hant₂ hxu (le_refl u) hxu
  have hmono₁ : MonotoneOn (logGapDeriv q) (Iic a) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := logGapDeriv2 q) (convex_Iic a) ?_ ?_ ?_
    · exact fun x hx => (d₁ x (hleftk x hx)).continuousAt.continuousWithinAt
    · exact fun x hx => (d₁ x (hleftk x (interior_subset hx))).hasDerivWithinAt
    · exact fun x hx => h₂ x (interior_subset hx)
  have h₁ (x : ℝ) (hx : x ∈ Iic a) : logGapDeriv q x ≤ 0 := by
    have hDa' : logGapDeriv q a = 0 := hDa
    simpa only [hDa'] using hmono₁ hx (le_refl a) hx
  have hcont : ContinuousOn (logGap q) (Iic a) :=
    fun x hx => (d₀ x (hleftk x hx)).continuousAt.continuousWithinAt
  exact ⟨convexOn_of_hasDerivWithinAt2_nonneg
      (f' := logGapDeriv q) (f'' := logGapDeriv2 q) (convex_Iic a) hcont
      (fun x hx => (d₀ x (hleftk x (interior_subset hx))).hasDerivWithinAt)
      (fun x hx => (d₁ x (hleftk x (interior_subset hx))).hasDerivWithinAt)
      (fun x hx => h₂ x (interior_subset hx)),
    antitoneOn_of_hasDerivWithinAt_nonpos (f' := logGapDeriv q) (convex_Iic a) hcont
      (fun x hx => (d₀ x (hleftk x (interior_subset hx))).hasDerivWithinAt)
      (fun x hx => h₁ x (interior_subset hx))⟩

private theorem logBarrier_eq_gap_comp_min (q : ℕ) (hq : 2 ≤ q) :
    logBarrier q = logGap q ∘ fun x => min x (-Real.sqrt q) := by
  funext x
  by_cases hx : x ≤ -Real.sqrt q
  · simp [logBarrier, hx]
  · simp [logBarrier, hx, min_eq_right (le_of_not_ge hx), (logGap_at_nodes q hq).1]

/-- The cutoff barrier is convex on the whole real line. -/
theorem convexOn_logBarrier (q : ℕ) (hq : 2 ≤ q) :
    ConvexOn ℝ Set.univ (logBarrier q) := by
  let a : ℝ := -Real.sqrt q
  have hmin : ConcaveOn ℝ Set.univ (fun x : ℝ => min x a) := by
    change ConcaveOn ℝ Set.univ ((id : ℝ → ℝ) ⊓ (fun _ => a))
    exact (concaveOn_id convex_univ).inf (concaveOn_const a convex_univ)
  have himage : (fun x : ℝ => min x a) '' Set.univ = Iic a := by
    ext x
    constructor
    · rintro ⟨y, _, rfl⟩
      exact (show min y a ≤ a from min_le_right y a)
    · intro hx
      exact ⟨x, mem_univ x, min_eq_left hx⟩
  obtain ⟨hconv, hant⟩ := logGap_on_left q hq
  rw [← himage] at hconv hant
  rw [logBarrier_eq_gap_comp_min q hq]
  exact hconv.comp_concaveOn hmin hant

/-- The cutoff barrier is non-increasing on the whole real line. -/
theorem antitone_logBarrier (q : ℕ) (hq : 2 ≤ q) : Antitone (logBarrier q) := by
  rw [logBarrier_eq_gap_comp_min q hq]
  intro x y hxy
  exact (logGap_on_left q hq).2 (min_le_right x _) (min_le_right y _)
    (min_le_min hxy le_rfl)

/-- The cutoff barrier is bounded above by the interpolation gap on its domain. -/
theorem logBarrier_le_logGap (q : ℕ) (hq : 2 ≤ q) {x : ℝ} (hx : x < (q : ℝ) + 1) :
    logBarrier q x ≤ logGap q x := by
  unfold logBarrier
  split
  · exact le_rfl
  · exact logGap_nonneg q hq hx

end

end LondonC4
