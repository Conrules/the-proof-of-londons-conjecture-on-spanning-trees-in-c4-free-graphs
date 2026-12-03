import LondonC4.LogDefs
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

/-! The coefficient estimates in Xu–Dong–Xu Lemma 4.1. -/

namespace LondonC4

open Set

private noncomputable def symmetricLog (k x : ℝ) : ℝ :=
  (Real.log (k+x) - Real.log (k-x)) / 2

private theorem hasDerivAt_symmetricLog {k x : ℝ} (hx : |x| < k) :
    HasDerivAt (symmetricLog k) (k/(k^2-x^2)) x := by
  have hp : 0 < k+x := by linarith [(abs_lt.mp hx).1]
  have hm : 0 < k-x := sub_pos.mpr (abs_lt.mp hx).2
  have hplus := ((hasDerivAt_id x).const_add k).log hp.ne'
  have hminus := ((hasDerivAt_id x).const_sub k).log hm.ne'
  have hc : k^2-x^2 = (k+x)*(k-x) := by ring
  unfold symmetricLog
  convert (hplus.sub hminus).div_const 2 using 1 <;> try rfl
  simp only [id]
  rw [hc]
  field_simp [hp.ne', hm.ne']
  ring

private theorem symmetricLog_bounds {k s : ℝ} (hs : 0 < s) (hsk : s < k) :
    s/k + s^3/(3*k^3) < symmetricLog k s ∧
    symmetricLog k s < s * (k/(k^2-s^2)) := by
  have hk : 0 < k := hs.trans hsk
  have habs : ∀ x ∈ Icc 0 s, |x| < k := by
    intro x hx
    rw [abs_of_nonneg hx.1]
    exact hx.2.trans_lt hsk
  have hpos : ∀ x ∈ Icc 0 s, 0 < k^2-x^2 := by
    intro x hx
    have hc : k^2-x^2 = (k+x)*(k-x) := by ring
    rw [hc]
    exact mul_pos (by linarith [hx.1]) (sub_pos.mpr (hx.2.trans_lt hsk))
  have hsclosed : s ∈ Icc 0 s := ⟨hs.le, le_rfl⟩
  have hzclosed : (0 : ℝ) ∈ Icc 0 s := ⟨le_rfl, hs.le⟩
  have hz : symmetricLog k 0 = 0 := by simp [symmetricLog]
  constructor
  · let f := fun x : ℝ => symmetricLog k x - (x/k+x^3/(3*k^3))
    have hderiv (x : ℝ) (hx : x ∈ Icc 0 s) :
        HasDerivAt f (k/(k^2-x^2)-(1/k+x^2/k^3)) x := by
      dsimp [f]
      have hx3 := (hasDerivAt_pow 3 x).div_const (3*k^3)
      have hlin := (hasDerivAt_id x).div_const k
      convert (hasDerivAt_symmetricLog (habs x hx)).sub (hlin.add hx3) using 1 <;> try rfl
      norm_num [id]
      field_simp [hk.ne']
    have hmm : StrictMonoOn f (Icc 0 s) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      · intro x hx
        exact (hderiv x hx).continuousAt.continuousWithinAt
      · rw [interior_Icc]
        intro x hx
        rw [(hderiv x ⟨hx.1.le, hx.2.le⟩).deriv]
        have hp := hpos x ⟨hx.1.le, hx.2.le⟩
        have hident : k/(k^2-x^2)-(1/k+x^2/k^3) = x^4/(k^3*(k^2-x^2)) := by
          field_simp
          ring
        rw [hident]
        exact div_pos (pow_pos hx.1 _) (mul_pos (pow_pos hk _) hp)
    have hh := hmm hzclosed hsclosed hs
    dsimp [f] at hh
    simp [hz] at hh
    linarith
  · let f := fun x : ℝ => x*(k/(k^2-s^2)) - symmetricLog k x
    have hderiv (x : ℝ) (hx : x ∈ Icc 0 s) :
        HasDerivAt f (k/(k^2-s^2)-k/(k^2-x^2)) x := by
      dsimp [f]
      convert (((hasDerivAt_id x).mul_const (k/(k^2-s^2))).sub
        (hasDerivAt_symmetricLog (habs x hx))) using 1 <;> first | rfl | simp
    have hmm : StrictMonoOn f (Icc 0 s) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      · intro x hx
        exact (hderiv x hx).continuousAt.continuousWithinAt
      · rw [interior_Icc]
        intro x hx
        rw [(hderiv x ⟨hx.1.le, hx.2.le⟩).deriv]
        have hsq : x^2 < s^2 := by
          nlinarith [mul_pos (sub_pos.mpr hx.2) (show 0 < s+x by linarith [hx.1])]
        exact sub_pos.mpr ((div_lt_div_iff₀ (hpos x ⟨hx.1.le,hx.2.le⟩)
          (hpos s hsclosed)).mpr (by nlinarith [mul_pos hk (sub_pos.mpr hsq)]))
    have hh := hmm hzclosed hsclosed hs
    dsimp [f] at hh
    simp [hz] at hh
    linarith

/-- Lower and upper bounds for the logarithmic secant coefficient. -/
theorem logCoeffA_bounds (q : ℕ) (hq : 2 ≤ q) :
    1/((q:ℝ)+1) + (q:ℝ)/(3*((q:ℝ)+1)^3) < logCoeffA q ∧
    logCoeffA q < ((q:ℝ)+1)/logOrder q := by
  let k : ℝ := (q:ℝ)+1
  let s : ℝ := Real.sqrt q
  have hqR : (2:ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : 0 < (q:ℝ) := by linarith
  have hs : 0 < s := Real.sqrt_pos.2 hq0
  have hs2 : s^2 = (q:ℝ) := Real.sq_sqrt hq0.le
  have hk : 0 < k := by dsimp [k]; linarith
  have hsk : s < k := by
    by_contra! h
    have hh := mul_nonneg (sub_nonneg.mpr h) (show 0≤s+k by linarith)
    dsimp [k] at hh
    nlinarith only [hh, hs2, sq_nonneg (q:ℝ), hqR]
  have hNo : k^2-s^2 = logOrder q := by
    rw [hs2]
    unfold logOrder k
    ring
  have hsec : logCoeffA q = symmetricLog k s / s := by
    have hp : 0 < k+s := by linarith
    have hm : 0 < k-s := sub_pos.mpr hsk
    unfold logCoeffA symmetricLog
    change Real.log ((k+s)/(k-s)) / (2*s) =
      (Real.log (k+s)-Real.log (k-s))/2/s
    rw [Real.log_div hp.ne' hm.ne']
    ring
  rw [hsec]
  change 1/k+(q:ℝ)/(3*k^3) < _ ∧ _ < k/logOrder q
  rw [←hNo]
  obtain ⟨hlow, hupp⟩ := symmetricLog_bounds hs hsk
  constructor
  · apply (lt_div_iff₀ hs).mpr
    calc
      (1/k+(q:ℝ)/(3*k^3))*s = s/k+s^3/(3*k^3) := by
        rw [←hs2]
        ring
      _ < symmetricLog k s := hlow
  · apply (div_lt_iff₀ hs).mpr
    simpa only [mul_comm] using hupp

theorem logOrder_pos (q : ℕ) : 0 < logOrder q := by
  unfold logOrder
  positivity

theorem logCoeffA_pos (q : ℕ) (hq : 2 ≤ q) : 0 < logCoeffA q := by
  have h := (logCoeffA_bounds q hq).1
  exact lt_trans (by positivity) h

/-- Bounds on B_q from Lemma 4.1, including the useful strict scaled bound. -/
theorem logCoeffB_bounds (q : ℕ) (hq : 2 ≤ q) :
    0 < logCoeffB q ∧
      logCoeffB q < (2*((q:ℝ)+1)^2+q)/(6*logOrder q*((q:ℝ)+1)^3) ∧
      logCoeffB q*((q:ℝ)+2) < 1/(2*logOrder q) := by
  let k : ℝ := (q:ℝ)+1
  let n := logOrder q
  have hqR : (2:ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : 0 < (q:ℝ) := by linarith
  have hk : 0 < k := by dsimp [k]; linarith
  have hn : 0 < n := logOrder_pos q
  have hnsq : n = k^2-q := by dsimp [n, k, logOrder]; ring
  obtain ⟨ha1, ha2⟩ := logCoeffA_bounds q hq
  change 1/k+(q:ℝ)/(3*k^3) < _ at ha1
  change logCoeffA q < k/n at ha2
  have hpos : 0 < 2*(q:ℝ) := by positivity
  have hb : 0 < logCoeffB q := div_pos (sub_pos.mpr ha2) hpos
  have hbu : logCoeffB q < (2*k^2+q)/(6*n*k^3) := by
    calc
      logCoeffB q < (k/n-(1/k+(q:ℝ)/(3*k^3)))/(2*(q:ℝ)) := by
        apply (div_lt_div_iff_of_pos_right hpos).mpr
        linarith
      _ = _ := by
        have hden : k^2-(q:ℝ) ≠ 0 := by rw [←hnsq]; exact hn.ne'
        rw [hnsq]
        field_simp [hden, hk.ne', hq0.ne']
        ring
  refine ⟨hb, hbu, ?_⟩
  have hq2 : 0 < (q:ℝ)+2 := by linarith
  calc
    logCoeffB q*((q:ℝ)+2) < (2*k^2+q)/(6*n*k^3)*((q:ℝ)+2) :=
      mul_lt_mul_of_pos_right hbu hq2
    _ < 1/(2*n) := by
      have hpoly : 0 < (q:ℝ)^3-3*q-1 := by
        have h1 : 0 ≤ (q:ℝ)^2-4 := by nlinarith
        have h2 := mul_nonneg hq0.le h1
        nlinarith
      have hclear : (2*k^2+q)*((q:ℝ)+2) < 3*k^3 := by
        dsimp [k]
        nlinarith only [hpoly]
      rw [div_mul_eq_mul_div]
      apply (div_lt_div_iff₀ (show 0 < 6*n*k^3 by positivity) (show 0 < 2*n by positivity)).mpr
      nlinarith only [mul_lt_mul_of_pos_right hclear (show 0 < 2*n by positivity)]

end LondonC4
