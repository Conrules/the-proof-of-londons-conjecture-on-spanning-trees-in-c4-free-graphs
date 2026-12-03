import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt

/-! The coefficients and auxiliary functions in Xu–Dong–Xu, equations (1.1) and (4.1). -/

namespace LondonC4

noncomputable def logOrder (q : ℕ) : ℝ := (q : ℝ)^2 + q + 1

noncomputable def logCoeffA (q : ℕ) : ℝ :=
  Real.log (((q : ℝ) + 1 + Real.sqrt q) / ((q : ℝ) + 1 - Real.sqrt q)) /
    (2 * Real.sqrt q)

noncomputable def logCoeffB (q : ℕ) : ℝ :=
  (((q : ℝ) + 1) / logOrder q - logCoeffA q) / (2 * q)

noncomputable def logCubic (q : ℕ) (x : ℝ) : ℝ :=
  Real.log (logOrder q) / 2 - logCoeffA q * x -
    (x^2 - q) / (2 * logOrder q) - logCoeffB q * (x^3 - q*x)

noncomputable def logGap (q : ℕ) (x : ℝ) : ℝ :=
  logCubic q x - Real.log ((q : ℝ) + 1 - x)

noncomputable def logBarrier (q : ℕ) (x : ℝ) : ℝ :=
  if x ≤ -Real.sqrt q then logGap q x else 0

end LondonC4
