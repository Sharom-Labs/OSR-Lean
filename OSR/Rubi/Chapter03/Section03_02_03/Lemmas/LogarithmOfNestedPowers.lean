module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import OSR.Core.Calculus

@[expose] public section
noncomputable section

/-! # Section 3.2.3: the derivative of `log (e (f A ^ p C ^ q) ^ r)` with linear `A` and `C`. -/

namespace OSR.Rubi

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- `d/dw log (e (f Aᵖ C^q)^r) = r (p b/A + q d/C)` for linear `A`, `C`, where the
argument is positive and `p, q, r ≠ 0`. -/
theorem Section03_02_03.hasDerivAt_log_nested_linear_powers (e f a b c d : ℝ) (p q r : ℤ) (t : ℝ) (hp : p ≠ 0) (hq : q ≠ 0)
    (hr : r ≠ 0) (h : 0 < e * (f * (a + b * t) ^ p * (c + d * t) ^ q) ^ r) :
    a + b * t ≠ 0 ∧ c + d * t ≠ 0 ∧
    HasDerivAt (fun w => Real.log (e * (f * (a + b * w) ^ p * (c + d * w) ^ q) ^ r))
      ((r : ℝ) * ((p : ℝ) * b * (a + b * t)⁻¹ + (q : ℝ) * d * (c + d * t)⁻¹)) t := by
  have hA : a + b * t ≠ 0 := by
    intro h0
    rw [h0, zero_zpow p hp, mul_zero, zero_mul, zero_zpow r hr, mul_zero] at h
    exact lt_irrefl 0 h
  have hC : c + d * t ≠ 0 := by
    intro h0
    rw [h0, zero_zpow q hq, mul_zero, zero_zpow r hr, mul_zero] at h
    exact lt_irrefl 0 h
  have hP : f * (a + b * t) ^ p * (c + d * t) ^ q ≠ 0 := by
    intro h0
    rw [h0, zero_zpow r hr, mul_zero] at h
    exact lt_irrefl 0 h
  have he : e ≠ 0 := by rintro rfl; simp at h
  have hf : f ≠ 0 := by rintro rfl; simp at hP
  refine ⟨hA, hC, ?_⟩
  have hAd : HasDerivAt (fun w => a + b * w) b t := by
    simpa using ((hasDerivAt_id' t).const_mul b).const_add a
  have hCd : HasDerivAt (fun w => c + d * w) d t := by
    simpa using ((hasDerivAt_id' t).const_mul d).const_add c
  have hAp := (hasDerivAt_zpow p _ (Or.inl hA)).comp t hAd
  have hCp := (hasDerivAt_zpow q _ (Or.inl hC)).comp t hCd
  have hPd := (hAp.const_mul f).mul hCp
  have hPr := (hasDerivAt_zpow r _ (Or.inl hP)).comp t hPd
  have hg := (hPr.const_mul e).log h.ne'
  convert hg using 1
  all_goals first
    | (funext w; simp [Function.comp_def]; done)
    | (simp only [Function.comp_def, Pi.mul_apply]
       rw [zpow_sub_one₀ hA, zpow_sub_one₀ hC, zpow_sub_one₀ hP]
       have hAp0 := zpow_ne_zero p hA
       have hCq0 := zpow_ne_zero q hC
       have hPr0 := zpow_ne_zero r hP
       generalize a + b * t = A at *
       generalize c + d * t = C at *
       field_simp
       try ring)

end

end OSR.Rubi
