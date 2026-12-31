module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Topology.Algebra.Module.ModuleTopology
import OSR.Toolkit.JumpNoAntiderivative
import OSR.Toolkit.LogarithmCutValues

@[expose] public section

namespace OSR.Toolkit

open Filter Topology in
/-- A nonvanishing continuous weight cannot remove the jump of `log(-z)` at `z = 1`. -/
theorem no_antiderivative_across_negative_log {f W : ℂ → ℂ} {a : ℂ}
    (hW : ContinuousAt W 1) (h0 : W 1 ≠ 0)
    (he : f =ᶠ[𝓝 1] fun z => W z * (a + Complex.log (-z))) :
    ¬ ∃ F : ℂ → ℂ, ∀ᶠ z in 𝓝 1, HasDerivAt F (f z) z := by
  apply OSR.Toolkit.no_antiderivative_of_not_continuousAt
  intro hf
  have h : ContinuousAt (fun z : ℂ => W z * (a + Complex.log (-z))) 1 := hf.congr he
  have hlog : ContinuousAt (fun z : ℂ => Complex.log (-z)) 1 := by
    refine ((h.div hW h0).sub (continuousAt_const (y := a))).congr ?_
    filter_upwards [hW.eventually_ne h0] with z hz
    change W z * (a + Complex.log (-z)) / W z - a = Complex.log (-z)
    rw [mul_div_cancel_left₀ _ hz, add_sub_cancel_left]
  have hneg : ContinuousAt (fun z : ℂ => -z) (-1) := by fun_prop
  have hc := hlog.comp_of_eq hneg (show -(-1 : ℂ) = 1 by simp)
  exact CalculusAudit.not_continuousAt_log_of_neg_real (z := -1) (by norm_num) (by norm_num)
    (by simpa [Function.comp_def] using hc)

end OSR.Toolkit
