module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.LogarithmCutValues

@[expose] public section
noncomputable section

/-! The logarithm of a function that maps neighborhoods onto neighborhoods jumps where the function meets the branch cut. -/

namespace OSR.Rubi.Section01_01_01_01

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology

/-- A nonzero strict derivative takes neighbourhoods onto neighbourhoods. -/
theorem not_continuousAt_log_of_neg_real_value {f : ℂ → ℂ} {f' t : ℂ} (h : HasStrictDerivAt f f' t)
    (nz : f' ≠ 0) (neg : (f t).re < 0) (real : (f t).im = 0) :
    ¬ ContinuousAt (fun z => Complex.log (f z)) t := by
  intro hc
  apply CalculusAudit.not_continuousAt_log_of_neg_real neg real
  change Tendsto Complex.log (𝓝 (f t)) _
  rw [← h.map_nhds_eq nz]
  exact (Filter.tendsto_map'_iff).2 hc

end

end OSR.Rubi.Section01_01_01_01
