module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Algebra.Module.ModuleTopology
import OSR.Core.Calculus
import OSR.Toolkit.MathlibImports

@[expose] public section
noncomputable section

/-! # The square root of a quadratic over a multiple of the variable. -/

set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace OSR.Toolkit

section
open OSR

noncomputable def sqrtOfAPlusBTimesSquareValue (a b x : ℝ) := Real.sqrt (a+b*x^2)

noncomputable def sqrtOverCTimesXValue (a b c x : ℝ) := sqrtOfAPlusBTimesSquareValue a b x / (c*x)

theorem hasDerivAt_sqrtOverCTimesXValue (a b c t : ℝ) (hp : 0 < a+b*t^2) (ct : c*t ≠ 0) :
    HasDerivAt (sqrtOverCTimesXValue a b c)
      ((b*t / sqrtOfAPlusBTimesSquareValue a b t * (c*t) - sqrtOfAPlusBTimesSquareValue a b t*c) / (c*t)^2) t := by
  have sqd : HasDerivAt (fun x:ℝ => a+b*x^2) (b*(2*t)) t := by
    simpa using ((hasDerivAt_pow 2 t).const_mul b).const_add a
  have rd : HasDerivAt (sqrtOfAPlusBTimesSquareValue a b) (b*t/sqrtOfAPlusBTimesSquareValue a b t) t := by
    have d := (Real.hasDerivAt_sqrt hp.ne').comp t sqd
    apply d.congr_deriv
    dsimp [sqrtOfAPlusBTimesSquareValue]
    ring
  exact rd.div ((hasDerivAt_id' t).const_mul c |>.congr_deriv (mul_one c)) ct

end

end OSR.Toolkit

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology

theorem sqrtOverCTimesXValue_ne_zero (a b c t:ℝ) (hp : 0 < a+b*t^2) (ct : c*t ≠ 0) :
    sqrtOverCTimesXValue a b c t ≠ 0 := div_ne_zero (Real.sqrt_pos.mpr hp).ne' ct

end

end OSR.Toolkit
