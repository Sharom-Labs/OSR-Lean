module

public import OSR.HeadSemantics
import OSR.Toolkit.ExcludedPoints

@[expose] public section

/-! # The points where the variable has a given value are isolated. -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-! ### Arguments of `CosIntegral` and `CoshIntegral` -/

/-- `x = 0` is an isolated point. -/
theorem excludedPointsAreIsolated_var {x : String} {cs : List Condition} {F : Expr} :
    ExcludedPointsAreIsolatedForAllExponents I P x cs F [.var x] := by
  intro env _ t _ e he
  obtain rfl := List.mem_singleton.1 he
  simpa [DefinedWithPowers, evalWithPowers] using eventually_ne_zero_linear 0 one_ne_zero t

end OSR.Toolkit
