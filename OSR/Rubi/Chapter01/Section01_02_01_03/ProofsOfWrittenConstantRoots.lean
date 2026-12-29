module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_03.StatedRules027To087
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

/-! # Written rules with constant square roots -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Toolkit Filter Topology

/-- The real source is regular near `1`, but the first residual uses a negative radicand. -/
theorem rubi01_02_01_03Rule027TwoLinearPowersTimesQuadraticPowerRewriting_not_holds_real : ¬ rubi01_02_01_03Rule027TwoLinearPowersTimesQuadraticPowerRewriting.HoldsForAllExponents .real := by
  let r := rubi01_02_01_03Rule027TwoLinearPowersTimesQuadraticPowerRewriting
  let env : String → ℝ := fun key => if key = "p" then -2 else 1
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl env 1 ?_ ?_ (r.integrals.head!) ?_ ?_
  · real_defined [r, rubi01_02_01_03Rule027TwoLinearPowersTimesQuadraticPowerRewriting, env, intValue?_eq_some_iff, FieldInterpretation.real]
  · filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with v hv
    change 0 < v at hv
    real_defined [r, rubi01_02_01_03Rule027TwoLinearPowersTimesQuadraticPowerRewriting, env, hv, hv.ne']
  · exact List.mem_cons_self ..
  · real_defined [r, rubi01_02_01_03Rule027TwoLinearPowersTimesQuadraticPowerRewriting, env, List.head!, FieldInterpretation.real, PowerExtension.real]

end OSR.Rubi
