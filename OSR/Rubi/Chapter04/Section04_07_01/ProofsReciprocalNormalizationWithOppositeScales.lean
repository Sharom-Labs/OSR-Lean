module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_01.StatedRules001To026
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.RealReciprocalPowerShift
import OSR.Toolkit.Trigonometric

@[expose] public section

/-! # Opposite signs in reciprocal trigonometric normalizations -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Toolkit Filter Topology

/-- For opposite scale signs, the source can have a value while the residual has a negative base to the half power. -/
theorem rubi04_07_01Rule005FunctionTimesSecPowerTimesCosPowerRewriting_not_holds_real :
    ¬ rubi04_07_01Rule005FunctionTimesSecPowerTimesCosPowerRewriting.HoldsForAllExponentsWithHeads rubi04_07_01Rule005FunctionTimesSecPowerTimesCosPowerRewriting.heads .real := by
  refine not_holds_reciprocal_normalization (r := rubi04_07_01Rule005FunctionTimesSecPowerTimesCosPowerRewriting) (by simp [HeadInterpretation.Admits, rubi04_07_01Rule005FunctionTimesSecPowerTimesCosPowerRewriting.heads]) rfl rfl rfl ?_ ?_ _ (List.mem_cons_self ..) ?_
  · real_defined [rubi04_07_01Rule005FunctionTimesSecPowerTimesCosPowerRewriting, reciprocalSample]
  · filter_upwards [eventually_trig_positive] with v hv
    have hs := hv.1
    have hcos := hv.2
    real_defined [rubi04_07_01Rule005FunctionTimesSecPowerTimesCosPowerRewriting, reciprocalSample, reciprocalSampleHeads, DefinedArgumentsWithPowers, evalArgumentsWithPowers, Function.update, FieldInterpretation.withHeadInterpretation,
      FieldInterpretation.real, PowerExtension.realWithHeads, RealFunctions.sec, RealFunctions.csc,
      hs, hs.ne', hcos, hcos.ne']
    exact Or.inr ⟨1, by norm_num⟩
  · have hhalf : ¬ ∃ k : ℤ, (2 : ℝ)⁻¹ = k := fun ⟨k, hk⟩ => real_half_ne_intCast k hk
    real_defined [rubi04_07_01Rule005FunctionTimesSecPowerTimesCosPowerRewriting, reciprocalSample, reciprocalSampleHeads, DefinedArgumentsWithPowers, evalArgumentsWithPowers, Function.update, FieldInterpretation.withHeadInterpretation,
      FieldInterpretation.real, PowerExtension.realWithHeads, RealFunctions.sec, RealFunctions.csc,
      hhalf, show 0 ≤ Real.sin 1 from sin_one_pos.le, Real.cos_one_pos.le]
    intro k hk
    exact hhalf ⟨k, by simpa [one_div] using hk⟩

end OSR.Rubi
