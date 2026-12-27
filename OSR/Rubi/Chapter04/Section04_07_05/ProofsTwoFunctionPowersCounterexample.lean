module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_05.StatedRules001To085
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.Trigonometric

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- At `m=n=1, p=1/2`, with `u=1`, `v=w=-1` and `k=0` as constant functions,
the body is `1`; the printed residual raises `-1` to `1/2`. -/
theorem rubi04_07_05Rule081FunctionTimesPowerOfTwoFunctionPowersRewriting_not_holds_complex :
    ¬CalculusRule.HoldsForAllExponentsWithHeads
      rubi04_07_05Rule081FunctionTimesPowerOfTwoFunctionPowersRewriting.heads
      rubi04_07_05Rule081FunctionTimesPowerOfTwoFunctionPowersRewriting .complex := OSR.Calculus.CalculusRule.HoldsForAllExponentsWithHeads.not_of_off_all_cuts (by decide) <| by
  intro h
  let E : HeadInterpretation ℂ := { HeadInterpretation.none with
    fn := fun s _ => if s = "v" ∨ s = "w" then -1 else if s = "u" then 1 else 0
    fnDefined := fun _ _ => True }
  have hE : E.Admits HeadSemantics.complex rubi04_07_05Rule081FunctionTimesPowerOfTwoFunctionPowersRewriting.heads := by
    simp [HeadInterpretation.Admits, rubi04_07_05Rule081FunctionTimesPowerOfTwoFunctionPowersRewriting.heads]
  let env : String → ℂ := fun s => if s = "p" then 2⁻¹ else 1
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  have half_not_int : ¬ ∃ k : ℤ, (2 : ℂ)⁻¹ = k := fun ⟨k, hk⟩ => complex_half_ne_intCast k hk
  have hc : ∀ c ∈ rubi04_07_05Rule081FunctionTimesPowerOfTwoFunctionPowersRewriting.conditions,
      ConditionHoldsWithPowers I P env c := by
    norm_num [rubi04_07_05Rule081FunctionTimesPowerOfTwoFunctionPowersRewriting,
      ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, DefinedArgumentsWithPowers,
      evalArgumentsWithPowers, I, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
      env, E, intValue?_eq_some_iff, half_not_int]
    exact fun j hj => complex_half_ne_intCast j (by simpa only [one_div] using hj)
  have hF : ∀ᶠ v in 𝓝 (0 : ℂ), DefinedWithPowers I P (Function.update env "x" v)
      rubi04_07_05Rule081FunctionTimesPowerOfTwoFunctionPowersRewriting.body := by
    refine .of_forall fun v => ?_
    norm_num [rubi04_07_05Rule081FunctionTimesPowerOfTwoFunctionPowersRewriting,
      DefinedWithPowers, evalWithPowers, DefinedArgumentsWithPowers, evalArgumentsWithPowers,
      I, P, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
      PowerExtension.complexWithHeads, PowerExtension.complex, Function.update,
      env, E, Complex.mem_slitPlane_iff, Complex.cpow_one]
    exact ⟨1, by norm_num⟩
  have hI := (((h.2 E hE) env hc 0 hF).1 _ List.mem_cons_self).self_of_nhds
  norm_num [rubi04_07_05Rule081FunctionTimesPowerOfTwoFunctionPowersRewriting,
    DefinedWithPowers, evalWithPowers, DefinedArgumentsWithPowers, evalArgumentsWithPowers,
    I, P, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
    PowerExtension.complexWithHeads, PowerExtension.complex, Function.update,
    env, E, Complex.mem_slitPlane_iff, half_not_int] at hI
  obtain ⟨j, hj⟩ := hI
  exact complex_half_ne_intCast j (by simpa only [one_div] using hj)

end OSR.Rubi
