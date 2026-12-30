module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_02_02.StatedRules065To081WithPowersOfSinAndLinearInSin
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter04.Section04_01_02_02.ProofsWithPrincipalValuesByRotation
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.UndefinedSubstitutionResult

@[expose] public section
namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- At `a=2`, `b=d=f=1`, `e=π/4`, `x=0`, the source has a real value but the result takes the square root of −3. -/
theorem rubi04_01_02_02Rule077SqrtSinOverProductOfSqrtCosAndLinearInSinSubstitution_not_holds_real : ¬ rubi04_01_02_02Rule077SqrtSinOverProductOfSqrtCosAndLinearInSinSubstitution.HoldsForAllExponents .real := by
  refine CalculusRule.HoldsForAllExponents.not_of_off_all_cuts_real ?_
  intro h
  let env : String → ℝ := fun s => if s = "a" then 2 else if s = "e" then Real.pi / 4 else 1
  refine not_holdsOnDomain_of_substitution_result_undefined (r := rubi04_01_02_02Rule077SqrtSinOverProductOfSqrtCosAndLinearInSinSubstitution) rfl (by decide) env 0 ?_ ?_ ?_ h
  · intro c hc
    simp only [rubi04_01_02_02Rule077SqrtSinOverProductOfSqrtCosAndLinearInSinSubstitution, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl <;>
      norm_num [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.real,
        PowerExtension.real, env, intValue?_eq_some_iff, Real.rpow_natCast]
  · have Hs : Continuous (fun x : ℝ => Real.sin (Real.pi / 4 + x)) := by fun_prop
    have Hc : Continuous (fun x : ℝ => Real.cos (Real.pi / 4 + x)) := by fun_prop
    have Hp : 0 < Real.sqrt 2 / 2 := div_pos (Real.sqrt_pos.2 (by norm_num)) (by norm_num)
    have hs := Hs.continuousAt.eventually (Ioi_mem_nhds (show 0 < Real.sin (Real.pi / 4 + 0) by rw [add_zero, Real.sin_pi_div_four]; exact Hp))
    have hc := Hc.continuousAt.eventually (Ioi_mem_nhds (show 0 < Real.cos (Real.pi / 4 + 0) by rw [add_zero, Real.cos_pi_div_four]; exact Hp))
    filter_upwards [hs, hc] with x hx hy
    have hn : 2 + Real.sin (Real.pi / 4 + x) ≠ 0 := ne_of_gt (by linarith)
    norm_num [rubi04_01_02_02Rule077SqrtSinOverProductOfSqrtCosAndLinearInSinSubstitution, DefinedWithPowers, evalWithPowers, FieldInterpretation.real, PowerExtension.real,
      env, Function.update, Real.sqrt_ne_zero', hx.le, hy.le, hy, hy.ne', hn, intValue?_eq_some_iff]
  · intro Φ
    norm_num [rubi04_01_02_02Rule077SqrtSinOverProductOfSqrtCosAndLinearInSinSubstitution, DefinedWithPowers, evalWithPowers, FieldInterpretation.real, PowerExtension.real,
      assignmentWithSubstitutedIntegralValuesWithPowers, env, Real.rpow_natCast, intValue?_eq_some_iff]

/-- Over ℂ the constant discriminant has a principal root and the printed unequal-squares test makes it nonzero. -/
theorem rubi04_01_02_02Rule077SqrtSinOverProductOfSqrtCosAndLinearInSinSubstitution_holds_complex : rubi04_01_02_02Rule077SqrtSinOverProductOfSqrtCosAndLinearInSinSubstitution.HoldsForAllExponents .complex := by
  intro env hc
  apply rubi04_01_02_02Rule077SqrtSinOverProductOfSqrtCosAndLinearInSinSubstitutionNonzeroDiscriminantRoot_holds_complex env
  intro c hm
  change c ∈ rubi04_01_02_02Rule077SqrtSinOverProductOfSqrtCosAndLinearInSinSubstitution.conditions ++ [_] at hm
  rcases List.mem_append.mp hm with hm | hm
  · exact hc c hm
  · simp only [List.mem_singleton] at hm
    subst c
    have hne := hc _ (List.mem_cons_self ..)
    simp [rubi04_01_02_02Rule077SqrtSinOverProductOfSqrtCosAndLinearInSinSubstitution, ConditionHoldsWithPrincipalValues, HasValueOffCuts, Expr.variesWith,
      PrincipalDomain.complex, evalWithPowers, FieldInterpretation.complex, PowerExtension.complex,
      Complex.cpow_natCast, intValue_complex_two] at hne ⊢
    refine ⟨by change True; trivial, ?_⟩
    unfold ComplexFunctions.sqrt
    apply Complex.cpow_ne_zero_iff.mpr
    left
    intro h0
    apply hne
    linear_combination -h0

end OSR.Rubi
