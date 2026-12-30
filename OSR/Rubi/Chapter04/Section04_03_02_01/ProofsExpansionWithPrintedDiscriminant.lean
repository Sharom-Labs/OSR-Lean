module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_02_01.StatedRule009AndUnreleasedRule057
import OSR.Rubi.Chapter04.Section04_03_02_01.ProofsIntegrandIdentities
import OSR.Rubi.Chapter04.Section04_03_02_01.ProofsWithPrincipalValues
import OSR.Toolkit.ComplexSquareRoots

@[expose] public section

/-! The archive expansion needs only its printed nonzero sum-of-squares test. -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

def rubi04_03_02_01UnreleasedRule057LinearInTanOverSqrtOfLinearInTanExpansionWithPrintedDiscriminant : CalculusRule :=
  { rubi04_03_02_01UnreleasedRule057LinearInTanOverSqrtOfLinearInTanExpansion with
    id := rubi04_03_02_01UnreleasedRule057LinearInTanOverSqrtOfLinearInTanExpansion.id ++ "WithPrintedDiscriminant"
    conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)] }

theorem rubi04_03_02_01UnreleasedRule057LinearInTanOverSqrtOfLinearInTanExpansionWithPrintedDiscriminant_holds_real : rubi04_03_02_01UnreleasedRule057LinearInTanOverSqrtOfLinearInTanExpansionWithPrintedDiscriminant.HoldsForAllExponents .real := by
  intro env hc
  apply rubi04_03_02_01UnreleasedRule057LinearInTanOverSqrtOfLinearInTanExpansion_holds_real env
  intro c hm
  simp only [rubi04_03_02_01UnreleasedRule057LinearInTanOverSqrtOfLinearInTanExpansion, List.mem_singleton] at hm
  subst c
  have hab : env "a" ^ 2 + env "b" ^ 2 ≠ 0 := by
    simpa [evalWithPowers, FieldInterpretation.real, PowerExtension.real, Real.rpow_natCast] using
      (hc _ List.mem_cons_self).2.2
  have hp : 0 < env "a" ^ 2 + env "b" ^ 2 := lt_of_le_of_ne (by positivity) hab.symm
  norm_num [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.real,
    PowerExtension.real, intValue?_eq_some_iff, Real.rpow_natCast, hp.le, (Real.sqrt_pos.2 hp).ne']

theorem rubi04_03_02_01UnreleasedRule057LinearInTanOverSqrtOfLinearInTanExpansionWithPrintedDiscriminant_holds_complex : rubi04_03_02_01UnreleasedRule057LinearInTanOverSqrtOfLinearInTanExpansionWithPrintedDiscriminant.HoldsForAllExponents .complex := by
  intro env hc
  apply rubi04_03_02_01UnreleasedRule057LinearInTanOverSqrtOfLinearInTanExpansion_holds_complex env
  intro c hm
  simp only [rubi04_03_02_01UnreleasedRule057LinearInTanOverSqrtOfLinearInTanExpansion, List.mem_singleton] at hm
  subst c
  have hab : env "a" ^ 2 + env "b" ^ 2 ≠ 0 := by
    simpa [evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, Complex.cpow_natCast] using
      (hc _ List.mem_cons_self).2.2
  norm_num [ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, FieldInterpretation.complex,
    PowerExtension.complex, PrincipalDomain.complex, Complex.cpow_natCast, Complex.mem_slitPlane_iff,
    Expr.variesWith, Expr.varList, List.any_nil, intValue?_eq_some_iff, complex_sqrt_eq_zero, hab]

end OSR.Rubi
