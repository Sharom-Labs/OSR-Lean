module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter08.Section08_01.StatedRules052To069
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LogarithmSubstitution

@[expose] public section
noncomputable section

/-! # Rubi section 8.1: `F(d (a + b ln(c x ^ n))) / x` (core v2 layout, docs/core-v2.md)

RUBI's result has no integral: it is `1/n F(d (a + b ln(c x ^ n)))`, whose derivative is another
function.  With the integral, `1/n (∫ F(d (a + b y)) dy)[y = ln(c x ^ n)]`, the formula holds. -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- `F(d (a + b y))`. -/
abbrev Section08_01.functionOfLinear (y : Expr) : Expr :=
  .fn "F" (.args [(.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") y)))])

/-- `rubi08_01Rule052FunctionOfLinearInLogOfXPowerOverXClosedForm` with the integral that RUBI's result leaves out. -/
def rubi08_01Rule052FunctionOfLinearInLogOfXPowerOverXClosedFormCorrected : CalculusRule := {rubi08_01Rule052FunctionOfLinearInLogOfXPowerOverXClosedForm with
  id := rubi08_01Rule052FunctionOfLinearInLogOfXPowerOverXClosedForm.id ++ "Corrected"
  shape := .antiderivSubst
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))) (.var "I1"))
  integrals := [("I1", Section08_01.functionOfLinear (.var "x"))]
  substs := [("I1", (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))]
  conditions := [.ne (.var "c") (.int 0), .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]}

noncomputable def rubi08_01Rule052FunctionOfLinearInLogOfXPowerOverXClosedFormCorrected.heads : List HeadSemantics := []

theorem rubi08_01Rule052FunctionOfLinearInLogOfXPowerOverXClosedFormCorrected_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule052FunctionOfLinearInLogOfXPowerOverXClosedFormCorrected.heads rubi08_01Rule052FunctionOfLinearInLogOfXPowerOverXClosedFormCorrected .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_log_substitution_real (H' := Section08_01.functionOfLinear (.app1 .ln cTimesXToTheN)) (H := Section08_01.functionOfLinear (.var "x")) rfl
    (by simp [AllHeadsHaveMeaning, rubi08_01Rule052FunctionOfLinearInLogOfXPowerOverXClosedFormCorrected.heads]) (by simp [rubi08_01Rule052FunctionOfLinearInLogOfXPowerOverXClosedFormCorrected])
    fun E env v => by simp [DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers]

theorem rubi08_01Rule052FunctionOfLinearInLogOfXPowerOverXClosedFormCorrected_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule052FunctionOfLinearInLogOfXPowerOverXClosedFormCorrected.heads rubi08_01Rule052FunctionOfLinearInLogOfXPowerOverXClosedFormCorrected .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_ln_complex (H' := Section08_01.functionOfLinear (.app1 .ln cTimesXToTheN)) (H := Section08_01.functionOfLinear (.var "x")) rfl (by decide)
    (by simp [AllHeadsHaveMeaning, rubi08_01Rule052FunctionOfLinearInLogOfXPowerOverXClosedFormCorrected.heads]) (by simp [rubi08_01Rule052FunctionOfLinearInLogOfXPowerOverXClosedFormCorrected])
    (by simp [rubi08_01Rule052FunctionOfLinearInLogOfXPowerOverXClosedFormCorrected]) (by decide) (by decide)
    fun E env v => by simp [DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers]

end

end OSR.Rubi
