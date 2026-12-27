module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_02.StatedRules001To019
public import OSR.Toolkit.RealTrigProductPowers
import OSR.FractionalPower.PrincipalValues.Transfer

/-! # Products of trigonometric powers on the full real source domain. -/

@[expose] public section
noncomputable section

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- Combine the powers on absolute sine and cosine bases, carrying `u` unchanged. -/
def rubi04_07_02Rule001FunctionTimesCotPowerTimesTanPowerRewritingAbsoluteBases : CalculusRule :=
  trigProductReduction rubi04_07_02Rule001FunctionTimesCotPowerTimesTanPowerRewriting .cot .tan (.fn "u" (.args [.var "x"]))

def rubi04_07_02Rule001FunctionTimesCotPowerTimesTanPowerRewritingAbsoluteBases.heads : List HeadSemantics := []

theorem rubi04_07_02Rule001FunctionTimesCotPowerTimesTanPowerRewritingAbsoluteBases_holds_real :
    rubi04_07_02Rule001FunctionTimesCotPowerTimesTanPowerRewritingAbsoluteBases.HoldsForAllExponentsWithHeads rubi04_07_02Rule001FunctionTimesCotPowerTimesTanPowerRewritingAbsoluteBases.heads .real := .of_off_all_cuts_real <|
  trigProductReduction_holds _ .cot .tan _ (Or.inr rfl) rfl rfl rfl (by decide)

theorem rubi04_07_02Rule001FunctionTimesCotPowerTimesTanPowerRewritingAbsoluteBases_instance : TrigProductExample rubi04_07_02Rule001FunctionTimesCotPowerTimesTanPowerRewritingAbsoluteBases :=
  trigProductExample _ .cot .tan (Or.inr rfl) rfl rfl

/-- Combine the powers on absolute sine and cosine bases, carrying `u` unchanged. -/
def rubi04_07_02Rule002FunctionTimesTanPowerTimesCosPowerRewritingAbsoluteBases : CalculusRule :=
  trigProductReduction rubi04_07_02Rule002FunctionTimesTanPowerTimesCosPowerRewriting .tan .cos (.fn "u" (.args [.var "x"]))

def rubi04_07_02Rule002FunctionTimesTanPowerTimesCosPowerRewritingAbsoluteBases.heads : List HeadSemantics := []

theorem rubi04_07_02Rule002FunctionTimesTanPowerTimesCosPowerRewritingAbsoluteBases_holds_real :
    rubi04_07_02Rule002FunctionTimesTanPowerTimesCosPowerRewritingAbsoluteBases.HoldsForAllExponentsWithHeads rubi04_07_02Rule002FunctionTimesTanPowerTimesCosPowerRewritingAbsoluteBases.heads .real := .of_off_all_cuts_real <|
  trigProductReduction_holds _ .tan .cos _ (Or.inl rfl) rfl rfl rfl (by decide)

theorem rubi04_07_02Rule002FunctionTimesTanPowerTimesCosPowerRewritingAbsoluteBases_instance : TrigProductExample rubi04_07_02Rule002FunctionTimesTanPowerTimesCosPowerRewritingAbsoluteBases :=
  trigProductExample _ .tan .cos (Or.inl rfl) rfl rfl

end OSR.Rubi
