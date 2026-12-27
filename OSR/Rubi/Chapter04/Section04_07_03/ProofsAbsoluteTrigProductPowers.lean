module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_03.StatedRules001To024
public import OSR.Toolkit.RealTrigProductPowers
import OSR.FractionalPower.PrincipalValues.Transfer

/-! # Products of trigonometric powers on the full real source domain. -/

@[expose] public section
noncomputable section

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- Combine the powers on absolute sine and cosine bases, carrying `u` unchanged. -/
def rubi04_07_03Rule003FunctionTimesTanPowerTimesSecPowerRewritingAbsoluteBases : CalculusRule :=
  trigProductReduction rubi04_07_03Rule003FunctionTimesTanPowerTimesSecPowerRewriting .tan .sec (.fn "u" (.args [.var "x"]))

def rubi04_07_03Rule003FunctionTimesTanPowerTimesSecPowerRewritingAbsoluteBases.heads : List HeadSemantics := []

theorem rubi04_07_03Rule003FunctionTimesTanPowerTimesSecPowerRewritingAbsoluteBases_holds_real :
    rubi04_07_03Rule003FunctionTimesTanPowerTimesSecPowerRewritingAbsoluteBases.HoldsForAllExponentsWithHeads rubi04_07_03Rule003FunctionTimesTanPowerTimesSecPowerRewritingAbsoluteBases.heads .real := .of_off_all_cuts_real <|
  trigProductReduction_holds _ .tan .sec _ (Or.inl rfl) rfl rfl rfl (by decide)

theorem rubi04_07_03Rule003FunctionTimesTanPowerTimesSecPowerRewritingAbsoluteBases_instance : TrigProductExample rubi04_07_03Rule003FunctionTimesTanPowerTimesSecPowerRewritingAbsoluteBases :=
  trigProductExample _ .tan .sec (Or.inl rfl) rfl rfl

/-- Combine the powers on absolute sine and cosine bases, carrying `u` unchanged. -/
def rubi04_07_03Rule004FunctionTimesTanPowerTimesCscPowerRewritingAbsoluteBases : CalculusRule :=
  trigProductReduction rubi04_07_03Rule004FunctionTimesTanPowerTimesCscPowerRewriting .tan .csc (.fn "u" (.args [.var "x"]))

def rubi04_07_03Rule004FunctionTimesTanPowerTimesCscPowerRewritingAbsoluteBases.heads : List HeadSemantics := []

theorem rubi04_07_03Rule004FunctionTimesTanPowerTimesCscPowerRewritingAbsoluteBases_holds_real :
    rubi04_07_03Rule004FunctionTimesTanPowerTimesCscPowerRewritingAbsoluteBases.HoldsForAllExponentsWithHeads rubi04_07_03Rule004FunctionTimesTanPowerTimesCscPowerRewritingAbsoluteBases.heads .real := .of_off_all_cuts_real <|
  trigProductReduction_holds _ .tan .csc _ (Or.inl rfl) rfl rfl rfl (by decide)

theorem rubi04_07_03Rule004FunctionTimesTanPowerTimesCscPowerRewritingAbsoluteBases_instance : TrigProductExample rubi04_07_03Rule004FunctionTimesTanPowerTimesCscPowerRewritingAbsoluteBases :=
  trigProductExample _ .tan .csc (Or.inl rfl) rfl rfl

/-- Combine the powers on absolute sine and cosine bases, carrying `u` unchanged. -/
def rubi04_07_03Rule005FunctionTimesCotPowerTimesSecPowerRewritingAbsoluteBases : CalculusRule :=
  trigProductReduction rubi04_07_03Rule005FunctionTimesCotPowerTimesSecPowerRewriting .cot .sec (.fn "u" (.args [.var "x"]))

def rubi04_07_03Rule005FunctionTimesCotPowerTimesSecPowerRewritingAbsoluteBases.heads : List HeadSemantics := []

theorem rubi04_07_03Rule005FunctionTimesCotPowerTimesSecPowerRewritingAbsoluteBases_holds_real :
    rubi04_07_03Rule005FunctionTimesCotPowerTimesSecPowerRewritingAbsoluteBases.HoldsForAllExponentsWithHeads rubi04_07_03Rule005FunctionTimesCotPowerTimesSecPowerRewritingAbsoluteBases.heads .real := .of_off_all_cuts_real <|
  trigProductReduction_holds _ .cot .sec _ (Or.inr rfl) rfl rfl rfl (by decide)

theorem rubi04_07_03Rule005FunctionTimesCotPowerTimesSecPowerRewritingAbsoluteBases_instance : TrigProductExample rubi04_07_03Rule005FunctionTimesCotPowerTimesSecPowerRewritingAbsoluteBases :=
  trigProductExample _ .cot .sec (Or.inr rfl) rfl rfl

/-- Combine the powers on absolute sine and cosine bases, carrying `u` unchanged. -/
def rubi04_07_03Rule006FunctionTimesCotPowerTimesCscPowerRewritingAbsoluteBases : CalculusRule :=
  trigProductReduction rubi04_07_03Rule006FunctionTimesCotPowerTimesCscPowerRewriting .cot .csc (.fn "u" (.args [.var "x"]))

def rubi04_07_03Rule006FunctionTimesCotPowerTimesCscPowerRewritingAbsoluteBases.heads : List HeadSemantics := []

theorem rubi04_07_03Rule006FunctionTimesCotPowerTimesCscPowerRewritingAbsoluteBases_holds_real :
    rubi04_07_03Rule006FunctionTimesCotPowerTimesCscPowerRewritingAbsoluteBases.HoldsForAllExponentsWithHeads rubi04_07_03Rule006FunctionTimesCotPowerTimesCscPowerRewritingAbsoluteBases.heads .real := .of_off_all_cuts_real <|
  trigProductReduction_holds _ .cot .csc _ (Or.inr rfl) rfl rfl rfl (by decide)

theorem rubi04_07_03Rule006FunctionTimesCotPowerTimesCscPowerRewritingAbsoluteBases_instance : TrigProductExample rubi04_07_03Rule006FunctionTimesCotPowerTimesCscPowerRewritingAbsoluteBases :=
  trigProductExample _ .cot .csc (Or.inr rfl) rfl rfl

end OSR.Rubi
