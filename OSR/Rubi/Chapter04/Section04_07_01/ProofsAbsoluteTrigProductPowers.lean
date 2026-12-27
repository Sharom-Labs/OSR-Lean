module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_01.StatedRules001To026
public import OSR.Toolkit.RealTrigProductPowers
import OSR.FractionalPower.PrincipalValues.Transfer

/-! # Products of trigonometric powers on the full real source domain. -/

@[expose] public section
noncomputable section

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- Combine the powers on absolute sine and cosine bases, carrying `u` unchanged. -/
def rubi04_07_01Rule001FunctionTimesTanPowerTimesSinPowerRewritingAbsoluteBases : CalculusRule :=
  trigProductReduction rubi04_07_01Rule001FunctionTimesTanPowerTimesSinPowerRewriting .tan .sin (.fn "u" (.args [.var "x"]))

def rubi04_07_01Rule001FunctionTimesTanPowerTimesSinPowerRewritingAbsoluteBases.heads : List HeadSemantics := []

theorem rubi04_07_01Rule001FunctionTimesTanPowerTimesSinPowerRewritingAbsoluteBases_holds_real :
    rubi04_07_01Rule001FunctionTimesTanPowerTimesSinPowerRewritingAbsoluteBases.HoldsForAllExponentsWithHeads rubi04_07_01Rule001FunctionTimesTanPowerTimesSinPowerRewritingAbsoluteBases.heads .real := .of_off_all_cuts_real <|
  trigProductReduction_holds _ .tan .sin _ (Or.inl rfl) rfl rfl rfl (by decide)

theorem rubi04_07_01Rule001FunctionTimesTanPowerTimesSinPowerRewritingAbsoluteBases_instance : TrigProductExample rubi04_07_01Rule001FunctionTimesTanPowerTimesSinPowerRewritingAbsoluteBases :=
  trigProductExample _ .tan .sin (Or.inl rfl) rfl rfl

/-- Combine the powers on absolute sine and cosine bases, carrying `u` unchanged. -/
def rubi04_07_01Rule002FunctionTimesTanPowerTimesCosPowerRewritingAbsoluteBases : CalculusRule :=
  trigProductReduction rubi04_07_01Rule002FunctionTimesTanPowerTimesCosPowerRewriting .tan .cos (.fn "u" (.args [.var "x"]))

def rubi04_07_01Rule002FunctionTimesTanPowerTimesCosPowerRewritingAbsoluteBases.heads : List HeadSemantics := []

theorem rubi04_07_01Rule002FunctionTimesTanPowerTimesCosPowerRewritingAbsoluteBases_holds_real :
    rubi04_07_01Rule002FunctionTimesTanPowerTimesCosPowerRewritingAbsoluteBases.HoldsForAllExponentsWithHeads rubi04_07_01Rule002FunctionTimesTanPowerTimesCosPowerRewritingAbsoluteBases.heads .real := .of_off_all_cuts_real <|
  trigProductReduction_holds _ .tan .cos _ (Or.inl rfl) rfl rfl rfl (by decide)

theorem rubi04_07_01Rule002FunctionTimesTanPowerTimesCosPowerRewritingAbsoluteBases_instance : TrigProductExample rubi04_07_01Rule002FunctionTimesTanPowerTimesCosPowerRewritingAbsoluteBases :=
  trigProductExample _ .tan .cos (Or.inl rfl) rfl rfl

/-- Combine the powers on absolute sine and cosine bases, carrying `u` unchanged. -/
def rubi04_07_01Rule003FunctionTimesCotPowerTimesSinPowerRewritingAbsoluteBases : CalculusRule :=
  trigProductReduction rubi04_07_01Rule003FunctionTimesCotPowerTimesSinPowerRewriting .cot .sin (.fn "u" (.args [.var "x"]))

def rubi04_07_01Rule003FunctionTimesCotPowerTimesSinPowerRewritingAbsoluteBases.heads : List HeadSemantics := []

theorem rubi04_07_01Rule003FunctionTimesCotPowerTimesSinPowerRewritingAbsoluteBases_holds_real :
    rubi04_07_01Rule003FunctionTimesCotPowerTimesSinPowerRewritingAbsoluteBases.HoldsForAllExponentsWithHeads rubi04_07_01Rule003FunctionTimesCotPowerTimesSinPowerRewritingAbsoluteBases.heads .real := .of_off_all_cuts_real <|
  trigProductReduction_holds _ .cot .sin _ (Or.inr rfl) rfl rfl rfl (by decide)

theorem rubi04_07_01Rule003FunctionTimesCotPowerTimesSinPowerRewritingAbsoluteBases_instance : TrigProductExample rubi04_07_01Rule003FunctionTimesCotPowerTimesSinPowerRewritingAbsoluteBases :=
  trigProductExample _ .cot .sin (Or.inr rfl) rfl rfl

/-- Combine the powers on absolute sine and cosine bases, carrying `u` unchanged. -/
def rubi04_07_01Rule004FunctionTimesCotPowerTimesCosPowerRewritingAbsoluteBases : CalculusRule :=
  trigProductReduction rubi04_07_01Rule004FunctionTimesCotPowerTimesCosPowerRewriting .cot .cos (.fn "u" (.args [.var "x"]))

def rubi04_07_01Rule004FunctionTimesCotPowerTimesCosPowerRewritingAbsoluteBases.heads : List HeadSemantics := []

theorem rubi04_07_01Rule004FunctionTimesCotPowerTimesCosPowerRewritingAbsoluteBases_holds_real :
    rubi04_07_01Rule004FunctionTimesCotPowerTimesCosPowerRewritingAbsoluteBases.HoldsForAllExponentsWithHeads rubi04_07_01Rule004FunctionTimesCotPowerTimesCosPowerRewritingAbsoluteBases.heads .real := .of_off_all_cuts_real <|
  trigProductReduction_holds _ .cot .cos _ (Or.inr rfl) rfl rfl rfl (by decide)

theorem rubi04_07_01Rule004FunctionTimesCotPowerTimesCosPowerRewritingAbsoluteBases_instance : TrigProductExample rubi04_07_01Rule004FunctionTimesCotPowerTimesCosPowerRewritingAbsoluteBases :=
  trigProductExample _ .cot .cos (Or.inr rfl) rfl rfl

end OSR.Rubi
