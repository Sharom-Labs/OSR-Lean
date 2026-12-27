module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Heads.BinomialSum
public import OSR.Rubi.Chapter03.Section03_03.StatedRules001To013WithPowersOfLinearInLogOfLinear
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.PowersAsBinomialSums

@[expose] public section

/-! # Explicit expansions of a fixed operand, leaving the other factors unchanged -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- Expand the affine numerator and retain the original logarithmic denominator. -/
def rubi03_03Rule011LinearPowerOverLinearInLogOfLinearPowerUnevaluatedWithBinomialNumerator : CalculusRule :=
  { rubi03_03Rule011LinearPowerOverLinearInLogOfLinearPowerUnevaluated with
    id := "integration.rubi03_03Rule011LinearPowerOverLinearInLogOfLinearPowerUnevaluatedWithBinomialNumerator"
    integrals := [("I1", (.app2 .mul (.head ⟨"osr1", "binomial_sum"⟩ (.args [(.var "f"), (.app2 .mul (.var "g") (.var "x")), (.var "q")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.int (-1)))))]
    offCutComplex := []
    description := "Expand the affine numerator and retain the original logarithmic denominator"
    conditions := [.int (.var "q"), .ge (.var "q") (.int 0)] }

noncomputable def rubi03_03Rule011LinearPowerOverLinearInLogOfLinearPowerUnevaluatedWithBinomialNumerator.heads : List HeadSemantics := [Heads.binomialSum]

theorem rubi03_03Rule011LinearPowerOverLinearInLogOfLinearPowerUnevaluatedWithBinomialNumerator_holds_real :
    rubi03_03Rule011LinearPowerOverLinearInLogOfLinearPowerUnevaluatedWithBinomialNumerator.HoldsForAllExponentsWithHeads rubi03_03Rule011LinearPowerOverLinearInLogOfLinearPowerUnevaluatedWithBinomialNumerator.heads .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_binomialSum {}

theorem rubi03_03Rule011LinearPowerOverLinearInLogOfLinearPowerUnevaluatedWithBinomialNumerator_holds_complex :
    rubi03_03Rule011LinearPowerOverLinearInLogOfLinearPowerUnevaluatedWithBinomialNumerator.HoldsForAllExponentsWithHeads rubi03_03Rule011LinearPowerOverLinearInLogOfLinearPowerUnevaluatedWithBinomialNumerator.heads .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_binomialSum {}

end OSR.Rubi
