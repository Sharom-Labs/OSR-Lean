module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_01_04.StatedRules001To032
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.CarriedIntegrand

@[expose] public section
noncomputable section

/-! # Rubi section 3.1.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def rubi01_04_01Rule050FunctionTimesBinomialPowerRewritingCopy : CalculusRule where
  id := "integration.release4173_1_4_1_r50"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.4 Miscellaneous/1.4.1 Algebraic function simplification.m:50"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.var "u") (.pow (.app2 .mul (.var "c") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "q"))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "q"))) (.var "p")) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "p") (.var "q"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.var "u") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "p") (.var "q")))))]
  conditions := [.ge (.var "a") (.int (0))]
  independent := ["a", "b", "c", "n", "p", "q", "u"]
  priority := 2081
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.4 Miscellaneous/1.4.1 Algebraic function simplification.m#50", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi01_04_01Rule067FunctionTimesPowerOfTwoBinomialPowersRewritingCopy : CalculusRule where
  id := "integration.release4173_1_4_1_r67"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.4 Miscellaneous/1.4.1 Algebraic function simplification.m:67"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.var "u") (.pow (.app2 .mul (.app2 .mul (.var "e") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "r"))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.var "e") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "r"))) (.var "p")) (.pow (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "p") (.var "q"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "p") (.var "r")))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.var "u") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "p") (.var "q")))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "p") (.var "r")))))]
  conditions := []
  independent := ["a", "b", "c", "d", "e", "n", "p", "q", "r", "u"]
  priority := 2095
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.4 Miscellaneous/1.4.1 Algebraic function simplification.m#67", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi01_04_01Rule077FunctionTimesTwoBinomialPowersRewritingCopy : CalculusRule where
  id := "integration.release4173_1_4_1_r77"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.4 Miscellaneous/1.4.1 Algebraic function simplification.m:77"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.var "u") (.pow (.app2 .mul (.var "e") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "r"))) (.var "p"))) (.pow (.app2 .mul (.var "f") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "s"))) (.var "q")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "r"))) (.var "p")) (.pow (.app2 .mul (.var "f") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "s"))) (.var "q"))) (.pow (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "p") (.var "r"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "q") (.var "s")))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.var "u") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "p") (.var "r")))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "q") (.var "s")))))]
  conditions := []
  independent := ["a", "b", "c", "d", "e", "f", "n", "p", "q", "r", "s", "u"]
  priority := 2105
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.4 Miscellaneous/1.4.1 Algebraic function simplification.m#77", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi01_04_03Rule033TwoPolynomialPowersTimesSqrtOfSumOfXPowerAndSqrtQuarticBinomialExpansionCopy : CalculusRule where
  id := "integration.release4173_1_4_3_r33"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.4 Miscellaneous/1.4.3 Miscellaneous algebraic functions.m:33"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.app2 .root (.app2 .add (.app2 .mul (.var "b") (.pow (.var "x") (.int (2)))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "e") (.pow (.var "x") (.int (4))))) (.int (2)))) (.int (2)))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "e") (.pow (.var "x") (.int (4))))) (.int (2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.int (1)) (.app2 .mul (.int (-1)) (.var "ImaginaryI"))) (.pow (.int (2)) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .add (.int (1)) (.var "ImaginaryI")) (.pow (.int (2)) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app2 .root (.app2 .add (.app2 .root (.var "a") (.int (2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "ImaginaryI")) (.var "b")) (.pow (.var "x") (.int (2))))) (.int (2))) (.int (-1))))), ("I2", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app2 .root (.app2 .add (.app2 .root (.var "a") (.int (2))) (.app2 .mul (.app2 .mul (.var "ImaginaryI") (.var "b")) (.pow (.var "x") (.int (2))))) (.int (2))) (.int (-1)))))]
  conditions := [.eq (.var "e") (.pow (.var "b") (.int (2))), .gt (.var "a") (.int (0))]
  independent := ["ImaginaryI", "a", "b", "c", "d", "e", "m"]
  priority := 2618
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.4 Miscellaneous/1.4.3 Miscellaneous algebraic functions.m#33", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi03_01_04Rule032TwoLinearPowersTimesPowerOfLinearInLogOfXPowerReductionCopy : CalculusRule where
  id := "integration.release4173_3_1_4_r32"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:3 Logarithms/3.1.4 (f x)^m (d+e x^r)^q (a+b log(c x^n))^p.m:32"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.app2 .add (.var "m") (.int (1)))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "q") (.int (1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))) (.pow (.app2 .mul (.app2 .add (.var "q") (.int (1))) (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g")))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.pow (.app2 .mul (.app2 .add (.var "q") (.int (1))) (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g")))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.app2 .add (.var "m") (.int (1)))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "q") (.int (1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int (1)))))) (.pow (.var "x") (.int (-1)))))]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int (0)), .eq (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int (2))) (.int (0)), .int (.var "p"), .gt (.var "p") (.int (0)), .gt (.int (-1)) (.var "q")]
  independent := ["a", "b", "c", "d", "e", "f", "g", "m", "n", "p", "q"]
  priority := 2859
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "3 Logarithms/3.1.4 (f x)^m (d+e x^r)^q (a+b log(c x^n))^p.m#32", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionCopy : CalculusRule where
  id := "integration.release4173_3_1_5_r34"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m:34"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "r")))))) (.var "q")))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "r")))))) (.var "q"))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "e") (.var "q")) (.var "r")) (.var "I1")))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "r")))))) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int (1))))))), ("I2", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int (1))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "r")))))) (.var "q"))))]
  conditions := [.int (.var "p"), .gt (.var "p") (.int (0)), .int (.var "q"), .gt (.var "q") (.int (0))]
  independent := ["a", "b", "c", "d", "e", "f", "n", "p", "q", "r"]
  priority := 2892
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m#34", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReductionCopy : CalculusRule where
  id := "integration.release4173_3_1_5_r39"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m:39"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "r")))))) (.var "q")))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.app2 .add (.var "m") (.int (1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "r")))))) (.var "q"))) (.pow (.app2 .mul (.var "g") (.app2 .add (.var "m") (.int (1)))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "e") (.var "q")) (.var "r")) (.pow (.app2 .add (.var "m") (.int (1))) (.int (-1)))) (.var "I1")))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.pow (.app2 .add (.var "m") (.int (1))) (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "r")))))) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int (1))))))), ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int (1)))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "r")))))) (.var "q"))))]
  conditions := [.int (.var "p"), .gt (.var "p") (.int (0)), .int (.var "q"), .gt (.var "q") (.int (0)), .ne (.var "m") (.int (-1))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "m", "n", "p", "q", "r"]
  priority := 2897
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m#39", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi09_03Rule065FunctionTimesTwoBinomialPowersRewritingCopy : CalculusRule where
  id := "integration.release4173_9_3_r65"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:9 Miscellaneous/9.3 Miscellaneous integration rules.m:65"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.var "u") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "m")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "m")))) (.var "p")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.pow (.var "x") (.app2 .mul (.var "m") (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.var "u") (.pow (.var "x") (.app2 .mul (.var "m") (.var "p")))))]
  conditions := [.eq (.app2 .add (.var "a") (.var "d")) (.int (0)), .eq (.app2 .add (.var "b") (.var "c")) (.int (0)), .eq (.app2 .add (.var "m") (.var "n")) (.int (0)), .eq (.app2 .add (.var "p") (.var "q")) (.int (0))]
  independent := ["a", "b", "c", "d", "m", "n", "p", "q", "u"]
  priority := 7372
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "9 Miscellaneous/9.3 Miscellaneous integration rules.m#65", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

end

/-! Rules whose substitution is `y = x ^ n`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi03_01_04Rule028XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi03_01_04Rule028XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitution.x rubi03_01_04Rule028XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitution.conditions rubi03_01_04Rule028XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitution.body rubi03_01_04Rule028XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitution.result
      rubi03_01_04Rule028XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitution.integrals rubi03_01_04Rule028XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitution.substs :=
  substitutionHoldsForAllExponents_power K A "n" (by decide) (fun _ hc => env_ne_zero_of_condition_ne_zero (hc _
  (List.mem_of_getElem? (i := 12) rfl)))
    fun env hc hn v hv => .mul_right (.mul_right (.pow_of_power_substitution K A hv (hc _ (List.mem_of_getElem? (i :=
    2) rfl)) hn) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.pow_eq_pow_div_of_power_substitution K A hv (hc _
    (List.mem_of_getElem? (i := 1) rfl)) hn))) (.var rfl) (by decide))) (.pow (.app2 _ (.var rfl)
    (.app2 _ (.var rfl) (.app1 _ (.app2 _ (.var rfl) .pow_eq_var_of_power_substitution)))) (.var rfl) (by decide))

theorem rubi03_01_04Rule028XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi03_01_04Rule028XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitution .real :=
  rubi03_01_04Rule028XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitution_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi03_01_04Rule028XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi03_01_04Rule028XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  rubi03_01_04Rule028XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitution_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex

end

end OSR.Rubi
