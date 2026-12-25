module

public import OSR.HeadSemantics
public import OSR.Toolkit.RubiProvenance
public import OSR.Toolkit.Statements

@[expose] public section
noncomputable section

/-! # Rubi section 3.1.4: variants for ℝ

The logarithms in the results of integrations by parts are taken of absolute values, so that they have a real
value wherever the integrand has one.  In `rule21_nondegenerate` the power of
`1 + e1 e2 x ^ 2/(d1 d2)` is real because `d1 d2 > 0` or the exponent is an integer. -/

namespace OSR.Rubi

section
open OSR OSR.Calculus

/-- Rubi 4.17.3.0, 3.1.4 #6 with the logarithm of an absolute value. -/
def rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionRealForm : CalculusRule where
  id := "integration.rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionRealForm"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:3 Logarithms/3.1.4 (f x)^m (d+e x^r)^q (a+b log(c x^n))^p.m:6"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "r")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "f") (.var "m")) (.app1 .ln (.app1 .abs (.app2 .add (.int (1)) (.app2 .mul (.app2 .mul (.var "e") (.pow (.var "x") (.var "r"))) (.pow (.var "d") (.int (-1)))))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))) (.pow (.app2 .mul (.var "e") (.var "r")) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "f") (.var "m"))) (.var "n")) (.var "p")) (.pow (.app2 .mul (.var "e") (.var "r")) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app1 .ln (.app1 .abs (.app2 .add (.int (1)) (.app2 .mul (.app2 .mul (.var "e") (.pow (.var "x") (.var "r"))) (.pow (.var "d") (.int (-1))))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int (1)))))) (.pow (.var "x") (.int (-1)))))]
  conditions := [.eq (.var "m") (.app2 .add (.var "r") (.app2 .mul (.int (-1)) (.int 1))),
    .or (.int (.var "m")) (.gt (.var "f") (.int 0)),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "r") (.int 0)]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n", "p", "r"]
  priority := 2836
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "3 Logarithms/3.1.4 (f x)^m (d+e x^r)^q (a+b log(c x^n))^p.m#6", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

/-- The heads `rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionRealForm` uses, with their registered meanings. -/
noncomputable def rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionRealForm.heads : List HeadSemantics := []

/-- Rubi 4.17.3.0, 3.1.5 #7 with the logarithm of an absolute value. -/
def rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionCopyFrom03_01_05RealForm : CalculusRule where
  id := "integration.rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionCopyFrom03_01_05RealForm"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m:7"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "r")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "f") (.var "m")) (.app1 .ln (.app1 .abs (.app2 .add (.int (1)) (.app2 .mul (.app2 .mul (.var "e") (.pow (.var "x") (.var "r"))) (.pow (.var "d") (.int (-1)))))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))) (.pow (.app2 .mul (.var "e") (.var "r")) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "f") (.var "m"))) (.var "n")) (.var "p")) (.pow (.app2 .mul (.var "e") (.var "r")) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app1 .ln (.app1 .abs (.app2 .add (.int (1)) (.app2 .mul (.app2 .mul (.var "e") (.pow (.var "x") (.var "r"))) (.pow (.var "d") (.int (-1))))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int (1)))))) (.pow (.var "x") (.int (-1)))))]
  conditions := [.eq (.var "m") (.app2 .add (.var "r") (.app2 .mul (.int (-1)) (.int 1))),
    .or (.int (.var "m")) (.gt (.var "f") (.int 0)),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "r") (.int 0)]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n", "p", "r"]
  priority := 2866
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m#7", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

/-- The heads `rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionCopyFrom03_01_05RealForm` uses, with their registered meanings. -/
noncomputable def rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionCopyFrom03_01_05RealForm.heads : List HeadSemantics := []

/-- RUBI 3.1.4 #4 with the logarithm of an absolute value. -/
def rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionListCopyRealForm : CalculusRule where
  id := "integration.rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionListCopyRealForm"; legacyId := some "rubi:3 Logarithms/3.1.4 (f x)^m (d+e x^r)^q (a+b log(c x^n))^p:4"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "r")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "f") (.var "m")) (.app1 .ln (.app1 .abs (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.pow (.var "x") (.var "r"))) (.pow (.var "d") (.int (-1)))))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))) (.pow (.app2 .mul (.var "e") (.var "r")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "f") (.var "m"))) (.var "n")) (.var "p")) (.pow (.app2 .mul (.var "e") (.var "r")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app1 .ln (.app1 .abs (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.pow (.var "x") (.var "r"))) (.pow (.var "d") (.int (-1))))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.var "x") (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n", "r", "p"]
  conditions := [.eq (.var "m") (.app2 .add (.var "r") (.app2 .mul (.int (-1)) (.int 1))),
    .or (.int (.var "m")) (.gt (.var "f") (.int 0)),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "r") (.int 0)]
  priority := 18343
  description := "RUBI 3.1.4 #4"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.1.4 (f x)^m (d+e x^r)^q (a+b log(c x^n))^p:4" "3 Logarithms/3.1.4 (f x)^m (d+e x^r)^q (a+b log(c x^n))^p.m#4"

/-- The heads `rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionListCopyRealForm` uses, with their registered meanings. -/
noncomputable def rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionListCopyRealForm.heads : List HeadSemantics := []

/-- RUBI 3.1.5 #5 with the logarithm of an absolute value. -/
def rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionCopyFrom03_01_05Rule5RealForm : CalculusRule where
  id := "integration.rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionCopyFrom03_01_05Rule5RealForm"; legacyId := some "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:5"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "r")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "f") (.var "m")) (.app1 .ln (.app1 .abs (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.pow (.var "x") (.var "r"))) (.pow (.var "d") (.int (-1)))))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))) (.pow (.app2 .mul (.var "e") (.var "r")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "f") (.var "m"))) (.var "n")) (.var "p")) (.pow (.app2 .mul (.var "e") (.var "r")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app1 .ln (.app1 .abs (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.pow (.var "x") (.var "r"))) (.pow (.var "d") (.int (-1))))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.var "x") (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n", "r", "p"]
  conditions := [.eq (.var "m") (.app2 .add (.var "r") (.app2 .mul (.int (-1)) (.int 1))),
    .or (.int (.var "m")) (.gt (.var "f") (.int 0)),
    .ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "r") (.int 0)]
  priority := 18324
  description := "RUBI 3.1.5 #5"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:5" "3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m#5"

/-- The heads `rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionCopyFrom03_01_05Rule5RealForm` uses, with their registered meanings. -/
noncomputable def rubi03_01_04Rule006XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialReductionCopyFrom03_01_05Rule5RealForm.heads : List HeadSemantics := []

/-- RUBI 3.1.4 #8 with the logarithm of an absolute value. -/
def rubi03_01_04Rule013PowerOfLinearInLogOfXPowerOverProductOfXAndBinomialReductionRealForm : CalculusRule where
  id := "integration.rubi03_01_04Rule013PowerOfLinearInLogOfXPowerOverProductOfXAndBinomialReductionRealForm"; legacyId := some "rubi:3 Logarithms/3.1.4 (f x)^m (d+e x^r)^q (a+b log(c x^n))^p:8"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")) (.pow (.app2 .mul (.var "x") (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "r"))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .ln (.app1 .abs (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.app2 .mul (.var "e") (.pow (.var "x") (.var "r"))) (.int (-1)))))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))) (.pow (.app2 .mul (.var "d") (.var "r")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.pow (.app2 .mul (.var "d") (.var "r")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app1 .ln (.app1 .abs (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.app2 .mul (.var "e") (.pow (.var "x") (.var "r"))) (.int (-1))))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.var "x") (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "n", "r", "p"]
  conditions := [.ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "r") (.int 0)]
  priority := 940
  description := "RUBI 3.1.4 #8"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.1.4 (f x)^m (d+e x^r)^q (a+b log(c x^n))^p:8" "3 Logarithms/3.1.4 (f x)^m (d+e x^r)^q (a+b log(c x^n))^p.m#8"

/-- The heads `rubi03_01_04Rule013PowerOfLinearInLogOfXPowerOverProductOfXAndBinomialReductionRealForm` uses, with their registered meanings. -/
noncomputable def rubi03_01_04Rule013PowerOfLinearInLogOfXPowerOverProductOfXAndBinomialReductionRealForm.heads : List HeadSemantics := []

/-- RUBI 3.1.5 #14 with the logarithm of an absolute value. -/
def rubi03_01_04Rule013PowerOfLinearInLogOfXPowerOverProductOfXAndBinomialReductionCopyFrom03_01_05RealForm : CalculusRule where
  id := "integration.rubi03_01_04Rule013PowerOfLinearInLogOfXPowerOverProductOfXAndBinomialReductionCopyFrom03_01_05RealForm"; legacyId := some "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:14"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")) (.pow (.app2 .mul (.var "x") (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "r"))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .ln (.app1 .abs (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.app2 .mul (.var "e") (.pow (.var "x") (.var "r"))) (.int (-1)))))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))) (.pow (.app2 .mul (.var "d") (.var "r")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.pow (.app2 .mul (.var "d") (.var "r")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app1 .ln (.app1 .abs (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.app2 .mul (.var "e") (.pow (.var "x") (.var "r"))) (.int (-1))))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.var "x") (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "n", "r", "p"]
  conditions := [.ne (.var "c") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "r") (.int 0)]
  priority := 960
  description := "RUBI 3.1.5 #14"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:14" "3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m#14"

/-- The heads `rubi03_01_04Rule013PowerOfLinearInLogOfXPowerOverProductOfXAndBinomialReductionCopyFrom03_01_05RealForm` uses, with their registered meanings. -/
noncomputable def rubi03_01_04Rule013PowerOfLinearInLogOfXPowerOverProductOfXAndBinomialReductionCopyFrom03_01_05RealForm.heads : List HeadSemantics := []

/-- RUBI 3.1.4 #15 for `q ∈ ℤ` or `d1 d2 > 0`. -/
def rubi03_01_04Rule021XPowerTimesTwoLinearPowersTimesLinearInLogOfXPowerRewritingNondegenerate : CalculusRule where
  id := "integration.rubi03_01_04Rule021XPowerTimesTwoLinearPowersTimesLinearInLogOfXPowerRewritingNondegenerate"; legacyId := some "rubi:3 Logarithms/3.1.4 (f x)^m (d+e x^r)^q (a+b log(c x^n))^p:15"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "d1") (.app2 .mul (.var "e1") (.var "x"))) (.var "q"))) (.pow (.app2 .add (.var "d2") (.app2 .mul (.var "e2") (.var "x"))) (.var "q"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d1") (.app2 .mul (.var "e1") (.var "x"))) (.var "q")) (.pow (.app2 .add (.var "d2") (.app2 .mul (.var "e2") (.var "x"))) (.var "q"))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.var "e1") (.var "e2")) (.pow (.app2 .mul (.var "d1") (.var "d2")) (.int (-1)))) (.pow (.var "x") (.int 2)))) (.var "q")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.var "e1") (.var "e2")) (.pow (.app2 .mul (.var "d1") (.var "d2")) (.int (-1)))) (.pow (.var "x") (.int 2)))) (.var "q"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))))]
  independent := ["m", "d1", "e1", "q", "d2", "e2", "a", "b", "c", "n"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "d2") (.var "e1")) (.app2 .mul (.var "d1") (.var "e2"))) (.int 0),
    .ne (.var "d1") (.int 0),
    .ne (.var "d2") (.int 0),
    .ne (.var "e1") (.int 0),
    .or (.int (.var "q")) (.gt (.app2 .mul (.var "d1") (.var "d2")) (.int 0))]
  priority := 203489
  description := "RUBI 3.1.4 #15"
  provenance := _root_.OSR.Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.1.4 (f x)^m (d+e x^r)^q (a+b log(c x^n))^p:15" "3 Logarithms/3.1.4 (f x)^m (d+e x^r)^q (a+b log(c x^n))^p.m#15"

/-- The heads `rubi03_01_04Rule021XPowerTimesTwoLinearPowersTimesLinearInLogOfXPowerRewritingNondegenerate` uses, with their registered meanings. -/
noncomputable def rubi03_01_04Rule021XPowerTimesTwoLinearPowersTimesLinearInLogOfXPowerRewritingNondegenerate.heads : List HeadSemantics := []

end

end OSR.Rubi
