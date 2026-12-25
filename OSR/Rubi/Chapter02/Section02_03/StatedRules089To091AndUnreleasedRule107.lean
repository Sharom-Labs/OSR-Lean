module

public import OSR.Heads.Polynomial
public import OSR.Rubi.Stated.Common
public import OSR.Toolkit.Statements
import OSR.IntegrationFindings

@[expose] public section
noncomputable section

/-! # Rubi section 2.3: rules with a power of `d + e x` in front of the integral, over ℝ

Over ℝ the results have a value for negative `d + e x` only if the exponent of `d + e x` is an integer. -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 2.3 #74, where the power of `d + e x` has a value over ℝ. -/
def rubi02_03Rule089ExpOfSquareOfLinearInLogOfLinearPowerRewritingNondegenerate : CalculusRule where
  id := "integration.rubi02_03Rule089ExpOfSquareOfLinearInLogOfLinearPowerRewritingNondegenerate"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:74"
  shape := .antiderivRec; x := "x"
  body := (.pow (.var "F") (.app2 .mul (.var "f") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.int 2))))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.var "f")) (.app1 .ln (.var "F")))) (.pow (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.var "f")) (.var "n")) (.app1 .ln (.var "F")))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.var "f")) (.var "n")) (.app1 .ln (.var "F")))) (.pow (.var "F") (.app2 .add (.app2 .mul (.pow (.var "a") (.int 2)) (.var "f")) (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "f")) (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))) (.int 2)))))))]
  independent := ["F", "f", "a", "b", "c", "d", "e", "n"]
  conditions := [.ne (.var "c") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0),
    .defined (.app1 .ln (.var "F")),
    .or (.or (.nint (.var "n")) (.int (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.var "f")) (.var "n")) (.app1 .ln (.var "F"))))) (.gt (.var "c") (.int 0)),
    .or (.int (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.var "f")) (.var "n")) (.app1 .ln (.var "F")))) (.nint (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))))]
  priority := 203397
  description := "RUBI 2.3 #74"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:2 Exponentials/2.3 Miscellaneous exponentials:74" "2 Exponentials/2.3 Miscellaneous exponentials.m#74"

/-- The heads `rubi02_03Rule089ExpOfSquareOfLinearInLogOfLinearPowerRewritingNondegenerate` uses, with their registered meanings. -/
noncomputable def rubi02_03Rule089ExpOfSquareOfLinearInLogOfLinearPowerRewritingNondegenerate.heads : List HeadSemantics := []

/-- RUBI 2.3 #76, where the power of `d + e x` has a value over ℝ. -/
def rubi02_03Rule091LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerRewritingNondegenerate : CalculusRule where
  id := "integration.rubi02_03Rule091LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerRewritingNondegenerate"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:76"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "m")) (.pow (.var "F") (.app2 .mul (.var "f") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.int 2)))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "m")) (.pow (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.var "f")) (.app1 .ln (.var "F"))))) (.pow (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.var "f")) (.var "n")) (.app1 .ln (.var "F"))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.var "f")) (.var "n")) (.app1 .ln (.var "F"))))) (.pow (.var "F") (.app2 .add (.app2 .mul (.pow (.var "a") (.int 2)) (.var "f")) (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "f")) (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))) (.int 2)))))))]
  independent := ["F", "a", "b", "c", "d", "e", "f", "g", "h", "m", "n"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "e") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "h"))) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "h") (.int 0),
    .ne (.var "n") (.int 0),
    .defined (.app1 .ln (.var "F")),
    .or (.or (.int (.var "m")) (.gt (.app2 .mul (.var "h") (.pow (.var "e") (.int (-1)))) (.int 0))) (.int (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.var "f")) (.var "n")) (.app1 .ln (.var "F"))))),
    .or (.or (.or (.nint (.var "m")) (.nint (.var "n"))) (.int (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.var "f")) (.var "n")) (.app1 .ln (.var "F")))))) (.gt (.var "c") (.int 0)),
    .or (.or (.nint (.var "m")) (.int (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.var "f")) (.var "n")) (.app1 .ln (.var "F")))))) (.nint (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))))]
  priority := 3690
  description := "RUBI 2.3 #76"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:2 Exponentials/2.3 Miscellaneous exponentials:76" "2 Exponentials/2.3 Miscellaneous exponentials.m#76"

/-- The heads `rubi02_03Rule091LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerRewritingNondegenerate` uses, with their registered meanings. -/
noncomputable def rubi02_03Rule091LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerRewritingNondegenerate.heads : List HeadSemantics := []

/-- RUBI 2.3 #107, where the power of `d + e x` has a value over ℝ. -/
def rubi02_03UnreleasedRule107PolynomialTimesLinearPowerTimesExpRewritingNondegenerate : CalculusRule where
  id := "integration.rubi02_03UnreleasedRule107PolynomialTimesLinearPowerTimesExpRewritingNondegenerate"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:107"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "w" (.args [(.var "x")])) (.pow (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "k")) (.var "m"))) (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))))))
  result := (.app2 .mul (.app2 .mul (.pow (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "k")) (.var "m")) (.pow (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "k") (.var "m"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "w" (.args [(.var "x")])) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "k") (.var "m")))) (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x")))))))]
  independent := ["d", "e", "k", "m", "F", "c", "v0", "v1"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "w" (.args [(.var "x")]))]) (.args []),
    .ne (.var "e") (.int 0),
    .ne (.var "v1") (.int 0),
    .nint (.var "m"),
    .or (.nint (.app2 .mul (.var "k") (.pow (.int 2) (.int (-1))))) (.int (.app2 .mul (.var "k") (.var "m")))]
  priority := 203431
  description := "RUBI 2.3 #107"
  provenance := migratedListProvenance "rubi:2 Exponentials/2.3 Miscellaneous exponentials:107" "2 Exponentials/2.3 Miscellaneous exponentials.m#107"

/-- The heads `rubi02_03UnreleasedRule107PolynomialTimesLinearPowerTimesExpRewritingNondegenerate` uses, with their registered meanings. -/
noncomputable def rubi02_03UnreleasedRule107PolynomialTimesLinearPowerTimesExpRewritingNondegenerate.heads : List HeadSemantics := [Heads.isPolynomial]

end

end OSR.Rubi
