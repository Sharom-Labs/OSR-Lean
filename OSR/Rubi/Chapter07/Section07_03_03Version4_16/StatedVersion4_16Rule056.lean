module

public import OSR.HeadSemantics
public import OSR.Toolkit.Statements
import OSR.Toolkit.PowersOfSquares

@[expose] public section

/-! # Rubi section 7.3.3: the rule 56, stated twice -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.Toolkit

/-- RUBI 7.3.6 #56 -/
def rubi07_03_03Version4_16Rule056XPowerTimesBinomialPowerTimesExpOfArccothSubstitutionCopyFrom07_03_06 : CalculusRule where
  id := "integration.rubi07_03_03Version4_16Rule056XPowerTimesBinomialPowerTimesExpOfArccothSubstitutionCopyFrom07_03_06"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent:56"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int (-1))))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1)))))))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.var "n"))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.var "n")))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "x") (.int 2))) (.pow (.pow (.var "a") (.int 2)) (.int (-1))))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))))) (.pow (.pow (.var "x") (.app2 .add (.var "m") (.int 2))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))))]
  independent := ["a", "c", "d", "p", "m", "n"]
  conditions := [.eq (.app2 .add (.var "c") (.app2 .mul (.var "a") (.var "d"))) (.int 0),
    .or (.int (.var "n")) (.gt (.var "c") (.int 0))]
  priority := 19058
  description := "RUBI 7.3.6 #56"
  provenance := provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent:56" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent.m#56"

/-- The heads `rubi07_03_03Version4_16Rule056XPowerTimesBinomialPowerTimesExpOfArccothSubstitutionCopyFrom07_03_06` uses. -/
noncomputable def rubi07_03_03Version4_16Rule056XPowerTimesBinomialPowerTimesExpOfArccothSubstitutionCopyFrom07_03_06.heads : List HeadSemantics := []

/-- RUBI 7.3.3 #56 -/
def rubi07_03_03Version4_16Rule056XPowerTimesBinomialPowerTimesExpOfArccothSubstitution : CalculusRule where
  id := "integration.rubi07_03_03Version4_16Rule056XPowerTimesBinomialPowerTimesExpOfArccothSubstitution"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent:56"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int (-1))))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1)))))))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.var "n"))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.var "n")))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "x") (.int 2))) (.pow (.pow (.var "a") (.int 2)) (.int (-1))))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))))) (.pow (.pow (.var "x") (.app2 .add (.var "m") (.int 2))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))))]
  independent := ["a", "c", "d", "p", "m", "n"]
  conditions := [.eq (.app2 .add (.var "c") (.app2 .mul (.var "a") (.var "d"))) (.int 0),
    .or (.int (.var "n")) (.gt (.var "c") (.int 0))]
  priority := 19633
  description := "RUBI 7.3.3 #56"
  provenance := provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent:56" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent.m#56"

/-- The heads `rubi07_03_03Version4_16Rule056XPowerTimesBinomialPowerTimesExpOfArccothSubstitution` uses. -/
noncomputable def rubi07_03_03Version4_16Rule056XPowerTimesBinomialPowerTimesExpOfArccothSubstitution.heads : List HeadSemantics := []

end OSR.Rubi
