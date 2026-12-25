module

public import OSR.HeadSemantics
public import OSR.Toolkit.Statements
import OSR.Toolkit.PowersOfSquares

@[expose] public section

/-! # Rubi section 7.3.6: the rules 42 and 84, with the substitution `y = ((1 + w)/(1 - w))^(n/2)` -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.Toolkit

def rubi07_03_06Rule042XPowerTimesExpOfArctanhOfLinearSubstitutionCopyFrom07_03_03 : CalculusRule where
  id := "integration.rubi07_03_06Rule042XPowerTimesExpOfArctanhOfLinearSubstitutionCopyFrom07_03_03"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent:40"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))))))
  result := (.app2 .mul (.app2 .mul (.int 4) (.pow (.app2 .mul (.app2 .mul (.var "n") (.pow (.var "b") (.app2 .add (.var "m") (.int 1)))) (.pow (.var "c") (.app2 .add (.var "m") (.int 1)))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .mul (.int 2) (.pow (.var "n") (.int (-1))))) (.pow (.app2 .add (.app2 .add (.int (-1)) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c"))) (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c"))) (.pow (.var "x") (.app2 .mul (.int 2) (.pow (.var "n") (.int (-1))))))) (.var "m"))) (.pow (.pow (.app2 .add (.int 1) (.pow (.var "x") (.app2 .mul (.int 2) (.pow (.var "n") (.int (-1)))))) (.app2 .add (.var "m") (.int 2))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.int (-1)))))]
  independent := ["a", "b", "c", "m", "n"]
  conditions := [.int (.var "m"),
    .ge (.var "n") (.int (-2)),
    .ge (.int 2) (.var "n"),
    .ne (.var "n") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 19376
  description := "RUBI 7.3.3 #40"
  provenance := provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent:40" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent.m#40"

/-- The heads `rubi07_03_06Rule042XPowerTimesExpOfArctanhOfLinearSubstitutionCopyFrom07_03_03` uses. -/
noncomputable def rubi07_03_06Rule042XPowerTimesExpOfArctanhOfLinearSubstitutionCopyFrom07_03_03.heads : List HeadSemantics := []

def rubi07_03_06Rule042XPowerTimesExpOfArctanhOfLinearSubstitution : CalculusRule where
  id := "integration.rubi07_03_06Rule042XPowerTimesExpOfArctanhOfLinearSubstitution"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent:40"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))))))
  result := (.app2 .mul (.app2 .mul (.int 4) (.pow (.app2 .mul (.app2 .mul (.var "n") (.pow (.var "b") (.app2 .add (.var "m") (.int 1)))) (.pow (.var "c") (.app2 .add (.var "m") (.int 1)))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .mul (.int 2) (.pow (.var "n") (.int (-1))))) (.pow (.app2 .add (.app2 .add (.int (-1)) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c"))) (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c"))) (.pow (.var "x") (.app2 .mul (.int 2) (.pow (.var "n") (.int (-1))))))) (.var "m"))) (.pow (.pow (.app2 .add (.int 1) (.pow (.var "x") (.app2 .mul (.int 2) (.pow (.var "n") (.int (-1)))))) (.app2 .add (.var "m") (.int 2))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.int (-1)))))]
  independent := ["a", "b", "c", "m", "n"]
  conditions := [.int (.var "m"),
    .ge (.var "n") (.int (-2)),
    .ge (.int 2) (.var "n"),
    .ne (.var "n") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 19699
  description := "RUBI 7.3.6 #40"
  provenance := provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent:40" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent.m#40"

/-- The heads `rubi07_03_06Rule042XPowerTimesExpOfArctanhOfLinearSubstitution` uses. -/
noncomputable def rubi07_03_06Rule042XPowerTimesExpOfArctanhOfLinearSubstitution.heads : List HeadSemantics := []

/-- `rubi07_03_06Rule042XPowerTimesExpOfArctanhOfLinearSubstitution` for every `n ≠ 0`, over ℝ. -/
def rubi07_03_06Rule042XPowerTimesExpOfArctanhOfLinearSubstitutionAnyExponent : CalculusRule := {rubi07_03_06Rule042XPowerTimesExpOfArctanhOfLinearSubstitution with
  id := rubi07_03_06Rule042XPowerTimesExpOfArctanhOfLinearSubstitution.id ++ "AnyExponent"
  conditions := [.int (.var "m"),
    .ne (.var "n") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]}

/-- The heads `rubi07_03_06Rule042XPowerTimesExpOfArctanhOfLinearSubstitutionAnyExponent` uses. -/
noncomputable def rubi07_03_06Rule042XPowerTimesExpOfArctanhOfLinearSubstitutionAnyExponent.heads : List HeadSemantics := []

def rubi07_03_06Rule084XPowerTimesExpOfArccothOfLinearSubstitutionCopyFrom07_03_03 : CalculusRule where
  id := "integration.rubi07_03_06Rule084XPowerTimesExpOfArccothOfLinearSubstitutionCopyFrom07_03_03"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent:78"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int (-1)))))))
  result := (.app2 .mul (.app2 .mul (.int (-4)) (.pow (.app2 .mul (.app2 .mul (.var "n") (.pow (.var "b") (.app2 .add (.var "m") (.int 1)))) (.pow (.var "c") (.app2 .add (.var "m") (.int 1)))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .mul (.int 2) (.pow (.var "n") (.int (-1))))) (.pow (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.var "a") (.var "c"))) (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c"))) (.pow (.var "x") (.app2 .mul (.int 2) (.pow (.var "n") (.int (-1))))))) (.var "m"))) (.pow (.pow (.app2 .add (.int (-1)) (.pow (.var "x") (.app2 .mul (.int 2) (.pow (.var "n") (.int (-1)))))) (.app2 .add (.var "m") (.int 2))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int (-1))))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int (-1))))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.int (-1)))))]
  independent := ["a", "b", "c", "m", "n"]
  conditions := [.int (.var "m"),
    .ge (.var "n") (.int (-2)),
    .ge (.int 2) (.var "n"),
    .ne (.var "n") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 19377
  description := "RUBI 7.3.3 #78"
  provenance := provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent:78" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.3 Exponentials of inverse hyperbolic tangent.m#78"

/-- The heads `rubi07_03_06Rule084XPowerTimesExpOfArccothOfLinearSubstitutionCopyFrom07_03_03` uses. -/
noncomputable def rubi07_03_06Rule084XPowerTimesExpOfArccothOfLinearSubstitutionCopyFrom07_03_03.heads : List HeadSemantics := []

def rubi07_03_06Rule084XPowerTimesExpOfArccothOfLinearSubstitution : CalculusRule where
  id := "integration.rubi07_03_06Rule084XPowerTimesExpOfArccothOfLinearSubstitution"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent:78"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int (-1)))))))
  result := (.app2 .mul (.app2 .mul (.int (-4)) (.pow (.app2 .mul (.app2 .mul (.var "n") (.pow (.var "b") (.app2 .add (.var "m") (.int 1)))) (.pow (.var "c") (.app2 .add (.var "m") (.int 1)))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .mul (.int 2) (.pow (.var "n") (.int (-1))))) (.pow (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.var "a") (.var "c"))) (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c"))) (.pow (.var "x") (.app2 .mul (.int 2) (.pow (.var "n") (.int (-1))))))) (.var "m"))) (.pow (.pow (.app2 .add (.int (-1)) (.pow (.var "x") (.app2 .mul (.int 2) (.pow (.var "n") (.int (-1)))))) (.app2 .add (.var "m") (.int 2))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int (-1))))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int (-1))))) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.int (-1)))))]
  independent := ["a", "b", "c", "m", "n"]
  conditions := [.int (.var "m"),
    .ge (.var "n") (.int (-2)),
    .ge (.int 2) (.var "n"),
    .ne (.var "n") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 19700
  description := "RUBI 7.3.6 #78"
  provenance := provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent:78" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.6 Exponentials of inverse hyperbolic tangent.m#78"

/-- The heads `rubi07_03_06Rule084XPowerTimesExpOfArccothOfLinearSubstitution` uses. -/
noncomputable def rubi07_03_06Rule084XPowerTimesExpOfArccothOfLinearSubstitution.heads : List HeadSemantics := []

/-- `rubi07_03_06Rule084XPowerTimesExpOfArccothOfLinearSubstitution` for every `n ≠ 0`, over ℝ. -/
def rubi07_03_06Rule084XPowerTimesExpOfArccothOfLinearSubstitutionAnyExponent : CalculusRule := {rubi07_03_06Rule084XPowerTimesExpOfArccothOfLinearSubstitution with
  id := rubi07_03_06Rule084XPowerTimesExpOfArccothOfLinearSubstitution.id ++ "AnyExponent"
  conditions := [.int (.var "m"),
    .ne (.var "n") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]}

/-- The heads `rubi07_03_06Rule084XPowerTimesExpOfArccothOfLinearSubstitutionAnyExponent` uses. -/
noncomputable def rubi07_03_06Rule084XPowerTimesExpOfArccothOfLinearSubstitutionAnyExponent.heads : List HeadSemantics := []

end OSR.Rubi
