module

public import OSR.Heads.Comparison
public import OSR.Heads.Derivative
public import OSR.Heads.Nonconstant
public import OSR.Rubi.Stated.Common
import OSR.IntegrationFindings

@[expose] public section

/-! # Rubi section 4.7.5: rules for an integrand with the derivative of an unknown function -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 4.7.5 #59, for both signs of the argument of the logarithm -/
def rubi04_07_05Rule064DerivativeOverFunctionClosedFormAbsoluteValueForm : CalculusRule where
  id := "integration.rubi04_07_05Rule064DerivativeOverFunctionClosedFormAbsoluteValueForm"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:59"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "q") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "y" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.fn "y" (.args [(.var "x")])) (.int (-1))))
  result := (.app2 .mul (.var "q") (.app1 .ln (.app1 .abs (.app2 .mul (.fn "k" (.args [(.var "q")])) (.fn "y" (.args [(.var "x")]))))))
  independent := ["q"]
  conditions := [.ne (.var "q") (.int 0),
    .ne (.fn "k" (.args [(.var "q")])) (.int 0)]
  priority := 205618
  description := "RUBI 4.7.5 #59"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:59" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#59"

/-- The heads `rubi04_07_05Rule064DerivativeOverFunctionClosedFormAbsoluteValueForm` uses, with their registered meanings. -/
noncomputable def rubi04_07_05Rule064DerivativeOverFunctionClosedFormAbsoluteValueForm.heads : List HeadSemantics := [OSR.Heads.derivative]

/-- RUBI 4.7.5 #59, off the branch cut of the logarithm -/
def rubi04_07_05Rule064DerivativeOverFunctionClosedFormNonconstantFunction : CalculusRule where
  id := "integration.rubi04_07_05Rule064DerivativeOverFunctionClosedFormNonconstantFunction"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:59"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "q") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "y" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.pow (.fn "y" (.args [(.var "x")])) (.int (-1))))
  result := (.app2 .mul (.var "q") (.app1 .ln (.app2 .mul (.fn "k" (.args [(.var "q")])) (.fn "y" (.args [(.var "x")])))))
  independent := ["q"]
  conditions := [.ne (.var "q") (.int 0),
    .ne (.fn "k" (.args [(.var "q")])) (.int 0),
    .pred Heads.nonconstantSymbol "x" (.args [(.fn "y" (.args [(.var "x")]))]) (.args [])]
  offCutComplex := [(.app2 .mul (.fn "k" (.args [(.var "q")])) (.fn "y" (.args [(.var "x")])))]
  priority := 205618
  description := "RUBI 4.7.5 #59"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:59" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#59"

/-- The heads `rubi04_07_05Rule064DerivativeOverFunctionClosedFormNonconstantFunction` uses, with their registered meanings. -/
noncomputable def rubi04_07_05Rule064DerivativeOverFunctionClosedFormNonconstantFunction.heads : List HeadSemantics := [OSR.Heads.derivative, OSR.Heads.nonconstant]

/-- RUBI 4.7.5 #60, for both signs of the argument of the logarithm -/
def rubi04_07_05Rule065DerivativeOverTwoFunctionsClosedFormAbsoluteValueForm : CalculusRule where
  id := "integration.rubi04_07_05Rule065DerivativeOverTwoFunctionsClosedFormAbsoluteValueForm"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:60"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "q") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.app2 .mul (.fn "y" (.args [(.var "x")])) (.fn "w" (.args [(.var "x")])))]) (.args [(.var "x")]))) (.pow (.app2 .mul (.fn "y" (.args [(.var "x")])) (.fn "w" (.args [(.var "x")]))) (.int (-1))))
  result := (.app2 .mul (.var "q") (.app1 .ln (.app1 .abs (.app2 .mul (.fn "k" (.args [(.var "q")])) (.app2 .mul (.fn "y" (.args [(.var "x")])) (.fn "w" (.args [(.var "x")])))))))
  independent := ["q"]
  conditions := [.ne (.var "q") (.int 0),
    .ne (.fn "k" (.args [(.var "q")])) (.int 0)]
  priority := 205619
  description := "RUBI 4.7.5 #60"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:60" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#60"

/-- The heads `rubi04_07_05Rule065DerivativeOverTwoFunctionsClosedFormAbsoluteValueForm` uses, with their registered meanings. -/
noncomputable def rubi04_07_05Rule065DerivativeOverTwoFunctionsClosedFormAbsoluteValueForm.heads : List HeadSemantics := [OSR.Heads.derivative]

/-- RUBI 4.7.5 #60, off the branch cut of the logarithm -/
def rubi04_07_05Rule065DerivativeOverTwoFunctionsClosedFormNonconstantFunction : CalculusRule where
  id := "integration.rubi04_07_05Rule065DerivativeOverTwoFunctionsClosedFormNonconstantFunction"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:60"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "q") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.app2 .mul (.fn "y" (.args [(.var "x")])) (.fn "w" (.args [(.var "x")])))]) (.args [(.var "x")]))) (.pow (.app2 .mul (.fn "y" (.args [(.var "x")])) (.fn "w" (.args [(.var "x")]))) (.int (-1))))
  result := (.app2 .mul (.var "q") (.app1 .ln (.app2 .mul (.fn "k" (.args [(.var "q")])) (.app2 .mul (.fn "y" (.args [(.var "x")])) (.fn "w" (.args [(.var "x")]))))))
  independent := ["q"]
  conditions := [.ne (.var "q") (.int 0),
    .ne (.fn "k" (.args [(.var "q")])) (.int 0),
    .pred Heads.nonconstantSymbol "x" (.args [(.app2 .mul (.fn "y" (.args [(.var "x")])) (.fn "w" (.args [(.var "x")])))]) (.args [])]
  offCutComplex := [(.app2 .mul (.fn "k" (.args [(.var "q")])) (.app2 .mul (.fn "y" (.args [(.var "x")])) (.fn "w" (.args [(.var "x")]))))]
  priority := 205619
  description := "RUBI 4.7.5 #60"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:60" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#60"

/-- The heads `rubi04_07_05Rule065DerivativeOverTwoFunctionsClosedFormNonconstantFunction` uses, with their registered meanings. -/
noncomputable def rubi04_07_05Rule065DerivativeOverTwoFunctionsClosedFormNonconstantFunction.heads : List HeadSemantics := [OSR.Heads.derivative, OSR.Heads.nonconstant]

/-- RUBI 4.7.5 #62, for an integer `m` or a differentiable `y` -/
def rubi04_07_05Rule067DerivativeTimesThreeFunctionPowersClosedFormDifferentiableFunction : CalculusRule where
  id := "integration.rubi04_07_05Rule067DerivativeTimesThreeFunctionPowersClosedFormDifferentiableFunction"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:62"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "q") (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.app2 .mul (.fn "y" (.args [(.var "x")])) (.fn "z" (.args [(.var "x")])))]) (.args [(.var "x")]))) (.pow (.pow (.fn "z" (.args [(.var "x")])) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "m")))) (.int (-1)))) (.pow (.fn "y" (.args [(.var "x")])) (.var "m"))) (.pow (.fn "z" (.args [(.var "x")])) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.var "q") (.app2 .mul (.pow (.fn "y" (.args [(.var "x")])) (.app2 .add (.var "m") (.int 1))) (.pow (.fn "z" (.args [(.var "x")])) (.app2 .add (.var "m") (.int 1))))) (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1))))
  independent := ["q", "n", "m"]
  conditions := [.ne (.var "m") (.int (-1)),
    .ne (.var "q") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "n") (.int 0),
    .or (.int (.var "m")) (.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.fn "y" (.args [(.var "x")]))]) (.args []))]
  priority := 205621
  description := "RUBI 4.7.5 #62"
  provenance := migratedListProvenance "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:62" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#62"

/-- The heads `rubi04_07_05Rule067DerivativeTimesThreeFunctionPowersClosedFormDifferentiableFunction` uses, with their registered meanings. -/
noncomputable def rubi04_07_05Rule067DerivativeTimesThreeFunctionPowersClosedFormDifferentiableFunction.heads : List HeadSemantics := [OSR.Heads.derivative, OSR.Heads.differentiable]

end OSR.Rubi
