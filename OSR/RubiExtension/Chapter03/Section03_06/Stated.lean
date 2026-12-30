module

public import OSR.Core.Calculus
public import OSR.HeadSemantics

@[expose] public section

namespace OSR.RubiExtension.Logarithms

open OSR.Calculus

/-- Two terms of the derivative of a quotient of logarithms. -/
noncomputable def rubiExtension03_06MobiusLogQuotient : CalculusRule where
  id := "integration.rubiExtension03_06MobiusLogQuotient"
  shape := .antideriv
  x := "x"
  body := (.app2 .add (.app2 .mul (.var "k") (.pow (.app2 .mul (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.app1 .ln (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "k") (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))))) (.pow (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.pow (.app1 .ln (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))) (.int 2))) (.int (-1)))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "k")) (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))))) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "d")))) (.app1 .ln (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))) (.int (-1))))
  integrals := []
  independent := ["k", "c", "d", "e", "f", "a", "b"]
  conditions := [.eq (.var "e") (.app2 .add (.var "c") (.app2 .mul (.int (-1)) (.var "a"))), .eq (.var "f") (.app2 .add (.var "d") (.app2 .mul (.int (-1)) (.var "b"))), .ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "d")))) (.int 0), .ne (.var "k") (.int 0), .ne (.var "d") (.int 0), .ne (.var "f") (.int 0), .ne (.var "b") (.int 0)]
  priority := 0
  description := "Two terms of the derivative of a quotient of logarithms"
  provenance := { method := .derived, sources := [] }

/-- Registered meanings of the heads in this rule. -/
noncomputable def rubiExtension03_06MobiusLogQuotient.heads : List OSR.HeadSemantics := []

/-- Two terms of the derivative of a quotient of logarithms with a reciprocal in the numerator. -/
noncomputable def rubiExtension03_06MobiusLogQuotientReciprocal : CalculusRule where
  id := "integration.rubiExtension03_06MobiusLogQuotientReciprocal"
  shape := .antideriv
  x := "x"
  body := (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.var "k")) (.pow (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.app1 .ln (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "k") (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1)))))))) (.pow (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.pow (.app1 .ln (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))) (.int 2))) (.int (-1)))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "k")) (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1)))))))) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "d")))) (.app1 .ln (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))) (.int (-1))))
  integrals := []
  independent := ["k", "a", "b", "e", "f", "c", "d"]
  conditions := [.eq (.var "e") (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.var "c"))), .eq (.var "f") (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.var "d"))), .ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "d")))) (.int 0), .ne (.var "k") (.int 0), .ne (.var "b") (.int 0), .ne (.var "f") (.int 0), .ne (.var "d") (.int 0)]
  priority := 1
  description := "Two terms of the derivative of a quotient of logarithms with a reciprocal in the numerator"
  provenance := { method := .derived, sources := [] }

/-- Registered meanings of the heads in this rule. -/
noncomputable def rubiExtension03_06MobiusLogQuotientReciprocal.heads : List OSR.HeadSemantics := []

/-- Stationary ratio in the two-log quotient. -/
noncomputable def rubiExtension03_06MobiusLogQuotientStationary : CalculusRule where
  id := "integration.rubiExtension03_06MobiusLogQuotientStationary"
  shape := .antideriv
  x := "x"
  body := (.app2 .add (.app2 .mul (.var "k") (.pow (.app2 .mul (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.app1 .ln (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "k") (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))))) (.pow (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.pow (.app1 .ln (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))) (.int 2))) (.int (-1)))))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "k") (.pow (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .mul (.var "b") (.pow (.var "d") (.int (-1)))))) (.app1 .ln (.app2 .mul (.var "b") (.pow (.var "d") (.int (-1)))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "k") (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .mul (.var "b") (.pow (.var "d") (.int (-1)))))))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "d") (.int (-1)))) (.pow (.app1 .ln (.app2 .mul (.var "b") (.pow (.var "d") (.int (-1))))) (.int 2))) (.int (-1)))))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int (-1))))
  integrals := []
  independent := ["k", "c", "d", "e", "f", "a", "b"]
  conditions := [.eq (.var "e") (.app2 .add (.var "c") (.app2 .mul (.int (-1)) (.var "a"))), .eq (.var "f") (.app2 .add (.var "d") (.app2 .mul (.int (-1)) (.var "b"))), .eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "d")))) (.int 0), .ne (.var "d") (.int 0), .ne (.var "k") (.int 0), .ne (.var "f") (.int 0), .ne (.var "b") (.int 0)]
  priority := 2
  description := "Stationary ratio in the two-log quotient"
  provenance := { method := .derived, sources := [] }

/-- Registered meanings of the heads in this rule. -/
noncomputable def rubiExtension03_06MobiusLogQuotientStationary.heads : List OSR.HeadSemantics := []

/-- Stationary ratio in the two-log quotient with a reciprocal in the numerator. -/
noncomputable def rubiExtension03_06MobiusLogQuotientStationaryReciprocal : CalculusRule where
  id := "integration.rubiExtension03_06MobiusLogQuotientStationaryReciprocal"
  shape := .antideriv
  x := "x"
  body := (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.var "k")) (.pow (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.app1 .ln (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "k") (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1)))))))) (.pow (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.pow (.app1 .ln (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))) (.int 2))) (.int (-1)))))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.var "k")) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "d") (.int (-1)))) (.app2 .add (.app2 .mul (.var "b") (.pow (.var "d") (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1)))) (.app1 .ln (.app2 .mul (.var "b") (.pow (.var "d") (.int (-1)))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "k") (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "b") (.pow (.var "d") (.int (-1)))) (.int (-1)))))))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "d") (.int (-1)))) (.pow (.app1 .ln (.app2 .mul (.var "b") (.pow (.var "d") (.int (-1))))) (.int 2))) (.int (-1)))))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int (-1))))
  integrals := []
  independent := ["k", "a", "b", "e", "f", "c", "d"]
  conditions := [.eq (.var "e") (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.var "c"))), .eq (.var "f") (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.var "d"))), .eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "d")))) (.int 0), .ne (.var "d") (.int 0), .ne (.var "k") (.int 0), .ne (.var "b") (.int 0), .ne (.var "f") (.int 0)]
  priority := 3
  description := "Stationary ratio in the two-log quotient with a reciprocal in the numerator"
  provenance := { method := .derived, sources := [] }

/-- Registered meanings of the heads in this rule. -/
noncomputable def rubiExtension03_06MobiusLogQuotientStationaryReciprocal.heads : List OSR.HeadSemantics := []

end OSR.RubiExtension.Logarithms
