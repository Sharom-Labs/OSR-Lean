module

public import OSR.Heads.Erfi
public import OSR.Heads.FresnelC
public import OSR.Heads.FresnelS
public import OSR.Toolkit.RubiProvenance
import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 7.1.6 Miscellaneous inverse hyperbolic sine: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 7.1.6 #5 -/
def rubi07_01_06Rule005SqrtOfLinearInArcsinhOfQuadraticBinomialClosedForm : CalculusRule where
  id := "integration.rubi07_01_06Rule005SqrtOfLinearInArcsinhOfQuadraticBinomialClosedForm"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.6 Miscellaneous inverse hyperbolic sine:5"
  shape := .antideriv; x := "x"
  body := (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2))
  result := (.app2 .add (.app2 .add (.app2 .mul (.var "x") (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.const .pi) (.int 2))) (.var "x")) (.app2 .add (.app1 .cosh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.app1 .sinh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))))) (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.app2 .mul (.const .pi) (.var "b")) (.int (-1)))) (.int 2)) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)))]))) (.pow (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.var "b") (.int (-1)))) (.int 2)) (.app2 .add (.app1 .cosh (.app2 .mul (.app1 .arcsinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.var "c") (.app1 .sinh (.app2 .mul (.app1 .arcsinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1)))))))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.const .pi) (.int 2)) (.var "x")) (.app2 .add (.app1 .cosh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))) (.app2 .mul (.var "c") (.app1 .sinh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))))) (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.app2 .mul (.const .pi) (.var "b")) (.int (-1)))) (.int 2)) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)))]))) (.pow (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.var "b") (.int (-1)))) (.int 2)) (.app2 .add (.app1 .cosh (.app2 .mul (.app1 .arcsinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.var "c") (.app1 .sinh (.app2 .mul (.app1 .arcsinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1)))))))) (.int (-1)))))
  independent := ["a", "b", "c", "d"]
  conditions := [.eq (.pow (.var "c") (.int 2)) (.int (-1)),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 207091
  description := "RUBI 7.1.6 #5"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.6 Miscellaneous inverse hyperbolic sine:5" "7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.6 Miscellaneous inverse hyperbolic sine.m#5"

/-- The heads `rubi07_01_06Rule005SqrtOfLinearInArcsinhOfQuadraticBinomialClosedForm` uses, with their registered meanings. -/
noncomputable def rubi07_01_06Rule005SqrtOfLinearInArcsinhOfQuadraticBinomialClosedForm.heads : List HeadSemantics := [OSR.Heads.fresnelS, OSR.Heads.fresnelC]

/-- RUBI 7.1.6 #5 for real `b`. -/
def rubi07_01_06Rule005SqrtOfLinearInArcsinhOfQuadraticBinomialClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi07_01_06Rule005SqrtOfLinearInArcsinhOfQuadraticBinomialClosedFormNondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.6 Miscellaneous inverse hyperbolic sine:5"
  shape := .antideriv; x := "x"
  body := (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2))
  result := (.app2 .add (.app2 .add (.app2 .mul (.var "x") (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.const .pi) (.int 2))) (.var "x")) (.app2 .add (.app1 .cosh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.app1 .sinh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))))) (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.app2 .mul (.const .pi) (.var "b")) (.int (-1)))) (.int 2)) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)))]))) (.pow (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.var "b") (.int (-1)))) (.int 2)) (.app2 .add (.app1 .cosh (.app2 .mul (.app1 .arcsinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.var "c") (.app1 .sinh (.app2 .mul (.app1 .arcsinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1)))))))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.const .pi) (.int 2)) (.var "x")) (.app2 .add (.app1 .cosh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))) (.app2 .mul (.var "c") (.app1 .sinh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))))) (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.app2 .mul (.const .pi) (.var "b")) (.int (-1)))) (.int 2)) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)))]))) (.pow (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.var "b") (.int (-1)))) (.int 2)) (.app2 .add (.app1 .cosh (.app2 .mul (.app1 .arcsinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.var "c") (.app1 .sinh (.app2 .mul (.app1 .arcsinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1)))))))) (.int (-1)))))
  independent := ["a", "b", "c", "d"]
  conditions := [.eq (.pow (.var "c") (.int 2)) (.int (-1)),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .gt (.pow (.var "b") (.int 2)) (.int 0)]
  priority := 207091
  description := "RUBI 7.1.6 #5"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.6 Miscellaneous inverse hyperbolic sine:5" "7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.6 Miscellaneous inverse hyperbolic sine.m#5"

/-- The heads `rubi07_01_06Rule005SqrtOfLinearInArcsinhOfQuadraticBinomialClosedFormNondegenerate` uses, with their registered meanings. -/
noncomputable def rubi07_01_06Rule005SqrtOfLinearInArcsinhOfQuadraticBinomialClosedFormNondegenerate.heads : List HeadSemantics := rubi07_01_06Rule005SqrtOfLinearInArcsinhOfQuadraticBinomialClosedForm.heads

/-- RUBI 7.1.6 #8 -/
def rubi07_01_06Rule008OneOverSqrtOfLinearInArcsinhOfQuadraticBinomialClosedForm : CalculusRule where
  id := "integration.rubi07_01_06Rule008OneOverSqrtOfLinearInArcsinhOfQuadraticBinomialClosedForm"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.6 Miscellaneous inverse hyperbolic sine:8"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.var "c") (.int 1)) (.app2 .root (.app2 .mul (.const .pi) (.pow (.int 2) (.int (-1)))) (.int 2))) (.var "x")) (.app2 .add (.app1 .cosh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))) (.app2 .mul (.int (-1)) (.app1 .sinh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))))) (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)) (.pow (.app2 .root (.app2 .mul (.int 2) (.var "b")) (.int 2)) (.int (-1))))]))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.app2 .root (.var "b") (.int 2))) (.app2 .add (.app1 .cosh (.app2 .mul (.app1 .arcsinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.var "c") (.app1 .sinh (.app2 .mul (.app1 .arcsinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1)))))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.int (-1)) (.int 1))) (.app2 .root (.app2 .mul (.const .pi) (.pow (.int 2) (.int (-1)))) (.int 2))) (.var "x")) (.app2 .add (.app1 .cosh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))) (.app1 .sinh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)) (.pow (.app2 .root (.app2 .mul (.int 2) (.var "b")) (.int 2)) (.int (-1))))]))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.app2 .root (.var "b") (.int 2))) (.app2 .add (.app1 .cosh (.app2 .mul (.app1 .arcsinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.var "c") (.app1 .sinh (.app2 .mul (.app1 .arcsinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1)))))))) (.int (-1)))))
  independent := ["a", "b", "c", "d"]
  conditions := [.eq (.pow (.var "c") (.int 2)) (.int (-1)),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 207094
  description := "RUBI 7.1.6 #8"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.6 Miscellaneous inverse hyperbolic sine:8" "7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.6 Miscellaneous inverse hyperbolic sine.m#8"

/-- The heads `rubi07_01_06Rule008OneOverSqrtOfLinearInArcsinhOfQuadraticBinomialClosedForm` uses, with their registered meanings. -/
noncomputable def rubi07_01_06Rule008OneOverSqrtOfLinearInArcsinhOfQuadraticBinomialClosedForm.heads : List HeadSemantics := [OSR.Heads.erf, OSR.Heads.erfi]

/-- RUBI 7.1.6 #8 where the square root of `b` has a value and is not 0. -/
def rubi07_01_06Rule008OneOverSqrtOfLinearInArcsinhOfQuadraticBinomialClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi07_01_06Rule008OneOverSqrtOfLinearInArcsinhOfQuadraticBinomialClosedFormNondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.6 Miscellaneous inverse hyperbolic sine:8"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.var "c") (.int 1)) (.app2 .root (.app2 .mul (.const .pi) (.pow (.int 2) (.int (-1)))) (.int 2))) (.var "x")) (.app2 .add (.app1 .cosh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))) (.app2 .mul (.int (-1)) (.app1 .sinh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))))) (.head ⟨"rubi1", "Erfi"⟩ (.args [(.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)) (.pow (.app2 .root (.app2 .mul (.int 2) (.var "b")) (.int 2)) (.int (-1))))]))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.app2 .root (.var "b") (.int 2))) (.app2 .add (.app1 .cosh (.app2 .mul (.app1 .arcsinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.var "c") (.app1 .sinh (.app2 .mul (.app1 .arcsinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1)))))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.int (-1)) (.int 1))) (.app2 .root (.app2 .mul (.const .pi) (.pow (.int 2) (.int (-1)))) (.int 2))) (.var "x")) (.app2 .add (.app1 .cosh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))) (.app1 .sinh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))))) (.head ⟨"rubi1", "Erf"⟩ (.args [(.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)) (.pow (.app2 .root (.app2 .mul (.int 2) (.var "b")) (.int 2)) (.int (-1))))]))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.app2 .root (.var "b") (.int 2))) (.app2 .add (.app1 .cosh (.app2 .mul (.app1 .arcsinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.var "c") (.app1 .sinh (.app2 .mul (.app1 .arcsinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1)))))))) (.int (-1)))))
  independent := ["a", "b", "c", "d"]
  conditions := [.eq (.pow (.var "c") (.int 2)) (.int (-1)),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.app2 .root (.var "b") (.int 2)) (.int 0)]
  priority := 207094
  description := "RUBI 7.1.6 #8"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.6 Miscellaneous inverse hyperbolic sine:8" "7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.6 Miscellaneous inverse hyperbolic sine.m#8"

/-- The heads `rubi07_01_06Rule008OneOverSqrtOfLinearInArcsinhOfQuadraticBinomialClosedFormNondegenerate` uses, with their registered meanings. -/
noncomputable def rubi07_01_06Rule008OneOverSqrtOfLinearInArcsinhOfQuadraticBinomialClosedFormNondegenerate.heads : List HeadSemantics := rubi07_01_06Rule008OneOverSqrtOfLinearInArcsinhOfQuadraticBinomialClosedForm.heads

/-- RUBI 7.1.6 #9 -/
def rubi07_01_06Rule009OneOverThreeHalvesPowerOfLinearInArcsinhOfQuadraticBinomialClosedForm : CalculusRule where
  id := "integration.rubi07_01_06Rule009OneOverThreeHalvesPowerOfLinearInArcsinhOfQuadraticBinomialClosedForm"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.6 Miscellaneous inverse hyperbolic sine:9"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1))))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.pow (.var "x") (.int 2))) (.app2 .mul (.pow (.var "d") (.int 2)) (.pow (.var "x") (.int 4)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "x")) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1)))))) (.app2 .root (.const .pi) (.int 2))) (.var "x")) (.app2 .add (.app1 .cosh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.app1 .sinh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))))) (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.app2 .mul (.const .pi) (.var "b")) (.int (-1)))) (.int 2)) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)))]))) (.pow (.app2 .add (.app1 .cosh (.app2 .mul (.app1 .arcsinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.var "c") (.app1 .sinh (.app2 .mul (.app1 .arcsinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1))))))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1))))) (.app2 .root (.const .pi) (.int 2))) (.var "x")) (.app2 .add (.app1 .cosh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))) (.app2 .mul (.var "c") (.app1 .sinh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))))) (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.app2 .mul (.const .pi) (.var "b")) (.int (-1)))) (.int 2)) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)))]))) (.pow (.app2 .add (.app1 .cosh (.app2 .mul (.app1 .arcsinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.var "c") (.app1 .sinh (.app2 .mul (.app1 .arcsinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1))))))) (.int (-1)))))
  independent := ["a", "b", "c", "d"]
  conditions := [.eq (.pow (.var "c") (.int 2)) (.int (-1)),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 207095
  description := "RUBI 7.1.6 #9"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.6 Miscellaneous inverse hyperbolic sine:9" "7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.6 Miscellaneous inverse hyperbolic sine.m#9"

/-- The heads `rubi07_01_06Rule009OneOverThreeHalvesPowerOfLinearInArcsinhOfQuadraticBinomialClosedForm` uses, with their registered meanings. -/
noncomputable def rubi07_01_06Rule009OneOverThreeHalvesPowerOfLinearInArcsinhOfQuadraticBinomialClosedForm.heads : List HeadSemantics := [OSR.Heads.fresnelS, OSR.Heads.fresnelC]

/-- RUBI 7.1.6 #9 for real `b`. -/
def rubi07_01_06Rule009OneOverThreeHalvesPowerOfLinearInArcsinhOfQuadraticBinomialClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi07_01_06Rule009OneOverThreeHalvesPowerOfLinearInArcsinhOfQuadraticBinomialClosedFormNondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.6 Miscellaneous inverse hyperbolic sine:9"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1))))) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.pow (.var "x") (.int 2))) (.app2 .mul (.pow (.var "d") (.int 2)) (.pow (.var "x") (.int 4)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "x")) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1)))))) (.app2 .root (.const .pi) (.int 2))) (.var "x")) (.app2 .add (.app1 .cosh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.app1 .sinh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))))) (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.app2 .mul (.const .pi) (.var "b")) (.int (-1)))) (.int 2)) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)))]))) (.pow (.app2 .add (.app1 .cosh (.app2 .mul (.app1 .arcsinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.var "c") (.app1 .sinh (.app2 .mul (.app1 .arcsinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1))))))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1))))) (.app2 .root (.const .pi) (.int 2))) (.var "x")) (.app2 .add (.app1 .cosh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))) (.app2 .mul (.var "c") (.app1 .sinh (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))))) (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.app2 .mul (.const .pi) (.var "b")) (.int (-1)))) (.int 2)) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.int 2)))]))) (.pow (.app2 .add (.app1 .cosh (.app2 .mul (.app1 .arcsinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.var "c") (.app1 .sinh (.app2 .mul (.app1 .arcsinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1))))))) (.int (-1)))))
  independent := ["a", "b", "c", "d"]
  conditions := [.eq (.pow (.var "c") (.int 2)) (.int (-1)),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .gt (.pow (.var "b") (.int 2)) (.int 0)]
  priority := 207095
  description := "RUBI 7.1.6 #9"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.6 Miscellaneous inverse hyperbolic sine:9" "7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.6 Miscellaneous inverse hyperbolic sine.m#9"

/-- The heads `rubi07_01_06Rule009OneOverThreeHalvesPowerOfLinearInArcsinhOfQuadraticBinomialClosedFormNondegenerate` uses, with their registered meanings. -/
noncomputable def rubi07_01_06Rule009OneOverThreeHalvesPowerOfLinearInArcsinhOfQuadraticBinomialClosedFormNondegenerate.heads : List HeadSemantics := rubi07_01_06Rule009OneOverThreeHalvesPowerOfLinearInArcsinhOfQuadraticBinomialClosedForm.heads

end

end OSR.Rubi
