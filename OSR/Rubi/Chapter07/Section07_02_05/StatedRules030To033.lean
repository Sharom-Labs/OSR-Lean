module

public import OSR.Heads.Polynomial
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 7.2.5 u (a+b arccosh(c x))^n: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- RUBI 7.2.5 #32 -/
def rubi07_02_05Rule030PolynomialTimesArccoshPowerOverPolynomialRewriting : CalculusRule where
  id := "integration.rubi07_02_05Rule030PolynomialTimesArccoshPowerOverPolynomialRewriting"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.5 u (a+b arccosh(c x))^n:32"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1)))) (.pow (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))) (.var "n")) (.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1))))))]
  independent := ["c", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 0),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Q" (.args [(.var "x")]))]) (.args []),
    .ne (.var "c") (.int 0)]
  priority := 207226
  description := "RUBI 7.2.5 #32"
  provenance := migratedListProvenance "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.5 u (a+b arccosh(c x))^n:32" "7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.5 u (a+b arccosh(c x))^n.m#32"

/-- The heads `rubi07_02_05Rule030PolynomialTimesArccoshPowerOverPolynomialRewriting` uses, with their registered meanings. -/
noncomputable def rubi07_02_05Rule030PolynomialTimesArccoshPowerOverPolynomialRewriting.heads : List HeadSemantics := [Heads.isPolynomial]

/-- RUBI 7.2.5 #20 -/
def rubi07_02_05Rule031PolynomialTimesPowerOfLinearInArccoshOverPolynomialUnevaluated : CalculusRule where
  id := "integration.rubi07_02_05Rule031PolynomialTimesPowerOfLinearInArccoshOverPolynomialUnevaluated"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.5 u (a+b arccosh(c x))^n:20"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))) (.var "n"))))]
  independent := ["a", "b", "c", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 0),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Q" (.args [(.var "x")]))]) (.args []),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 207227
  description := "RUBI 7.2.5 #20"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.5 u (a+b arccosh(c x))^n:20" "7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.5 u (a+b arccosh(c x))^n.m#20"

/-- The heads `rubi07_02_05Rule031PolynomialTimesPowerOfLinearInArccoshOverPolynomialUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi07_02_05Rule031PolynomialTimesPowerOfLinearInArccoshOverPolynomialUnevaluated.heads : List HeadSemantics := [Heads.isPolynomial]

/-- RUBI 7.2.5 #33 -/
def rubi07_02_05Rule032PolynomialTimesTwoLinearPowersTimesArccoshPowerOverPolynomialRewriting : CalculusRule where
  id := "integration.rubi07_02_05Rule032PolynomialTimesTwoLinearPowersTimesArccoshPowerOverPolynomialRewriting"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.5 u (a+b arccosh(c x))^n:33"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1)))) (.pow (.app2 .add (.var "d1") (.app2 .mul (.var "e1") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.var "d2") (.app2 .mul (.var "e2") (.var "x"))) (.var "p"))) (.pow (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d1") (.app2 .mul (.var "e1") (.var "x"))) (.var "p")) (.pow (.app2 .add (.var "d2") (.app2 .mul (.var "e2") (.var "x"))) (.var "p"))) (.pow (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))) (.var "n"))) (.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1))))))]
  independent := ["d1", "e1", "p", "d2", "e2", "c", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 0),
    .eq (.app2 .add (.var "e1") (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d1"))) (.int 0),
    .eq (.app2 .add (.var "e2") (.app2 .mul (.var "c") (.var "d2"))) (.int 0),
    .int (.app2 .add (.var "p") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1))))),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Q" (.args [(.var "x")]))]) (.args []),
    .ne (.var "d1") (.int 0),
    .ne (.var "e1") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "d2") (.int 0),
    .ne (.var "e2") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 207228
  description := "RUBI 7.2.5 #33"
  provenance := migratedListProvenance "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.5 u (a+b arccosh(c x))^n:33" "7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.5 u (a+b arccosh(c x))^n.m#33"

/-- The heads `rubi07_02_05Rule032PolynomialTimesTwoLinearPowersTimesArccoshPowerOverPolynomialRewriting` uses, with their registered meanings. -/
noncomputable def rubi07_02_05Rule032PolynomialTimesTwoLinearPowersTimesArccoshPowerOverPolynomialRewriting.heads : List HeadSemantics := [Heads.isPolynomial]

/-- RUBI 7.2.5 #21 -/
def rubi07_02_05Rule033PolynomialTimesTwoLinearPowersTimesPowerOfLinearInArccoshOverPolynomialRewriting : CalculusRule where
  id := "integration.rubi07_02_05Rule033PolynomialTimesTwoLinearPowersTimesPowerOfLinearInArccoshOverPolynomialRewriting"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.5 u (a+b arccosh(c x))^n:21"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1)))) (.pow (.app2 .add (.var "d1") (.app2 .mul (.var "e1") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.var "d2") (.app2 .mul (.var "e2") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))) (.var "n")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d1") (.app2 .mul (.var "e1") (.var "x"))) (.var "p")) (.pow (.app2 .add (.var "d2") (.app2 .mul (.var "e2") (.var "x"))) (.var "p"))) (.app2 .mul (.app2 .mul (.fn "P" (.args [(.var "x")])) (.pow (.fn "Q" (.args [(.var "x")])) (.int (-1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))) (.var "n")))))]
  independent := ["d1", "e1", "p", "d2", "e2", "a", "b", "c", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 0),
    .eq (.app2 .add (.var "e1") (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d1"))) (.int 0),
    .eq (.app2 .add (.var "e2") (.app2 .mul (.var "c") (.var "d2"))) (.int 0),
    .int (.app2 .add (.var "p") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1))))),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Q" (.args [(.var "x")]))]) (.args []),
    .ne (.var "d1") (.int 0),
    .ne (.var "e1") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "d2") (.int 0),
    .ne (.var "e2") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 207229
  description := "RUBI 7.2.5 #21"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.5 u (a+b arccosh(c x))^n:21" "7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.5 u (a+b arccosh(c x))^n.m#21"

/-- The heads `rubi07_02_05Rule033PolynomialTimesTwoLinearPowersTimesPowerOfLinearInArccoshOverPolynomialRewriting` uses, with their registered meanings. -/
noncomputable def rubi07_02_05Rule033PolynomialTimesTwoLinearPowersTimesPowerOfLinearInArccoshOverPolynomialRewriting.heads : List HeadSemantics := [Heads.isPolynomial]

end

end OSR.Rubi
