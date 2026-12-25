module

public import OSR.Heads.ImaginaryUnit
public import OSR.Rubi.Stated.Common

@[expose] public section

/-! # RUBI 5.3.4 u (a+b arctan(c x))^p: stated rules

Rules as RUBI states them (docs/integration.md, Encoding; docs/fork-changes.md, Mechanically stated
rules).  Their proofs and counterexamples are found by name in this section's `Proofs` modules. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.Rubi.Stated.Common

/-- Rubi 4.17.3.0 5.3.4 #7 -/
def rubi05_03_04Rule007XPowerTimesLinearPowerTimesLinearInArctanByParts : CalculusRule where
  id := "integration.rubi05_03_04Rule007XPowerTimesLinearPowerTimesLinearInArctanByParts"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m:7"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "q"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "q")))),
    ("I2", (.app2 .mul (.var "I1") (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["f", "m", "d", "e", "q", "a", "b", "c"]
  conditions := [.ne (.var "q") (.int (-1)),
    .int (.app2 .mul (.int 2) (.var "m")),
    .or (.int (.var "m")) (.int (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 1))),
    .or (.int (.var "m")) (.gt (.int 0) (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 1))),
    .or (.int (.var "m")) (.gt (.int 0) (.app2 .mul (.var "m") (.var "q"))),
    .or (.gt (.var "m") (.int 0)) (.int (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 1))),
    .or (.gt (.var "m") (.int 0)) (.gt (.int 0) (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 1))),
    .or (.gt (.var "m") (.int 0)) (.gt (.int 0) (.app2 .mul (.var "m") (.var "q"))),
    .or (.int (.var "q")) (.int (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 1))),
    .or (.int (.var "q")) (.gt (.int 0) (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 1))),
    .or (.int (.var "q")) (.gt (.int 0) (.app2 .mul (.var "m") (.var "q"))),
    .or (.gt (.var "q") (.int 0)) (.int (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 1))),
    .or (.gt (.var "q") (.int 0)) (.gt (.int 0) (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 1))),
    .or (.gt (.var "q") (.int 0)) (.gt (.int 0) (.app2 .mul (.var "m") (.var "q"))),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app2 .mul (.var "c") (.var "x")) (.int 2)))]
  priority := 206179
  description := "Rubi 4.17.3.0 5.3.4 #7"
  provenance := releaseProvenance "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#7"

/-- The heads `rubi05_03_04Rule007XPowerTimesLinearPowerTimesLinearInArctanByParts` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule007XPowerTimesLinearPowerTimesLinearInArctanByParts.heads : List HeadSemantics := []

/-- Rubi 4.17.3.0 5.3.4 #8 -/
def rubi05_03_04Rule008XPowerTimesLinearPowerTimesLinearInArccotByParts : CalculusRule where
  id := "integration.rubi05_03_04Rule008XPowerTimesLinearPowerTimesLinearInArccotByParts"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m:8"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "q"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "I1")) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "q")))),
    ("I2", (.app2 .mul (.var "I1") (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["f", "m", "d", "e", "q", "a", "b", "c"]
  conditions := [.ne (.var "q") (.int (-1)),
    .int (.app2 .mul (.int 2) (.var "m")),
    .or (.int (.var "m")) (.int (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 1))),
    .or (.int (.var "m")) (.gt (.int 0) (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 1))),
    .or (.int (.var "m")) (.gt (.int 0) (.app2 .mul (.var "m") (.var "q"))),
    .or (.gt (.var "m") (.int 0)) (.int (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 1))),
    .or (.gt (.var "m") (.int 0)) (.gt (.int 0) (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 1))),
    .or (.gt (.var "m") (.int 0)) (.gt (.int 0) (.app2 .mul (.var "m") (.var "q"))),
    .or (.int (.var "q")) (.int (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 1))),
    .or (.int (.var "q")) (.gt (.int 0) (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 1))),
    .or (.int (.var "q")) (.gt (.int 0) (.app2 .mul (.var "m") (.var "q"))),
    .or (.gt (.var "q") (.int 0)) (.int (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 1))),
    .or (.gt (.var "q") (.int 0)) (.gt (.int 0) (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 1))),
    .or (.gt (.var "q") (.int 0)) (.gt (.int 0) (.app2 .mul (.var "m") (.var "q"))),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))) (.int 2)))]
  priority := 206180
  description := "Rubi 4.17.3.0 5.3.4 #8"
  provenance := releaseProvenance "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#8"

/-- The heads `rubi05_03_04Rule008XPowerTimesLinearPowerTimesLinearInArccotByParts` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule008XPowerTimesLinearPowerTimesLinearInArccotByParts.heads : List HeadSemantics := []

/-- Rubi 4.17.3.0 5.3.4 #9 -/
def rubi05_03_04Rule009XPowerTimesLinearPowerTimesPowerOfLinearInArctanByParts : CalculusRule where
  id := "integration.rubi05_03_04Rule009XPowerTimesLinearPowerTimesPowerOfLinearInArctanByParts"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m:9"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p")) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "p")) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "q")))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.app2 .mul (.var "I1") (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1))))))]
  independent := ["f", "m", "d", "e", "q", "a", "b", "c", "p"]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app2 .mul (.var "c") (.var "x")) (.int 2)))]
  priority := 206181
  description := "Rubi 4.17.3.0 5.3.4 #9"
  provenance := releaseProvenance "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#9"

/-- The heads `rubi05_03_04Rule009XPowerTimesLinearPowerTimesPowerOfLinearInArctanByParts` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule009XPowerTimesLinearPowerTimesPowerOfLinearInArctanByParts.heads : List HeadSemantics := []

/-- Rubi 4.17.3.0 5.3.4 #10 -/
def rubi05_03_04Rule010XPowerTimesLinearPowerTimesPowerOfLinearInArccotByParts : CalculusRule where
  id := "integration.rubi05_03_04Rule010XPowerTimesLinearPowerTimesPowerOfLinearInArccotByParts"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m:10"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "p")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "q")))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.app2 .mul (.var "I1") (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1))))))]
  independent := ["f", "m", "d", "e", "q", "a", "b", "c", "p"]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))) (.int 2)))]
  priority := 206182
  description := "Rubi 4.17.3.0 5.3.4 #10"
  provenance := releaseProvenance "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#10"

/-- The heads `rubi05_03_04Rule010XPowerTimesLinearPowerTimesPowerOfLinearInArccotByParts` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule010XPowerTimesLinearPowerTimesPowerOfLinearInArccotByParts.heads : List HeadSemantics := []

/-- RUBI 5.3.4 #39 -/
def rubi05_03_04Rule045ArctanOverQuadraticBinomialExpansion : CalculusRule where
  id := "integration.rubi05_03_04Rule045ArctanOverQuadraticBinomialExpansion"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:39"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.pow (.int 2) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.pow (.int 2) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "c")) (.var "x")))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))),
    ("I2", (.app2 .mul (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "c")) (.var "x")))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["c", "d", "e"]
  offCutComplex := [(.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.app2 .mul (.var "c") (.var "x"))))]
  priority := 206215
  description := "RUBI 5.3.4 #39"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:39" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#39"

/-- The heads `rubi05_03_04Rule045ArctanOverQuadraticBinomialExpansion` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule045ArctanOverQuadraticBinomialExpansion.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit]

/-- RUBI 5.3.4 #40 -/
def rubi05_03_04Rule046ArccotOverQuadraticBinomialExpansion : CalculusRule where
  id := "integration.rubi05_03_04Rule046ArccotOverQuadraticBinomialExpansion"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:40"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.pow (.int 2) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.pow (.int 2) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))),
    ("I2", (.app2 .mul (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["c", "d", "e"]
  offCutComplex := [(.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))]
  priority := 206216
  description := "RUBI 5.3.4 #40"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:40" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#40"

/-- The heads `rubi05_03_04Rule046ArccotOverQuadraticBinomialExpansion` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule046ArccotOverQuadraticBinomialExpansion.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit]

/-- Rubi 4.17.3.0 5.3.4 #49 -/
def rubi05_03_04Rule049QuadraticBinomialPowerTimesLinearInArctanByParts : CalculusRule where
  id := "integration.rubi05_03_04Rule049QuadraticBinomialPowerTimesLinearInArctanByParts"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m:49"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2"))))
  integrals := [("I1", (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))),
    ("I2", (.app2 .mul (.var "I1") (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["d", "e", "q", "a", "b", "c"]
  conditions := [.or (.int (.var "q")) (.int (.app2 .add (.var "q") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))))),
    .or (.int (.var "q")) (.gt (.int 0) (.app2 .add (.var "q") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))))),
    .ne (.var "e") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app2 .mul (.var "c") (.var "x")) (.int 2)))]
  priority := 206219
  description := "Rubi 4.17.3.0 5.3.4 #49"
  provenance := releaseProvenance "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#49"

/-- The heads `rubi05_03_04Rule049QuadraticBinomialPowerTimesLinearInArctanByParts` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule049QuadraticBinomialPowerTimesLinearInArctanByParts.heads : List HeadSemantics := []

/-- Rubi 4.17.3.0 5.3.4 #50 -/
def rubi05_03_04Rule050QuadraticBinomialPowerTimesLinearInArccotByParts : CalculusRule where
  id := "integration.rubi05_03_04Rule050QuadraticBinomialPowerTimesLinearInArccotByParts"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m:50"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "I1")) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2")))
  integrals := [("I1", (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))),
    ("I2", (.app2 .mul (.var "I1") (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["d", "e", "q", "a", "b", "c"]
  conditions := [.or (.int (.var "q")) (.int (.app2 .add (.var "q") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))))),
    .or (.int (.var "q")) (.gt (.int 0) (.app2 .add (.var "q") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))))),
    .ne (.var "e") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))) (.int 2)))]
  priority := 206220
  description := "Rubi 4.17.3.0 5.3.4 #50"
  provenance := releaseProvenance "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#50"

/-- The heads `rubi05_03_04Rule050QuadraticBinomialPowerTimesLinearInArccotByParts` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule050QuadraticBinomialPowerTimesLinearInArccotByParts.heads : List HeadSemantics := []

/-- RUBI 5.3.4 #49 -/
def rubi05_03_04Rule057XTimesPowerOfLinearInArctanOverQuadraticBinomialReduction : CalculusRule where
  id := "integration.rubi05_03_04Rule057XTimesPowerOfLinearInArctanOverQuadraticBinomialReduction"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:49"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.var "c") (.var "d")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p")) (.pow (.app2 .add (.head ⟨"nums1", "i"⟩ (.args [])) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "x"))) (.int (-1)))))]
  independent := ["a", "b", "c", "p", "d", "e"]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app2 .mul (.var "c") (.var "x")) (.int 2)))]
  priority := 206227
  description := "RUBI 5.3.4 #49"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:49" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#49"

/-- The heads `rubi05_03_04Rule057XTimesPowerOfLinearInArctanOverQuadraticBinomialReduction` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule057XTimesPowerOfLinearInArctanOverQuadraticBinomialReduction.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit]

/-- RUBI 5.3.4 #50 -/
def rubi05_03_04Rule058XTimesPowerOfLinearInArccotOverQuadraticBinomialReduction : CalculusRule where
  id := "integration.rubi05_03_04Rule058XTimesPowerOfLinearInArccotOverQuadraticBinomialReduction"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:50"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.var "c") (.var "d")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")) (.pow (.app2 .add (.head ⟨"nums1", "i"⟩ (.args [])) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "x"))) (.int (-1)))))]
  independent := ["a", "b", "c", "p", "d", "e"]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0),
    .ne (.var "b") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))) (.int 2)))]
  priority := 206228
  description := "RUBI 5.3.4 #50"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:50" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#50"

/-- The heads `rubi05_03_04Rule058XTimesPowerOfLinearInArccotOverQuadraticBinomialReduction` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule058XTimesPowerOfLinearInArccotOverQuadraticBinomialReduction.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit]

/-- RUBI 5.3.4 #53 -/
def rubi05_03_04Rule061PowerOfLinearInArctanOverProductOfXAndQuadraticBinomialReduction : CalculusRule where
  id := "integration.rubi05_03_04Rule061PowerOfLinearInArctanOverProductOfXAndQuadraticBinomialReduction"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:53"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p")) (.pow (.app2 .mul (.var "x") (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.pow (.var "d") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p")) (.pow (.app2 .mul (.var "x") (.app2 .add (.head ⟨"nums1", "i"⟩ (.args [])) (.app2 .mul (.var "c") (.var "x")))) (.int (-1)))))]
  independent := ["a", "b", "c", "p", "d", "e"]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0),
    .ne (.var "b") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app2 .mul (.var "c") (.var "x")) (.int 2)))]
  priority := 206231
  description := "RUBI 5.3.4 #53"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:53" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#53"

/-- The heads `rubi05_03_04Rule061PowerOfLinearInArctanOverProductOfXAndQuadraticBinomialReduction` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule061PowerOfLinearInArctanOverProductOfXAndQuadraticBinomialReduction.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit]

/-- RUBI 5.3.4 #54 -/
def rubi05_03_04Rule062PowerOfLinearInArccotOverProductOfXAndQuadraticBinomialReduction : CalculusRule where
  id := "integration.rubi05_03_04Rule062PowerOfLinearInArccotOverProductOfXAndQuadraticBinomialReduction"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:54"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")) (.pow (.app2 .mul (.var "x") (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.pow (.var "d") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")) (.pow (.app2 .mul (.var "x") (.app2 .add (.head ⟨"nums1", "i"⟩ (.args [])) (.app2 .mul (.var "c") (.var "x")))) (.int (-1)))))]
  independent := ["a", "b", "c", "p", "d", "e"]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0),
    .ne (.var "b") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))) (.int 2)))]
  priority := 206232
  description := "RUBI 5.3.4 #54"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:54" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#54"

/-- The heads `rubi05_03_04Rule062PowerOfLinearInArccotOverProductOfXAndQuadraticBinomialReduction` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule062PowerOfLinearInArccotOverProductOfXAndQuadraticBinomialReduction.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit]

/-- RUBI 5.3.4 #156 -/
def rubi05_03_04Rule117XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanRewriting : CalculusRule where
  id := "integration.rubi05_03_04Rule117XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanRewriting"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:156"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p")) (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")))))]
  independent := ["f", "m", "d", "e", "q", "a", "b", "c", "p"]
  conditions := [.int (.var "q"),
    .int (.var "p"),
    .gt (.var "p") (.int 0),
    .or (.eq (.var "p") (.int 1)) (.int (.var "m")),
    .or (.gt (.var "q") (.int 0)) (.int (.var "m")),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 206287
  description := "RUBI 5.3.4 #156"
  provenance := migratedListProvenance "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:156" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#156"

/-- The heads `rubi05_03_04Rule117XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanRewriting` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule117XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanRewriting.heads : List HeadSemantics := []

/-- RUBI 5.3.4 #157 -/
def rubi05_03_04Rule118XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotRewriting : CalculusRule where
  id := "integration.rubi05_03_04Rule118XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotRewriting"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:157"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")) (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")))))]
  independent := ["f", "m", "d", "e", "q", "a", "b", "c", "p"]
  conditions := [.int (.var "q"),
    .int (.var "p"),
    .gt (.var "p") (.int 0),
    .or (.eq (.var "p") (.int 1)) (.int (.var "m")),
    .or (.gt (.var "q") (.int 0)) (.int (.var "m")),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 206288
  description := "RUBI 5.3.4 #157"
  provenance := migratedListProvenance "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:157" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#157"

/-- The heads `rubi05_03_04Rule118XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotRewriting` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule118XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotRewriting.heads : List HeadSemantics := []

/-- RUBI 5.3.4 #128 -/
def rubi05_03_04Rule140ArctanOverBinomialExpansion : CalculusRule where
  id := "integration.rubi05_03_04Rule140ArctanOverBinomialExpansion"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:128"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .arctan (.app2 .mul (.var "a") (.var "x"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.pow (.int 2) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.pow (.int 2) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "a")) (.var "x")))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.int (-1))))),
    ("I2", (.app2 .mul (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "a")) (.var "x")))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.int (-1)))))]
  independent := ["a", "c", "d", "n"]
  offCutComplex := [(.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.app2 .mul (.var "a") (.var "x"))))]
  priority := 206310
  description := "RUBI 5.3.4 #128"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:128" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#128"

/-- The heads `rubi05_03_04Rule140ArctanOverBinomialExpansion` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule140ArctanOverBinomialExpansion.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit]

/-- RUBI 5.3.4 #129 -/
def rubi05_03_04Rule141ArccotOverBinomialExpansion : CalculusRule where
  id := "integration.rubi05_03_04Rule141ArccotOverBinomialExpansion"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:129"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app1 .arctan (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.pow (.int 2) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.pow (.int 2) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1)))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.int (-1))))),
    ("I2", (.app2 .mul (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1)))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.int (-1)))))]
  independent := ["a", "c", "d", "n"]
  offCutComplex := [(.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1)))))]
  priority := 206311
  description := "RUBI 5.3.4 #129"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:129" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#129"

/-- The heads `rubi05_03_04Rule141ArccotOverBinomialExpansion` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule141ArccotOverBinomialExpansion.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit]

/-- RUBI 5.3.4 #130 -/
def rubi05_03_04Rule142LogOfXPowerTimesArctanOfXPowerOverXExpansion : CalculusRule where
  id := "integration.rubi05_03_04Rule142LogOfXPowerTimesArctanOfXPowerOverXExpansion"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:130"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app1 .ln (.app2 .mul (.var "d") (.pow (.var "x") (.var "m")))) (.app1 .arctan (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))) (.pow (.var "x") (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.pow (.int 2) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.pow (.int 2) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app1 .ln (.app2 .mul (.var "d") (.pow (.var "x") (.var "m")))) (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "c")) (.pow (.var "x") (.var "n")))))) (.pow (.var "x") (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.app1 .ln (.app2 .mul (.var "d") (.pow (.var "x") (.var "m")))) (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "c")) (.pow (.var "x") (.var "n")))))) (.pow (.var "x") (.int (-1)))))]
  independent := ["d", "m", "c", "n"]
  conditions := [.or (.ne (.var "n") (.int 0)) (.gt (.app2 .add (.int 1) (.pow (.var "c") (.int 2))) (.int 0))]
  offCutComplex := [(.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))]
  priority := 206312
  description := "RUBI 5.3.4 #130"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:130" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#130"

/-- The heads `rubi05_03_04Rule142LogOfXPowerTimesArctanOfXPowerOverXExpansion` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule142LogOfXPowerTimesArctanOfXPowerOverXExpansion.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit]

/-- RUBI 5.3.4 #131 -/
def rubi05_03_04Rule143LogOfXPowerTimesArccotOfXPowerOverXExpansion : CalculusRule where
  id := "integration.rubi05_03_04Rule143LogOfXPowerTimesArccotOfXPowerOverXExpansion"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:131"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app1 .ln (.app2 .mul (.var "d") (.pow (.var "x") (.var "m")))) (.app1 .arctan (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.int (-1))))) (.pow (.var "x") (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.pow (.int 2) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.pow (.int 2) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app1 .ln (.app2 .mul (.var "d") (.pow (.var "x") (.var "m")))) (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.int (-1))))))) (.pow (.var "x") (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.app1 .ln (.app2 .mul (.var "d") (.pow (.var "x") (.var "m")))) (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.int (-1))))))) (.pow (.var "x") (.int (-1)))))]
  independent := ["d", "m", "c", "n"]
  conditions := [.or (.ne (.var "n") (.int 0)) (.gt (.app2 .add (.int 1) (.pow (.var "c") (.int (-2)))) (.int 0))]
  offCutComplex := [(.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.int (-1)))))]
  priority := 206313
  description := "RUBI 5.3.4 #131"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:131" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#131"

/-- The heads `rubi05_03_04Rule143LogOfXPowerTimesArccotOfXPowerOverXExpansion` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule143LogOfXPowerTimesArccotOfXPowerOverXExpansion.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit]

/-- RUBI 5.3.4 #136 -/
def rubi05_03_04Rule148LogOfQuadraticBinomialTimesArctanOverXExpansion : CalculusRule where
  id := "integration.rubi05_03_04Rule148LogOfQuadraticBinomialTimesArctanOverXExpansion"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:136"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2))))) (.app1 .arctan (.app2 .mul (.var "c") (.var "x")))) (.pow (.var "x") (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .add (.app2 .add (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2))))) (.app2 .mul (.int (-1)) (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "c")) (.var "x")))))) (.app2 .mul (.int (-1)) (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "c")) (.var "x")))))) (.var "I1")) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.pow (.int 2) (.int (-1)))) (.var "I2"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.pow (.int 2) (.int (-1)))) (.var "I3")))
  integrals := [("I1", (.app2 .mul (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))) (.pow (.var "x") (.int (-1))))),
    ("I2", (.app2 .mul (.pow (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "c")) (.var "x")))) (.int 2)) (.pow (.var "x") (.int (-1))))),
    ("I3", (.app2 .mul (.pow (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "c")) (.var "x")))) (.int 2)) (.pow (.var "x") (.int (-1)))))]
  independent := ["f", "g", "c"]
  conditions := [.eq (.var "g") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "f")),
    .or (.ne (.var "c") (.int 0)) (.gt (.var "f") (.int 0))]
  offCutComplex := [(.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))), (.app2 .add (.int 1) (.pow (.app2 .mul (.var "c") (.var "x")) (.int 2)))]
  priority := 206318
  description := "RUBI 5.3.4 #136"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:136" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#136"

/-- The heads `rubi05_03_04Rule148LogOfQuadraticBinomialTimesArctanOverXExpansion` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule148LogOfQuadraticBinomialTimesArctanOverXExpansion.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit]

/-- RUBI 5.3.4 #137 -/
def rubi05_03_04Rule149LogOfQuadraticBinomialTimesArccotOverXExpansion : CalculusRule where
  id := "integration.rubi05_03_04Rule149LogOfQuadraticBinomialTimesArccotOverXExpansion"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:137"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2))))) (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))) (.pow (.var "x") (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .add (.app2 .add (.app2 .add (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2))))) (.app2 .mul (.int (-1)) (.app1 .ln (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2)))))) (.app2 .mul (.int (-1)) (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))) (.app2 .mul (.int (-1)) (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))) (.var "I1")) (.var "I2")) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.pow (.int 2) (.int (-1)))) (.var "I3"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.pow (.int 2) (.int (-1)))) (.var "I4")))
  integrals := [("I1", (.app2 .mul (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))) (.pow (.var "x") (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.app1 .ln (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2)))) (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))) (.pow (.var "x") (.int (-1))))),
    ("I3", (.app2 .mul (.pow (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.int 2)) (.pow (.var "x") (.int (-1))))),
    ("I4", (.app2 .mul (.pow (.app1 .ln (.app2 .add (.int 1) (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.int 2)) (.pow (.var "x") (.int (-1)))))]
  independent := ["f", "g", "c"]
  conditions := [.eq (.var "g") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "f"))]
  offCutComplex := [(.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))), (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2))), (.app2 .add (.int 1) (.pow (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))) (.int 2)))]
  priority := 206319
  description := "RUBI 5.3.4 #137"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:137" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#137"

/-- The heads `rubi05_03_04Rule149LogOfQuadraticBinomialTimesArccotOverXExpansion` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule149LogOfQuadraticBinomialTimesArccotOverXExpansion.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit]

/-- Rubi 4.17.3.0 5.3.4 #156 -/
def rubi05_03_04Rule156XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByParts : CalculusRule where
  id := "integration.rubi05_03_04Rule156XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByParts"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m:156"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))))))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2))))))))),
    ("I2", (.app2 .mul (.var "I1") (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["m", "d", "e", "f", "g", "a", "b", "c"]
  conditions := [.int (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))),
    .gt (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))) (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  offCutComplex := [(.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))), (.app2 .add (.int 1) (.pow (.app2 .mul (.var "c") (.var "x")) (.int 2)))]
  priority := 206326
  description := "Rubi 4.17.3.0 5.3.4 #156"
  provenance := releaseProvenance "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#156"

/-- The heads `rubi05_03_04Rule156XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByParts` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule156XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByParts.heads : List HeadSemantics := []

/-- Rubi 4.17.3.0 5.3.4 #157 -/
def rubi05_03_04Rule157XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByParts : CalculusRule where
  id := "integration.rubi05_03_04Rule157XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByParts"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m:157"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))))))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "I1")) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2))))))))),
    ("I2", (.app2 .mul (.var "I1") (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["m", "d", "e", "f", "g", "a", "b", "c"]
  conditions := [.int (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))),
    .gt (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))) (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  offCutComplex := [(.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))), (.app2 .add (.int 1) (.pow (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))) (.int 2)))]
  priority := 206327
  description := "Rubi 4.17.3.0 5.3.4 #157"
  provenance := releaseProvenance "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#157"

/-- The heads `rubi05_03_04Rule157XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByParts` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule157XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByParts.heads : List HeadSemantics := []

/-- Rubi 4.17.3.0 5.3.4 #158 -/
def rubi05_03_04Rule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByParts : CalculusRule where
  id := "integration.rubi05_03_04Rule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByParts"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m:158"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))))))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2))))))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.var "g")) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))))),
    ("I2", (.app2 .mul (.app2 .mul (.var "x") (.var "I1")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["m", "d", "e", "f", "g", "a", "b", "c"]
  conditions := [.int (.var "m"),
    .ne (.var "m") (.int (-1)),
    .ne (.var "m") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  offCutComplex := [(.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))), (.app2 .add (.int 1) (.pow (.app2 .mul (.var "c") (.var "x")) (.int 2)))]
  priority := 206328
  description := "Rubi 4.17.3.0 5.3.4 #158"
  provenance := releaseProvenance "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#158"

/-- The heads `rubi05_03_04Rule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByParts` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByParts.heads : List HeadSemantics := []

/-- Rubi 4.17.3.0 5.3.4 #159 -/
def rubi05_03_04Rule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByParts : CalculusRule where
  id := "integration.rubi05_03_04Rule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByParts"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m:159"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))))))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2))))))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.var "g")) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))),
    ("I2", (.app2 .mul (.app2 .mul (.var "x") (.var "I1")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["m", "d", "e", "f", "g", "a", "b", "c"]
  conditions := [.int (.var "m"),
    .ne (.var "m") (.int (-1)),
    .ne (.var "m") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  offCutComplex := [(.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))), (.app2 .add (.int 1) (.pow (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))) (.int 2)))]
  priority := 206329
  description := "Rubi 4.17.3.0 5.3.4 #159"
  provenance := releaseProvenance "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#159"

/-- The heads `rubi05_03_04Rule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByParts` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByParts.heads : List HeadSemantics := []

/-- RUBI 5.3.4 #146 -/
def rubi05_03_04Rule162FunctionTimesPowerOfLinearInArctanUnevaluated : CalculusRule where
  id := "integration.rubi05_03_04Rule162FunctionTimesPowerOfLinearInArctanUnevaluated"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:146"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))))]
  independent := ["a", "b", "c", "p"]
  priority := 206332
  description := "RUBI 5.3.4 #146"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:146" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#146"

/-- The heads `rubi05_03_04Rule162FunctionTimesPowerOfLinearInArctanUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule162FunctionTimesPowerOfLinearInArctanUnevaluated.heads : List HeadSemantics := []

/-- RUBI 5.3.4 #147 -/
def rubi05_03_04Rule163FunctionTimesPowerOfLinearInArccotUnevaluated : CalculusRule where
  id := "integration.rubi05_03_04Rule163FunctionTimesPowerOfLinearInArccotUnevaluated"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:147"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))))]
  independent := ["a", "b", "c", "p"]
  priority := 206333
  description := "RUBI 5.3.4 #147"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:147" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#147"

/-- The heads `rubi05_03_04Rule163FunctionTimesPowerOfLinearInArccotUnevaluated` uses, with their registered meanings. -/
noncomputable def rubi05_03_04Rule163FunctionTimesPowerOfLinearInArccotUnevaluated.heads : List HeadSemantics := []

/-- RUBI 5.3.4 #148 -/
def rubi05_03_04UnreleasedRule148XPowerTimesLinearPowerTimesLinearInArctanByParts : CalculusRule where
  id := "integration.rubi05_03_04UnreleasedRule148XPowerTimesLinearPowerTimesLinearInArctanByParts"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:148"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "q"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "q")))),
    ("I2", (.app2 .mul (.var "I1") (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["f", "m", "d", "e", "q", "a", "b", "c"]
  conditions := [.ne (.var "q") (.int (-1)),
    .int (.app2 .mul (.int 2) (.var "m")),
    .or (.int (.var "m")) (.int (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 1))),
    .or (.int (.var "m")) (.gt (.int 0) (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 1))),
    .or (.int (.var "m")) (.gt (.int 0) (.app2 .mul (.var "m") (.var "q"))),
    .or (.gt (.var "m") (.int 0)) (.int (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 1))),
    .or (.gt (.var "m") (.int 0)) (.gt (.int 0) (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 1))),
    .or (.gt (.var "m") (.int 0)) (.gt (.int 0) (.app2 .mul (.var "m") (.var "q"))),
    .or (.int (.var "q")) (.int (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 1))),
    .or (.int (.var "q")) (.gt (.int 0) (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 1))),
    .or (.int (.var "q")) (.gt (.int 0) (.app2 .mul (.var "m") (.var "q"))),
    .or (.gt (.var "q") (.int 0)) (.int (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 1))),
    .or (.gt (.var "q") (.int 0)) (.gt (.int 0) (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 1))),
    .or (.gt (.var "q") (.int 0)) (.gt (.int 0) (.app2 .mul (.var "m") (.var "q"))),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app2 .mul (.var "c") (.var "x")) (.int 2)))]
  priority := 206334
  description := "RUBI 5.3.4 #148"
  provenance := migratedListProvenance "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:148" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#148"

/-- The heads `rubi05_03_04UnreleasedRule148XPowerTimesLinearPowerTimesLinearInArctanByParts` uses, with their registered meanings. -/
noncomputable def rubi05_03_04UnreleasedRule148XPowerTimesLinearPowerTimesLinearInArctanByParts.heads : List HeadSemantics := []

/-- RUBI 5.3.4 #149 -/
def rubi05_03_04UnreleasedRule149XPowerTimesLinearPowerTimesLinearInArccotByParts : CalculusRule where
  id := "integration.rubi05_03_04UnreleasedRule149XPowerTimesLinearPowerTimesLinearInArccotByParts"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:149"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "q"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "I1")) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "q")))),
    ("I2", (.app2 .mul (.var "I1") (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["f", "m", "d", "e", "q", "a", "b", "c"]
  conditions := [.ne (.var "q") (.int (-1)),
    .int (.app2 .mul (.int 2) (.var "m")),
    .or (.int (.var "m")) (.int (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 1))),
    .or (.int (.var "m")) (.gt (.int 0) (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 1))),
    .or (.int (.var "m")) (.gt (.int 0) (.app2 .mul (.var "m") (.var "q"))),
    .or (.gt (.var "m") (.int 0)) (.int (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 1))),
    .or (.gt (.var "m") (.int 0)) (.gt (.int 0) (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 1))),
    .or (.gt (.var "m") (.int 0)) (.gt (.int 0) (.app2 .mul (.var "m") (.var "q"))),
    .or (.int (.var "q")) (.int (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 1))),
    .or (.int (.var "q")) (.gt (.int 0) (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 1))),
    .or (.int (.var "q")) (.gt (.int 0) (.app2 .mul (.var "m") (.var "q"))),
    .or (.gt (.var "q") (.int 0)) (.int (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 1))),
    .or (.gt (.var "q") (.int 0)) (.gt (.int 0) (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 1))),
    .or (.gt (.var "q") (.int 0)) (.gt (.int 0) (.app2 .mul (.var "m") (.var "q"))),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))) (.int 2)))]
  priority := 206335
  description := "RUBI 5.3.4 #149"
  provenance := migratedListProvenance "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:149" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#149"

/-- The heads `rubi05_03_04UnreleasedRule149XPowerTimesLinearPowerTimesLinearInArccotByParts` uses, with their registered meanings. -/
noncomputable def rubi05_03_04UnreleasedRule149XPowerTimesLinearPowerTimesLinearInArccotByParts.heads : List HeadSemantics := []

/-- RUBI 5.3.4 #150 -/
def rubi05_03_04UnreleasedRule150XPowerTimesLinearPowerTimesPowerOfLinearInArctanByParts : CalculusRule where
  id := "integration.rubi05_03_04UnreleasedRule150XPowerTimesLinearPowerTimesPowerOfLinearInArctanByParts"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:150"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p")) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "p")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "q")))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.app2 .mul (.var "I1") (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1))))))]
  independent := ["f", "m", "d", "e", "q", "a", "b", "c", "p"]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app2 .mul (.var "c") (.var "x")) (.int 2)))]
  priority := 206336
  description := "RUBI 5.3.4 #150"
  provenance := migratedListProvenance "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:150" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#150"

/-- The heads `rubi05_03_04UnreleasedRule150XPowerTimesLinearPowerTimesPowerOfLinearInArctanByParts` uses, with their registered meanings. -/
noncomputable def rubi05_03_04UnreleasedRule150XPowerTimesLinearPowerTimesPowerOfLinearInArctanByParts.heads : List HeadSemantics := []

/-- RUBI 5.3.4 #151 -/
def rubi05_03_04UnreleasedRule151XPowerTimesLinearPowerTimesPowerOfLinearInArccotByParts : CalculusRule where
  id := "integration.rubi05_03_04UnreleasedRule151XPowerTimesLinearPowerTimesPowerOfLinearInArccotByParts"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:151"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "p")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "q")))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.app2 .mul (.var "I1") (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1))))))]
  independent := ["f", "m", "d", "e", "q", "a", "b", "c", "p"]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))) (.int 2)))]
  priority := 206337
  description := "RUBI 5.3.4 #151"
  provenance := migratedListProvenance "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:151" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#151"

/-- The heads `rubi05_03_04UnreleasedRule151XPowerTimesLinearPowerTimesPowerOfLinearInArccotByParts` uses, with their registered meanings. -/
noncomputable def rubi05_03_04UnreleasedRule151XPowerTimesLinearPowerTimesPowerOfLinearInArccotByParts.heads : List HeadSemantics := []

/-- RUBI 5.3.4 #152 -/
def rubi05_03_04UnreleasedRule152QuadraticBinomialPowerTimesLinearInArctanByParts : CalculusRule where
  id := "integration.rubi05_03_04UnreleasedRule152QuadraticBinomialPowerTimesLinearInArctanByParts"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:152"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2")))
  integrals := [("I1", (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))),
    ("I2", (.app2 .mul (.var "I1") (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["d", "e", "q", "a", "b", "c"]
  conditions := [.or (.int (.var "q")) (.int (.app2 .add (.var "q") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))))),
    .or (.int (.var "q")) (.gt (.int 0) (.app2 .add (.var "q") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))))),
    .ne (.var "e") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app2 .mul (.var "c") (.var "x")) (.int 2)))]
  priority := 206338
  description := "RUBI 5.3.4 #152"
  provenance := migratedListProvenance "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:152" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#152"

/-- The heads `rubi05_03_04UnreleasedRule152QuadraticBinomialPowerTimesLinearInArctanByParts` uses, with their registered meanings. -/
noncomputable def rubi05_03_04UnreleasedRule152QuadraticBinomialPowerTimesLinearInArctanByParts.heads : List HeadSemantics := []

/-- RUBI 5.3.4 #153 -/
def rubi05_03_04UnreleasedRule153QuadraticBinomialPowerTimesLinearInArccotByParts : CalculusRule where
  id := "integration.rubi05_03_04UnreleasedRule153QuadraticBinomialPowerTimesLinearInArccotByParts"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:153"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "I1")) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2")))
  integrals := [("I1", (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))),
    ("I2", (.app2 .mul (.var "I1") (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["d", "e", "q", "a", "b", "c"]
  conditions := [.or (.int (.var "q")) (.int (.app2 .add (.var "q") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))))),
    .or (.int (.var "q")) (.gt (.int 0) (.app2 .add (.var "q") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))))),
    .ne (.var "e") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))) (.int 2)))]
  priority := 206339
  description := "RUBI 5.3.4 #153"
  provenance := migratedListProvenance "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:153" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#153"

/-- The heads `rubi05_03_04UnreleasedRule153QuadraticBinomialPowerTimesLinearInArccotByParts` uses, with their registered meanings. -/
noncomputable def rubi05_03_04UnreleasedRule153QuadraticBinomialPowerTimesLinearInArccotByParts.heads : List HeadSemantics := []

/-- RUBI 5.3.4 #158 -/
def rubi05_03_04UnreleasedRule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByParts : CalculusRule where
  id := "integration.rubi05_03_04UnreleasedRule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByParts"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:158"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))))))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2))))))))),
    ("I2", (.app2 .mul (.var "I1") (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["m", "d", "e", "f", "g", "a", "b", "c"]
  conditions := [.int (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))),
    .gt (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))) (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  offCutComplex := [(.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))), (.app2 .add (.int 1) (.pow (.app2 .mul (.var "c") (.var "x")) (.int 2)))]
  priority := 206342
  description := "RUBI 5.3.4 #158"
  provenance := migratedListProvenance "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:158" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#158"

/-- The heads `rubi05_03_04UnreleasedRule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByParts` uses, with their registered meanings. -/
noncomputable def rubi05_03_04UnreleasedRule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByParts.heads : List HeadSemantics := []

/-- RUBI 5.3.4 #159 -/
def rubi05_03_04UnreleasedRule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByParts : CalculusRule where
  id := "integration.rubi05_03_04UnreleasedRule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByParts"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:159"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))))))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "I1")) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2))))))))),
    ("I2", (.app2 .mul (.var "I1") (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["m", "d", "e", "f", "g", "a", "b", "c"]
  conditions := [.int (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))),
    .gt (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))) (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  offCutComplex := [(.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))), (.app2 .add (.int 1) (.pow (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))) (.int 2)))]
  priority := 206343
  description := "RUBI 5.3.4 #159"
  provenance := migratedListProvenance "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:159" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#159"

/-- The heads `rubi05_03_04UnreleasedRule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByParts` uses, with their registered meanings. -/
noncomputable def rubi05_03_04UnreleasedRule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByParts.heads : List HeadSemantics := []

/-- RUBI 5.3.4 #160 -/
def rubi05_03_04UnreleasedRule160XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByParts : CalculusRule where
  id := "integration.rubi05_03_04UnreleasedRule160XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByParts"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:160"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))))))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2))))))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "e")) (.var "g")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))))),
    ("I2", (.app2 .mul (.app2 .mul (.var "x") (.var "I1")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["m", "d", "e", "f", "g", "a", "b", "c"]
  conditions := [.int (.var "m"),
    .ne (.var "m") (.int (-1)),
    .ne (.var "m") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  offCutComplex := [(.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))), (.app2 .add (.int 1) (.pow (.app2 .mul (.var "c") (.var "x")) (.int 2)))]
  priority := 206344
  description := "RUBI 5.3.4 #160"
  provenance := migratedListProvenance "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:160" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#160"

/-- The heads `rubi05_03_04UnreleasedRule160XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByParts` uses, with their registered meanings. -/
noncomputable def rubi05_03_04UnreleasedRule160XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByParts.heads : List HeadSemantics := []

/-- RUBI 5.3.4 #161 -/
def rubi05_03_04UnreleasedRule161XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByParts : CalculusRule where
  id := "integration.rubi05_03_04UnreleasedRule161XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByParts"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:161"
  shape := .antiderivShared; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))))))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2))))))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "e")) (.var "g")) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))),
    ("I2", (.app2 .mul (.app2 .mul (.var "x") (.var "I1")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["m", "d", "e", "f", "g", "a", "b", "c"]
  conditions := [.int (.var "m"),
    .ne (.var "m") (.int (-1)),
    .ne (.var "m") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0)]
  offCutComplex := [(.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))), (.app2 .add (.int 1) (.pow (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))) (.int 2)))]
  priority := 206345
  description := "RUBI 5.3.4 #161"
  provenance := migratedListProvenance "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:161" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#161"

/-- The heads `rubi05_03_04UnreleasedRule161XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByParts` uses, with their registered meanings. -/
noncomputable def rubi05_03_04UnreleasedRule161XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByParts.heads : List HeadSemantics := []

end

end OSR.Rubi
