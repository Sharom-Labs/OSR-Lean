module

public import OSR.HeadSemantics
public import OSR.Heads.Comparison
public import OSR.Heads.Nonconstant
public import OSR.IntegrationFindings
public import OSR.IntegrationNum1.Provenance
public import OSR.Rubi.Stated.Common
public import OSR.Toolkit.Statements

@[expose] public section

/-! # Rubi section 4.7.5: factors of a power, off the branch cuts -/

namespace OSR.Rubi.S4_7_5

open OSR OSR.Calculus OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 4.7.5 #67, for a differentiable function, off the branch cuts -/
def rule79_offCut : CRule where
  id := "integration.rubi_4_7_5_r67_off_cut"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:67"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "a") (.fn "v" (.args [(.var "x")]))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.fn "k" (.args [(.var "p")]))) (.pow (.app2 .mul (.var "a") (.fn "v" (.args [(.var "x")]))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.pow (.pow (.fn "v" (.args [(.var "x")])) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")]))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.fn "v" (.args [(.var "x")])) (.var "p"))))]
  independent := ["a", "p"]
  conditions := [.int (.fn "k" (.args [(.var "p")])),
    .ne (.var "a") (.int 0),
    .pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args []),
    .pred Heads.nonconstantSymbol "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [])]
  offCutComplex := [(.app2 .mul (.var "a") (.fn "v" (.args [(.var "x")]))), (.fn "v" (.args [(.var "x")]))]
  priority := 205633
  description := "RUBI 4.7.5 #67, for a differentiable function, off the branch cuts"
  provenance := migratedList "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:67" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#67"

/-- The heads `rule79_offCut` uses, with their registered meanings. -/
noncomputable def rule79_offCut.heads : List OSR.HeadSem := [OSR.Heads.differentiable, OSR.Heads.nonconstant]

/-- RUBI 4.7.5 #68, for a differentiable function, off the branch cuts -/
def rule80_offCut : CRule where
  id := "integration.rubi_4_7_5_r68_off_cut"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:68"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.pow (.fn "v" (.args [(.var "x")])) (.var "m")) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.pow (.fn "v" (.args [(.var "x")])) (.var "m")) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")]))))) (.pow (.pow (.fn "v" (.args [(.var "x")])) (.app2 .mul (.var "m") (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "p")])))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.fn "v" (.args [(.var "x")])) (.app2 .mul (.var "m") (.var "p")))))]
  independent := ["m", "p"]
  conditions := [.int (.fn "k" (.args [(.var "p")])),
    .ne (.var "m") (.int 0),
    .pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args []),
    .pred Heads.nonconstantSymbol "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [])]
  offCutComplex := [(.pow (.fn "v" (.args [(.var "x")])) (.var "m")), (.fn "v" (.args [(.var "x")]))]
  priority := 205634
  description := "RUBI 4.7.5 #68, for a differentiable function, off the branch cuts"
  provenance := migratedList "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:68" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#68"

/-- The heads `rule80_offCut` uses, with their registered meanings. -/
noncomputable def rule80_offCut.heads : List OSR.HeadSem := [OSR.Heads.differentiable, OSR.Heads.nonconstant]

/-- RUBI 4.7.5 #14, for a differentiable function, off the branch cuts -/
def rule14_offCut : CRule where
  id := "integration.rubi_4_7_5_r14_off_cut"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:14"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .mul (.var "a") (.pow (.app2 .mul (.var "b") (.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]))) (.var "p"))) (.var "n"))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.fn "k" (.args [(.var "n")]))) (.pow (.app2 .mul (.var "a") (.pow (.app2 .mul (.var "b") (.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]))) (.var "p"))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "n")])))))) (.pow (.pow (.app2 .mul (.var "b") (.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]))) (.app2 .mul (.var "p") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "n")])))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .mul (.var "b") (.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]))) (.app2 .mul (.var "n") (.var "p"))))]
  independent := ["a", "b", "c", "d", "p", "n"]
  conditions := [.int (.fn "k" (.args [(.var "n")])),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0),
    .pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]))]) (.args []),
    .pred Heads.nonconstantSymbol "x" (.args [(.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]))]) (.args [])]
  offCutComplex := [(.app2 .mul (.var "a") (.pow (.app2 .mul (.var "b") (.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]))) (.var "p"))), (.app2 .mul (.var "b") (.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])))]
  priority := 205568
  description := "RUBI 4.7.5 #14, for a differentiable function, off the branch cuts"
  provenance := migratedList "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:14" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#14"

/-- The heads `rule14_offCut` uses, with their registered meanings. -/
noncomputable def rule14_offCut.heads : List OSR.HeadSem := [OSR.Heads.differentiable, OSR.Heads.nonconstant]

/-- RUBI 4.7.5 #64, for a differentiable function, off the branch cuts -/
def rule69_offCut : CRule where
  id := "integration.rubi_4_7_5_r64_off_cut"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:64"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "a") (.pow (.app2 .mul (.var "b") (.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]))) (.var "p"))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.fn "k" (.args [(.var "n")]))) (.pow (.app2 .mul (.var "a") (.pow (.app2 .mul (.var "b") (.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]))) (.var "p"))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "n")])))))) (.pow (.pow (.app2 .mul (.var "b") (.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]))) (.app2 .mul (.var "p") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "n")])))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "b") (.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]))) (.app2 .mul (.var "n") (.var "p")))))]
  independent := ["a", "b", "c", "d", "p", "n"]
  conditions := [.int (.fn "k" (.args [(.var "n")])),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0),
    .pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]))]) (.args []),
    .pred Heads.nonconstantSymbol "x" (.args [(.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]))]) (.args [])]
  offCutComplex := [(.app2 .mul (.var "a") (.pow (.app2 .mul (.var "b") (.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))]))) (.var "p"))), (.app2 .mul (.var "b") (.fn "F" (.args [(.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))])))]
  priority := 205623
  description := "RUBI 4.7.5 #64, for a differentiable function, off the branch cuts"
  provenance := migratedList "rubi:4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions:64" "4 Trig functions/4.7 Miscellaneous/4.7.5 Inert trig functions.m#64"

/-- The heads `rule69_offCut` uses, with their registered meanings. -/
noncomputable def rule69_offCut.heads : List OSR.HeadSem := [OSR.Heads.differentiable, OSR.Heads.nonconstant]

end OSR.Rubi.S4_7_5
