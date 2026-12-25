import OSRTest.CoreV2

/-! Fixture rules of `OSRTest/Discovery.lean` (statements only, like a generated
`Stated` module).  Each rule is a test rule of `OSRTest/CoreV2.lean` under a new identifier. -/

namespace OSRTest.Discovery.Fix

open OSR OSR.Calculus

/-- Proved by `good_holds_real_integer_exponents`. -/
def good : CalculusRule := { OSRTest.CoreV2.r91n12 with id := "test.good", independent := ["a", "u"] }
def good.heads : List HeadSemantics := []

/-- Refuted by `bad_not_holds_real_integer_exponents`, with a docstring. -/
def bad : CalculusRule := { OSRTest.CoreV2.r91n12Wrong with id := "test.bad", independent := ["a", "u"] }
def bad.heads : List HeadSemantics := []

/-- `wrongType_holds_real_integer_exponents` has the right name and the wrong type. -/
def wrongType : CalculusRule := { OSRTest.CoreV2.r91n12 with id := "test.wrong_type", independent := ["a", "u"] }
def wrongType.heads : List HeadSemantics := []

/-- `wrongModule_holds_real_integer_exponents` has the right type in the wrong module. -/
def wrongModule : CalculusRule := { OSRTest.CoreV2.r91n12 with id := "test.wrong_module", independent := ["a", "u"] }
def wrongModule.heads : List HeadSemantics := []

/-- `noDoc_not_holds_real_integer_exponents` has no docstring. -/
def noDoc : CalculusRule := { OSRTest.CoreV2.r91n12Wrong with id := "test.no_doc", independent := ["a", "u"] }
def noDoc.heads : List HeadSemantics := []

/-- `emptyDoc_not_holds_real_integer_exponents` has a blank docstring. -/
def emptyDoc : CalculusRule := { OSRTest.CoreV2.r91n12Wrong with id := "test.empty_doc", independent := ["a", "u"] }
def emptyDoc.heads : List HeadSemantics := []

/-- Uses the symbol of a head with a meaning that is not the one of `OSR/Heads`. -/
def ownHead : CalculusRule := { OSRTest.CoreV2.r91n12 with
  id := "test.own_head", independent := ["a", "u"]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (OSR.Expr.args [.var "x"]) .nil] }
def ownPolyQ : HeadSemantics := { sym := ⟨"rubi1", "PolyQ"⟩ }
def ownHead.heads : List HeadSemantics := [ownPolyQ]

/-- Not v1 (a function metavariable), with a v1 `Holds` theorem `vacuous_holds_real_integer_exponents`. -/
def vacuous : CalculusRule := { OSRTest.CoreV2.r91n12 with id := "test.vacuous", independent := ["a", "u"] }

/-- Not v1 (excluded points), with a true v1 `Holds` theorem `excluded_holds_real_integer_exponents`, which says nothing
about the excluded points. -/
def excluded : CalculusRule where
  id := "test.excluded"
  shape := .antideriv
  x := "x"
  body := .int 1
  result := .var "x"
  excluded := [.var "x"]
  priority := 0
  description := "excluded points test"
  provenance := provenanceFromCalculusRulesAndRubi "excluded-points-test"

/-- `∫ 1 dx = x`, stated over ℝ only where `x x > 0`: the point `0` is left out, and
`offCutThin_branch_cuts_thin_real` proves that this is no interval. -/
def offCutThin : CalculusRule where
  id := "test.off_cut_thin"
  shape := .antideriv
  x := "x"
  body := .int 1
  result := .var "x"
  offCutReal := [.app2 .mul (.var "x") (.var "x")]
  priority := 0
  description := "branch cuts test"
  provenance := provenanceFromCalculusRulesAndRubi "branch-cuts-test"
def offCutThin.heads : List HeadSemantics := []

/-- The same where `x > 0`: an interval is left out, and the rule is proved on part of the domain. -/
def offCutHalf : CalculusRule :=
  { offCutThin with id := "test.off_cut_half", offCutReal := [.var "x"] }
def offCutHalf.heads : List HeadSemantics := []

/-- `offCutHalfWrong_branch_cuts_thin_real` says only that some interval is left. -/
def offCutHalfWrong : CalculusRule := { offCutHalf with id := "test.off_cut_half_wrong" }
def offCutHalfWrong.heads : List HeadSemantics := []

/-- `offCutUnproved_branch_cuts_thin_real` goes with no proof of the rule. -/
def offCutUnproved : CalculusRule := { offCutThin with id := "test.off_cut_unproved" }
def offCutUnproved.heads : List HeadSemantics := []

/-- `∫ ln x = ln (-x)` (wrong, of course): no `x` has a real value of both sides, which
`noCommon_no_common_real_domain` proves. -/
def noCommon : CalculusRule where
  id := "test.no_common"
  x := "x"
  shape := .antideriv
  body := .app1 .ln (.var "x")
  result := .app1 .ln (.app2 .mul (.int (-1)) (.var "x"))
  description := "Two sides that never both have a real value."
  priority := 0
  provenance := OSRTest.CoreV2.r91n12.provenance

/-- `noCommonWrong_no_common_real_domain` has the wrong type. -/
def noCommonWrong : CalculusRule := { noCommon with id := "test.no_common_wrong" }

end OSRTest.Discovery.Fix

-- The fixture rules pass the exporter's checks of a rule's value.
#guard OSRTest.Discovery.Fix.good.residualIntegralsWellFormed && OSRTest.Discovery.Fix.bad.residualIntegralsWellFormed
