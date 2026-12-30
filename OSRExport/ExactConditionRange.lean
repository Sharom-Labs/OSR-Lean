import OSR.Toolkit.ExactConditionRange
import OSRExport.Discovery
import OSRText.Table

/-! Verification of `exact, proved` range rows. -/

open Lean Meta OSR OSR.Calculus

namespace OSRExport

/-- Only the verdict on the whole rule is an assertion of proved exactness. -/
def exactConditionRanges (text : String) : Std.HashMap String (List Domain) := Id.run do
  let mut out := {}
  for row in OSRText.tableRows text do
    if row[1]? != some "*" then continue
    let ds := [(3, Domain.real), (4, Domain.complex)].filterMap fun (i, d) =>
      if row[i]? == some "exact, proved" then some d else none
    if !ds.isEmpty then out := out.insert row[0]! ds
  return out

/-- Pair the necessity theorem with a checked proof of sufficiency on the
whole stated domain. A proof off extra cuts does not establish sufficiency. -/
def auditExactConditionRanges (exact : List Domain) (d : Discovery.DiscoveredRule) : MetaM (Array Json) :=
  exact.toArray.mapM fun dom => do
    let row := d.row
    let thm : Name := .str row.ruleDecl.getPrefix
      s!"{row.ruleDecl.getString!}_condition_range_exact_{Discovery.domainKey dom}"
    unless [.antideriv, .antiderivRec, .antiderivSubst, .antiderivShared].contains d.rule.shape do
      throwError "{thm}: exactness currently requires an integration rule"
    Discovery.checkPlace row thm
    let some proof := d.found.find? (fun f => f.claim.domain == dom && !f.claim.refuted &&
      f.claim.kind.isFractional && (f.claim.kind.usesHeads || d.rule.headSymbols.isEmpty))
      | throwError "{thm}: expected an audited all-exponent sufficiency theorem"
    unless d.rule.excluded.isEmpty && (if dom == .real then d.rule.offCutReal else d.rule.offCutComplex).isEmpty do
      throwError "{thm}: the proof of sufficiency must not exclude extra points"
    let heads := if d.rule.headSymbols.isEmpty then mkApp (mkConst ``List.nil [Level.zero]) (mkConst ``HeadSemantics)
      else mkConst (row.ruleDecl ++ `heads)
    let axioms ← Discovery.checkTheorem row thm <|
      mkApp3 (mkConst ``CalculusRule.ExactConditionRange) (mkConst row.ruleDecl) heads
        (mkConst (Discovery.domainConstantName dom))
    return Json.mkObj [("id", toJson row.id), ("domain", toJson (Discovery.domainKey dom)),
      ("theorem", toJson thm.toString), ("axioms", toJson (axioms.map toString)),
      ("sufficiency", toJson proof.thm.toString)]

end OSRExport
