import OSR.Toolkit.VariantCoverage
import OSRExport.Discovery

/-! Audited coverage receipts are separate from the verification of the written result. -/

open Lean Meta OSR OSR.Calculus

namespace OSRExport

/-- The standard coverage theorem name for one domain. -/
def variantCoverageName (decl : Name) (d : Domain) : Name :=
  .str decl.getPrefix s!"{decl.getString!}_covered_by_variants_{Discovery.domainKey d}"

private def variantDecls : Lean.Expr → Option (List Name)
  | .app (.const n _) _ => if n == ``List.nil then some [] else none
  | .app (.app (.app (.const n _) _) (.const v [])) tail =>
    if n == ``List.cons then (variantDecls tail).map (v :: ·) else none
  | _ => none

private def integrates (r : CalculusRule) : Bool :=
  r.shape == .antideriv || r.shape == .antiderivRec || r.shape == .antiderivSubst || r.shape == .antiderivShared

/-- Every listed case is itself an audited antiderivative theorem. Do not
accept a proof for a different family, an anonymous list member, or an
integer-only proof of a case over the full fractional-power source. -/
def auditVariantCoverage (discover : Discovery.LayoutRow → MetaM Discovery.DiscoveredRule)
    (rows : Std.HashMap Name Discovery.LayoutRow) (writtenSources : Array String)
    (original : Discovery.DiscoveredRule) : MetaM (Array Json) := do
  let row := original.row
  let env ← getEnv
  let mut out := #[]
  for dom in [Domain.real, .complex] do
    let name := variantCoverageName row.ruleDecl dom
    let some info := env.find? name | continue
    Discovery.checkPlace row name
    unless writtenSources.contains row.id do
      throwError "{name}: register the faithful written source in data/variant-coverage-sources.tsv"
    unless integrates original.rule && !row.noInstance.contains dom && !original.headless.contains dom do
      throwError "{name}: the written source must be an integration rule in this domain"
    unless info.type.isAppOfArity ``CalculusRule.CoveredByVariants 4 do
      throwError "{name}: expected CoveredByVariants"
    let cases := info.type.getArg! 2
    let some names := variantDecls cases | throwError "{name}: list the case declarations explicitly"
    unless !names.isEmpty && names.eraseDups == names do
      throwError "{name}: expected distinct case declarations"
    let heads := if original.rule.headSymbols.isEmpty then mkApp (mkConst ``List.nil [Level.zero]) (mkConst ``HeadSemantics)
      else mkConst (row.ruleDecl ++ `heads)
    let axioms ← Discovery.checkTheorem row name <|
      mkApp4 (mkConst ``CalculusRule.CoveredByVariants) (mkConst row.ruleDecl) heads cases
        (mkConst (Discovery.domainConstantName dom))
    let cases ← names.mapM fun decl => do
      let some caseRow := rows[decl]? | throwError "{name}: {decl} is not in the layout"
      let v ← discover caseRow
      unless integrates v.rule && original.rule.legacyId.isSome && original.rule.legacyId == v.rule.legacyId do
        throwError "{name}: {decl} must integrate the same written rule"
      let some proof := v.found.find? (fun f => f.claim.domain == dom && !f.claim.refuted &&
        f.claim.kind.isFractional && (f.claim.kind.usesHeads || v.rule.headSymbols.isEmpty))
        | throwError "{name}: {decl} has no audited all-exponent proof in {Discovery.domainKey dom}"
      pure <| Json.mkObj [("id", toJson v.rule.id), ("theorem", toJson proof.thm.toString)]
    out := out.push <| Json.mkObj [("id", toJson row.id), ("domain", toJson (Discovery.domainKey dom)),
      ("theorem", toJson name.toString), ("axioms", toJson (axioms.map toString)), ("variants", toJson cases)]
  return out

end OSRExport
