import OSR.Calculus.Catalog
import OSRExport.CalculusText
import OSRExport.CatalogueAudit

/-!
# The rule sets calculus and Integration

The export of the calculus catalogue, and what the Integration set says about itself.  Its rules are exported section by
section (`OSRExport/Integration.lean`).
-/

open Lean Meta OSR OSR.Export

namespace OSRExport

open OSRExport.Discovery (standardAxioms)

/-- Audit one calculus rule: declaration, well-formedness, registry symbols,
and for each listed domain a theorem of type exactly
`OSR.Calculus.CalculusRule.Holds <decl> <domain>` with the standard axioms. -/
def auditCalculusEntry (evalCRule : Name → MetaM Calculus.CalculusRule) (e : Calculus.CalculusCatalogEntry) : MetaM (List Verification) := do
  let r ← evalCRule e.ruleDecl
  unless r == e.rule do
    throwError "{e.rule.id}: catalogue rule differs from declaration {e.ruleDecl}"
  unless e.rule.shape == .antiderivRec || e.rule.shape == .antiderivSubst ||
      e.rule.shape == .antiderivShared || e.rule.wellFormed do
    throwError "{e.rule.id}: ill-formed calculus rule"
  unless e.rule.residualIntegralsWellFormed do
    throwError "{e.rule.id}: ill-formed residual integrals"
  unless e.rule.offCutReal.isEmpty && e.rule.offCutComplex.isEmpty do
    throwError "{e.rule.id}: a v1 statement does not read branch cuts"
  unless e.rule.excluded.isEmpty do
    throwError "{e.rule.id}: a v1 statement does not read excluded points"
  unless e.rule.conditionsWellFormed do
    throwError "{e.rule.id}: conditions mention the bound variable or a non-antiderivative rule has conditions"
  for s in e.rule.symbols do
    if (Registry.lookup s).isNone then
      throwError "{e.rule.id}: OpenMath symbol {s.uri} is not in the registry"
  let mut out := []
  for d in [Domain.real, Domain.complex] do
    let assurance := Registry.mappingAssurance e.rule.symbols d
    match e.proofs.lookup d with
    | some thm =>
      let some info := (← getEnv).find? thm
        | throwError "{e.rule.id}: proof {thm} does not exist"
      unless info matches .thmInfo _ do
        throwError "{e.rule.id}: {thm} is not a theorem"
      let domainConst := match d with
        | .real => ``OSR.Domain.real
        | .complex => ``OSR.Domain.complex
        | .boolean => ``OSR.Domain.boolean
      let expected := mkApp2 (mkConst ``Calculus.CalculusRule.Holds) (mkConst e.ruleDecl)
        (mkConst domainConst)
      unless info.type == expected do
        throwError "{e.rule.id}: {thm} has type{indentExpr info.type}\nexpected{indentExpr expected}"
      let axioms := (← collectAxioms thm).toList.mergeSort (·.toString ≤ ·.toString)
      let forbidden := axioms.filter (· ∉ standardAxioms)
      unless forbidden.isEmpty do
        throwError "{e.rule.id}: {thm} depends on forbidden axioms {forbidden}"
      let v : Verification :=
        { domain := d, status := .proved, theoremName := some thm,
          statement := some s!"OSR.Calculus.CalculusRule.Holds {e.ruleDecl} {domainConst}", axioms,
          mappingAssurance := assurance, certified := assurance.certifiable }
      out := out ++ [v]
    | none =>
      match e.counterexamples.lookup d with
      | some thm =>
        let some info := (← getEnv).find? thm
          | throwError "{e.rule.id}: counterexample {thm} does not exist"
        let domainConst := match d with
          | .real => ``OSR.Domain.real
          | .complex => ``OSR.Domain.complex
          | .boolean => ``OSR.Domain.boolean
        let expected := mkApp (mkConst ``Not) (mkApp2 (mkConst ``Calculus.CalculusRule.Holds)
          (mkConst e.ruleDecl) (mkConst domainConst))
        unless info.type == expected do
          throwError "{e.rule.id}: {thm} has type{indentExpr info.type}\nexpected{indentExpr expected}"
        let axioms := (← collectAxioms thm).toList.mergeSort (·.toString ≤ ·.toString)
        unless (axioms.filter (· ∉ standardAxioms)).isEmpty do
          throwError "{e.rule.id}: {thm} depends on forbidden axioms"
        let v : Verification :=
          { domain := d, status := .counterexample, theoremName := some thm,
            statement := some s!"¬ OSR.Calculus.CalculusRule.Holds {e.ruleDecl} {domainConst}", axioms,
            mappingAssurance := assurance, certified := false }
        out := out ++ [v]
      | none =>
        let status := statusWithoutProof (e.unproved.contains d) assurance
        let v : Verification :=
          { domain := d, status, theoremName := none, statement := none, axioms := [],
            mappingAssurance := assurance, certified := false }
        out := out ++ [v]
  return out

/-- Inputs: every rule pattern, the patterns with another bound variable, and
inputs no rule matches. -/
def calculusSeeds : List (String × Calculus.CalculusTerm) :=
  (Calculus.calculusRuleCatalog.map fun e =>
    let r := e.rule
    (s!"pattern.{r.id}", match r.shape with
      | .deriv => Calculus.CalculusTerm.diff r.x r.body
      | .limit => Calculus.CalculusTerm.limit r.point r.x r.body
      | .antideriv | .antiderivRec | .antiderivSubst | .antiderivShared =>
        Calculus.CalculusTerm.integral r.x r.body)) ++
  (Calculus.calculusRuleCatalog.map fun e =>
    let r := e.rule
    let σ : Substitution := [(r.x, .var "t")]
    (s!"renamed.{r.id}", match r.shape with
      | .deriv => Calculus.CalculusTerm.diff "t" (r.body.subst σ)
      | .limit => Calculus.CalculusTerm.limit r.point "t" (r.body.subst σ)
      | .antideriv | .antiderivRec | .antiderivSubst | .antiderivShared =>
        Calculus.CalculusTerm.integral "t" (r.body.subst σ))) ++
  [("independent.constant_body", .diff "t" (.app1 .sin (.var "u"))),
   ("independent.limit_of_constant", .limit (.int 1) "t" (.app1 .sin (.var "u"))),
   ("independent.body_mentions_bound", .diff "t" (.app2 .mul boundVariableT (.var "u"))),
   ("nomatch.sin_of_double", .diff "t" (.app1 .sin (.app2 .mul (.int 2) boundVariableT))),
   ("nomatch.limit_at_one", .limit (.int 1) "t" (.app2 .div (.app1 .sin boundVariableT) boundVariableT)),
   ("nomatch.square", .diff "t" (.pow boundVariableT (.int 2))),
   ("normal.lambda", .lam "t" (.app1 .cos boundVariableT))]

def calculusRuleSet : CalculusRuleSet where
  name := "calculus"
  title := "Calculus"
  catalog := Calculus.calculusRuleCatalog
  notMigrated := Calculus.unmigratedRules
  seeds := calculusSeeds
  statement := "A derivative rule `diff(λx. F) ⟶ λx. G` states that wherever `F` is defined
near `t`, `v ↦ F[x := v]` has derivative `G[x := t]` at `t` (`HasDerivAt`). A
limit rule `limit(a, both_sides, λx. F) ⟶ L` states `Tendsto` along `𝓝[≠] a`."
  strategy := "Rules apply at the root of a `diff` or `limit` term (their bodies are field
expressions, to which no calculus rule applies); the result of a rule is a
lambda or a value, so normalization takes at most one step
(`OSR.Calculus.rewriteWithFirstMatchingRule_eq_none_of_eq_some`)."

/-- Audit a calculus set and write its rule set, reports, and conformance cases
(for the Integration set: `exportIntegration`). -/
def exportCalculusRuleSet (evalCRule : Name → MetaM Calculus.CalculusRule) (outDir : String) (build : BuildInfo) (cs : CalculusRuleSet) : MetaM Nat := do
  let ids := cs.catalog.map (·.rule.id)
  unless ids.eraseDups.length == ids.length do
    throwError "duplicate rule identifiers in the {cs.title} catalogue"
  let mut audited : Array (Calculus.CalculusCatalogEntry × List Verification) := #[]
  for e in cs.catalog do
    audited := audited.push (e, ← withCurrHeartbeats (auditCalculusEntry evalCRule e))
  let syms := ((audited.toList.map (exportedSymbols ·.1.rule false)).flatten.eraseDups).filterMap symbolTableEntry?
  let doc := calculusRuleSetJson cs build (ids.map jsonString).toArray (syms.map symbolJson).toArray
    (audited.map fun (e, vs) => calculusRuleJson build e vs)
  IO.FS.writeFile (outDir ++ s!"/{cs.name}.osr.json") (doc.pretty ++ "\n")
  let c := calculusStatusCounts (audited.toList.map (·.2))
  let withFindings := (audited.filter (!·.1.findings.isEmpty)).size
  let report := calculusReportJson cs build audited.size withFindings c cs.seeds.length
  IO.FS.writeFile (outDir ++ s!"/{cs.name}.report.json") (report.pretty ++ "\n")
  let rows := audited.toList.map fun (e, vs) => calculusReportRow e vs
  let findings := (audited.toList.filter (!·.1.findings.isEmpty)).map (calculusFinding ·.1)
  IO.FS.writeFile (outDir ++ s!"/{cs.name}.report.md")
    (calculusReportMarkdown cs build audited.size c rows findings cs.seeds.length)
  let rules := cs.provedRealRules
  let cases := cs.seeds.toArray.map fun (name, t) => calculusConformanceCaseJson name t (Calculus.rewriteWithFirstMatchingRule rules t)
  IO.FS.writeFile (outDir ++ s!"/conformance/{cs.name}.cases.json")
    ((calculusConformanceFileJson cs build cases).pretty ++ "\n")
  return audited.size

def integrationRuleSet : CalculusRuleSet where
  name := "integration"
  title := "Integration"
  -- discovered from `data/layout-v2.tsv` (`OSRExport/Integration.lean`)
  catalog := []
  -- read from `data/not-migrated.tsv` by `writeBaseExportFiles`
  notMigrated := []
  seeds := []
  statement := "An antiderivative rule `int(λx. F) ⟶ λx. G` (`calculus1#int`) states that
wherever `F` is defined near `t`, `G` is defined near `t` and `v ↦ G[x := v]`
has derivative `F[x := t]` at `t` (`HasDerivAt`), for every assignment of the
metavariables satisfying the rule's conditions. A recursive rule
`int(λx. F) ⟶ λx. G[int(λx. H)(x)]` states that the residual integrands are
defined near `t` and that, for every choice of antiderivatives of them, the
result is an antiderivative of `F`. A rule with excluded points (the condition
`osr1#away_from_zeros(λx. e)`) claims this only at the `t` near which `e` is defined
and not `0`, and that the points it leaves out are isolated. Each entry identifies its source rule and records its real and complex status separately.
A source rule may have additional, explicitly identified strengthened variants.
The table below counts catalogue entries. The v0.1 manifest defines RUBI load order.
The reference rewriter applies a
conditional rule only when its substituted conditions are closed and decided
true by exact rational arithmetic (`OSR.Condition.decide?`), and does not apply
recursive rules."
  strategy := "Rules apply at the root of an `int` term (their bodies are field expressions,
to which no calculus rule applies); the result of a rule is a lambda, so
normalization takes at most one step (`OSR.Calculus.rewriteWithFirstMatchingRule_eq_none_of_eq_some`)."

end OSRExport
