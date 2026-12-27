import OSR.Rubi.Chapter01.Section01_01_01_01.StatedRules002To037AndVersion4_16Rules001To005
import OSR.Rubi.Chapter01.Section01_01_01_02.StatedRules001To051AndUnreleasedRules038To039AndVersion4_16Rules002To023
import OSR.Rubi.Chapter01.Section01_01_03_01.StatedRules001To056AndVersion4_16Rules002To052
import OSR.Rubi.Chapter04.Section04_01_02_01.StatedRules001To013OfTwoPowersOfLinearInSin
import OSR.Rubi.Chapter04.Section04_01_02_01.StatedRules014To031OfTwoPowersOfLinearInSin
import OSR.Rubi.Chapter04.Section04_01_02_01.StatedRules032To047OfTwoPowersOfLinearInSin
import OSR.Rubi.Chapter04.Section04_01_02_01.StatedRules048To061OfTwoPowersOfLinearInSin
import OSR.Rubi.Chapter04.Section04_01_02_01.StatedRules062To102WithHalfPowersOfLinearInSin
import OSRExport.RuleIndex

/-!
# The rule index gives the result of the reference rewriter

For the rules of four sections, in two orders, with and without their conditions (without them a rule
applies to its own pattern), and for four integrals per rule: the pattern, the pattern with another bound
variable, and the pattern with integers for the other variables, different or equal ones.
-/

open Lean Meta OSR OSRExport

/-- The list of the rules that the given modules declare. -/
elab "rules_of% " modules:ident+ : term => do
  let env ← getEnv
  let modules := modules.map (·.getId)
  for m in modules do
    unless env.header.moduleNames.contains m do throwError "{m} is not imported"
  let names := env.constants.fold (init := #[]) fun out n info =>
    if info.type.isConstOf ``Calculus.CalculusRule && !n.isInternal &&
      ((env.getModuleIdxFor? n).map fun i => modules.contains env.header.moduleNames[i.toNat]!) == some true
    then out.push n else out
  mkListLit (mkConst ``Calculus.CalculusRule) ((names.qsort (·.toString < ·.toString)).toList.map mkConst)

def rules : List Calculus.CalculusRule := rules_of% OSR.Rubi.Chapter01.Section01_01_01_01.StatedRules002To037AndVersion4_16Rules001To005 OSR.Rubi.Chapter01.Section01_01_01_02.StatedRules001To051AndUnreleasedRules038To039AndVersion4_16Rules002To023
  OSR.Rubi.Chapter01.Section01_01_03_01.StatedRules001To056AndVersion4_16Rules002To052
  OSR.Rubi.Chapter04.Section04_01_02_01.StatedRules001To013OfTwoPowersOfLinearInSin
  OSR.Rubi.Chapter04.Section04_01_02_01.StatedRules014To031OfTwoPowersOfLinearInSin
  OSR.Rubi.Chapter04.Section04_01_02_01.StatedRules032To047OfTwoPowersOfLinearInSin
  OSR.Rubi.Chapter04.Section04_01_02_01.StatedRules048To061OfTwoPowersOfLinearInSin
  OSR.Rubi.Chapter04.Section04_01_02_01.StatedRules062To102WithHalfPowersOfLinearInSin

def seedsOf (r : Calculus.CalculusRule) : List Calculus.CalculusTerm :=
  let vars := r.body.vars.filter (· != r.x)
  let image (f : Nat → Int) : Substitution := vars.zipIdx.map fun (v, i) => (v, .int (f i))
  [.integral r.x r.body, .integral "t" (r.body.subst [(r.x, .var "t")]),
   .integral r.x (r.body.subst (image fun i => i + 2)), .integral r.x (r.body.subst (image fun _ => 3)),
   .diff r.x r.body]

#eval show IO Unit from do
  unless rules.length > 100 do throw <| IO.userError s!"too few rules: {rules.length}"
  let seeds := rules.flatMap seedsOf
  let free := rules.map ({ · with conditions := [] })
  for (order, least) in [(rules, 40), (rules.reverse, 40), (free, rules.length), (free.reverse, rules.length)] do
    let index := RuleIndex.ofRules order
    let mut hits : Nat := 0
    for t in seeds do
      let direct := Calculus.rewriteWithFirstMatchingRule order t
      unless index.rewrite t == direct do throw <| IO.userError s!"the index differs from the rewriter on {repr t}"
      if direct.isSome then hits := hits + 1
    unless hits ≥ least do throw <| IO.userError s!"too few seeds with a rule: {hits}"
