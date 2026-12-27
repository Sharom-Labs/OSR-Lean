module

public import OSR.FractionalPower.PrincipalValues.ConstantsKeptByConditions
public import OSR.Toolkit.WithoutHeads

@[expose] public section

/-!
# The conditions that a rule without a proof for principal values needs

`CalculusRule.withConstantsOffCut` adds to a rule, for each constant with a cut in the integrand or in a condition that no
condition keeps off its cut, the weakest condition that does (`OSR.FractionalPower.PrincipalValues.ConstantsKeptByConditions`).  Then the older
theorem of the rule proves it with principal values: `holdsForAllExponentsWithHeads_withConstantsOffCut`.
-/

namespace OSR.FractionalPower

open OSR OSR.Calculus OSR.Heads

/-- The condition that keeps the constant radicand `a` off the cut or at 0; without "or 0" if a condition of `cs` says `a ≠ 0`. -/
def radicandCondition (cs : List Condition) (a : Expr) : Condition :=
  if cs.any fun c => decide (c = .ne a (.int 0)) then .offCutComplex a else .or (.eq a (.int 0)) (.offCutComplex a)

/-- The condition that keeps `a^p` off its cut; a numeral `p`, or one with a variable of `varying`, is no integer for all purposes. -/
def powerCondition (varying : List String) (a p : Expr) : Condition :=
  if p.varList.isEmpty || p.variesWith varying then .offCutComplex a else .or (.int p) (.offCutComplex a)

/-- The conditions that the constants of an expression need, beside `cs`. -/
def _root_.OSR.Expr.cutConditionsBeside (cs : List Condition) (varying : List String) : Expr → List Condition
  | .var _ | .int _ | .const _ | .nil => []
  | .app1 o a => a.cutConditionsBeside cs varying ++
      if a.variesWith varying then [] else ((o.cutTerms a).filter fun q => !cs.any (Condition.isOffCut q)).map (.offCutComplex ·)
  | .head _ a | .fn _ a | .bind _ _ _ a => a.cutConditionsBeside cs varying
  | .app2 .root a b => a.cutConditionsBeside cs varying ++ b.cutConditionsBeside cs varying ++
      if a.variesWith varying || a.isPositiveInteger || cs.any (Condition.keepsRadicand a) then [] else [radicandCondition cs a]
  | .app2 _ a b | .cons a b => a.cutConditionsBeside cs varying ++ b.cutConditionsBeside cs varying
  | .pow a p => a.cutConditionsBeside cs varying ++ p.cutConditionsBeside cs varying ++
      if a.variesWith varying || a.isPositiveInteger || p.isIntegerTerm || cs.any (Condition.isOffCut a) ||
        (!p.variesWith varying && cs.any (Condition.keepsPower a p)) then [] else [powerCondition varying a p]

/-- `Expr.cutConditionsBeside` for the terms of a condition. -/
def _root_.OSR.Condition.cutConditionsBeside (cs : List Condition) : Condition → List Condition
  | .ne a b | .gt a b | .eq a b | .ge a b => a.cutConditionsBeside cs [] ++ b.cutConditionsBeside cs []
  | .int a | .nint a | .rat a | .nrat a | .defined a => a.cutConditionsBeside cs []
  | .pred _ x b a => b.cutConditionsBeside cs [x] ++ a.cutConditionsBeside cs []
  | .or c d => c.cutConditionsBeside cs ++ d.cutConditionsBeside cs

/-- The conditions that keep the constants of the rule off their cuts and that it doesn't have, each once. -/
def _root_.OSR.Calculus.CalculusRule.missingCutConditions (r : CalculusRule) : List Condition :=
  (r.conditions.flatMap (Condition.cutConditionsBeside r.conditions) ++
    Expr.cutConditionsBeside r.conditions r.varyingVariables (undefinedAtZerosOf (undefinedOnBranchCutsOf r.body r.offCutComplex) r.excluded)).foldr
      (fun c l => if l.any fun d => decide (d = c) then l else c :: l) []

/-- The rule with the conditions that keep its constants off their cuts after its own. -/
def _root_.OSR.Calculus.CalculusRule.withConstantsOffCut (r : CalculusRule) : CalculusRule :=
  { r with conditions := r.conditions ++ r.missingCutConditions }

/-- **The rule with the missing conditions holds with principal values**, by its older theorem; `(by decide)` proves `hr`. -/
theorem holdsForAllExponentsWithHeads_withConstantsOffCut {r s : CalculusRule} {hs : List HeadSemantics}
    (he : s = { r.withConstantsOffCut with id := s.id }) (hr : s.keepsConstants = true) (hn : ∀ h ∈ hs, h.sym ≠ offCutComplexSymbol)
    (h : r.HoldsOffAllCutsWithHeads hs .complex) : s.HoldsForAllExponentsWithHeads (offCutComplex :: hs) .complex := by
  refine holdsForAllExponentsWithHeads_of_further_conditions r.conditions ?_ hn hr ?_
  · rw [he]
    refine List.all_eq_true.2 fun c hc => List.any_eq_true.2 ⟨c, List.mem_append_left _ hc, by simp⟩
  · rw [he]
    exact h

/-- The same for a reduction without heads. -/
theorem holdsForAllExponentsWithHeads_withConstantsOffCut_of_no_heads {r s : CalculusRule}
    (he : s = { r.withConstantsOffCut with id := s.id }) (hr : s.keepsConstants = true)
    (hh : isReductionWithoutHeads r = true) (h : r.HoldsOffAllCuts .complex) : s.HoldsForAllExponentsWithHeads [offCutComplex] .complex :=
  holdsForAllExponentsWithHeads_withConstantsOffCut he hr (by simp) (holdsOffAllCutsWithHeads_complex_of_holds_f hh h)

end OSR.FractionalPower
