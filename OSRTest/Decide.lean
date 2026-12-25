module

public import OSR.Decide

meta import OSR.Decide

@[expose] public section

/-!
# Tests of the decision of closed conditions
-/

namespace OSRTest.Decide

open OSR

-- Exact rational evaluation of closed arithmetic.
#guard (Expr.ratEval? (.app2 .div (.int 1) (.int 2))) == some (1 / 2)
#guard (Expr.ratEval? (.app2 .add (.int 3) (.int 1))) == some 4
#guard (Expr.ratEval? (.pow (.int 2) (.int (-1)))) == some (1 / 2)
#guard (Expr.ratEval? (.app1 .neg (.int 5))) == some (-5)

-- Undefined or non-closed expressions have no value.
#guard (Expr.ratEval? (.app2 .div (.int 1) (.int 0))).isNone
#guard (Expr.ratEval? (.pow (.int 0) (.int (-1)))).isNone
#guard (Expr.ratEval? (.pow (.int 2) (.app2 .div (.int 1) (.int 2)))).isNone
#guard (Expr.ratEval? (.var "m")).isNone
#guard (Expr.ratEval? (.app1 .ln (.int 1))).isNone

-- Decisions: true, false, or none when a side is not closed.
#guard (Condition.ne (.int 3) (.int (-1))).decide? == some true
#guard (Condition.ne (.int (-1)) (.int (-1))).decide? == some false
#guard (Condition.gt (.int 1) (.int 0)).decide? == some true
#guard (Condition.eq (.app2 .mul (.int 2) (.int 3)) (.int 6)).decide? == some true
#guard (Condition.eq (.int 1) (.int 2)).decide? == some false
#guard (Condition.eq (.var "a") (.int 0)).decide? == none
#guard ((Condition.eq (.var "a") (.int 0)).subst [("a", .int 0)]).decide? == some true
#guard (Condition.eq (.var "a") (.int 0)).symbols == [⟨"relation1", "eq"⟩]
#guard (Condition.gt (.int 0) (.var "n")).decide? == none
#guard (Condition.int (.app2 .div (.int 4) (.int 2))).decide? == some true
#guard (Condition.int (.app2 .div (.int 1) (.int 2))).decide? == some false

-- `relation1#geq` and `logic1#or` (RUBI's LeQ, GeQ, Not[LtQ], Not[GtQ], Or).
#guard (Condition.ge (.int 1) (.int 1)).decide? == some true
#guard (Condition.ge (.int 0) (.int 1)).decide? == some false
#guard (Condition.ge (.var "a") (.int 1)).decide? == none
#guard (Condition.or (.eq (.int 1) (.int 2)) (.gt (.int 3) (.int 2))).decide? == some true
#guard (Condition.or (.eq (.int 1) (.int 2)) (.gt (.int 1) (.int 2))).decide? == some false
#guard (Condition.or (.eq (.var "a") (.int 2)) (.gt (.int 3) (.int 2))).decide? == some true
#guard (Condition.or (.eq (.var "a") (.int 2)) (.gt (.int 1) (.int 2))).decide? == none
#guard (Condition.or (.ge (.var "a") (.int 0)) (.int (.var "b"))).symbols ==
  [⟨"logic1", "or"⟩, ⟨"relation1", "geq"⟩, ⟨"set1", "in"⟩, ⟨"setname1", "Z"⟩]
#guard (Condition.or (.ge (.var "a") (.int 0)) (.int (.var "b"))).vars == ["a", "b"]
#guard ((Condition.or (.ge (.var "a") (.int 0)) (.eq (.int 0) (.int 1))).subst [("a", .int 2)]).decide? == some true

-- `set1#notin` with `setname1#Z` and `set1#in` with `setname1#Q` (RUBI's
-- Not[IntegerQ] and RationalQ).
#guard (Condition.nint (.app2 .div (.int 1) (.int 2))).decide? == some true
#guard (Condition.nint (.app2 .div (.int 4) (.int 2))).decide? == some false
#guard (Condition.nint (.var "p")).decide? == none
#guard (Condition.rat (.app2 .div (.int 1) (.int 3))).decide? == some true
#guard (Condition.rat (.app2 .div (.int 1) (.int 0))).decide? == none
#guard (Condition.rat (.app1 .ln (.int 2))).decide? == none
#guard (Condition.nint (.var "p")).symbols == [⟨"set1", "notin"⟩, ⟨"setname1", "Z"⟩]
#guard (Condition.rat (.var "p")).symbols == [⟨"set1", "in"⟩, ⟨"setname1", "Q"⟩]
#guard ((Condition.nint (.var "p")).subst [("p", .app2 .div (.int 3) (.int 2))]).decide? == some true

-- Substitution then decision, as the calculus rewriter does.
#guard ((Condition.ne (.var "m") (.int (-1))).subst [("m", .int 3)]).decide? == some true

end OSRTest.Decide
