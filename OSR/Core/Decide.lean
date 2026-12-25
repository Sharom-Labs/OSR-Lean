module

public import OSR.Core.Rewrite

@[expose] public section

/-!
# Deciding closed conditions: the functions

Their soundness is proved in `OSR.Decide`.
-/

namespace OSR

/-- The rational value of a closed arithmetic expression, if it is defined. -/
@[no_expose] def Expr.ratEval? : Expr → Option Rat
  | .int z => some z
  | .app1 .neg a => (fun q => -q) <$> a.ratEval?
  | .app2 .add a b => do return (← a.ratEval?) + (← b.ratEval?)
  | .app2 .sub a b => do return (← a.ratEval?) - (← b.ratEval?)
  | .app2 .mul a b => do return (← a.ratEval?) * (← b.ratEval?)
  | .app2 .div a b => do
    let q ← a.ratEval?
    let r ← b.ratEval?
    if r = 0 then none else some (q / r)
  | .pow a e => do
    let q ← a.ratEval?
    let k ← e.ratEval?
    if k.den = 1 then
      if k.num < 0 ∧ q = 0 then none else some (q ^ k.num)
    else none
  | _ => none

/-- The decision of a closed condition: `some b` if both sides have rational
values, `none` otherwise. -/
@[no_expose] def Condition.decide? : Condition → Option Bool
  | .ne a b => do return decide ((← a.ratEval?) ≠ (← b.ratEval?))
  | .gt a b => do return decide ((← b.ratEval?) < (← a.ratEval?))
  | .eq a b => do return decide ((← a.ratEval?) = (← b.ratEval?))
  | .int a => do return decide ((← a.ratEval?).den = 1)
  | .ge a b => do return decide ((← b.ratEval?) ≤ (← a.ratEval?))
  | .nint a => do return decide ((← a.ratEval?).den ≠ 1)
  | .rat a => do let _ ← a.ratEval?; return true
  | .nrat _ | .pred _ _ _ _ => none
  | .defined a => do let _ ← a.ratEval?; return true
  | .or c d =>
    match c.decide?, d.decide? with
    | some true, _ => some true
    | _, some true => some true
    | some false, some false => some false
    | _, _ => none

/-- Substitution in a condition. -/
def Condition.subst (σ : Substitution) : Condition → Condition
  | .ne a b => .ne (a.subst σ) (b.subst σ)
  | .gt a b => .gt (a.subst σ) (b.subst σ)
  | .eq a b => .eq (a.subst σ) (b.subst σ)
  | .int a => .int (a.subst σ)
  | .ge a b => .ge (a.subst σ) (b.subst σ)
  | .or c d => .or (c.subst σ) (d.subst σ)
  | .nint a => .nint (a.subst σ)
  | .rat a => .rat (a.subst σ)
  | .nrat a => .nrat (a.subst σ)
  | .defined a => .defined (a.subst σ)
  | .pred s x b a => .pred s (Substitution.fresh (Expr.namesToAvoidUnderBinder σ x b))
      (b.substituteInArguments ((x, .var (Substitution.fresh (Expr.namesToAvoidUnderBinder σ x b))) :: σ)) (a.substituteInArguments σ)

end OSR
