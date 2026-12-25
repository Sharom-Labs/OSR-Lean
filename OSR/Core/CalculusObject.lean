module

public import OSR.Core.CalculusRewrite
public import OSR.Core.OMObject

@[expose] public section

/-!
# OpenMath objects of calculus rules and terms
-/

namespace OSR.Calculus

open OSR

/-- `λx. e` as an OpenMath object. -/
@[no_expose] def lambdaOpenMathObject (x : String) (e : Expr) : OpenMathObject := .ombind lambdaSymbol [x] e.toOpenMath

/-- The pattern as an OpenMath object. -/
@[no_expose] def CalculusRule.patternOpenMathObject (r : CalculusRule) : OpenMathObject :=
  match r.shape with
  | .deriv => .oma diffSymbol [lambdaOpenMathObject r.x r.body]
  | .limit => .oma limitSymbol [r.point.toOpenMath, .oms bothSidesSymbol, lambdaOpenMathObject r.x r.body]
  | .antideriv | .antiderivRec | .antiderivSubst | .antiderivShared =>
    .oma intSymbol [lambdaOpenMathObject r.x r.body]

/-- The objects filling the holes of an `antiderivShared` rule, in order:
hole `i` is `int(λx. H_i)(x)` with the earlier holes in `H_i` filled. -/
@[no_expose] def sharedHoleOpenMathObjects (x : String) (ints : List (String × Expr)) :
    List (String × OpenMathObject) :=
  ints.foldl (fun acc (h, H) =>
    acc ++ [(h, .omapp (.oma intSymbol [.ombind lambdaSymbol [x]
      (H.toOpenMathWithHoles fun n => acc.lookup n)]) [.omv x])]) []

/-- The replacement as an OpenMath object. -/
@[no_expose] def CalculusRule.replacementOpenMathObject (r : CalculusRule) : OpenMathObject :=
  match r.shape with
  | .deriv => lambdaOpenMathObject r.x r.result
  | .limit => r.result.toOpenMath
  | .antideriv => lambdaOpenMathObject r.x r.result
  | .antiderivRec => .ombind lambdaSymbol [r.x] (r.result.toOpenMathWithHoles fun n =>
      (r.integrals.lookup n).map fun H => .omapp (.oma intSymbol [lambdaOpenMathObject r.x H]) [.omv r.x])
  | .antiderivSubst => .ombind lambdaSymbol [r.x] (r.result.toOpenMathWithHoles fun n =>
      (r.integrals.lookup n).map fun H => .omapp (.oma intSymbol [lambdaOpenMathObject r.x H])
        [((r.substs.lookup n).map Expr.toOpenMath).getD (.omv r.x)])
  | .antiderivShared => .ombind lambdaSymbol [r.x]
      (r.result.toOpenMathWithHoles fun n => (sharedHoleOpenMathObjects r.x r.integrals).lookup n)

/-- The OpenMath object of a term. -/
@[no_expose] def CalculusTerm.toOpenMath : CalculusTerm → OpenMathObject
  | .diff y e => .oma diffSymbol [lambdaOpenMathObject y e]
  | .limit a y e => .oma limitSymbol [a.toOpenMath, .oms bothSidesSymbol, lambdaOpenMathObject y e]
  | .integral y e => .oma intSymbol [lambdaOpenMathObject y e]
  | .lam y e => lambdaOpenMathObject y e
  | .val e => e.toOpenMath

end OSR.Calculus
