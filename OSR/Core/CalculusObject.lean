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
@[no_expose] def lamOM (x : String) (e : Expr) : OMObj := .ombind lambdaSymbol [x] e.toOM

/-- The pattern as an OpenMath object. -/
@[no_expose] def CRule.patternOM (r : CRule) : OMObj :=
  match r.shape with
  | .deriv => .oma diffSymbol [lamOM r.x r.body]
  | .limit => .oma limitSymbol [r.point.toOM, .oms bothSidesSymbol, lamOM r.x r.body]
  | .antideriv | .antiderivRec | .antiderivSubst | .antiderivShared =>
    .oma intSymbol [lamOM r.x r.body]

/-- The objects filling the holes of an `antiderivShared` rule, in order:
hole `i` is `int(λx. H_i)(x)` with the earlier holes in `H_i` filled. -/
@[no_expose] def sharedHoleObjs (x : String) (ints : List (String × Expr)) :
    List (String × OMObj) :=
  ints.foldl (fun acc (h, H) =>
    acc ++ [(h, .omapp (.oma intSymbol [.ombind lambdaSymbol [x]
      (H.toOMWith fun n => acc.lookup n)]) [.omv x])]) []

/-- The replacement as an OpenMath object. -/
@[no_expose] def CRule.replacementOM (r : CRule) : OMObj :=
  match r.shape with
  | .deriv => lamOM r.x r.result
  | .limit => r.result.toOM
  | .antideriv => lamOM r.x r.result
  | .antiderivRec => .ombind lambdaSymbol [r.x] (r.result.toOMWith fun n =>
      (r.integrals.lookup n).map fun H => .omapp (.oma intSymbol [lamOM r.x H]) [.omv r.x])
  | .antiderivSubst => .ombind lambdaSymbol [r.x] (r.result.toOMWith fun n =>
      (r.integrals.lookup n).map fun H => .omapp (.oma intSymbol [lamOM r.x H])
        [((r.substs.lookup n).map Expr.toOM).getD (.omv r.x)])
  | .antiderivShared => .ombind lambdaSymbol [r.x]
      (r.result.toOMWith fun n => (sharedHoleObjs r.x r.integrals).lookup n)

/-- The OpenMath object of a term. -/
@[no_expose] def CTerm.toOM : CTerm → OMObj
  | .diff y e => .oma diffSymbol [lamOM y e]
  | .limit a y e => .oma limitSymbol [a.toOM, .oms bothSidesSymbol, lamOM y e]
  | .integral y e => .oma intSymbol [lamOM y e]
  | .lam y e => lamOM y e
  | .val e => e.toOM

end OSR.Calculus
