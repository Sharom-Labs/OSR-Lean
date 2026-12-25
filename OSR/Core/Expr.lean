module

public import OSR.Core.Registry

@[expose] public section

/-!
# OSR expressions: the data type and its syntactic functions
-/

namespace OSR

/-- Unary operators of the fragment. -/
inductive UnaryOperation where
  | neg
  | sin
  | cos
  | tan
  | arctan
  | exp
  | ln
  | sinh | cosh | tanh | coth | sech | csch
  | cot | sec | csc
  | arcsin | arccos
  | arcsinh | arccosh | arctanh
  | abs
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Binary operators of the fragment. -/
inductive BinaryOperation where
  | add
  | sub
  | mul
  | div
  /-- `arith1#root`, interpreted for the square root only. -/
  | root
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Named constants of the fragment. -/
inductive Const where
  | pi
  deriving DecidableEq, Repr, Inhabited, BEq

/-- The OpenMath symbol of a unary operator. -/
def UnaryOperation.symbol : UnaryOperation → OpenMathSymbol
  | .neg => ⟨"arith1", "unary_minus"⟩
  | .sin => ⟨"transc1", "sin"⟩
  | .cos => ⟨"transc1", "cos"⟩
  | .tan => ⟨"transc1", "tan"⟩
  | .arctan => ⟨"transc1", "arctan"⟩
  | .exp => ⟨"transc1", "exp"⟩
  | .ln => ⟨"transc1", "ln"⟩
  | .sinh => ⟨"transc1", "sinh"⟩
  | .cosh => ⟨"transc1", "cosh"⟩
  | .tanh => ⟨"transc1", "tanh"⟩
  | .coth => ⟨"transc1", "coth"⟩
  | .sech => ⟨"transc1", "sech"⟩
  | .csch => ⟨"transc1", "csch"⟩
  | .cot => ⟨"transc1", "cot"⟩
  | .sec => ⟨"transc1", "sec"⟩
  | .csc => ⟨"transc1", "csc"⟩
  | .arcsin => ⟨"transc1", "arcsin"⟩
  | .arccos => ⟨"transc1", "arccos"⟩
  | .arcsinh => ⟨"transc1", "arcsinh"⟩
  | .arccosh => ⟨"transc1", "arccosh"⟩
  | .arctanh => ⟨"transc1", "arctanh"⟩
  | .abs => ⟨"arith1", "abs"⟩

/-- The OpenMath symbol of a binary operator. -/
def BinaryOperation.symbol : BinaryOperation → OpenMathSymbol
  | .add => ⟨"arith1", "plus"⟩
  | .sub => ⟨"arith1", "minus"⟩
  | .mul => ⟨"arith1", "times"⟩
  | .div => ⟨"arith1", "divide"⟩
  | .root => ⟨"arith1", "root"⟩

/-- The OpenMath symbol of a constant. -/
def Const.symbol : Const → OpenMathSymbol
  | .pi => ⟨"nums1", "pi"⟩

/-- The OpenMath symbol used for powers. -/
def powerSymbol : OpenMathSymbol := ⟨"arith1", "power"⟩

/-- Expressions of the supported fragment. -/
inductive Expr where
  /-- A rule variable. -/
  | var (name : String)
  /-- An integer literal. -/
  | int (value : Int)
  /-- A named constant. -/
  | const (c : Const)
  /-- A unary application. -/
  | app1 (op : UnaryOperation) (arg : Expr)
  /-- A binary application. -/
  | app2 (op : BinaryOperation) (lhs rhs : Expr)
  /-- A power `base ^ exponent`, interpreted only for an integer exponent
  (`arith1#power`). -/
  | pow (base exponent : Expr)
  /-- The empty argument list (core v2).  `nil` and `cons` only occur as the
  arguments of `head`, `fn` and `bind`; they have no value of their own.  A
  list of arguments is an `Expr` rather than a `List Expr` so that `Expr`
  stays a plain inductive type (structural recursion and `induction` keep
  working). -/
  | nil
  /-- An argument followed by further arguments (core v2). -/
  | cons (arg rest : Expr)
  /-- A head whose meaning is given by its own module (`OSR.HeadSemantics`),
  applied to values (core v2). -/
  | head (s : OpenMathSymbol) (args : Expr)
  /-- A function metavariable applied to values: Rubi's `F_[…]`, or a
  wildcard `u_` that depends on `x` (`fn "u" (args [x])`) (core v2). -/
  | fn (f : String) (args : Expr)
  /-- A head applied to functions of the bound variable `x` (`bodies`) and to
  values (`args`): `PolynomialQuotient[P, Q, x]`, `Coeff[P, x, k]`, `D[u, x]`,
  `Sum` (core v2). -/
  | bind (s : OpenMathSymbol) (x : String) (bodies args : Expr)
  deriving DecidableEq, Repr, Inhabited, BEq

namespace Expr

/-- An argument list `[a, b, …]` as an expression (`cons a (cons b … nil)`). -/
@[reducible] def args : List Expr → Expr
  | [] => .nil
  | a :: as => .cons a (args as)

/-- Variables occurring in an expression, in first-occurrence order.  The
bound variable of a `bind` is not free in its bodies. -/
def vars : Expr → List String
  | .var n => [n]
  | .int _ | .const _ | .nil => []
  | .app1 _ a => a.vars
  | .app2 _ a b => (a.vars ++ b.vars).eraseDups
  | .pow a e => (a.vars ++ e.vars).eraseDups
  | .cons a b => (a.vars ++ b.vars).eraseDups
  | .head _ a => a.vars
  | .fn _ a => a.vars
  | .bind _ x b a => ((b.vars.filter (· != x)) ++ a.vars).eraseDups

/-- OpenMath symbols occurring in an expression, in first-use order. -/
def symbols : Expr → List OpenMathSymbol
  | .var _ | .int _ | .nil => []
  | .const c => [c.symbol]
  | .app1 op a => (op.symbol :: a.symbols).eraseDups
  | .app2 op a b => (op.symbol :: a.symbols ++ b.symbols).eraseDups
  | .pow a e => (powerSymbol :: a.symbols ++ e.symbols).eraseDups
  | .cons a b => (a.symbols ++ b.symbols).eraseDups
  | .head s a => (s :: a.symbols).eraseDups
  | .fn _ a => a.symbols
  | .bind s _ b a => (s :: b.symbols ++ a.symbols).eraseDups

/-- The head symbols (`head`, `bind`) of an expression: the symbols whose
meaning comes from a head module. -/
def headSymbols : Expr → List OpenMathSymbol
  | .var _ | .int _ | .nil | .const _ => []
  | .app1 _ a => a.headSymbols
  | .app2 _ a b | .pow a b | .cons a b => (a.headSymbols ++ b.headSymbols).eraseDups
  | .head s a => (s :: a.headSymbols).eraseDups
  | .fn _ a => a.headSymbols
  | .bind s _ b a => (s :: b.headSymbols ++ a.headSymbols).eraseDups

/-- Whether the expression is in the v1 fragment (none of the core v2
constructors).  The v1 statements (`Holds`, `HoldsForAllExponents`) are only meaningful for
such expressions; the exporter refuses them for any other rule. -/
def isV1 : Expr → Bool
  | .var _ | .int _ | .const _ => true
  | .app1 _ a => a.isV1
  | .app2 _ a b | .pow a b => a.isV1 && b.isV1
  | .nil | .cons _ _ | .head _ _ | .fn _ _ | .bind _ _ _ _ => false

/-- Whether the expression is an argument list cell (`nil`, `cons`). -/
def isArgList : Expr → Bool
  | .nil | .cons _ _ => true
  | _ => false

mutual
/-- Argument lists occur only as arguments: `nil` and `cons` are not values. -/
def argsWellPlaced : Expr → Bool
  | .var _ | .int _ | .const _ => true
  | .app1 _ a => a.argsWellPlaced && !a.isArgList
  | .app2 _ a b | .pow a b => a.argsWellPlaced && b.argsWellPlaced && !a.isArgList && !b.isArgList
  | .nil | .cons _ _ => false
  | .head _ a | .fn _ a => isWellFormedArgumentList a
  | .bind _ _ b a => isWellFormedArgumentList b && isWellFormedArgumentList a
/-- A well-formed argument list. -/
def isWellFormedArgumentList : Expr → Bool
  | .nil => true
  | .cons a b => a.argsWellPlaced && !a.isArgList && isWellFormedArgumentList b
  | _ => false
end

/-- Every OpenMath symbol the fragment can emit. -/
@[no_expose] def allFragmentSymbols : List OpenMathSymbol :=
  [UnaryOperation.neg, .sin, .cos, .tan, .arctan, .exp, .ln, .sinh, .cosh, .tanh, .coth, .sech, .csch,
      .cot, .sec, .csc, .arcsin, .arccos, .arcsinh, .arccosh, .arctanh, .abs].map UnaryOperation.symbol ++
  [BinaryOperation.add, .sub, .mul, .div, .root].map BinaryOperation.symbol ++
  [Const.pi].map Const.symbol ++ [powerSymbol]

/-- Whether the expression is a bare variable. -/
def isVar : Expr → Bool
  | .var _ => true
  | _ => false

end Expr

end OSR
