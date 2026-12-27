module

public import OSR.Core.Rewrite
public import OSR.Interp
import OSR.Core.Calculus

@[expose] public section

/-! # The derivative of an expression, the laws it needs, and where it applies. -/

namespace OSR.SymbolicDerivative
open OSR OSR.Calculus Filter Topology

/-- The derivative of an expression with respect to `x`. -/
def derivativeExpr (x : String) : Expr → Expr
  | .var n => if n = x then .int 1 else .int 0
  | .int _ => .int 0
  | .const _ => .int 0
  | .app1 .neg a => .app1 .neg (derivativeExpr x a)
  | .app1 .sin a => .app2 .mul (.app1 .cos a) (derivativeExpr x a)
  | .app1 .cos a => .app2 .mul (.app1 .neg (.app1 .sin a)) (derivativeExpr x a)
  | .app1 .exp a => .app2 .mul (.app1 .exp a) (derivativeExpr x a)
  | .app1 .ln a => .app2 .mul (.pow a (.int (-1))) (derivativeExpr x a)
  | .app1 .tan a => .app2 .mul (.app2 .div (.int 1) (.pow (.app1 .cos a) (.int 2))) (derivativeExpr x a)
  | .app1 .arctan a =>
    .app2 .mul (.app2 .div (.int 1) (.app2 .add (.int 1) (.pow a (.int 2)))) (derivativeExpr x a)
  | .app1 .sinh a => .app2 .mul (.app1 .cosh a) (derivativeExpr x a)
  | .app1 .cosh a => .app2 .mul (.app1 .sinh a) (derivativeExpr x a)
  | .app1 .arcsin a => .app2 .mul (.app2 .div (.int 1)
      (.app2 .root (.app2 .sub (.int 1) (.pow a (.int 2))) (.int 2))) (derivativeExpr x a)
  | .app1 .arccos a => .app2 .mul (.app1 .neg (.app2 .div (.int 1)
      (.app2 .root (.app2 .sub (.int 1) (.pow a (.int 2))) (.int 2)))) (derivativeExpr x a)
  | .app1 .sec a => .app2 .mul (.app2 .div (.app1 .sin a) (.pow (.app1 .cos a) (.int 2))) (derivativeExpr x a)
  | .app1 .csc a =>
    .app2 .mul (.app1 .neg (.app2 .div (.app1 .cos a) (.pow (.app1 .sin a) (.int 2)))) (derivativeExpr x a)
  | .app1 .cot a =>
    .app2 .mul (.app1 .neg (.app2 .div (.int 1) (.pow (.app1 .sin a) (.int 2)))) (derivativeExpr x a)
  | .app1 .tanh a => .app2 .mul (.app2 .div (.int 1) (.pow (.app1 .cosh a) (.int 2))) (derivativeExpr x a)
  | .app1 .sech a =>
    .app2 .mul (.app1 .neg (.app2 .div (.app1 .sinh a) (.pow (.app1 .cosh a) (.int 2)))) (derivativeExpr x a)
  | .app1 .csch a =>
    .app2 .mul (.app1 .neg (.app2 .div (.app1 .cosh a) (.pow (.app1 .sinh a) (.int 2)))) (derivativeExpr x a)
  | .app1 .coth a =>
    .app2 .mul (.app1 .neg (.app2 .div (.int 1) (.pow (.app1 .sinh a) (.int 2)))) (derivativeExpr x a)
  | .app1 .arctanh a =>
    .app2 .mul (.app2 .div (.int 1) (.app2 .sub (.int 1) (.pow a (.int 2)))) (derivativeExpr x a)
  | .app1 .arcsinh a => .app2 .mul (.app2 .div (.int 1)
      (.app2 .root (.app2 .add (.pow a (.int 2)) (.int 1)) (.int 2))) (derivativeExpr x a)
  | .app1 _ _ => .int 0
  | .app2 .add a b => .app2 .add (derivativeExpr x a) (derivativeExpr x b)
  | .app2 .sub a b => .app2 .sub (derivativeExpr x a) (derivativeExpr x b)
  | .app2 .mul a b => .app2 .add (.app2 .mul (derivativeExpr x a) b) (.app2 .mul a (derivativeExpr x b))
  | .app2 .div a b =>
    .app2 .div (.app2 .sub (.app2 .mul (derivativeExpr x a) b) (.app2 .mul a (derivativeExpr x b))) (.pow b (.int 2))
  | .app2 .root a n =>
    .app2 .mul (.app2 .div (.int 1) (.app2 .mul (.int 2) (.app2 .root a n))) (derivativeExpr x a)
  | .pow a e => .app2 .mul (.app2 .mul e (.pow a (.app2 .add e (.int (-1))))) (derivativeExpr x a)
  -- core v2 constructors are not differentiated symbolically (`IsDifferentiable` is false)
  | .nil | .cons _ _ | .head _ _ | .fn _ _ | .bind _ _ _ _ => .int 0

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- The derivative facts of an interpretation used by `derivativeExpr`. -/
structure DerivativeLaws (I : FieldInterpretation 𝕜) where
  /-- Where `ln` is differentiable. -/
  lnOk : 𝕜 → Prop
  /-- Where the square root is differentiable. -/
  rootOk : 𝕜 → Prop
  sin : ∀ z, HasStrictDerivAt I.sin (I.cos z) z
  cos : ∀ z, HasStrictDerivAt I.cos (-I.sin z) z
  exp : ∀ z, HasStrictDerivAt I.exp (I.exp z) z
  ln : ∀ z, lnOk z → HasStrictDerivAt I.ln z⁻¹ z
  root : ∀ z n, rootOk z → I.toInt? n = some 2 →
    HasStrictDerivAt (fun w => I.root w n) (1 / (2 * I.root z n)) z
  /-- `ln` is defined near a point where it is differentiable. -/
  lnOpen : ∀ z, lnOk z → ∀ᶠ w in 𝓝 z, I.lnDefined w
  /-- The square root is defined near a point where it is differentiable. -/
  rootOpen : ∀ z n, rootOk z → I.toInt? n = some 2 → ∀ᶠ w in 𝓝 z, I.rootDefined w n
  /-- Where `tan`, `arctan`, `arcsin`, `arccos` are differentiable. -/
  tanOk : 𝕜 → Prop
  arctanOk : 𝕜 → Prop
  asinOk : 𝕜 → Prop
  acosOk : 𝕜 → Prop
  tan : ∀ z, tanOk z → HasStrictDerivAt I.tan (1 / I.cos z ^ (2 : ℤ)) z
  tanOpen : ∀ z, tanOk z → ∀ᶠ w in 𝓝 z, I.tanDefined w
  arctan : ∀ z, arctanOk z → HasStrictDerivAt I.arctan (1 / (1 + z ^ (2 : ℤ))) z
  arctanOpen : ∀ z, arctanOk z → ∀ᶠ w in 𝓝 z, I.arctanDefined w
  sinh : ∀ z, HasStrictDerivAt (I.fn .sinh) (I.fn .cosh z) z
  cosh : ∀ z, HasStrictDerivAt (I.fn .cosh) (I.fn .sinh z) z
  sinhDef : ∀ z, I.fnDefined .sinh z
  coshDef : ∀ z, I.fnDefined .cosh z
  asin : ∀ z, asinOk z →
    HasStrictDerivAt (I.fn .arcsin) (1 / I.root (1 - z ^ (2 : ℤ)) ((2 : ℤ) : 𝕜)) z
  asinOpen : ∀ z, asinOk z → ∀ᶠ w in 𝓝 z, I.fnDefined .arcsin w
  acos : ∀ z, acosOk z →
    HasStrictDerivAt (I.fn .arccos) (-(1 / I.root (1 - z ^ (2 : ℤ)) ((2 : ℤ) : 𝕜))) z
  acosOpen : ∀ z, acosOk z → ∀ᶠ w in 𝓝 z, I.fnDefined .arccos w
  /-- Where `sec`, `csc`, `cot`, `tanh`, `sech`, `csch` are differentiable. -/
  fnOk : UnaryOperation → 𝕜 → Prop
  sec : ∀ z, fnOk .sec z → HasStrictDerivAt (I.fn .sec) (I.sin z / I.cos z ^ (2 : ℤ)) z
  csc : ∀ z, fnOk .csc z → HasStrictDerivAt (I.fn .csc) (-(I.cos z / I.sin z ^ (2 : ℤ))) z
  cot : ∀ z, fnOk .cot z → HasStrictDerivAt (I.fn .cot) (-(1 / I.sin z ^ (2 : ℤ))) z
  tanh : ∀ z, fnOk .tanh z → HasStrictDerivAt (I.fn .tanh) (1 / I.fn .cosh z ^ (2 : ℤ)) z
  sech : ∀ z, fnOk .sech z →
    HasStrictDerivAt (I.fn .sech) (-(I.fn .sinh z / I.fn .cosh z ^ (2 : ℤ))) z
  csch : ∀ z, fnOk .csch z →
    HasStrictDerivAt (I.fn .csch) (-(I.fn .cosh z / I.fn .sinh z ^ (2 : ℤ))) z
  /-- `coth` and `arctanh` (the real interpretation leaves them out: `fnOk` is false). -/
  coth : ∀ z, fnOk .coth z → HasStrictDerivAt (I.fn .coth) (-(1 / I.fn .sinh z ^ (2 : ℤ))) z
  arctanh : ∀ z, fnOk .arctanh z → HasStrictDerivAt (I.fn .arctanh) (1 / (1 - z ^ (2 : ℤ))) z
  arcsinh : ∀ z, fnOk .arcsinh z →
    HasStrictDerivAt (I.fn .arcsinh) (1 / I.root (z ^ (2 : ℤ) + 1) ((2 : ℤ) : 𝕜)) z
  fnOpen : ∀ o z, fnOk o z → ∀ᶠ w in 𝓝 z, I.fnDefined o w

variable {I : FieldInterpretation 𝕜}

/-- Where `derivativeExpr` is a derivative: the conditions of `hasStrictDerivAt_eval` at the assignment
`ρ` (whose value at `x` is the point). -/
def IsDifferentiable (C : DerivativeLaws I) (x : String) (ρ : String → 𝕜) : Expr → Prop
  | .var _ => True
  | .int _ => True
  | .const _ => True
  | .app1 .neg a => IsDifferentiable C x ρ a
  | .app1 .sin a => IsDifferentiable C x ρ a
  | .app1 .cos a => IsDifferentiable C x ρ a
  | .app1 .exp a => IsDifferentiable C x ρ a
  | .app1 .ln a => IsDifferentiable C x ρ a ∧ C.lnOk (eval I ρ a)
  | .app1 .tan a => IsDifferentiable C x ρ a ∧ C.tanOk (eval I ρ a)
  | .app1 .arctan a => IsDifferentiable C x ρ a ∧ C.arctanOk (eval I ρ a)
  | .app1 .sinh a => IsDifferentiable C x ρ a
  | .app1 .cosh a => IsDifferentiable C x ρ a
  | .app1 .arcsin a => IsDifferentiable C x ρ a ∧ C.asinOk (eval I ρ a)
  | .app1 .arccos a => IsDifferentiable C x ρ a ∧ C.acosOk (eval I ρ a)
  | .app1 .sec a => IsDifferentiable C x ρ a ∧ C.fnOk .sec (eval I ρ a)
  | .app1 .csc a => IsDifferentiable C x ρ a ∧ C.fnOk .csc (eval I ρ a)
  | .app1 .cot a => IsDifferentiable C x ρ a ∧ C.fnOk .cot (eval I ρ a)
  | .app1 .tanh a => IsDifferentiable C x ρ a ∧ C.fnOk .tanh (eval I ρ a)
  | .app1 .sech a => IsDifferentiable C x ρ a ∧ C.fnOk .sech (eval I ρ a)
  | .app1 .csch a => IsDifferentiable C x ρ a ∧ C.fnOk .csch (eval I ρ a)
  | .app1 .coth a => IsDifferentiable C x ρ a ∧ C.fnOk .coth (eval I ρ a)
  | .app1 .arctanh a => IsDifferentiable C x ρ a ∧ C.fnOk .arctanh (eval I ρ a)
  | .app1 .arcsinh a => IsDifferentiable C x ρ a ∧ C.fnOk .arcsinh (eval I ρ a)
  | .app1 _ _ => False
  | .app2 .add a b => IsDifferentiable C x ρ a ∧ IsDifferentiable C x ρ b
  | .app2 .sub a b => IsDifferentiable C x ρ a ∧ IsDifferentiable C x ρ b
  | .app2 .mul a b => IsDifferentiable C x ρ a ∧ IsDifferentiable C x ρ b
  | .app2 .div a b => IsDifferentiable C x ρ a ∧ IsDifferentiable C x ρ b ∧ eval I ρ b ≠ 0
  | .app2 .root a n => IsDifferentiable C x ρ a ∧ x ∉ n.varList ∧ I.toInt? (eval I ρ n) = some 2 ∧
      C.rootOk (eval I ρ a)
  | .pow a e => IsDifferentiable C x ρ a ∧ x ∉ e.varList ∧
      ∃ m, I.toInt? (eval I ρ e) = some m ∧ (eval I ρ a ≠ 0 ∨ 0 ≤ m)
  | .nil | .cons _ _ | .head _ _ | .fn _ _ | .bind _ _ _ _ => False

end OSR.SymbolicDerivative
