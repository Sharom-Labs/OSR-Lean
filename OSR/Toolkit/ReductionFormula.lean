module

public import OSR.FractionalPower.InverseFunctions
public import OSR.Toolkit.LinearCombination
import Lean.Exception
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Data.String.Basic

@[expose] public section

/-!
# Results with boundary terms and integrals

The result of a reduction formula is `B + K₁ I₁ + K₂ I₂ + …`: a boundary term `B` in the variable
and a linear combination of integrals with constant coefficients.  `derivE` differentiates such a
result as an expression; an integral `Iᵢ` becomes the name `Iᵢ` again, which then stands for the
integrand.  So the rule holds if, wherever the integrand is defined, the new integrands and the
result are defined and the differentiated result equals the integrand (`InterpretationLaws.reduction_holds`).

Logarithms and inverse functions are differentiated where they have a derivative (`FunctionHasDerivativeAt`).  Over
ℂ, `ln` and `arctan` are defined on their branch cuts and have no derivative there, so rules that
differentiate them are proved over ℝ only.  `InterpretationLaws.reduction_holds_with_exponentials` allows the variable in exponents.

A function metavariable `u(x)` has the derivative `calculus1#diff[u, x]`, where it has one.  A
binder head such as `rubi1#PolynomialRemainder` can stand in a result if its value does not depend
on the variable (`Smooth`).
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- `e` mentions no integral. -/
def containsNoIntegral (holes : List String) (e : Expr) : Bool := e.varList.all fun n => !holes.contains n

/-- A sum, without a summand `0`. -/
def sumOmittingZero (a b : Expr) : Expr :=
  if a = .int 0 then b else if b = .int 0 then a else .app2 .add a b

/-- A product, without a factor `1`, and `0` if a factor is `0`. -/
def productOmittingOne (a b : Expr) : Expr :=
  if a = .int 0 then .int 0 else if b = .int 0 then .int 0
  else if a = .int 1 then b else if b = .int 1 then a else .app2 .mul a b

/-- An integer power, without the exponents `0` and `1`. -/
def powerOmittingTrivialExponent (a : Expr) (z : ℤ) : Expr :=
  if z = 0 then .int 1 else if z = 1 then a else .pow a (.int z)

/-- The derivative of the outer function at `a`. -/
def derivativeOfUnaryOperation (a : Expr) : UnaryOperation → Option Expr
  | .sin => some (.app1 .cos a)
  | .cos => some (.app1 .neg (.app1 .sin a))
  | .exp => some (.app1 .exp a)
  | .sinh => some (.app1 .cosh a)
  | .cosh => some (.app1 .sinh a)
  | .tan => some (.app2 .add (.int 1) (.pow (.app1 .tan a) (.int 2)))
  | .cot => some (.app1 .neg (.app2 .add (.int 1) (.pow (.app1 .cot a) (.int 2))))
  | .sec => some (.app2 .mul (.app1 .sec a) (.app1 .tan a))
  | .csc => some (.app1 .neg (.app2 .mul (.app1 .csc a) (.app1 .cot a)))
  | .tanh => some (.app2 .add (.int 1) (.app1 .neg (.pow (.app1 .tanh a) (.int 2))))
  | .coth => some (.app2 .add (.int 1) (.app1 .neg (.pow (.app1 .coth a) (.int 2))))
  | .sech => some (.app1 .neg (.app2 .mul (.app1 .sech a) (.app1 .tanh a)))
  | .csch => some (.app1 .neg (.app2 .mul (.app1 .csch a) (.app1 .coth a)))
  | .ln => some (.pow a (.int (-1)))
  | .arctan => some (.pow (.app2 .add (.int 1) (.pow a (.int 2))) (.int (-1)))
  | .arctanh => some (.pow (.app2 .add (.int 1) (.app1 .neg (.pow a (.int 2)))) (.int (-1)))
  | .arcsin => some (.pow (.app2 .root
      (.app2 .add (.int 1) (.app1 .neg (.pow a (.int 2)))) (.int 2)) (.int (-1)))
  | .arccos => some (.app1 .neg (.pow (.app2 .root
      (.app2 .add (.int 1) (.app1 .neg (.pow a (.int 2)))) (.int 2)) (.int (-1))))
  | .arcsinh => some (.pow (.app2 .root
      (.app2 .add (.int 1) (.pow a (.int 2))) (.int 2)) (.int (-1)))
  | .arccosh => some (.app2 .mul
      (.pow (.app2 .root (.app2 .add (.int (-1)) a) (.int 2)) (.int (-1)))
      (.pow (.app2 .root (.app2 .add (.int 1) a) (.int 2)) (.int (-1))))
  | _ => none

/-- The derivative of `e` with respect to `x`.  An integral must occur linearly with a constant
coefficient, and its derivative is written with its own name. -/
def symbolicDerivative (x : String) (holes : List String) : Expr → Option Expr
  | .var n => some (if n = x then .int 1 else if holes.contains n then .var n else .int 0)
  | .int _ => some (.int 0)
  | .const _ => some (.int 0)
  | .app1 .neg a => (symbolicDerivative x holes a).map fun a' => if a' = .int 0 then .int 0 else .app1 .neg a'
  | .app1 o a => if isConstantCoefficient x holes a then some (.int 0) else
      if containsNoIntegral holes a then
        (symbolicDerivative x holes a).bind fun a' => (derivativeOfUnaryOperation a o).map fun d => productOmittingOne d a'
      else none
  | .app2 .add a b => (symbolicDerivative x holes a).bind fun a' => (symbolicDerivative x holes b).map fun b' => sumOmittingZero a' b'
  | .app2 .mul a b =>
      if isConstantCoefficient x holes a then (symbolicDerivative x holes b).map fun b' => productOmittingOne a b'
      else if isConstantCoefficient x holes b then (symbolicDerivative x holes a).map fun a' => productOmittingOne a' b
      else if containsNoIntegral holes a && containsNoIntegral holes b then
        (symbolicDerivative x holes a).bind fun a' => (symbolicDerivative x holes b).map fun b' =>
          sumOmittingZero (productOmittingOne a' b) (productOmittingOne a b')
      else none
  | .app2 .root a b => if isConstantCoefficient x holes a && isConstantCoefficient x holes b then some (.int 0) else
      if b = .int 2 ∧ containsNoIntegral holes a = true then (symbolicDerivative x holes a).map fun a' =>
        productOmittingOne (.app2 .mul (.pow (.int 2) (.int (-1))) (.app2 .mul (.app2 .root a (.int 2))
          (.pow a (.int (-1))))) a'
      else none
  | .pow a e => if isConstantCoefficient x holes a && isConstantCoefficient x holes e then some (.int 0) else
      if containsNoIntegral holes a && isConstantCoefficient x holes e then
        (symbolicDerivative x holes a).map fun a' => match e with
          | .int z => productOmittingOne (productOmittingOne (.int z) (powerOmittingTrivialExponent a (z - 1))) a'
          | _ => productOmittingOne (.app2 .mul e (.pow a (.app2 .add e (.int (-1))))) a'
      else if isConstantCoefficient x holes a && containsNoIntegral holes e then
        (symbolicDerivative x holes e).map fun e' => productOmittingOne (.app2 .mul (.pow a e) (.app1 .ln a)) e'
      else none
  | .fn f as => if isConstantCoefficient x holes as then some (.int 0) else
      if as = .cons (.var x) .nil ∧ !holes.contains x then
        some (.bind ⟨"calculus1", "diff"⟩ x (.cons (.fn f as) .nil) as)
      else none
  | .bind _ _ bs as => if containsNoIntegral holes bs && containsNoIntegral holes as then some (.int 0) else none
  | _ => none

section
open Lean Meta Elab Term

/-- The value of a closed `Expr`, with constructors and numerals only. -/
private meta partial def reduceToExprConstructors (e : Lean.Expr) : MetaM Lean.Expr := do
  if e.isAppOf ``OSR.Expr.var || e.isAppOf ``OSR.Expr.const then return e
  let e ← whnfD e
  if e.isAppOf ``OSR.Expr.var || e.isAppOf ``OSR.Expr.const then return e
  if e.isAppOf ``OSR.Expr.int then
    let z ← whnfD e.appArg!
    match z.getAppFnArgs with
    | (``Int.ofNat, #[n]) =>
      let some n ← getNatValue? (← whnfD n) | throwError "no numeral: {n}"
      return .app e.appFn! (toExpr (n : Int))
    | (``Int.negSucc, #[n]) =>
      let some n ← getNatValue? (← whnfD n) | throwError "no numeral: {n}"
      return .app e.appFn! (toExpr (Int.negSucc n))
    | _ => throwError "no numeral: {z}"
  let args ← e.getAppArgs.mapM fun a => do
    if (← whnfR (← inferType a)).isConstOf ``OSR.Expr then reduceToExprConstructors a else return a
  return mkAppN e.getAppFn args

/-- `derivative% r` is the derivative of the result of the rule `r`, as a term of constructors. -/
elab "derivative% " r:term:max : term => do
  let r ← elabTerm r (mkConst ``CalculusRule)
  let holes ← mkAppM ``List.map #[← withLocalDeclD `i (← mkAppM ``Prod #[mkConst ``String,
    mkConst ``OSR.Expr]) fun i => do mkLambdaFVars #[i] (← mkAppM ``Prod.fst #[i]),
    ← mkAppM ``CalculusRule.integrals #[r]]
  let d ← whnfD (← mkAppM ``symbolicDerivative #[mkStrLit "x", holes, ← mkAppM ``CalculusRule.result #[r]])
  unless d.isAppOf ``Option.some do throwError "the result of {r} has no derivative: {d}"
  reduceToExprConstructors d.appArg!

end

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The function `o` has the derivative of `derivativeOfUnaryOperation` at `u`, and is defined around `u`. For the
functions that are smooth everywhere this says nothing. -/
def FunctionHasDerivativeAt (I : FieldInterpretation 𝕜) (o : UnaryOperation) (u : 𝕜) : Prop :=
  match o with
  | .tan => HasDerivAt I.tan (1 + I.tan u ^ 2) u ∧ ∀ᶠ w in 𝓝 u, I.tanDefined w
  | .cot => HasDerivAt (I.fn .cot) (-(1 + I.fn .cot u ^ 2)) u ∧
      ∀ᶠ w in 𝓝 u, I.fnDefined .cot w
  | .sec => HasDerivAt (I.fn .sec) (I.fn .sec u * I.tan u) u ∧
      ∀ᶠ w in 𝓝 u, I.fnDefined .sec w
  | .csc => HasDerivAt (I.fn .csc) (-(I.fn .csc u * I.fn .cot u)) u ∧
      ∀ᶠ w in 𝓝 u, I.fnDefined .csc w
  | .tanh => HasDerivAt (I.fn .tanh) (1 + -I.fn .tanh u ^ 2) u ∧
      ∀ᶠ w in 𝓝 u, I.fnDefined .tanh w
  | .coth => HasDerivAt (I.fn .coth) (1 + -I.fn .coth u ^ 2) u ∧
      ∀ᶠ w in 𝓝 u, I.fnDefined .coth w
  | .sech => HasDerivAt (I.fn .sech) (-(I.fn .sech u * I.fn .tanh u)) u ∧
      ∀ᶠ w in 𝓝 u, I.fnDefined .sech w
  | .csch => HasDerivAt (I.fn .csch) (-(I.fn .csch u * I.fn .coth u)) u ∧
      ∀ᶠ w in 𝓝 u, I.fnDefined .csch w
  | .ln => HasDerivAt I.ln u⁻¹ u ∧ ∀ᶠ w in 𝓝 u, I.lnDefined w
  | .arctan => HasDerivAt I.arctan (1 + u ^ 2)⁻¹ u ∧ ∀ᶠ w in 𝓝 u, I.arctanDefined w
  | .arctanh => HasDerivAt (I.fn .arctanh) (1 + -u ^ 2)⁻¹ u ∧
      ∀ᶠ w in 𝓝 u, I.fnDefined .arctanh w
  | .arcsin => HasDerivAt (I.fn .arcsin) (I.root (1 + -u ^ 2) 2)⁻¹ u ∧
      ∀ᶠ w in 𝓝 u, I.fnDefined .arcsin w
  | .arccos => HasDerivAt (I.fn .arccos) (-(I.root (1 + -u ^ 2) 2)⁻¹) u ∧
      ∀ᶠ w in 𝓝 u, I.fnDefined .arccos w
  | .arcsinh => HasDerivAt (I.fn .arcsinh) (I.root (1 + u ^ 2) 2)⁻¹ u ∧
      ∀ᶠ w in 𝓝 u, I.fnDefined .arcsinh w
  | .arccosh => HasDerivAt (I.fn .arccosh) ((I.root (-1 + u) 2)⁻¹ * (I.root (1 + u) 2)⁻¹) u ∧
      ∀ᶠ w in 𝓝 u, I.fnDefined .arccosh w
  | _ => True

theorem InverseFunctionDerivativeLaws.real_with_heads (E : HeadInterpretation ℝ) : InverseFunctionDerivativeLaws (FieldInterpretation.real.withHeadInterpretation E) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := InverseFunctionDerivativeLaws.real
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩

theorem InverseFunctionDerivativeLaws.complex_with_heads (E : HeadInterpretation ℂ) : InverseFunctionDerivativeLaws (FieldInterpretation.complex.withHeadInterpretation E) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := InverseFunctionDerivativeLaws.complex
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩

theorem ArctanDerivativeLaws.real_with_heads (E : HeadInterpretation ℝ) : ArctanDerivativeLaws (FieldInterpretation.real.withHeadInterpretation E) :=
  ⟨ArctanDerivativeLaws.real.ne, ArctanDerivativeLaws.real.arctan, ArctanDerivativeLaws.real.nhds⟩

namespace FunctionHasDerivativeAt

variable {u v : 𝕜}

theorem ln (lc : LogDerivativeLaws I) (h : I.lnDefined v) (e : v = u) : FunctionHasDerivativeAt I .ln u :=
  e ▸ ⟨lc.ln v h, lc.nhds v h⟩

theorem tan (F : TrigAndExpLaws I) (h : I.tanDefined v) (e : v = u) : FunctionHasDerivativeAt I .tan u := by
  subst e
  have h0 := F.tan_ne v h
  refine ⟨?_, ((F.cos v).continuousAt.eventually_ne h0).mono fun w => F.tan_of w⟩
  rw [show I.tan = fun w => I.sin w * (I.cos w)⁻¹ from funext F.tan_eq]
  convert (F.sin v).mul ((F.cos v).inv h0) using 1
  rw [Pi.inv_apply]
  field_simp

theorem cot (F : TrigAndExpLaws I) (h : I.fnDefined .cot v) (e : v = u) : FunctionHasDerivativeAt I .cot u := by
  subst e
  have h0 := F.cot_ne v h
  refine ⟨?_, ((F.sin v).continuousAt.eventually_ne h0).mono fun w => F.cot_of w⟩
  rw [show I.fn .cot = fun w => I.cos w * (I.sin w)⁻¹ from funext F.cot_eq]
  convert (F.cos v).mul ((F.sin v).inv h0) using 1
  rw [Pi.inv_apply]
  field_simp
  ring

theorem sec (F : TrigAndExpLaws I) (h : I.fnDefined .sec v) (e : v = u) : FunctionHasDerivativeAt I .sec u := by
  subst e
  have h0 := F.sec_ne v h
  refine ⟨?_, ((F.cos v).continuousAt.eventually_ne h0).mono fun w => F.sec_of w⟩
  rw [show I.fn .sec = fun w => (I.cos w)⁻¹ from funext F.sec_eq]
  convert (F.cos v).inv h0 using 1
  rw [F.tan_eq]
  field_simp

theorem csc (F : TrigAndExpLaws I) (h : I.fnDefined .csc v) (e : v = u) : FunctionHasDerivativeAt I .csc u := by
  subst e
  have h0 := F.csc_ne v h
  refine ⟨?_, ((F.sin v).continuousAt.eventually_ne h0).mono fun w => F.csc_of w⟩
  rw [show I.fn .csc = fun w => (I.sin w)⁻¹ from funext F.csc_eq]
  convert (F.sin v).inv h0 using 1
  rw [F.cot_eq]
  field_simp

theorem tanh (F : TrigAndExpLaws I) (h : I.fnDefined .tanh v) (e : v = u) : FunctionHasDerivativeAt I .tanh u := by
  subst e
  have h0 := F.tanh_ne v h
  refine ⟨?_, ((F.cosh v).continuousAt.eventually_ne h0).mono fun w => F.tanh_of w⟩
  rw [show I.fn .tanh = fun w => I.fn .sinh w * (I.fn .cosh w)⁻¹ from funext F.tanh_eq]
  convert (F.sinh v).mul ((F.cosh v).inv h0) using 1
  rw [Pi.inv_apply]
  field_simp

theorem coth (F : TrigAndExpLaws I) (h : I.fnDefined .coth v) (e : v = u) : FunctionHasDerivativeAt I .coth u := by
  subst e
  have h0 := F.coth_ne v h
  refine ⟨?_, ((F.sinh v).continuousAt.eventually_ne h0).mono fun w => F.coth_of w⟩
  rw [show I.fn .coth = fun w => I.fn .cosh w * (I.fn .sinh w)⁻¹ from funext F.coth_eq]
  convert (F.cosh v).mul ((F.sinh v).inv h0) using 1
  rw [Pi.inv_apply]
  field_simp

theorem sech (F : TrigAndExpLaws I) (h : I.fnDefined .sech v) (e : v = u) : FunctionHasDerivativeAt I .sech u := by
  subst e
  have h0 := F.sech_ne v h
  refine ⟨?_, ((F.cosh v).continuousAt.eventually_ne h0).mono fun w => F.sech_of w⟩
  rw [show I.fn .sech = fun w => (I.fn .cosh w)⁻¹ from funext F.sech_eq]
  convert (F.cosh v).inv h0 using 1
  rw [F.tanh_eq]
  field_simp

theorem csch (F : TrigAndExpLaws I) (h : I.fnDefined .csch v) (e : v = u) : FunctionHasDerivativeAt I .csch u := by
  subst e
  have h0 := F.csch_ne v h
  refine ⟨?_, ((F.sinh v).continuousAt.eventually_ne h0).mono fun w => F.csch_of w⟩
  rw [show I.fn .csch = fun w => (I.fn .sinh w)⁻¹ from funext F.csch_eq]
  convert (F.sinh v).inv h0 using 1
  rw [F.coth_eq]
  field_simp

theorem arctan (ac : ArctanDerivativeLaws I) (h : I.arctanDefined v) (e : v = u) : FunctionHasDerivativeAt I .arctan u :=
  e ▸ ⟨ac.arctan v h, ac.nhds v h⟩

theorem arctanh (ic : InverseFunctionDerivativeLaws I) (h : I.fnDefined .arctanh v) (e : v = u) :
    FunctionHasDerivativeAt I .arctanh u :=
  e ▸ ⟨ic.hasDerivAt_arctanh v h, ic.arctanh_nhds v h⟩

theorem arcsin (ic : InverseFunctionDerivativeLaws I) (h : I.fnDefined .arcsin v) (h0 : 1 - v ^ 2 ≠ 0) (e : v = u) :
    FunctionHasDerivativeAt I .arcsin u :=
  e ▸ ⟨by simpa only [sub_eq_add_neg] using ic.arcsin v h h0, ic.arcsin_nhds v h h0⟩

theorem arccos (ic : InverseFunctionDerivativeLaws I) (h : I.fnDefined .arccos v) (h0 : 1 - v ^ 2 ≠ 0) (e : v = u) :
    FunctionHasDerivativeAt I .arccos u :=
  e ▸ ⟨by simpa only [sub_eq_add_neg] using ic.arccos v ((ic.arccos_iff v).1 h) h0,
    (ic.arcsin_nhds v ((ic.arccos_iff v).1 h) h0).mono fun w => (ic.arccos_iff w).2⟩

theorem arcsinh (ic : InverseFunctionDerivativeLaws I) (h : I.fnDefined .arcsinh v) (e : v = u) :
    FunctionHasDerivativeAt I .arcsinh u :=
  e ▸ ⟨ic.arcsinh v h, ic.arcsinh_nhds v h⟩

theorem arccosh (hc : ArccoshDerivativeLaws I) (h : I.fnDefined .arccosh v) (h0 : -1 + v ≠ 0) (e : v = u) :
    FunctionHasDerivativeAt I .arccosh u :=
  e ▸ ⟨hc.arccosh v h h0, hc.nhds v h h0⟩

end FunctionHasDerivativeAt

/-- Each square root that is differentiated has a radicand that is not zero, and each logarithm
and inverse function that is differentiated has a derivative. -/
def IsDifferentiableTerm (I : FieldInterpretation 𝕜) (P : PowerExtension I) (x : String) (ρ : String → 𝕜) : Expr → Prop
  | .app1 .tan a => IsDifferentiableTerm I P x ρ a ∧ (x ∈ a.varList → FunctionHasDerivativeAt I .tan (exprValue I P ρ a))
  | .app1 .cot a => IsDifferentiableTerm I P x ρ a ∧ (x ∈ a.varList → FunctionHasDerivativeAt I .cot (exprValue I P ρ a))
  | .app1 .sec a => IsDifferentiableTerm I P x ρ a ∧ (x ∈ a.varList → FunctionHasDerivativeAt I .sec (exprValue I P ρ a))
  | .app1 .csc a => IsDifferentiableTerm I P x ρ a ∧ (x ∈ a.varList → FunctionHasDerivativeAt I .csc (exprValue I P ρ a))
  | .app1 .tanh a => IsDifferentiableTerm I P x ρ a ∧ (x ∈ a.varList → FunctionHasDerivativeAt I .tanh (exprValue I P ρ a))
  | .app1 .coth a => IsDifferentiableTerm I P x ρ a ∧ (x ∈ a.varList → FunctionHasDerivativeAt I .coth (exprValue I P ρ a))
  | .app1 .sech a => IsDifferentiableTerm I P x ρ a ∧ (x ∈ a.varList → FunctionHasDerivativeAt I .sech (exprValue I P ρ a))
  | .app1 .csch a => IsDifferentiableTerm I P x ρ a ∧ (x ∈ a.varList → FunctionHasDerivativeAt I .csch (exprValue I P ρ a))
  | .app1 .ln a => IsDifferentiableTerm I P x ρ a ∧ (x ∈ a.varList → FunctionHasDerivativeAt I .ln (exprValue I P ρ a))
  | .app1 .arctan a => IsDifferentiableTerm I P x ρ a ∧ (x ∈ a.varList → FunctionHasDerivativeAt I .arctan (exprValue I P ρ a))
  | .app1 .arctanh a => IsDifferentiableTerm I P x ρ a ∧ (x ∈ a.varList → FunctionHasDerivativeAt I .arctanh (exprValue I P ρ a))
  | .app1 .arcsin a => IsDifferentiableTerm I P x ρ a ∧ (x ∈ a.varList → FunctionHasDerivativeAt I .arcsin (exprValue I P ρ a))
  | .app1 .arccos a => IsDifferentiableTerm I P x ρ a ∧ (x ∈ a.varList → FunctionHasDerivativeAt I .arccos (exprValue I P ρ a))
  | .app1 .arcsinh a => IsDifferentiableTerm I P x ρ a ∧ (x ∈ a.varList → FunctionHasDerivativeAt I .arcsinh (exprValue I P ρ a))
  | .app1 .arccosh a => IsDifferentiableTerm I P x ρ a ∧ (x ∈ a.varList → FunctionHasDerivativeAt I .arccosh (exprValue I P ρ a))
  | .app1 _ a => IsDifferentiableTerm I P x ρ a
  | .app2 .root a _ => IsDifferentiableTerm I P x ρ a ∧ (x ∈ a.varList → exprValue I P ρ a ≠ 0)
  | .app2 _ a b => IsDifferentiableTerm I P x ρ a ∧ IsDifferentiableTerm I P x ρ b
  | .pow a _ => IsDifferentiableTerm I P x ρ a
  | .fn f as => x ∈ as.varList →
      HasDerivAt (fun v => I.ext.fn f [v])
        (evalWithPowers I P ρ (.bind ⟨"calculus1", "diff"⟩ x (.cons (.fn f as) .nil) as)) (ρ x) ∧
      ∀ᶠ v in 𝓝 (ρ x), I.ext.fnDefined f [v]
  | .bind s y bs as => ∀ v, exprValue I P (Function.update ρ x v) (.bind s y bs as) =
        exprValue I P ρ (.bind s y bs as) ∧
      (TermIsDefined I P (Function.update ρ x v) (.bind s y bs as) ↔ TermIsDefined I P ρ (.bind s y bs as))
  | _ => True

/-- `x` is in no exponent. -/
def exponentsAreFreeOfVariable (x : String) : Expr → Bool
  | .app1 _ a => exponentsAreFreeOfVariable x a
  | .app2 _ a b => exponentsAreFreeOfVariable x a && exponentsAreFreeOfVariable x b
  | .pow a e => exponentsAreFreeOfVariable x a && !e.varList.contains x
  | _ => true

/-- Each exponent with the variable belongs to a base that has a logarithm and all powers. -/
def IsDifferentiableExponentialTerm (I : FieldInterpretation 𝕜) (P : PowerExtension I) (x : String) (ρ : String → 𝕜) : Expr → Prop
  | .app1 _ a => IsDifferentiableExponentialTerm I P x ρ a
  | .app2 _ a b => IsDifferentiableExponentialTerm I P x ρ a ∧ IsDifferentiableExponentialTerm I P x ρ b
  | .pow a e => IsDifferentiableExponentialTerm I P x ρ a ∧ (x ∈ e.varList → IsDifferentiableTerm I P x ρ e ∧ exponentsAreFreeOfVariable x e = true ∧
      I.lnDefined (exprValue I P ρ a) ∧ ∀ p, P.powDefined (exprValue I P ρ a) p)
  | _ => True

theorem IsDifferentiableExponentialTerm.of_exponentsAreFreeOfVariable {x : String} {ρ : String → 𝕜} :
    ∀ e : Expr, exponentsAreFreeOfVariable x e = true → IsDifferentiableExponentialTerm I P x ρ e
  | .app1 _ a, h => of_exponentsAreFreeOfVariable a h
  | .app2 _ a b, h => by
    simp only [exponentsAreFreeOfVariable, Bool.and_eq_true] at h
    exact ⟨of_exponentsAreFreeOfVariable a h.1, of_exponentsAreFreeOfVariable b h.2⟩
  | .pow a e, h => by
    simp only [exponentsAreFreeOfVariable, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not] at h
    exact ⟨of_exponentsAreFreeOfVariable a h.1, fun hx => absurd hx h.2⟩
  | .var _, _ | .int _, _ | .const _, _ | .nil, _ => trivial
  | .cons _ _, _ | .head _ _, _ | .fn _ _, _ => trivial
  | .bind _ _ _ _, _ => trivial

variable {ρ : String → 𝕜}

theorem exprValue_sumOmittingZero (a b : Expr) : exprValue I P ρ (sumOmittingZero a b) = exprValue I P ρ a + exprValue I P ρ b := by
  unfold sumOmittingZero; split_ifs with h h' <;> simp_all [exprValue]

theorem exprValue_productOmittingOne (a b : Expr) : exprValue I P ρ (productOmittingOne a b) = exprValue I P ρ a * exprValue I P ρ b := by
  unfold productOmittingOne; split_ifs <;> simp_all [exprValue]

theorem exprValue_powerOmittingTrivialExponent (a : Expr) (z : ℤ) : exprValue I P ρ (powerOmittingTrivialExponent a z) = exprValue I P ρ a ^ z := by
  unfold powerOmittingTrivialExponent; split_ifs <;> simp_all [exprValue]

/-- What the proofs use about the order: a sum of differences `b - a` with `a < b`, not all with the
coefficient `0`, and a natural number is not zero. -/
structure NatCombinationOfPositiveDifferencesNonzeroLaw (I : FieldInterpretation 𝕜) : Prop where
  combination : ∀ (a b a' b' : 𝕜) (i j k : ℕ), 0 < i → I.lt a b → I.lt a' b' →
    i * (b - a) + j * (b' - a') + k ≠ 0

theorem NatCombinationOfPositiveDifferencesNonzeroLaw.real : NatCombinationOfPositiveDifferencesNonzeroLaw FieldInterpretation.real where
  combination a b a' b' i j k hi h h' := by
    have h : 0 < b - a := sub_pos.2 h
    have h' : 0 < b' - a' := sub_pos.2 h'
    have hi : (0 : ℝ) < i := by exact_mod_cast hi
    positivity

theorem NatCombinationOfPositiveDifferencesNonzeroLaw.complex : NatCombinationOfPositiveDifferencesNonzeroLaw FieldInterpretation.complex where
  combination a b a' b' i j k hi h h' h0 := by
    have h1 := real.combination a.re b.re a'.re b'.re i j k hi h.2.2 h'.2.2
    exact h1 (by simpa using congrArg Complex.re h0)

theorem NatCombinationOfPositiveDifferencesNonzeroLaw.realWithHeads (E : HeadInterpretation ℝ) : NatCombinationOfPositiveDifferencesNonzeroLaw (FieldInterpretation.real.withHeadInterpretation E) :=
  ⟨real.combination⟩

theorem NatCombinationOfPositiveDifferencesNonzeroLaw.complexWithHeads (E : HeadInterpretation ℂ) : NatCombinationOfPositiveDifferencesNonzeroLaw (FieldInterpretation.complex.withHeadInterpretation E) :=
  ⟨complex.combination⟩

/-- A square root that is defined around a zero of its radicand has a double zero there: the
discriminant of a quadratic radicand is zero. -/
structure QuadraticRadicandNonzeroLaw (I : FieldInterpretation 𝕜) : Prop where
  quadratic : ∀ (a b c t : 𝕜), (∀ᶠ v in 𝓝 t, I.rootDefined (a + b * v + c * v ^ 2) 2) →
    b ^ 2 - 4 * a * c ≠ 0 → a + b * t + c * t ^ 2 ≠ 0

private theorem quadratic_derivative_ne_zero_of_discriminant_ne_zero {b a c t : 𝕜} (h : b ^ 2 - 4 * a * c ≠ 0)
    (h0 : a + b * t + c * t ^ 2 = 0) : b + 2 * c * t ≠ 0 :=
  fun h1 => h (by linear_combination (b + 2 * c * t) * h1 - 4 * c * h0)

theorem QuadraticRadicandNonzeroLaw.real : QuadraticRadicandNonzeroLaw FieldInterpretation.real where
  quadratic a b c t h hd h0 := by
    have hq : HasDerivAt (fun v : ℝ => a + b * v + c * v ^ 2) (b + 2 * c * t) t := by
      have := ((hasDerivAt_id' t).const_mul b).const_add a |>.add
        (((hasDerivAt_id' t).fun_pow 2).const_mul c)
      exact this.congr_deriv (by push_cast; ring)
    have hm : IsLocalMin (fun v : ℝ => a + b * v + c * v ^ 2) t := by
      filter_upwards [h] with v hv
      rw [h0]
      exact hv.2
    exact quadratic_derivative_ne_zero_of_discriminant_ne_zero hd h0 (hm.hasDerivAt_eq_zero hq)

theorem QuadraticRadicandNonzeroLaw.complex : QuadraticRadicandNonzeroLaw FieldInterpretation.complex where
  quadratic a b c t h hd h0 := by
    have hq : HasStrictDerivAt (fun v : ℂ => a + b * v + c * v ^ 2) (b + 2 * c * t) t := by
      have := ((hasStrictDerivAt_id t).const_mul b).const_add a |>.add
        (((hasStrictDerivAt_id t).fun_pow 2).const_mul c)
      exact this.congr_deriv (by simp; ring)
    have hm := hq.map_nhds_eq (quadratic_derivative_ne_zero_of_discriminant_ne_zero hd h0)
    rw [h0] at hm
    have h1 : ∀ᶠ w in 𝓝 (0 : ℂ), FieldInterpretation.complex.rootDefined w 2 := by
      rw [← hm]
      exact h
    have h2 : Tendsto (fun r : ℝ => ((-r : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun r : ℝ => ((-r : ℝ) : ℂ)) (𝓝 0) (𝓝 ((-0 : ℝ) : ℂ)) :=
        (Complex.continuous_ofReal.comp continuous_neg).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    obtain ⟨r, hr, hr0⟩ := ((h2.eventually h1).and self_mem_nhdsWithin).exists
    have hr0 : 0 < r := hr0
    rcases hr.2 with h3 | h3
    · rcases h3 with h3 | h3
      · simp only [Complex.ofReal_re] at h3; linarith
      · simp at h3
    · have h3 : ((-r : ℝ) : ℂ) = 0 := h3
      rw [Complex.ofReal_eq_zero] at h3
      linarith

theorem QuadraticRadicandNonzeroLaw.realWithHeads (E : HeadInterpretation ℝ) : QuadraticRadicandNonzeroLaw (FieldInterpretation.real.withHeadInterpretation E) :=
  ⟨real.quadratic⟩

theorem QuadraticRadicandNonzeroLaw.complexWithHeads (E : HeadInterpretation ℂ) : QuadraticRadicandNonzeroLaw (FieldInterpretation.complex.withHeadInterpretation E) :=
  ⟨complex.quadratic⟩

/-- Use a relation `r = s`, for instance the square of a root, with a coefficient `c`. -/
theorem eq_of_eq_add_mul_sub {a b r s : 𝕜} (c : 𝕜) (h : r = s) (e : a = b + c * (r - s)) : a = b := by
  rw [e, h, sub_self, mul_zero, add_zero]

namespace InterpretationLaws

/-- A power with an exponent that does not change. -/
theorem hasDerivAt_pow_comp (L : InterpretationLaws I P) {f : 𝕜 → 𝕜} {f' t p : 𝕜} (hf : HasDerivAt f f' t)
    (h : (∃ n : ℤ, p = n ∧ (n < 0 → f t ≠ 0)) ∨ P.powDefined (f t) p) :
    HasDerivAt (fun v => P.pow (f v) p) (p * P.pow (f t) (p + -1) * f') t := by
  rcases h with ⟨n, rfl, h⟩ | h
  · have e : ((n : 𝕜) + -1) = ((n - 1 : ℤ) : 𝕜) := by push_cast; ring
    simp only [L.pow.pow_int, e]
    exact (hasDerivAt_zpow n (f t) (by by_cases hn : 0 ≤ n
                                       · exact Or.inr hn
                                       · exact Or.inl (h (by omega)))).comp t hf
  · simpa [sub_eq_add_neg] using L.pow.hasDerivAt_comp h hf

theorem eventually_powDefined_or_integer_exponent (L : InterpretationLaws I P) {f : 𝕜 → 𝕜} {f' t p : 𝕜} {c : Prop} (hf : HasDerivAt f f' t)
    (h : (c ∧ ∃ n : ℤ, p = n ∧ (n < 0 → f t ≠ 0)) ∨ P.powDefined (f t) p) :
    ∀ᶠ v in 𝓝 t, (c ∧ ∃ n : ℤ, p = n ∧ (n < 0 → f v ≠ 0)) ∨ P.powDefined (f v) p := by
  rcases h with ⟨hc, n, rfl, h⟩ | h
  · by_cases hn : n < 0
    · filter_upwards [hf.continuousAt.eventually_ne (h hn)] with v hv
      exact Or.inl ⟨hc, n, rfl, fun _ => hv⟩
    · exact Eventually.of_forall fun v => Or.inl ⟨hc, n, rfl, fun h => absurd h hn⟩
  · exact (hf.continuousAt.eventually (L.pow.defined_nhds _ _ h)).mono fun v hv => Or.inr hv

theorem rootDefined_of_powDefined_half (L : InterpretationLaws I P) [CharZero 𝕜] {u : 𝕜} (h : P.powDefined u 2⁻¹) :
    I.rootDefined u 2 := L.root_of_half u 2⁻¹ 1 h (by norm_num)

theorem hasDerivAt_root_comp (L : InterpretationLaws I P) [CharZero 𝕜] {f : 𝕜 → 𝕜} {f' t : 𝕜} (hf : HasDerivAt f f' t)
    (h : I.rootDefined (f t) 2) (h0 : f t ≠ 0) :
    HasDerivAt (fun v => I.root (f v) 2) (2⁻¹ * (I.root (f t) 2 * (f t)⁻¹) * f') t ∧
      ∀ᶠ v in 𝓝 t, I.rootDefined (f v) 2 := by
  have hp := L.root_pow (f t) 2⁻¹ h h0
  refine ⟨?_, (hf.continuousAt.eventually (L.pow.defined_nhds _ _ hp)).mono fun v => L.rootDefined_of_powDefined_half⟩
  have := L.hasDerivAt_pow_comp hf (Or.inr hp)
  rw [show P.pow (f t) (2⁻¹ + -1) = I.root (f t) 2 * (f t)⁻¹ by
    simpa [L.pow_half _ h0] using L.pow.pow_add_int (f t) 2⁻¹ (-1) h0] at this
  refine this.congr_of_eventuallyEq ?_
  filter_upwards [hf.continuousAt.eventually_ne h0] with v hv using (L.pow_half _ hv).symm

variable {holes : List String}

theorem exprValue_congr_assignment (L : InterpretationLaws I P) {ρ ρ' : String → 𝕜} (e : Expr)
    (h : ∀ n ∈ e.varList, ρ n = ρ' n) :
    exprValue I P ρ e = exprValue I P ρ' e ∧ (TermIsDefined I P ρ e ↔ TermIsDefined I P ρ' e) := by
  rw [← (L.evalWithPowers_eq_exprValue_and_defined_iff ρ e).1, ← (L.evalWithPowers_eq_exprValue_and_defined_iff ρ' e).1, ← (L.evalWithPowers_eq_exprValue_and_defined_iff ρ e).2, ← (L.evalWithPowers_eq_exprValue_and_defined_iff ρ' e).2]
  exact ⟨evalWithPowers_congr I P e h, definedWithPowers_congr I P e h⟩

/-- `symbolicDerivative` is the derivative, and near `t` the result stays defined. -/
theorem hasDerivAt_symbolicDerivative (L : InterpretationLaws I P) [CharZero 𝕜] (env : String → 𝕜) (Φ : String → 𝕜 → 𝕜) (t : 𝕜)
    (hx : ρ "x" = t) (hc : ∀ n, n ≠ "x" → n ∉ holes → ρ n = env n)
    (hΦ : ∀ h ∈ holes, HasDerivAt (Φ h) (ρ h) t) :
    ∀ G G' : Expr, symbolicDerivative "x" holes G = some G' → TermIsDefined I P ρ G → IsDifferentiableTerm I P "x" ρ G →
      IsDifferentiableExponentialTerm I P "x" ρ G →
      HasDerivAt (fun v => exprValue I P (assignmentWithIntegralValues env holes Φ "x" v) G) (exprValue I P ρ G') t ∧
        ∀ᶠ v in 𝓝 t, TermIsDefined I P (assignmentWithIntegralValues env holes Φ "x" v) G := by
  have const : ∀ K : Expr, isConstantCoefficient "x" holes K = true → ∀ v,
      exprValue I P (assignmentWithIntegralValues env holes Φ "x" v) K = exprValue I P ρ K ∧
        (TermIsDefined I P (assignmentWithIntegralValues env holes Φ "x" v) K ↔ TermIsDefined I P ρ K) := by
    intro K hK v
    refine L.exprValue_congr_assignment K fun n hn => ?_
    have h := List.all_eq_true.1 hK n hn
    simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not] at h
    simp [assignmentWithIntegralValues, Function.update_of_ne h.1, h.2, hc n h.1 h.2]
  have free : ∀ K : Expr, containsNoIntegral holes K = true →
      exprValue I P (assignmentWithIntegralValues env holes Φ "x" t) K = exprValue I P ρ K := by
    intro K hK
    refine (L.exprValue_congr_assignment K fun n hn => ?_).1
    have h := List.all_eq_true.1 hK n hn
    simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
    by_cases hn : n = "x"
    · subst hn; simp [assignmentWithIntegralValues, hx]
    · simp [assignmentWithIntegralValues, Function.update_of_ne hn, h, hc n hn h]
  have const' : ∀ K : Expr, isConstantCoefficient "x" holes K = true → TermIsDefined I P ρ K →
      HasDerivAt (fun v => exprValue I P (assignmentWithIntegralValues env holes Φ "x" v) K) (exprValue I P ρ (.int 0)) t ∧
        ∀ᶠ v in 𝓝 t, TermIsDefined I P (assignmentWithIntegralValues env holes Φ "x" v) K := by
    intro K hK hD
    refine ⟨?_, Eventually.of_forall fun v => (const K hK v).2.2 hD⟩
    simp only [fun v => (const K hK v).1, exprValue, Int.cast_zero]
    exact hasDerivAt_const _ _
  intro G
  induction G with
  | var n =>
    intro G' h _ _ _
    refine ⟨?_, Eventually.of_forall fun v => by simp [TermIsDefined]⟩
    simp only [symbolicDerivative, Option.some.injEq, List.contains_eq_mem, decide_eq_true_eq] at h
    subst h
    by_cases hn : n = "x"
    · subst hn
      simpa [exprValue, assignmentWithIntegralValues] using hasDerivAt_id' t
    · by_cases hn' : n ∈ holes
      · simpa [exprValue, assignmentWithIntegralValues, hn, hn', Function.update_of_ne hn] using hΦ n hn'
      · simpa [exprValue, assignmentWithIntegralValues, hn, hn', Function.update_of_ne hn] using hasDerivAt_const t (env n)
  | int n =>
    intro G' h _ _ _
    simp only [symbolicDerivative, Option.some.injEq] at h
    subst h
    exact const' _ (by simp [isConstantCoefficient, Expr.varList]) (by simp [TermIsDefined])
  | const c =>
    intro G' h _ _ _
    simp only [symbolicDerivative, Option.some.injEq] at h
    subst h
    exact const' _ (by simp [isConstantCoefficient, Expr.varList]) (by simp [TermIsDefined])
  | app1 o a ih =>
    intro G' h hD hS hE
    by_cases ho : o = .neg
    · subst ho
      simp only [symbolicDerivative, Option.map_eq_some_iff] at h
      obtain ⟨a', ha, rfl⟩ := h
      obtain ⟨h1, h2⟩ := ih a' ha hD hS hE
      refine ⟨?_, h2⟩
      have e : exprValue I P ρ (if a' = .int 0 then .int 0 else .app1 .neg a') = -exprValue I P ρ a' := by
        split_ifs with h0 <;> simp [h0, exprValue]
      rw [e]
      exact h1.fun_neg
    · have h' : (if isConstantCoefficient "x" holes a then some (.int 0) else
          if containsNoIntegral holes a then
            (symbolicDerivative "x" holes a).bind fun a' => (derivativeOfUnaryOperation a o).map fun d => productOmittingOne d a'
          else none) = some G' := by
        rw [← h]; cases o <;> first | rfl | exact absurd rfl ho
      split_ifs at h' with hK hf
      · obtain rfl := Option.some_injective _ h'
        exact const' _ (by simpa [isConstantCoefficient, Expr.varList] using hK) hD
      · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h'
        obtain ⟨a', ha, d, hd, rfl⟩ := h'
        have hDa : TermIsDefined I P ρ a := by
          cases o <;> simp only [derivativeOfUnaryOperation, reduceCtorEq] at hd <;>
            first | exact hD | exact hD.1
        have hSa : IsDifferentiableTerm I P "x" ρ a := by
          cases o <;> first | exact hS | exact hS.1
        obtain ⟨h1, h2⟩ := ih a' ha hDa hSa hE
        have hv := free a hf
        have hxa : "x" ∈ a.varList := by
          by_contra hxa
          refine hK (List.all_eq_true.2 fun n hn => ?_)
          simp only [Bool.and_eq_true, bne_iff_ne]
          exact ⟨fun h => hxa (h ▸ hn), List.all_eq_true.1 hf n hn⟩
        have near : ∀ {q : 𝕜 → Prop}, (∀ᶠ w in 𝓝 (exprValue I P ρ a), q w) →
            ∀ᶠ v in 𝓝 t, q (exprValue I P (assignmentWithIntegralValues env holes Φ "x" v) a) := fun hq =>
          h1.continuousAt.eventually (by beta_reduce; rw [hv]; exact hq)
        have arc : ∀ {f : 𝕜 → 𝕜} {d : 𝕜}, HasDerivAt f d (exprValue I P ρ a) →
            HasDerivAt (fun v => f (exprValue I P (assignmentWithIntegralValues env holes Φ "x" v) a)) (d * exprValue I P ρ a') t :=
          fun hf => (hv ▸ hf : HasDerivAt _ _ (exprValue I P (assignmentWithIntegralValues env holes Φ "x" t) a)).comp t h1
        rw [exprValue_productOmittingOne]
        cases o <;> simp only [derivativeOfUnaryOperation, reduceCtorEq, Option.some.injEq] at hd <;> subst hd
        all_goals first
          | exact ⟨arc (L.fn.sin _), h2⟩
          | exact ⟨arc (L.fn.cos _), h2⟩
          | exact ⟨arc (L.fn.exp _), h2⟩
          | exact ⟨arc (L.fn.sinh _), h2.mono fun v hv => ⟨hv, L.sinh_defined _⟩⟩
          | exact ⟨arc (L.fn.cosh _), h2.mono fun v hv => ⟨hv, L.cosh_defined _⟩⟩
          | exact ⟨by simpa [exprValue] using arc (hS.2 hxa).1, h2.and (near (hS.2 hxa).2)⟩
  | app2 o a b iha ihb =>
    intro G' h hD hS hE
    cases o with
    | add =>
      simp only [symbolicDerivative, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨a', ha, b', hb, rfl⟩ := h
      obtain ⟨a1, a2⟩ := iha a' ha hD.1 hS.1 hE.1
      obtain ⟨b1, b2⟩ := ihb b' hb hD.2 hS.2 hE.2
      rw [exprValue_sumOmittingZero]
      exact ⟨by simpa only [exprValue] using a1.fun_add b1, a2.and b2⟩
    | mul =>
      simp only [symbolicDerivative] at h
      split_ifs at h with hKa hKb hf
      · simp only [Option.map_eq_some_iff] at h
        obtain ⟨b', hb, rfl⟩ := h
        obtain ⟨b1, b2⟩ := ihb b' hb hD.2 hS.2 hE.2
        rw [exprValue_productOmittingOne]
        refine ⟨?_, b2.mono fun v hv => ⟨(const a hKa v).2.2 hD.1, hv⟩⟩
        simp only [exprValue, fun v => (const a hKa v).1]
        exact b1.const_mul _
      · simp only [Option.map_eq_some_iff] at h
        obtain ⟨a', ha, rfl⟩ := h
        obtain ⟨a1, a2⟩ := iha a' ha hD.1 hS.1 hE.1
        rw [exprValue_productOmittingOne]
        refine ⟨?_, a2.mono fun v hv => ⟨hv, (const b hKb v).2.2 hD.2⟩⟩
        simp only [exprValue, fun v => (const b hKb v).1]
        exact a1.mul_const _
      · simp only [Bool.and_eq_true] at hf
        simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
        obtain ⟨a', ha, b', hb, rfl⟩ := h
        obtain ⟨a1, a2⟩ := iha a' ha hD.1 hS.1 hE.1
        obtain ⟨b1, b2⟩ := ihb b' hb hD.2 hS.2 hE.2
        rw [exprValue_sumOmittingZero, exprValue_productOmittingOne, exprValue_productOmittingOne, ← free a hf.1, ← free b hf.2]
        exact ⟨by simpa only [exprValue] using a1.fun_mul b1, a2.and b2⟩
    | root =>
      simp only [symbolicDerivative] at h
      split_ifs at h with hK hf
      · obtain rfl := Option.some_injective _ h
        refine const' _ ?_ hD
        simp only [Bool.and_eq_true, isConstantCoefficient] at hK
        simp only [isConstantCoefficient, Expr.varList, List.all_append, hK.1, hK.2, Bool.and_self]
      · obtain ⟨rfl, hf⟩ := hf
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨a', ha, rfl⟩ := h
        obtain ⟨a1, a2⟩ := iha a' ha hD.1 hS.1 hE.1
        have hxa : "x" ∈ a.varList := by
          by_contra hxa
          refine hK ?_
          simp only [Bool.and_eq_true]
          refine ⟨List.all_eq_true.2 fun n hn => ?_, by simp [isConstantCoefficient, Expr.varList]⟩
          simp only [Bool.and_eq_true, bne_iff_ne]
          exact ⟨fun h => hxa (h ▸ hn), List.all_eq_true.1 hf n hn⟩
        have hv := free a hf
        have hr : I.rootDefined (exprValue I P ρ a) 2 := by simpa [exprValue] using hD.2.2
        obtain ⟨r1, r2⟩ := L.hasDerivAt_root_comp a1 (by rw [hv]; exact hr) (by rw [hv]; exact hS.2 hxa)
        rw [exprValue_productOmittingOne]
        refine ⟨?_, ?_⟩
        · simpa [exprValue, hv] using r1
        · filter_upwards [a2, r2] with v h1 h2
          exact ⟨h1, trivial, by simpa [exprValue] using h2⟩
    | _ => simp [symbolicDerivative] at h
  | pow a e iha ihe =>
    intro G' h hD hS hE
    simp only [symbolicDerivative] at h
    split_ifs at h with hK hf hg
    · obtain rfl := Option.some_injective _ h
      refine const' _ ?_ hD
      simp only [Bool.and_eq_true, isConstantCoefficient] at hK
      simp only [isConstantCoefficient, Expr.varList, List.all_append, hK.1, hK.2, Bool.and_self]
    · simp only [Bool.and_eq_true] at hf
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨a', ha, rfl⟩ := h
      have hDa : TermIsDefined I P ρ a := by cases e <;> exact hD.1
      obtain ⟨a1, a2⟩ := iha a' ha hDa hS hE.1
      have hv := free a hf.1
      cases e with
      | int z =>
        have hz : z < 0 → exprValue I P ρ a ≠ 0 := hD.2
        refine ⟨?_, ?_⟩
        · simp only [exprValue_productOmittingOne, exprValue_powerOmittingTrivialExponent, exprValue]
          rw [← hv]
          exact (hasDerivAt_zpow z _ (by by_cases hn : 0 ≤ z
                                         · exact Or.inr hn
                                         · exact Or.inl (hv ▸ hz (by omega)))).comp t a1
        · by_cases hn : z < 0
          · filter_upwards [a2, a1.continuousAt.eventually_ne (hv ▸ hz hn)] with v h1 h2
            exact ⟨h1, fun _ => h2⟩
          · exact a2.mono fun v h1 => ⟨h1, fun h => absurd h hn⟩
      | _ =>
        have hp := hD.2.2
        have hDe := hD.2.1
        have he := fun v => const _ hf.2 v
        rw [← hv] at hp
        refine ⟨?_, ?_⟩
        · have := L.hasDerivAt_pow_comp a1 (hp.imp And.right id)
          rw [hv] at this
          simp only [exprValue_productOmittingOne]
          refine (this.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun v => ?_)
          · simp [exprValue]
          · change P.pow _ _ = P.pow _ _
            rw [(he v).1]
        · filter_upwards [a2, L.eventually_powDefined_or_integer_exponent a1 hp] with v h1 h2
          exact ⟨h1, (he v).2.2 hDe, by rw [(he v).1]; exact h2⟩
    · simp only [Bool.and_eq_true] at hg
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨e', he, rfl⟩ := h
      have hxe : "x" ∈ e.varList := by
        by_contra hxe
        refine hK ?_
        simp only [Bool.and_eq_true]
        refine ⟨hg.1, List.all_eq_true.2 fun n hn => ?_⟩
        simp only [Bool.and_eq_true, bne_iff_ne]
        exact ⟨fun h => hxe (h ▸ hn), List.all_eq_true.1 hg.2 n hn⟩
      obtain ⟨hSe, hCe, hl, hp⟩ := hE.2 hxe
      have hv := free e hg.2
      have ha := fun v => const a hg.1 v
      cases e with
      | int z => simp [Expr.varList] at hxe
      | _ =>
        obtain ⟨e1, e2⟩ := ihe e' he hD.2.1 hSe (IsDifferentiableExponentialTerm.of_exponentsAreFreeOfVariable _ hCe)
        refine ⟨?_, ?_⟩
        · rw [exprValue_productOmittingOne]
          have := (L.alg.const_base (exprValue I P ρ a) (exprValue I P (assignmentWithIntegralValues env holes Φ "x" t) _) hl).comp
            t e1
          refine (this.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun v => ?_)
          · rw [hv]; rfl
          · change P.pow _ _ = P.pow _ _
            rw [(ha v).1]
        · filter_upwards [e2] with v h1
          exact ⟨(ha v).2.2 hD.1, h1, Or.inr (by rw [(ha v).1]; exact hp _)⟩
  | fn f as _ =>
    intro G' h hD hS _
    simp only [symbolicDerivative] at h
    split_ifs at h with hK hf
    · obtain rfl := Option.some_injective _ h
      exact const' _ hK hD
    · obtain rfl := Option.some_injective _ h
      obtain ⟨rfl, -⟩ := hf
      obtain ⟨h1, h2⟩ := hS (by simp [Expr.varList])
      rw [hx] at h1 h2
      refine ⟨?_, h2.mono fun v hv => ?_⟩
      · simpa [exprValue, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues] using h1
      · simpa [TermIsDefined, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues] using hv
  | bind s y bs as _ _ =>
    intro G' h hD hS _
    simp only [symbolicDerivative] at h
    split_ifs at h with hf
    obtain rfl := Option.some_injective _ h
    simp only [Bool.and_eq_true] at hf
    have key : ∀ v, exprValue I P (assignmentWithIntegralValues env holes Φ "x" v) (.bind s y bs as) =
          exprValue I P ρ (.bind s y bs as) ∧
        (TermIsDefined I P (assignmentWithIntegralValues env holes Φ "x" v) (.bind s y bs as) ↔ TermIsDefined I P ρ (.bind s y bs as)) := by
      intro v
      have h1 := L.exprValue_congr_assignment (ρ := assignmentWithIntegralValues env holes Φ "x" v) (ρ' := Function.update ρ "x" v)
        (.bind s y bs as) fun n hn => ?_
      · exact ⟨h1.1.trans (hS v).1, h1.2.trans (hS v).2⟩
      · have hn' : n ∉ holes := by
          simp only [Expr.varList, List.mem_append, List.mem_filter] at hn
          rcases hn with hn | hn
          · simpa using List.all_eq_true.1 hf.1 n hn.1
          · simpa using List.all_eq_true.1 hf.2 n hn
        by_cases hnx : n = "x"
        · subst hnx; simp [assignmentWithIntegralValues]
        · simp [assignmentWithIntegralValues, Function.update_of_ne hnx, hn', hc n hnx hn']
    exact ⟨((hasDerivAt_const t (exprValue I P ρ (.bind s y bs as))).congr_deriv
        (by simp only [exprValue, Int.cast_zero])).congr_of_eventuallyEq
          (Eventually.of_forall fun v => (key v).1), Eventually.of_forall fun v => (key v).2.2 hD⟩
  | _ => intro G' h; simp [symbolicDerivative] at h

/-- `reduction_holds_near_point` for results with the variable in an exponent. -/
theorem reduction_holds_with_exponentials [CharZero 𝕜] (L : InterpretationLaws I P) {cs : List Condition} {F G : Expr}
    {ints : List (String × Expr)} (G' : Expr) (hG : symbolicDerivative "x" (ints.map (·.1)) G = some G')
    (hx : ("x" ∉ ints.map (·.1)))
    (h : ∀ env : String → 𝕜, AllConditionsHold I P env cs → ∀ x : 𝕜,
      TermIsDefined I P (Function.update env "x" x) F →
      (∀ᶠ v in 𝓝 x, TermIsDefined I P (Function.update env "x" v) F) →
        AllIntegrandsDefined I P (Function.update env "x" x) ints ∧
          (TermIsDefined I P (assignmentWithIntegrals I P (Function.update env "x" x) (Function.update env "x" x) ints) G ∧
            IsDifferentiableTerm I P "x"
              (assignmentWithIntegrals I P (Function.update env "x" x) (Function.update env "x" x) ints) G ∧
            IsDifferentiableExponentialTerm I P "x"
              (assignmentWithIntegrals I P (Function.update env "x" x) (Function.update env "x" x) ints) G) ∧
            exprValue I P
              (assignmentWithIntegrals I P (Function.update env "x" x) (Function.update env "x" x) ints) G' =
              exprValue I P (Function.update env "x" x) F) :
    ReductionHoldsForAllExponents I P "x" cs F G ints := by
  intro env hc t hF
  have hc' : ∀ cs : List Condition, (∀ c ∈ cs, ConditionHoldsWithPowers I P env c) → AllConditionsHold I P env cs := by
    intro cs
    induction cs with
    | nil => exact fun _ => trivial
    | cons c cs ih =>
      exact fun h => ⟨(L.conditionHoldsWithPowers_iff_conditionHolds env c).1 (h c (by simp)), ih fun d hd => h d (by simp [hd])⟩
  have hd : ∀ (ρ : String → 𝕜) (is : List (String × Expr)), AllIntegrandsDefined I P ρ is →
      ∀ i ∈ is, DefinedWithPowers I P ρ i.2 := by
    intro ρ is
    induction is with
    | nil => simp
    | cons i is ih =>
      intro h j hj
      rcases List.mem_cons.1 hj with rfl | hj
      · exact (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 h.1
      · exact ih h.2 j hj
  have ho : ∀ (ρ : String → 𝕜) (is : List (String × Expr)) (n : String), n ∉ is.map (·.1) →
      assignmentWithIntegrals I P ρ ρ is n = ρ n := by
    intro ρ is n
    induction is with
    | nil => intro _; rfl
    | cons i is ih =>
      intro h
      simp only [List.map_cons, List.mem_cons, not_or] at h
      simp only [assignmentWithIntegrals, h.1, ite_false, ih h.2]
  have hN : ∀ᶠ v in 𝓝 t, ∀ᶠ w in 𝓝 v, TermIsDefined I P (Function.update env "x" w) F :=
    (hF.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hv).eventually_nhds
  refine ⟨fun i hi => (hF.and hN).mono fun v hv =>
    hd _ _ (h env (hc' cs hc) v ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hv.1) hv.2).1 i hi,
    fun Φ hΦ => ?_⟩
  obtain ⟨-, ⟨h1, h2, h4⟩, h3⟩ :=
    h env (hc' cs hc) t ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hF.self_of_nhds) hN.self_of_nhds
  have hΦ' : ∀ (is : List (String × Expr)),
      (∀ i ∈ is, HasDerivAt (Φ i.1) (evalWithPowers I P (Function.update env "x" t) i.2) t) →
      ∀ n ∈ is.map (·.1), HasDerivAt (Φ n)
        (assignmentWithIntegrals I P (Function.update env "x" t) (Function.update env "x" t) is n) t := by
    intro is
    induction is with
    | nil => simp
    | cons i is ih =>
      intro h n hn
      by_cases hni : n = i.1
      · subst hni
        simpa only [assignmentWithIntegrals, ite_true, (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1] using h i (by simp)
      · simp only [List.map_cons, List.mem_cons, hni, false_or] at hn
        simpa only [assignmentWithIntegrals, hni, ite_false] using ih (fun j hj => h j (by simp [hj])) n hn
  obtain ⟨d1, d2⟩ := L.hasDerivAt_symbolicDerivative env Φ t (by rw [ho _ _ _ hx]; simp)
    (fun n hn hn' => by rw [ho _ _ _ hn', Function.update_of_ne hn]) (hΦ' ints hΦ) G G' hG h1 h2 h4
  refine ⟨d2.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hv, ?_⟩
  rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1, ← h3]
  simpa only [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1] using d1

/-- `reduction_holds`, where the proof may use that the integrand is defined around the point. -/
theorem reduction_holds_near_point [CharZero 𝕜] (L : InterpretationLaws I P) {cs : List Condition} {F G : Expr}
    {ints : List (String × Expr)} (G' : Expr) (hG : symbolicDerivative "x" (ints.map (·.1)) G = some G')
    (hx : "x" ∉ ints.map (·.1) ∧ exponentsAreFreeOfVariable "x" G = true)
    (h : ∀ env : String → 𝕜, AllConditionsHold I P env cs → ∀ x : 𝕜,
      TermIsDefined I P (Function.update env "x" x) F →
      (∀ᶠ v in 𝓝 x, TermIsDefined I P (Function.update env "x" v) F) →
        AllIntegrandsDefined I P (Function.update env "x" x) ints ∧
          (TermIsDefined I P (assignmentWithIntegrals I P (Function.update env "x" x) (Function.update env "x" x) ints) G ∧
            IsDifferentiableTerm I P "x"
              (assignmentWithIntegrals I P (Function.update env "x" x) (Function.update env "x" x) ints) G) ∧
            exprValue I P
              (assignmentWithIntegrals I P (Function.update env "x" x) (Function.update env "x" x) ints) G' =
              exprValue I P (Function.update env "x" x) F) :
    ReductionHoldsForAllExponents I P "x" cs F G ints :=
  L.reduction_holds_with_exponentials G' hG hx.1 fun env hc x hF hN =>
    have h := h env hc x hF hN
    ⟨h.1, ⟨h.2.1.1, h.2.1.2, IsDifferentiableExponentialTerm.of_exponentsAreFreeOfVariable _ hx.2⟩, h.2.2⟩

/-- **Reduction formulas.**  A rule whose result is a boundary term plus a linear combination of
integrals holds if, wherever the integrand is defined, the new integrands and the result are
defined and the derivative `G'` of the result equals the integrand. -/
theorem reduction_holds [CharZero 𝕜] (L : InterpretationLaws I P) {cs : List Condition} {F G : Expr}
    {ints : List (String × Expr)} (G' : Expr) (hG : symbolicDerivative "x" (ints.map (·.1)) G = some G')
    (hx : "x" ∉ ints.map (·.1) ∧ exponentsAreFreeOfVariable "x" G = true)
    (h : ∀ env : String → 𝕜, AllConditionsHold I P env cs → ∀ x : 𝕜,
      TermIsDefined I P (Function.update env "x" x) F →
        AllIntegrandsDefined I P (Function.update env "x" x) ints ∧
          (TermIsDefined I P (assignmentWithIntegrals I P (Function.update env "x" x) (Function.update env "x" x) ints) G ∧
            IsDifferentiableTerm I P "x"
              (assignmentWithIntegrals I P (Function.update env "x" x) (Function.update env "x" x) ints) G) ∧
            exprValue I P
              (assignmentWithIntegrals I P (Function.update env "x" x) (Function.update env "x" x) ints) G' =
              exprValue I P (Function.update env "x" x) F) :
    ReductionHoldsForAllExponents I P "x" cs F G ints :=
  L.reduction_holds_near_point G' hG hx fun env hc x hF _ => h env hc x hF

end InterpretationLaws

end OSR.Toolkit
