module

public import OSR.Core.Json
public import OSR.Core.OMObject
public import OSR.Semantics
import all OSR.Core.OMObject

@[expose] public section

/-!
# OpenMath objects and the exporter

A Lean model of the OpenMath objects the exporter emits, and three facts about
`Expr.toOpenMathJson`:

1. **Shape.**  `Expr.toOMJson e` is exactly the OpenMath 2.0 JSON
   serialization (`OpenMathObject.toJson`) of the object `e.toOM`
   (`toOpenMathJson_eq_toJson_toOpenMath`).
2. **Faithfulness.**  Decoding an object by symbol identity (`cd`, `name`) and
   arity alone, with no access to Lean constructor names, recovers the
   expression (`decode_toOM`).  Reading the exported object through its
   OpenMath symbols therefore yields the value `eval` gives, which is the
   value the rule theorems are about (`evalOpenMath_toOpenMath`).
3. **Registry coverage.**  Every symbol an object can contain has a registry
   entry with the arity it is used with (`registry_covers_toOpenMath`).

The decoding table (`decodeApp`) maps OpenMath symbols to operations; it is the
only place where symbols are read.  What remains trusted is that Lean's
`Json` printer renders `OpenMathObject.toJson` as the JSON text, and that the registry
interpretation of each symbol is the one in `OSR.Interp` (see
`docs/trust-model.md`).
-/

namespace OSR

namespace Expr

theorem toOpenMathWithHoles_none (e : Expr) : e.toOpenMathWithHoles (fun _ => none) = e.toOpenMath := by
  induction e <;> simp_all [toOpenMathWithHoles, toOpenMath]

theorem map_attach_toJson (l : List OpenMathObject) :
    l.attach.map (fun x => x.1.toJson) = l.map OpenMathObject.toJson := by
  rw [show (fun x : {x // x ∈ l} => x.1.toJson) = OpenMathObject.toJson ∘ Subtype.val from rfl,
    ← List.map_map]; simp

mutual
theorem toOpenMathJson_eq_toJson_toOpenMath : ∀ e : Expr, e.toOpenMathJson = e.toOpenMath.toJson
  | .var n => by simp [toOpenMathJson, toOpenMath, OpenMathObject.toJson]
  | .int z => by simp [toOpenMathJson, toOpenMath, OpenMathObject.toJson]
  | .const c => by simp [toOpenMathJson, toOpenMath, OpenMathObject.toJson]
  | .app1 op a => by
    simp [toOpenMathJson, toOpenMath, OpenMathObject.toJson, toOpenMathJson_eq_toJson_toOpenMath a]
  | .app2 op a b => by
    simp [toOpenMathJson, toOpenMath, OpenMathObject.toJson, toOpenMathJson_eq_toJson_toOpenMath a, toOpenMathJson_eq_toJson_toOpenMath b]
  | .pow a b => by
    simp [toOpenMathJson, toOpenMath, OpenMathObject.toJson, toOpenMathJson_eq_toJson_toOpenMath a, toOpenMathJson_eq_toJson_toOpenMath b]
  | .nil => by simp [toOpenMathJson, toOpenMath, OpenMathObject.toJson]
  | .cons a r => by
    simp [toOpenMathJson, toOpenMath, OpenMathObject.toJson, toOpenMathJson_eq_toJson_toOpenMath a, toOpenMathJson_eq_toJson_toOpenMath r]
  | .head s as => by
    simp [toOpenMathJson, toOpenMath, OpenMathObject.toJson, argsJson_eq_map_toJson as]
  | .fn f as => by
    simp [toOpenMathJson, toOpenMath, OpenMathObject.toJson, argsJson_eq_map_toJson as]
  | .bind s x bs as => by
    simp [toOpenMathJson, toOpenMath, OpenMathObject.toJson, argsJson_eq_map_toJson as, argsJson_eq_map_toJson bs, List.map_append, map_attach_toJson,
      Function.comp_def]
theorem argsJson_eq_map_toJson : ∀ e : Expr, argsJson e = (argumentsToOpenMath e).map OpenMathObject.toJson
  | .cons a r => by simp [argsJson, argumentsToOpenMath, toOpenMathJson_eq_toJson_toOpenMath a, argsJson_eq_map_toJson r]
  | .var _ | .int _ | .const _ | .app1 _ _ | .app2 _ _ _ | .pow _ _ | .nil | .head _ _
  | .fn _ _ | .bind _ _ _ _ => by simp [argsJson, argumentsToOpenMath]
end

end Expr

/-! ## Decoding by symbol identity -/

/-- The constant named by an OpenMath symbol. -/
@[no_expose] def decodeConstant (s : OpenMathSymbol) : Option Const :=
  if s = ⟨"nums1", "pi"⟩ then some .pi else none

/-- The unary operation named by an OpenMath symbol. -/
@[no_expose] def decodeUnaryOperation (s : OpenMathSymbol) : Option UnaryOperation :=
  if s = ⟨"arith1", "unary_minus"⟩ then some .neg
  else if s = ⟨"transc1", "sin"⟩ then some .sin
  else if s = ⟨"transc1", "cos"⟩ then some .cos
  else if s = ⟨"transc1", "tan"⟩ then some .tan
  else if s = ⟨"transc1", "arctan"⟩ then some .arctan
  else if s = ⟨"transc1", "exp"⟩ then some .exp
  else if s = ⟨"transc1", "ln"⟩ then some .ln
  else if s = ⟨"transc1", "sinh"⟩ then some .sinh
  else if s = ⟨"transc1", "cosh"⟩ then some .cosh
  else if s = ⟨"transc1", "tanh"⟩ then some .tanh
  else if s = ⟨"transc1", "coth"⟩ then some .coth
  else if s = ⟨"transc1", "sech"⟩ then some .sech
  else if s = ⟨"transc1", "csch"⟩ then some .csch
  else if s = ⟨"transc1", "cot"⟩ then some .cot
  else if s = ⟨"transc1", "sec"⟩ then some .sec
  else if s = ⟨"transc1", "csc"⟩ then some .csc
  else if s = ⟨"transc1", "arcsin"⟩ then some .arcsin
  else if s = ⟨"transc1", "arccos"⟩ then some .arccos
  else if s = ⟨"transc1", "arcsinh"⟩ then some .arcsinh
  else if s = ⟨"transc1", "arccosh"⟩ then some .arccosh
  else if s = ⟨"transc1", "arctanh"⟩ then some .arctanh
  else if s = ⟨"arith1", "abs"⟩ then some .abs
  else none

/-- The binary operation named by an OpenMath symbol. -/
@[no_expose] def decodeBinaryOperation (s : OpenMathSymbol) : Option BinaryOperation :=
  if s = ⟨"arith1", "plus"⟩ then some .add
  else if s = ⟨"arith1", "minus"⟩ then some .sub
  else if s = ⟨"arith1", "times"⟩ then some .mul
  else if s = ⟨"arith1", "divide"⟩ then some .div
  else if s = ⟨"arith1", "root"⟩ then some .root
  else none

theorem decodeConstant_symbol : ∀ c : Const, decodeConstant c.symbol = some c := by
  intro c; cases c; decide

theorem decodeUnaryOperation_symbol : ∀ o : UnaryOperation, decodeUnaryOperation o.symbol = some o := by
  intro o; cases o <;> decide

theorem decodeBinaryOperation_symbol : ∀ o : BinaryOperation, decodeBinaryOperation o.symbol = some o := by
  intro o; cases o <;> decide

theorem decodeUnaryOperation_powerSymbol_eq_none : decodeUnaryOperation powerSymbol = none := by decide
theorem decodeBinaryOperation_powerSymbol_eq_none : decodeBinaryOperation powerSymbol = none := by decide

/-- Read an object as an expression, using only symbol identities and arities.
Objects outside the fragment decode to `none`. -/
@[no_expose] def decodeOpenMath : OpenMathObject → Option Expr
  | .omv n => some (.var n)
  | .omi z => some (.int z)
  | .oms s => (decodeConstant s).map .const
  | .oma h [a] => do
    let o ← decodeUnaryOperation h
    return .app1 o (← decodeOpenMath a)
  | .oma h [a, b] =>
    if h = powerSymbol then return .pow (← decodeOpenMath a) (← decodeOpenMath b)
    else do
      let o ← decodeBinaryOperation h
      return .app2 o (← decodeOpenMath a) (← decodeOpenMath b)
  | .oma _ _ => none
  | .ombind _ _ _ => none
  | .omapp _ _ => none

/-- **Faithfulness of the exporter.**  Decoding the exported object by symbol
identity recovers the expression. -/
theorem decodeOpenMath_toOpenMath : ∀ e : Expr, e.isV1 = true → decodeOpenMath e.toOpenMath = some e
  | .var n, _ => rfl
  | .int z, _ => rfl
  | .const c, _ => by simp [Expr.toOpenMath, decodeOpenMath, decodeConstant_symbol]
  | .app1 o a, h => by
    simp [Expr.isV1] at h
    simp [Expr.toOpenMath, decodeOpenMath, decodeUnaryOperation_symbol, decodeOpenMath_toOpenMath a h]
  | .app2 o a b, h => by
    simp [Expr.isV1] at h
    have hne : o.symbol ≠ powerSymbol := by cases o <;> decide
    simp [Expr.toOpenMath, decodeOpenMath, decodeBinaryOperation_symbol, decodeOpenMath_toOpenMath a h.1, decodeOpenMath_toOpenMath b h.2, hne]
  | .pow a b, h => by
    simp [Expr.isV1] at h
    simp [Expr.toOpenMath, decodeOpenMath, decodeOpenMath_toOpenMath a h.1, decodeOpenMath_toOpenMath b h.2]
  | .nil, h | .cons _ _, h | .head _ _, h | .fn _ _, h | .bind _ _ _ _, h => by
    simp [Expr.isV1] at h

/-- The value of an OpenMath object read through its symbols. -/
@[no_expose] def evalOpenMath {α : Type} [Field α] (I : FieldInterpretation α) (env : String → α) (o : OpenMathObject) : Option α :=
  (decodeOpenMath o).map (eval I env)

/-- The exported object denotes the value the rule theorems are about. -/
theorem evalOpenMath_toOpenMath {α : Type} [Field α] (I : FieldInterpretation α) (env : String → α) (e : Expr)
    (he : e.isV1 = true) : evalOpenMath I env e.toOpenMath = some (eval I env e) := by
  simp [evalOpenMath, decodeOpenMath_toOpenMath e he]

/-- Two expressions with the same export are equal: the export loses nothing. -/
theorem toOpenMath_injective {e f : Expr} (he : e.isV1 = true) (hf : f.isV1 = true)
    (h : e.toOpenMath = f.toOpenMath) : e = f := by
  have := decodeOpenMath_toOpenMath e he
  rw [h, decodeOpenMath_toOpenMath f hf] at this
  exact (Option.some.inj this).symm

/-! ## Registry coverage

`fragmentSymbols` and `registry_covers_fragment` are in `OSR.Semantics`, next to the registry
entries their proof unfolds. -/

theorem symbolsWithArity_toOpenMath_mem :
    ∀ (e : Expr), e.isV1 = true → ∀ p ∈ e.toOpenMath.symbolsWithArity, p ∈ fragmentSymbols
  | .var _, _ => by simp [Expr.toOpenMath, OpenMathObject.symbolsWithArity]
  | .int _, _ => by simp [Expr.toOpenMath, OpenMathObject.symbolsWithArity]
  | .const c, _ => by cases c; simp [Expr.toOpenMath, OpenMathObject.symbolsWithArity, fragmentSymbols]
  | .nil, h | .cons _ _, h | .head _ _, h | .fn _ _, h | .bind _ _ _ _, h => by
    simp [Expr.isV1] at h
  | .app1 o a, h => by
    simp only [Expr.isV1] at h
    intro p hp
    simp only [Expr.toOpenMath, OpenMathObject.symbolsWithArity, List.mem_cons, List.length_singleton] at hp
    rcases hp with rfl | hp
    · cases o <;> simp [fragmentSymbols]
    · simp only [List.attach_cons, List.attach_nil, List.map_nil, List.flatMap_cons,
        List.flatMap_nil, List.append_nil] at hp
      exact symbolsWithArity_toOpenMath_mem a h p hp
  | .app2 o a b, h => by
    simp only [Expr.isV1, Bool.and_eq_true] at h
    intro p hp
    simp only [Expr.toOpenMath, OpenMathObject.symbolsWithArity, List.mem_cons] at hp
    rcases hp with rfl | hp
    · cases o <;> simp [fragmentSymbols]
    · simp only [List.attach_cons, List.attach_nil, List.map_cons, List.map_nil,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append] at hp
      rcases hp with hp | hp
      · exact symbolsWithArity_toOpenMath_mem a h.1 p hp
      · exact symbolsWithArity_toOpenMath_mem b h.2 p hp
  | .pow a b, h => by
    simp only [Expr.isV1, Bool.and_eq_true] at h
    intro p hp
    simp only [Expr.toOpenMath, OpenMathObject.symbolsWithArity, List.mem_cons] at hp
    rcases hp with rfl | hp
    · simp [fragmentSymbols]
    · simp only [List.attach_cons, List.attach_nil, List.map_cons, List.map_nil,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append] at hp
      rcases hp with hp | hp
      · exact symbolsWithArity_toOpenMath_mem a h.1 p hp
      · exact symbolsWithArity_toOpenMath_mem b h.2 p hp

/-- **Registry coverage.**  Every symbol of an exported v1 object has a
registry entry with the arity it is applied at.  (Head symbols of core v2 are
covered by their head modules instead: `CalculusRule.Supported`.) -/
theorem registry_covers_toOpenMath (e : Expr) (he : e.isV1 = true) :
    ∀ p ∈ e.toOpenMath.symbolsWithArity, (Registry.lookup p.1).map (·.arity) = some p.2 :=
  fun p hp => registry_covers_fragment p (symbolsWithArity_toOpenMath_mem e he p hp)

end OSR
