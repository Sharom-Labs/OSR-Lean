module

public import CoreV2Proto.Core
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section

/-!
# Polynomial heads (core v2 prototype)

The meanings of Rubi's polynomial helpers, in their own module: the core
does not know them.  A polynomial metavariable is a function metavariable
`fn "Px" [x]` with the condition `PolyQ` (`polyQ`): "the function is a
polynomial", so one theorem covers polynomials of every degree.

* `PolyQ[P, x]` (predicate): `P` is defined everywhere and equal to a
  polynomial function.
* `PolynomialQuotient[P, Q, x]` and `PolynomialRemainder[P, Q, x]`
  (binders): the quotient and remainder of the polynomials of `P` and `Q`,
  evaluated at the point; defined when both are polynomials and `Q ≠ 0`.
* `identity` (predicate): the two functions are defined everywhere and
  equal (Rubi's `EqQ` between terms in `x`).
-/

namespace OSR.CoreV2.Heads

open Polynomial

variable {α : Type} [Field α]

/-- `f` is a polynomial function: defined everywhere, equal to `p.eval`. -/
def IsPolynomialFunction (f : PartialFunction α) : Prop := ∃ p : α[X], ∀ v, f.dom v ∧ f.val v = p.eval v

/-- The polynomial of a polynomial function (`0` for any other function). -/
noncomputable def polynomialOfFunction (f : PartialFunction α) : α[X] :=
  open Classical in if h : IsPolynomialFunction f then h.choose else 0

/-- Over an infinite field the polynomial of a polynomial function is unique. -/
theorem polynomialOfFunction_eq [Infinite α] {f : PartialFunction α} {p : α[X]}
    (h : ∀ v, f.dom v ∧ f.val v = p.eval v) : polynomialOfFunction f = p := by
  have hp : IsPolynomialFunction f := ⟨p, h⟩
  unfold polynomialOfFunction
  rw [dite_eq_left_of_eq_true (eq_true hp)]
  apply Polynomial.funext
  intro r
  rw [← (hp.choose_spec r).2, (h r).2]

/-- `PolyQ[P, x]`. -/
def polyQMeaning : HeadMeaning α :=
  .predicate fun fs _ => match fs with
    | [f] => IsPolynomialFunction f
    | _ => False

/-- `EqQ[u, v]` between terms in `x`: equal as functions, both defined everywhere. -/
def identityMeaning : HeadMeaning α :=
  .predicate fun fs _ => match fs with
    | [f, g] => ∀ v, f.dom v ∧ g.dom v ∧ f.val v = g.val v
    | _ => False

/-- Where a quotient or remainder is defined. -/
def PolynomialDivisionIsDefined (fs : List (PartialFunction α)) (xs : List α) : Prop :=
  match fs, xs with
  | [f, g], [_] => IsPolynomialFunction f ∧ IsPolynomialFunction g ∧ polynomialOfFunction g ≠ 0
  | _, _ => False

/-- `PolynomialQuotient[P, Q, x]` at a point. -/
noncomputable def quotientMeaning : HeadMeaning α :=
  .binder (fun fs xs => match fs, xs with
      | [f, g], [t] => (polynomialOfFunction f / polynomialOfFunction g).eval t
      | _, _ => 0)
    PolynomialDivisionIsDefined

/-- `PolynomialRemainder[P, Q, x]` at a point. -/
noncomputable def remainderMeaning : HeadMeaning α :=
  .binder (fun fs xs => match fs, xs with
      | [f, g], [t] => (polynomialOfFunction f % polynomialOfFunction g).eval t
      | _, _ => 0)
    PolynomialDivisionIsDefined

/-- Symbols (names to be approved; docs/core-v2.md, "New names"). -/
def polyQSymbol : OpenMathSymbol := ⟨"rubi1", "PolyQ"⟩
def identitySymbol : OpenMathSymbol := ⟨"osr1", "identity"⟩
def quotientSymbol : OpenMathSymbol := ⟨"rubi1", "PolynomialQuotient"⟩
def remainderSymbol : OpenMathSymbol := ⟨"rubi1", "PolynomialRemainder"⟩

noncomputable def polyQ : HeadSemantics :=
  { sym := polyQSymbol, real := some polyQMeaning, complex := some polyQMeaning }
noncomputable def identity : HeadSemantics :=
  { sym := identitySymbol, real := some identityMeaning, complex := some identityMeaning }
noncomputable def quotient : HeadSemantics :=
  { sym := quotientSymbol, real := some quotientMeaning, complex := some quotientMeaning }
noncomputable def remainder : HeadSemantics :=
  { sym := remainderSymbol, real := some remainderMeaning, complex := some remainderMeaning }

end OSR.CoreV2.Heads
