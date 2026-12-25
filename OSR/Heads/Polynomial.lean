module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import OSR.HeadSemantics

@[expose] public section

/-!
# Polynomial heads

The meanings of RUBI's polynomial helpers.  A polynomial metavariable is a
function metavariable `fn "Px" [x]` with the condition `PolyQ`: "the function
is a polynomial", so one theorem covers polynomials of every degree.

* `rubi1#PolyQ[P, x]` (predicate): `P` is defined everywhere and equal to a
  polynomial function.
* `rubi1#PolynomialQuotient[P, Q, x]`, `rubi1#PolynomialRemainder[P, Q, x]`
  (binders, applied at the point): quotient and remainder of the polynomials
  of `P` and `Q`; defined when both are polynomials and `Q ≠ 0`.
* `rubi1#Coeff[P, x, k]` (binder): the coefficient of `x^k`; defined when `P`
  is a polynomial and `k` a natural number.
* `rubi1#Expon[P, x]` (binder): the degree; defined when `P` is a nonzero
  polynomial.
-/

namespace OSR.Heads

open Polynomial

variable {α : Type} [Field α]

/-- `f` is a polynomial function: defined everywhere, equal to `p.eval`. -/
def IsPolynomialFunction (f : PartialFunction α) : Prop := ∃ p : α[X], ∀ v, f.dom v ∧ f.val v = p.eval v

/-- The values of `f` are those of a polynomial. -/
def HasPolynomialValues (f : α → α) : Prop := ∃ p : α[X], ∀ v, f v = p.eval v

/-- The polynomial of a polynomial function (`0` for any other function). -/
noncomputable def polynomialOfFunction (f : α → α) : α[X] :=
  open Classical in if h : HasPolynomialValues f then h.choose else 0

/-- Over an infinite field the polynomial of a polynomial function is unique. -/
theorem polynomialOfFunction_eq [Infinite α] {f : α → α} {p : α[X]} (h : ∀ v, f v = p.eval v) :
    polynomialOfFunction f = p := by
  have hp : HasPolynomialValues f := ⟨p, h⟩
  unfold polynomialOfFunction
  rw [dite_eq_left_of_eq_true (eq_true hp)]
  apply Polynomial.funext
  intro r
  rw [← hp.choose_spec r, h r]

/-- `PolyQ[P, x]`. -/
def isPolynomialMeaning : HeadMeaning α :=
  .predicate fun fs _ => match fs with
    | [f] => IsPolynomialFunction f
    | _ => False

/-- Where a quotient or remainder is defined. -/
def PolynomialDivisionDomain (fs : List (PartialFunction α)) (xs : List α) : Prop :=
  match fs, xs with
  | [f, g], [_] => IsPolynomialFunction f ∧ IsPolynomialFunction g ∧ polynomialOfFunction g.val ≠ 0
  | _, _ => False

/-- `PolynomialQuotient[P, Q, x]` at a point. -/
noncomputable def polynomialQuotientMeaning : HeadMeaning α :=
  .binder (fun fs xs => match fs, xs with
      | [f, g], [t] => (polynomialOfFunction f / polynomialOfFunction g).eval t
      | _, _ => 0)
    PolynomialDivisionDomain

/-- `PolynomialRemainder[P, Q, x]` at a point. -/
noncomputable def polynomialRemainderMeaning : HeadMeaning α :=
  .binder (fun fs xs => match fs, xs with
      | [f, g], [t] => (polynomialOfFunction f % polynomialOfFunction g).eval t
      | _, _ => 0)
    PolynomialDivisionDomain

/-- The natural number a value equals, if any. -/
noncomputable def natValue? [CharZero α] (v : α) : Option ℕ :=
  open Classical in if h : ∃ n : ℕ, (n : α) = v then some h.choose else none

/-- `Coeff[P, x, k]`. -/
noncomputable def polynomialCoefficientMeaning [CharZero α] : HeadMeaning α :=
  .binder (fun fs xs => match fs, xs with
      | [f], [k] => match natValue? k with
        | some n => (polynomialOfFunction f).coeff n
        | none => 0
      | _, _ => 0)
    (fun fs xs => match fs, xs with
      | [f], [k] => IsPolynomialFunction f ∧ ∃ n : ℕ, (n : α) = k
      | _, _ => False)

/-- `Expon[P, x]`. -/
noncomputable def polynomialDegreeMeaning : HeadMeaning α :=
  .binder (fun fs xs => match fs, xs with
      | [f], [] => ((polynomialOfFunction f).natDegree : α)
      | _, _ => 0)
    (fun fs xs => match fs, xs with
      | [f], [] => IsPolynomialFunction f ∧ polynomialOfFunction f.val ≠ 0
      | _, _ => False)

noncomputable def isPolynomial : HeadSemantics :=
  { sym := ⟨"rubi1", "PolyQ"⟩, real := some isPolynomialMeaning, complex := some isPolynomialMeaning }
noncomputable def polynomialQuotient : HeadSemantics :=
  { sym := ⟨"rubi1", "PolynomialQuotient"⟩, real := some polynomialQuotientMeaning,
    complex := some polynomialQuotientMeaning }
noncomputable def polynomialRemainder : HeadSemantics :=
  { sym := ⟨"rubi1", "PolynomialRemainder"⟩, real := some polynomialRemainderMeaning,
    complex := some polynomialRemainderMeaning }
noncomputable def polynomialCoefficient : HeadSemantics :=
  { sym := ⟨"rubi1", "Coeff"⟩, real := some polynomialCoefficientMeaning, complex := some polynomialCoefficientMeaning }
noncomputable def polynomialDegree : HeadSemantics :=
  { sym := ⟨"rubi1", "Expon"⟩, real := some polynomialDegreeMeaning, complex := some polynomialDegreeMeaning }

end OSR.Heads
