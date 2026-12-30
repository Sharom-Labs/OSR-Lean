module

public import OSR.Toolkit.LinearCombination
import OSR.Toolkit.ExpandedFactors
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.PolynomialReduction
import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.SubstitutionPowers

@[expose] public section

/-! # Partial fractions with a coprime affine and quadratic denominator

At order minus one on both factors, Bezout's identity separates the affine
pole from the quadratic without choosing any roots. The resultant is the
only new divisor. The numerator may be affine or the constant one.
-/

namespace OSR.Toolkit.AffineQuadraticReciprocals

open OSR.Calculus OSR.FractionalPower

abbrev v := Expr.var
abbrev i := Expr.int
abbrev add := Expr.app2 .add
abbrev mul := Expr.app2 .mul
def sub (s t : Expr) := add s (mul (i (-1)) t)
def sq (s : Expr) := Expr.pow s (i 2)
def inv (s : Expr) := Expr.pow s (i (-1))
def line (d e : Expr) := add d (mul e (v "x"))
def quad (b : Expr) := add (add (v "a") (mul b (v "x"))) (mul (v "c") (sq (v "x")))
def resultant (b : Expr) := add (mul (sub (mul (v "c") (v "d")) (mul b (v "e"))) (v "d"))
  (mul (v "a") (sq (v "e")))
def determinant (f g : Expr) := sub (mul (v "e") f) (mul (v "d") g)
def remainder (b f g : Expr) := sub
  (add (mul (sub (mul (v "c") (v "d")) (mul b (v "e"))) f)
    (mul (mul (v "a") (v "e")) g))
  (mul (mul (v "c") (determinant f g)) (v "x"))
def tests (b : Expr) : List Condition :=
  [.eq (v "p") (i (-1)), .eq (v "m") (i (-1)), .ne (resultant b) (i 0)]
def split (b Q f g : Expr) := mul (inv (resultant b))
  (add (mul (mul (v "e") (determinant f g)) (inv (line (v "d") (v "e"))))
       (mul (remainder b f g) (inv Q)))

private theorem split_value {𝕜 : Type} [Field 𝕜] (a b c d e f g t : 𝕜)
    (hK : (c * d - b * e) * d + a * e ^ 2 ≠ 0)
    (hD : d + e * t ≠ 0) (hQ : a + b * t + c * t ^ 2 ≠ 0) :
    ((c * d - b * e) * d + a * e ^ 2)⁻¹ *
      (e * (e * f - d * g) * (d + e * t)⁻¹ +
       ((c * d - b * e) * f + a * e * g - c * (e * f - d * g) * t) *
         (a + b * t + c * t ^ 2)⁻¹) =
      (d + e * t)⁻¹ * (f + g * t) * (a + b * t + c * t ^ 2)⁻¹ := by
  apply (inv_mul_eq_iff_eq_mul₀ hK).2
  generalize hDL : d + e * t = D at *
  generalize hQL : a + b * t + c * t ^ 2 = Q at *
  field_simp
  rw [← hDL, ← hQL]
  ring

def reciprocalSplit (r : CalculusRule) (b Q f g : Expr) : CalculusRule :=
  { r with
    id := r.id ++ "AtReciprocalOrders"
    shape := .antiderivRec
    result := v "I1"
    integrals := [("I1", split b Q f g)]
    conditions := tests b
    offCutComplex := []
    description := "Separate the affine and quadratic denominators at orders minus one" }

/-- The exact source shape, with `none` for an unweighted reciprocal product. -/
def sourceBody (Q : Expr) : Option (Expr × Expr) → Expr
  | none => mul (.pow (line (v "d") (v "e")) (v "m")) (.pow Q (v "p"))
  | some (f, g) => mul (mul (.pow (line (v "d") (v "e")) (v "m")) (line f g)) (.pow Q (v "p"))

/-- The coprime split holds on every neighborhood where the written integrand has a value. -/
theorem split_sound {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (b Q : Expr) (weighted : Bool)
    (hb : (b = v "b" ∧ Q = quad b) ∨ (b = i 0 ∧ Q = add (v "a") (mul (v "c") (sq (v "x"))))) :
    ReductionHoldsForAllExponents I P "x" (tests b)
      (sourceBody Q (if weighted then some (v "f", v "g") else none))
      (v "I1") [("I1", split b Q (if weighted then v "f" else i 1) (if weighted then v "g" else i 0))] := by
  refine reductionHoldsForAllExponents_of_same_value (by decide) (fun env hc t hd => ?_)
  have hp := hc _ List.mem_cons_self
  have hm := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hK := hc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases weighted <;>
    simp only [v, i, add, mul, sq, inv, line, quad, determinant, resultant, remainder, sub, split,
      Bool.false_eq_true, if_false, if_true, sourceBody] at hp hm hK hd ⊢ <;>
    read_powers at hp hm hK hd ⊢ <;>
    simp only [L.pow.pow_two, L.pow.pow_neg_one, hp, hm, neg_one_mul, ← sub_eq_add_neg,
      zero_mul, toInt_neg_one, toInt_ofNat, Option.some.injEq, exists_eq_left',
      Int.reduceLT, false_imp_iff, true_or, true_and] at hK hd ⊢ <;>
    obtain ⟨hD, hQ⟩ := hd <;>
    have hD := L.pow.ne_zero _ _ hD <;> have hQ := L.pow.ne_zero _ _ hQ <;>
    refine ⟨⟨Or.inl (fun _ => hK), Or.inl (fun _ => hD), Or.inl (fun _ => hQ)⟩, ?_⟩
  · simpa using split_value (env "a") (env "b") (env "c") (env "d") (env "e") 1 0 t hK hD hQ
  · exact split_value _ _ _ _ _ _ _ _ hK hD hQ
  · simpa using split_value (env "a") 0 (env "c") (env "d") (env "e") 1 0 t
      (by simpa using hK) hD (by simpa using hQ)
  · simpa using split_value (env "a") 0 (env "c") (env "d") (env "e") (env "f") (env "g") t
      (by simpa using hK) hD (by simpa using hQ)

end OSR.Toolkit.AffineQuadraticReciprocals
