module

public import OSR.HeadSemantics
import OSR.FractionalPower.WithExt
import OSR.Toolkit.AssumedExpansions

@[expose] public section

/-!
Factor a quadratic in a coordinate without distributing a principal power across its factors.

Dividing by `d + e*y` at nonzero slope gives the quotient
`(b*e - c*d + c*e*y)/e²`. Unlike the expression with intercept `a/d`,
it works at `d = 0`. The powered base is unchanged pointwise, so the
factorization requires neither a logarithm phase guard nor extra cuts.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

local notation "v" => Expr.var
local notation "mul" => Expr.app2 BinaryOperation.mul
local notation "add" => Expr.app2 BinaryOperation.add

/-- The coefficient equation says that the quadratic vanishes at the first factor's root. -/
def affineRootConditions : List Condition :=
  [.eq (add (add (mul (v "c") (.pow (v "d") (.int 2))) (mul (mul (mul (.int (-1)) (v "b")) (v "d")) (v "e")))
    (mul (v "a") (.pow (v "e") (.int 2)))) (.int 0), .ne (v "e") (.int 0)]

/-- The first factor times the quotient obtained by division at a nonzero slope. -/
def affineRootFactorization (Y : Expr) : Expr :=
  mul (add (v "d") (mul (v "e") Y))
    (mul (add (add (mul (v "b") (v "e")) (mul (mul (.int (-1)) (v "c")) (v "d")))
      (mul (mul (v "c") (v "e")) Y)) (.pow (.pow (v "e") (.int 2)) (.int (-1))))

/-- Keep the original weight and apply the original power to the *whole* factored base. -/
def groupedTrinomialResidual (W Y : Expr) : Expr :=
  mul W (.pow (affineRootFactorization Y) (v "p"))

/-- The source quadratic uses a potentially separately written square of the coordinate. -/
def groupedTrinomialSource (W Y Z : Expr) : Expr :=
  mul W (.pow (add (add (v "a") (mul (v "b") Y)) (mul (v "c") Z)) (v "p"))

private theorem affine_root_factorization {a b c d e y : ℂ} (he : e ≠ 0)
    (h : c * d ^ 2 + -1 * b * d * e + a * e ^ 2 = 0) :
    a + b * y + c * y ^ 2 = (d + e * y) * ((b * e + -1 * c * d + c * e * y) * (e ^ 2)⁻¹) := by
  field_simp
  linear_combination h

/-- A coordinate and its written square give identical power domains before and after factoring. -/
theorem grouped_trinomial_reduction (E : HeadInterpretation ℂ) (cs : List Condition) (W Y Z : Expr)
    (hroot : ∀ c ∈ affineRootConditions, c ∈ cs)
    (hsquare : ∀ (env : String → ℂ),
      (∀ c ∈ cs, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) env c) → ∀ x : ℂ,
      evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
        (Function.update env "x" x) Z =
      (evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
        (Function.update env "x" x) Y) ^ 2) :
    ReductionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) "x" cs (groupedTrinomialSource W Y Z) (.var "I1")
      [("I1", groupedTrinomialResidual W Y)] := by
  refine reductionHoldsForAllExponents_of_eventually_same_value (by decide) fun env hc t hF => ?_
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  have K := PowerDerivativeLaws.complexWithHeads E
  have hc' : env "c" * env "d" ^ 2 + -1 * env "b" * env "d" * env "e" + env "a" * env "e" ^ 2 = 0 ∧ env "e" ≠ 0 := by
    have h : ∀ c ∈ affineRootConditions, ConditionHoldsWithPowers I P env c := fun c hm => hc c (hroot c hm)
    simpa [affineRootConditions, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_two, I, P] using h
  filter_upwards [hF] with x hF
  let ρ := Function.update env "x" x
  let y := evalWithPowers I P ρ Y
  have hy : DefinedWithPowers I P ρ Y := hF.2.1.1.2.2
  have hv : DefinedWithPowers I P ρ (affineRootFactorization Y) := by
    simp [affineRootFactorization, DefinedWithPowers, evalWithPowers, ρ, K.pow_two, hy, I, P, hc'.2]
  have hbase : evalWithPowers I P ρ (affineRootFactorization Y) =
      env "a" + env "b" * y + env "c" * evalWithPowers I P ρ Z := by
    rw [hsquare env hc x]
    simpa [affineRootFactorization, evalWithPowers, K.pow_two, K.pow_neg_one, ρ, y, I, P] using
      (affine_root_factorization (y := y) hc'.2 hc'.1).symm
  have hp := hF.2.2.2.resolve_left (by simp [Expr.closed])
  change P.powDefined (env "a" + env "b" * y + env "c" * evalWithPowers I P ρ Z) (env "p") at hp
  refine ⟨⟨hF.1, ⟨hv, trivial, Or.inr (hbase.symm ▸ hp)⟩⟩, ?_⟩
  change evalWithPowers I P ρ W * P.pow (evalWithPowers I P ρ (affineRootFactorization Y)) (env "p") = _
  rw [hbase]
  rfl

/-- Read the equation relating the separately written exponents of a monomial coordinate. -/
theorem grouped_monomial_square (E : HeadInterpretation ℂ) (env : String → ℂ) (x : ℂ)
    (h : ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) env (.eq (v "n2") (mul (.int 2) (v "n")))) :
    evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      (Function.update env "x" x) (.pow (v "x") (v "n2")) =
    (evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      (Function.update env "x" x) (.pow (v "x") (v "n"))) ^ 2 := by
  have H : env "n2" = 2 * env "n" := by simpa [ConditionHoldsWithPowers, evalWithPowers, DefinedWithPowers] using h
  change x ^ env "n2" = (x ^ env "n") ^ (2 : ℕ)
  rw [H]
  exact Complex.cpow_nat_mul x 2 (env "n")

end OSR.Toolkit
