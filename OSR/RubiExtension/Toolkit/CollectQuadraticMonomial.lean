module

public import OSR.Toolkit.LinearCombination
public import OSR.FractionalPower.PrincipalValues.Statement
import OSR.FractionalPower.PrincipalValues.Transfer
import Mathlib.Tactic.Ring

@[expose] public section

/-! # Collect an integral quadratic monomial factor

The identity verifies a normalization already performed by the evaluator on
literal integer powers. It is not a new release-dispatch rule.
-/
namespace OSR.RubiExtension.CollectQuadraticMonomial

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

abbrev v := Expr.var
abbrev x := v "x"
abbrev add := Expr.app2 .add
abbrev mul := Expr.app2 .mul
abbrev pwr := Expr.pow
abbrev i := Expr.int
abbrev two := i 2
abbrev xx := pwr x two
abbrev V := add (v "c") (mul (v "d") xx)
abbrev W := add (v "e") (mul (v "f") xx)
abbrev body := mul (mul (mul (pwr x (v "m")) (pwr (mul (v "b") xx) (v "p")))
  (pwr V (v "q"))) (pwr W (v "r"))
abbrev residual := mul (mul (pwr x (add (v "m") (mul two (v "p")))) (pwr V (v "q"))) (pwr W (v "r"))
abbrev result := mul (pwr (v "b") (v "p")) (v "I1")
abbrev conditions : List Condition := [.int (v "p")]

private theorem extension_holds {K : Type} [RCLike K] {I : FieldInterpretation K} {P : PowerExtension I}
    (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" conditions body result [("I1", residual)] := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc t hF => ?_
  let b := env "b"; let m := env "m"; let p := env "p"
  obtain ⟨j, hj⟩ : ∃ j : ℤ, p = j := hc.1.2
  have hm : P.powDefined t m := by
    simpa [exprValue, Expr.closed, Function.update, m] using hF.1.1.1.2.2
  have hb : P.powDefined (b*t^2) p := by
    simpa [exprValue, Expr.closed, Function.update, L.pow.pow_two, b,p] using hF.1.1.2.2.2
  have hb₀ := left_ne_zero_of_mul (L.pow.ne_zero _ _ hb)
  have ht₀ := L.pow.ne_zero _ _ hm
  have hh : P.powDefined t (m+2*p) :=
    L.pow.defined_of_eq_add_int (2*j) hm (by rw [hj]; push_cast; ring)
  have hc₀ : P.powDefined b p := hj ▸ L.pow.int_defined b j hb₀
  refine ⟨⟨?_, trivial⟩, ?_, ?_⟩
  · exact ⟨⟨⟨trivial, ⟨trivial, ⟨trivial, trivial⟩⟩, Or.inr (by simpa [exprValue, Function.update, m,p] using hh)⟩, hF.1.2⟩, hF.2⟩
  · exact ⟨⟨trivial, trivial, Or.inr hc₀⟩, trivial⟩
  · simp [assignmentWithIntegrals, exprValue, Function.update, L.pow.pow_two]
    have eq₁ : P.pow (b*t^2) p = P.pow b p * t^(2*j) := by
      rw [hj, L.pow.pow_int, L.pow.pow_int, mul_zpow, zpow_mul, zpow_ofNat]
    have eq₂ : P.pow t (m+2*p) = P.pow t m * t^(2*j) :=
      L.pow.pow_eq_pow_mul_zpow (2*j) ht₀ (by rw [hj]; push_cast; ring)
    change _ * (P.pow t (m+2*p) * _ * _) = P.pow t m * P.pow (b*t^2) p * _ * _
    rw [eq₁,eq₂]
    ac_rfl

theorem collect_quadratic_monomial_real :
    ReductionHoldsForAllExponents .real .real "x" conditions body result [("I1", residual)] :=
  extension_holds InterpretationLaws.real

theorem collect_quadratic_monomial_complex :
    ReductionHoldsForAllExponents .complex .complex "x" conditions body result [("I1", residual)] :=
  extension_holds InterpretationLaws.complex

end OSR.RubiExtension.CollectQuadraticMonomial
