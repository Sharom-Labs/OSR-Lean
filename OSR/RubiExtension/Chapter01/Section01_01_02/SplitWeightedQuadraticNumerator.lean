module

public import OSR.FractionalPower.PrincipalValues.Statement
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

/-! # Extract an affine numerator in the one-pole weighted residual -/
namespace OSR.RubiExtension.SplitWeightedQuadraticNumerator

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

abbrev v := Expr.var
abbrev i := Expr.int
abbrev x := v "x"
abbrev add := Expr.app2 .add
abbrev sub := Expr.app2 .sub
abbrev mul := Expr.app2 .mul
abbrev pwr := Expr.pow
abbrev quad (a b : Expr) := add a (mul b (pwr x (i 2)))
abbrev U := quad (v "a") (v "b")
abbrev weight := pwr (mul (v "g") x) (v "m")
abbrev numerator := quad (v "A") (v "B")
abbrev p := v "p"
abbrev product (s : Expr) := mul weight (pwr U s)
abbrev body := mul (product p) numerator
abbrev leftResidual := product p
abbrev rightResidual := product (add p (i 1))
abbrev coeff := sub (mul (v "A") (v "b")) (mul (v "B") (v "a"))
abbrev result := mul (pwr (v "b") (i (-1))) (add (mul coeff (v "I1")) (mul (v "B") (v "I2")))
abbrev conditions : List Condition := [.ne (v "b") (i 0), .ne (v "B") (i 0)]

def rubiExtension01_01_02SplitWeightedQuadraticNumerator : CalculusRule where
  id := "integration.rubiExtension01_01_02SplitWeightedQuadraticNumerator"
  shape := .antiderivRec
  x := "x"
  body := body
  result := result
  integrals := [("I1", leftResidual), ("I2", rightResidual)]
  conditions := conditions
  independent := ["a", "b", "A", "B", "g", "m", "p"]
  priority := 900033
  description := "Remove the affine numerator over a weighted quadratic pole"
  provenance := ⟨.derived, []⟩

private theorem extension_holds {K : Type} [RCLike K] {I : FieldInterpretation K} {P : PowerExtension I}
    (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" conditions body result
      [("I1", leftResidual), ("I2", rightResidual)] := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc t hF => ?_
  let a := env "a"; let b := env "b"; let A := env "A"; let B := env "B"
  let u := a+b*t^2
  let pp := env "p"
  let Y := P.pow (env "g"*t) (env "m")
  have hb : b ≠ 0 := by simpa [exprValue,b] using hc.1.2.2
  have hU : P.powDefined u pp := by
    simpa [exprValue,Expr.closed,Function.update,L.pow.pow_two,u,a,b,pp] using hF.1.2.2.2
  have hY : P.powDefined (env "g"*t) (env "m") := by
    simpa [exprValue,Function.update] using hF.1.1.2.2
  refine ⟨?_, ?_, ?_⟩
  · simp [AllIntegrandsDefined,TermIsDefined,exprValue,Expr.closed,Function.update,L.pow.pow_two,
      hY,show P.powDefined (env "a"+env "b"*t^2) (env "p") from hU,
      show P.powDefined (env "a"+env "b"*t^2) (env "p"+1) from L.pow.defined_add_one hU]
  · simp [TermIsDefined,exprValue,assignmentWithIntegrals,Expr.closed,b,hb]
  · suffices b⁻¹*((A*b-B*a)*(Y*P.pow u pp)+B*(Y*P.pow u (pp+1))) =
        Y*P.pow u pp*(A+B*t^2) by
      simpa [exprValue,assignmentWithIntegrals,Function.update,L.pow.pow_two,L.pow.pow_neg_one,
        u,a,b,A,B,Y,pp] using this
    rw [L.pow.pow_add_one pp (L.pow.ne_zero _ _ hU)]
    field_simp [hb]
    dsimp [u]
    ring

theorem rubiExtension01_01_02SplitWeightedQuadraticNumerator_holds_real :
    rubiExtension01_01_02SplitWeightedQuadraticNumerator.HoldsForAllExponents .real := by
  exact extension_holds InterpretationLaws.real

theorem rubiExtension01_01_02SplitWeightedQuadraticNumerator_holds_complex :
    rubiExtension01_01_02SplitWeightedQuadraticNumerator.HoldsForAllExponents .complex := by
  exact .of_off_all_cuts (by decide) (extension_holds InterpretationLaws.complex)

end OSR.RubiExtension.SplitWeightedQuadraticNumerator
