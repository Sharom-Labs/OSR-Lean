module

public import OSR.FractionalPower.PrincipalValues.Statement
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

/-! # Pairwise partial fractions beneath an intact symbolic power -/
namespace OSR.RubiExtension.SplitWeightedQuadraticPoles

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
abbrev V := quad (v "c") (v "d")
abbrev W := quad (v "e") (v "f")
abbrev weight := mul (pwr (mul (v "g") x) (v "m")) (pwr W (v "r"))
abbrev p := v "p"
abbrev q := v "q"
abbrev product (s t : Expr) := mul (mul weight (pwr U s)) (pwr V t)
abbrev body := product p q
abbrev leftResidual := product (add p (i 1)) q
abbrev rightResidual := product p (add q (i 1))
abbrev det := sub (mul (v "a") (v "d")) (mul (v "b") (v "c"))
abbrev result := mul (pwr det (i (-1))) (sub (mul (v "d") (v "I1")) (mul (v "b") (v "I2")))
abbrev conditions : List Condition := [.int p, .gt (i 0) p, .int q, .gt (i 0) q, .ne det (i 0)]

def rubiExtension01_01_02SplitWeightedQuadraticPoles : CalculusRule where
  id := "integration.rubiExtension01_01_02SplitWeightedQuadraticPoles"
  shape := .antiderivRec
  x := "x"
  body := body
  result := result
  integrals := [("I1", leftResidual), ("I2", rightResidual)]
  conditions := conditions
  independent := ["a", "b", "c", "d", "e", "f", "g", "m", "p", "q", "r"]
  priority := 900032
  description := "Separate distinct weighted quadratic poles without distributing the symbolic power or changing the third order"
  provenance := ⟨.derived, []⟩

private theorem extension_holds {K : Type} [RCLike K] {I : FieldInterpretation K} {P : PowerExtension I}
    (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" conditions body result
      [("I1", leftResidual), ("I2", rightResidual)] := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc t hF => ?_
  let a := env "a"; let b := env "b"; let c := env "c"; let d := env "d"
  let delta := a*d-b*c
  let u := a+b*t^2; let w := c+d*t^2
  let pp := env "p"; let qq := env "q"
  let Y := P.pow (env "g"*t) (env "m") * P.pow (env "e" + env "f"*t^2) (env "r")
  have hdelta : delta ≠ 0 := by simpa [exprValue,delta,a,b,c,d] using hc.2.2.2.2.1.2.2
  have hU : P.powDefined u pp := by
    simpa [exprValue,Expr.closed,Function.update,L.pow.pow_two,u,a,b,pp] using hF.1.2.2.2
  have hV : P.powDefined w qq := by
    simpa [exprValue,Expr.closed,Function.update,L.pow.pow_two,w,c,d,qq] using hF.2.2.2
  have hY : P.powDefined (env "g"*t) (env "m") := by
    simpa [exprValue,Function.update] using hF.1.1.1.2.2
  have hW : P.powDefined (env "e"+env "f"*t^2) (env "r") := by
    simpa [exprValue,Expr.closed,Function.update,L.pow.pow_two] using hF.1.1.2.2.2
  refine ⟨?_, ?_, ?_⟩
  · simp [AllIntegrandsDefined,TermIsDefined,exprValue,Expr.closed,Function.update,L.pow.pow_two,
      hY,hW,show P.powDefined (env "a"+env "b"*t^2) (env "p") from hU,
      show P.powDefined (env "c"+env "d"*t^2) (env "q") from hV,
      show P.powDefined (env "a"+env "b"*t^2) (env "p"+1) from L.pow.defined_add_one hU,
      show P.powDefined (env "c"+env "d"*t^2) (env "q"+1) from L.pow.defined_add_one hV]
  · simp [TermIsDefined,exprValue,assignmentWithIntegrals,Expr.closed,delta,a,b,c,d,hdelta]
  · suffices delta⁻¹*(d*(Y*P.pow u (pp+1)*P.pow w qq)-b*(Y*P.pow u pp*P.pow w (qq+1))) =
        Y*P.pow u pp*P.pow w qq by
      simpa [exprValue,assignmentWithIntegrals,Function.update,L.pow.pow_two,L.pow.pow_neg_one,
        delta,u,w,a,b,c,d,Y,pp,qq] using this
    rw [L.pow.pow_add_one pp (L.pow.ne_zero _ _ hU), L.pow.pow_add_one qq (L.pow.ne_zero _ _ hV)]
    field_simp [hdelta]
    dsimp [delta,u,w]
    ring

theorem rubiExtension01_01_02SplitWeightedQuadraticPoles_holds_real :
    rubiExtension01_01_02SplitWeightedQuadraticPoles.HoldsForAllExponents .real := by
  exact extension_holds InterpretationLaws.real

theorem rubiExtension01_01_02SplitWeightedQuadraticPoles_holds_complex :
    rubiExtension01_01_02SplitWeightedQuadraticPoles.HoldsForAllExponents .complex := by
  exact .of_off_all_cuts (by decide) (extension_holds InterpretationLaws.complex)

end OSR.RubiExtension.SplitWeightedQuadraticPoles
