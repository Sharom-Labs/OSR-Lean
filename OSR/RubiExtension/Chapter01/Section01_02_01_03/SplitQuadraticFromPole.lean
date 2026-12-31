module

public import OSR.FractionalPower.PrincipalValues.Statement
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LinearCombination

@[expose] public section

/-! # Partial fractions of a linear pole and a quadratic beside another linear factor -/
namespace OSR.RubiExtension.SplitQuadraticFromPole

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

abbrev v := Expr.var
abbrev i := Expr.int
abbrev x := v "x"
abbrev add := Expr.app2 .add
abbrev sub := Expr.app2 .sub
abbrev mul := Expr.app2 .mul
abbrev pwr := Expr.pow
abbrev half := pwr (i 2) (i (-1))
abbrev linearU := add (v "d") (mul (v "e") x)
abbrev linearV := add (v "f") (mul (v "g") x)
abbrev general := add (add (v "a") (mul (v "b") x)) (mul (v "c") (pwr x (i 2)))
abbrev pure := add (v "a") (mul (v "c") (pwr x (i 2)))
abbrev m := v "m"
abbrev n := v "n"
abbrev p := v "p"
abbrev product (quad s t w : Expr) := mul (mul (pwr linearU s) (pwr linearV t)) (pwr quad w)
abbrev resultant := add (sub (mul (v "c") (pwr (v "d") (i 2))) (mul (mul (v "b") (v "d")) (v "e")))
  (mul (v "a") (pwr (v "e") (i 2)))
abbrev resultantPure := add (mul (v "c") (pwr (v "d") (i 2))) (mul (v "a") (pwr (v "e") (i 2)))
abbrev slope := sub (mul (v "b") (v "e")) (mul (mul (i 2) (v "c")) (v "d"))
abbrev result := mul (pwr resultant (i (-1))) (sub (sub (mul (pwr (v "e") (i 2)) (v "I1"))
  (mul slope (v "I2"))) (mul (v "c") (v "I3")))
abbrev resultPure := mul (pwr resultantPure (i (-1))) (sub (add (mul (pwr (v "e") (i 2)) (v "I1"))
  (mul (mul (mul (i 2) (v "c")) (v "d")) (v "I2"))) (mul (v "c") (v "I3")))
abbrev integralsOf (quad : Expr) : List (String × Expr) :=
  [("I1", product quad m n (add p (i 1))), ("I2", product quad (add m (i 1)) n p),
    ("I3", product quad (add m (i 2)) n p)]
abbrev conditionsOf (det : Expr) : List Condition :=
  [.ne det (i 0), .int m, .gt (i 0) m, .int (add n half), .int (add p half), .gt (i (-1)) p]

def rubiExtension01_02_01_03SplitQuadraticFromPole : CalculusRule where
  id := "integration.rubiExtension01_02_01_03SplitQuadraticFromPole"
  shape := .antiderivRec
  x := "x"
  body := product general m n p
  result := result
  integrals := [("I1", product general m n (add p (i 1))), ("I2", product general (add m (i 1)) n p),
    ("I3", product general (add m (i 2)) n p)]
  conditions := conditionsOf resultant
  independent := ["a", "b", "c", "d", "e", "f", "g", "m", "n", "p"]
  priority := 900332
  description := "Separate an integer pole from a half-integer order of a trinomial beside another linear factor"
  provenance := ⟨.derived, []⟩

def rubiExtension01_02_01_03SplitQuadraticFromPolePure : CalculusRule where
  id := "integration.rubiExtension01_02_01_03SplitQuadraticFromPolePure"
  shape := .antiderivRec
  x := "x"
  body := product pure m n p
  result := resultPure
  integrals := [("I1", product pure m n (add p (i 1))), ("I2", product pure (add m (i 1)) n p),
    ("I3", product pure (add m (i 2)) n p)]
  conditions := conditionsOf resultantPure
  independent := ["a", "c", "d", "e", "f", "g", "m", "n", "p"]
  priority := 900333
  description := "Separate an integer pole from a half-integer order of a binomial beside another linear factor"
  provenance := ⟨.derived, []⟩

private theorem general_holds {K : Type} [RCLike K] {I : FieldInterpretation K} {P : PowerExtension I}
    (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" (conditionsOf resultant) (product general m n p) result (integralsOf general) := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc t hF => ?_
  let a := env "a"; let b := env "b"; let c := env "c"; let d := env "d"; let e := env "e"
  let u := d+e*t; let w := env "f"+env "g"*t; let q := a+b*t+c*t^2
  let mm := env "m"; let nn := env "n"; let pp := env "p"
  let delta := c*d^2-b*d*e+a*e^2
  have hdelta : delta ≠ 0 := by simpa [exprValue,delta,a,b,c,d,e,L.pow.pow_two] using hc.1.2.2
  have hU : P.powDefined u mm := by
    simpa [exprValue,Expr.closed,Function.update,u,d,e,mm] using hF.1.1.2.2
  have hV : P.powDefined w nn := by
    simpa [exprValue,Expr.closed,Function.update,w,nn] using hF.1.2.2.2
  have hQ : P.powDefined q pp := by
    simpa [exprValue,Expr.closed,Function.update,L.pow.pow_two,q,a,b,c,pp] using hF.2.2.2
  have hU₂ : P.powDefined u (mm+2) := by
    simpa [add_assoc,one_add_one_eq_two] using L.pow.defined_add_one (L.pow.defined_add_one hU)
  refine ⟨?_, ?_, ?_⟩
  · simp [AllIntegrandsDefined,TermIsDefined,exprValue,Expr.closed,Function.update,L.pow.pow_two,
      show P.powDefined (env "d"+env "e"*t) (env "m") from hU,
      show P.powDefined (env "f"+env "g"*t) (env "n") from hV,
      show P.powDefined (env "a"+env "b"*t+env "c"*t^2) (env "p") from hQ,
      show P.powDefined (env "d"+env "e"*t) (env "m"+1) from L.pow.defined_add_one hU,
      show P.powDefined (env "d"+env "e"*t) (env "m"+2) from hU₂,
      show P.powDefined (env "a"+env "b"*t+env "c"*t^2) (env "p"+1) from L.pow.defined_add_one hQ]
  · simpa [TermIsDefined,exprValue,assignmentWithIntegrals,Expr.closed,L.pow.pow_two,delta,a,b,c,d,e] using hdelta
  · suffices delta⁻¹*(e^2*(P.pow u mm*P.pow w nn*P.pow q (pp+1))-(b*e-2*c*d)*(P.pow u (mm+1)*P.pow w nn*P.pow q pp)
        -c*(P.pow u (mm+2)*P.pow w nn*P.pow q pp)) = P.pow u mm*P.pow w nn*P.pow q pp by
      simpa [exprValue,assignmentWithIntegrals,Function.update,L.pow.pow_two,L.pow.pow_neg_one,
        delta,u,w,q,a,b,c,d,e,mm,nn,pp] using this
    have hu := L.pow.ne_zero _ _ hU
    rw [show mm+2 = mm+1+1 by ring, L.pow.pow_add_one (mm+1) hu, L.pow.pow_add_one mm hu,
      L.pow.pow_add_one pp (L.pow.ne_zero _ _ hQ)]
    field_simp [hdelta]
    dsimp [delta,u,q]
    ring

private theorem pure_holds {K : Type} [RCLike K] {I : FieldInterpretation K} {P : PowerExtension I}
    (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" (conditionsOf resultantPure) (product pure m n p) resultPure (integralsOf pure) := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc t hF => ?_
  let a := env "a"; let c := env "c"; let d := env "d"; let e := env "e"
  let u := d+e*t; let w := env "f"+env "g"*t; let q := a+c*t^2
  let mm := env "m"; let nn := env "n"; let pp := env "p"
  let delta := c*d^2+a*e^2
  have hdelta : delta ≠ 0 := by simpa [exprValue,delta,a,c,d,e,L.pow.pow_two] using hc.1.2.2
  have hU : P.powDefined u mm := by
    simpa [exprValue,Expr.closed,Function.update,u,d,e,mm] using hF.1.1.2.2
  have hV : P.powDefined w nn := by
    simpa [exprValue,Expr.closed,Function.update,w,nn] using hF.1.2.2.2
  have hQ : P.powDefined q pp := by
    simpa [exprValue,Expr.closed,Function.update,L.pow.pow_two,q,a,c,pp] using hF.2.2.2
  have hU₂ : P.powDefined u (mm+2) := by
    simpa [add_assoc,one_add_one_eq_two] using L.pow.defined_add_one (L.pow.defined_add_one hU)
  refine ⟨?_, ?_, ?_⟩
  · simp [AllIntegrandsDefined,TermIsDefined,exprValue,Expr.closed,Function.update,L.pow.pow_two,
      show P.powDefined (env "d"+env "e"*t) (env "m") from hU,
      show P.powDefined (env "f"+env "g"*t) (env "n") from hV,
      show P.powDefined (env "a"+env "c"*t^2) (env "p") from hQ,
      show P.powDefined (env "d"+env "e"*t) (env "m"+1) from L.pow.defined_add_one hU,
      show P.powDefined (env "d"+env "e"*t) (env "m"+2) from hU₂,
      show P.powDefined (env "a"+env "c"*t^2) (env "p"+1) from L.pow.defined_add_one hQ]
  · simpa [TermIsDefined,exprValue,assignmentWithIntegrals,Expr.closed,L.pow.pow_two,delta,a,c,d,e] using hdelta
  · suffices delta⁻¹*(e^2*(P.pow u mm*P.pow w nn*P.pow q (pp+1))+2*c*d*(P.pow u (mm+1)*P.pow w nn*P.pow q pp)
        -c*(P.pow u (mm+2)*P.pow w nn*P.pow q pp)) = P.pow u mm*P.pow w nn*P.pow q pp by
      simpa [exprValue,assignmentWithIntegrals,Function.update,L.pow.pow_two,L.pow.pow_neg_one,
        delta,u,w,q,a,c,d,e,mm,nn,pp] using this
    have hu := L.pow.ne_zero _ _ hU
    rw [show mm+2 = mm+1+1 by ring, L.pow.pow_add_one (mm+1) hu, L.pow.pow_add_one mm hu,
      L.pow.pow_add_one pp (L.pow.ne_zero _ _ hQ)]
    field_simp [hdelta]
    dsimp [delta,u,q]
    ring

theorem rubiExtension01_02_01_03SplitQuadraticFromPole_holds_real : rubiExtension01_02_01_03SplitQuadraticFromPole.HoldsForAllExponents .real := by
  exact general_holds InterpretationLaws.real

theorem rubiExtension01_02_01_03SplitQuadraticFromPole_holds_complex : rubiExtension01_02_01_03SplitQuadraticFromPole.HoldsForAllExponents .complex := by
  exact .of_off_all_cuts (by decide) (general_holds InterpretationLaws.complex)

theorem rubiExtension01_02_01_03SplitQuadraticFromPolePure_holds_real : rubiExtension01_02_01_03SplitQuadraticFromPolePure.HoldsForAllExponents .real := by
  exact pure_holds InterpretationLaws.real

theorem rubiExtension01_02_01_03SplitQuadraticFromPolePure_holds_complex : rubiExtension01_02_01_03SplitQuadraticFromPolePure.HoldsForAllExponents .complex := by
  exact .of_off_all_cuts (by decide) (pure_holds InterpretationLaws.complex)

end OSR.RubiExtension.SplitQuadraticFromPole
