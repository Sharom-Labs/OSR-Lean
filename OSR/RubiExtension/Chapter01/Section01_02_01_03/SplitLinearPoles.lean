module

public import OSR.FractionalPower.PrincipalValues.Statement
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LinearCombination

@[expose] public section

/-! # Partial fractions of two linear factors beside a quadratic of any order -/
namespace OSR.RubiExtension.SplitLinearPoles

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
abbrev det := sub (mul (v "e") (v "f")) (mul (v "d") (v "g"))
abbrev result := mul (pwr det (i (-1))) (sub (mul (v "e") (v "I1")) (mul (v "g") (v "I2")))
abbrev integralsOf (quad : Expr) : List (String × Expr) :=
  [("I1", product quad m (add n (i 1)) p), ("I2", product quad (add m (i 1)) n p)]
abbrev conditions : List Condition :=
  [.ne det (i 0), .int m, .gt (i 0) m, .int (add n half), .gt (i (-1)) n, .int (add p half)]

def rubiExtension01_02_01_03SplitLinearPoles : CalculusRule where
  id := "integration.rubiExtension01_02_01_03SplitLinearPoles"
  shape := .antiderivRec
  x := "x"
  body := product general m n p
  result := result
  integrals := [("I1", product general m (add n (i 1)) p), ("I2", product general (add m (i 1)) n p)]
  conditions := conditions
  independent := ["a", "b", "c", "d", "e", "f", "g", "m", "n", "p"]
  priority := 900330
  description := "Separate an integer pole from a half-integer order of another linear factor beside a trinomial"
  provenance := ⟨.derived, []⟩

def rubiExtension01_02_01_03SplitLinearPolesPure : CalculusRule where
  id := "integration.rubiExtension01_02_01_03SplitLinearPolesPure"
  shape := .antiderivRec
  x := "x"
  body := product pure m n p
  result := result
  integrals := [("I1", product pure m (add n (i 1)) p), ("I2", product pure (add m (i 1)) n p)]
  conditions := conditions
  independent := ["a", "c", "d", "e", "f", "g", "m", "n", "p"]
  priority := 900331
  description := "Separate an integer pole from a half-integer order of another linear factor beside a binomial"
  provenance := ⟨.derived, []⟩

private theorem general_holds {K : Type} [RCLike K] {I : FieldInterpretation K} {P : PowerExtension I}
    (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" conditions (product general m n p) result (integralsOf general) := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc t hF => ?_
  let a := env "a"; let b := env "b"; let c := env "c"; let d := env "d"; let e := env "e"
  let u := d+e*t; let w := env "f"+env "g"*t; let q := a+b*t+c*t^2
  let mm := env "m"; let nn := env "n"; let pp := env "p"
  let delta := e*env "f"-d*env "g"
  have hdelta : delta ≠ 0 := by simpa [exprValue,delta,a,c,d,e,L.pow.pow_two] using hc.1.2.2
  have hU : P.powDefined u mm := by
    simpa [exprValue,Expr.closed,Function.update,u,d,e,mm] using hF.1.1.2.2
  have hV : P.powDefined w nn := by
    simpa [exprValue,Expr.closed,Function.update,w,nn] using hF.1.2.2.2
  have hQ : P.powDefined q pp := by
    simpa [exprValue,Expr.closed,Function.update,L.pow.pow_two,q,a,b,c,pp] using hF.2.2.2
  refine ⟨?_, ?_, ?_⟩
  · simp [AllIntegrandsDefined,TermIsDefined,exprValue,Expr.closed,Function.update,L.pow.pow_two,
      show P.powDefined (env "d"+env "e"*t) (env "m") from hU,
      show P.powDefined (env "f"+env "g"*t) (env "n") from hV,
      show P.powDefined (env "a"+env "b"*t+env "c"*t^2) (env "p") from hQ,
      show P.powDefined (env "d"+env "e"*t) (env "m"+1) from L.pow.defined_add_one hU,
      show P.powDefined (env "f"+env "g"*t) (env "n"+1) from L.pow.defined_add_one hV]
  · simpa [TermIsDefined,exprValue,assignmentWithIntegrals,Expr.closed,delta,d,e] using hdelta
  · suffices delta⁻¹*(e*(P.pow u mm*P.pow w (nn+1)*P.pow q pp)-env "g"*(P.pow u (mm+1)*P.pow w nn*P.pow q pp)) =
        P.pow u mm*P.pow w nn*P.pow q pp by
      simpa [exprValue,assignmentWithIntegrals,Function.update,L.pow.pow_two,L.pow.pow_neg_one,
        delta,u,w,q,a,b,c,d,e,mm,nn,pp] using this
    rw [L.pow.pow_add_one mm (L.pow.ne_zero _ _ hU), L.pow.pow_add_one nn (L.pow.ne_zero _ _ hV)]
    field_simp [hdelta]
    dsimp [delta,u,w]
    ring

private theorem pure_holds {K : Type} [RCLike K] {I : FieldInterpretation K} {P : PowerExtension I}
    (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" conditions (product pure m n p) result (integralsOf pure) := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc t hF => ?_
  let a := env "a"; let c := env "c"; let d := env "d"; let e := env "e"
  let u := d+e*t; let w := env "f"+env "g"*t; let q := a+c*t^2
  let mm := env "m"; let nn := env "n"; let pp := env "p"
  let delta := e*env "f"-d*env "g"
  have hdelta : delta ≠ 0 := by simpa [exprValue,delta,a,c,d,e,L.pow.pow_two] using hc.1.2.2
  have hU : P.powDefined u mm := by
    simpa [exprValue,Expr.closed,Function.update,u,d,e,mm] using hF.1.1.2.2
  have hV : P.powDefined w nn := by
    simpa [exprValue,Expr.closed,Function.update,w,nn] using hF.1.2.2.2
  have hQ : P.powDefined q pp := by
    simpa [exprValue,Expr.closed,Function.update,L.pow.pow_two,q,a,c,pp] using hF.2.2.2
  refine ⟨?_, ?_, ?_⟩
  · simp [AllIntegrandsDefined,TermIsDefined,exprValue,Expr.closed,Function.update,L.pow.pow_two,
      show P.powDefined (env "d"+env "e"*t) (env "m") from hU,
      show P.powDefined (env "f"+env "g"*t) (env "n") from hV,
      show P.powDefined (env "a"+env "c"*t^2) (env "p") from hQ,
      show P.powDefined (env "d"+env "e"*t) (env "m"+1) from L.pow.defined_add_one hU,
      show P.powDefined (env "f"+env "g"*t) (env "n"+1) from L.pow.defined_add_one hV]
  · simpa [TermIsDefined,exprValue,assignmentWithIntegrals,Expr.closed,delta,d,e] using hdelta
  · suffices delta⁻¹*(e*(P.pow u mm*P.pow w (nn+1)*P.pow q pp)-env "g"*(P.pow u (mm+1)*P.pow w nn*P.pow q pp)) =
        P.pow u mm*P.pow w nn*P.pow q pp by
      simpa [exprValue,assignmentWithIntegrals,Function.update,L.pow.pow_two,L.pow.pow_neg_one,
        delta,u,w,q,a,c,d,e,mm,nn,pp] using this
    rw [L.pow.pow_add_one mm (L.pow.ne_zero _ _ hU), L.pow.pow_add_one nn (L.pow.ne_zero _ _ hV)]
    field_simp [hdelta]
    dsimp [delta,u,w]
    ring

theorem rubiExtension01_02_01_03SplitLinearPoles_holds_real : rubiExtension01_02_01_03SplitLinearPoles.HoldsForAllExponents .real := by
  exact general_holds InterpretationLaws.real

theorem rubiExtension01_02_01_03SplitLinearPoles_holds_complex : rubiExtension01_02_01_03SplitLinearPoles.HoldsForAllExponents .complex := by
  exact .of_off_all_cuts (by decide) (general_holds InterpretationLaws.complex)

theorem rubiExtension01_02_01_03SplitLinearPolesPure_holds_real : rubiExtension01_02_01_03SplitLinearPolesPure.HoldsForAllExponents .real := by
  exact pure_holds InterpretationLaws.real

theorem rubiExtension01_02_01_03SplitLinearPolesPure_holds_complex : rubiExtension01_02_01_03SplitLinearPolesPure.HoldsForAllExponents .complex := by
  exact .of_off_all_cuts (by decide) (pure_holds InterpretationLaws.complex)

end OSR.RubiExtension.SplitLinearPoles
