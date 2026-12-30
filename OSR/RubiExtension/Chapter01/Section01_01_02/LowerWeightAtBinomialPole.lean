module

public import OSR.FractionalPower.PrincipalValues.Statement
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

/-! # Move the monomial order toward zero at a quadratic pole -/
namespace OSR.RubiExtension.LowerWeightAtBinomialPole

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

abbrev v := Expr.var
abbrev i := Expr.int
abbrev x := v "x"
abbrev add := Expr.app2 .add
abbrev sub := Expr.app2 .sub
abbrev mul := Expr.app2 .mul
abbrev pwr := Expr.pow
abbrev inv (a : Expr) := pwr a (i (-1))
abbrev two := i 2
abbrev xx := pwr x two
abbrev U := add (v "a") (mul (v "b") xx)
abbrev V := add (v "c") (mul (v "d") xx)
abbrev W := add (v "e") (mul (v "f") xx)
abbrev m := v "m"
abbrev p := v "p"
abbrev nextOrder := add p (i 1)
abbrev shifted := add m (i (-2))
abbrev rest := mul (pwr V (v "q")) (pwr W (v "r"))
abbrev body := mul (mul (pwr x m) (pwr U p)) rest
abbrev lowerOrder := mul (pwr x shifted) (mul (pwr U nextOrder) rest)
abbrev sameOrder := mul (mul (pwr x shifted) (pwr U p)) rest
abbrev result := mul (inv (v "b")) (sub (v "I1") (mul (v "a") (v "I2")))
abbrev conditions : List Condition := [.ge m two, .ne (v "b") (i 0), .ge (i (-1)) p]

def rubiExtension01_01_02LowerWeightAtBinomialPole : CalculusRule where
  id := "integration.rubiExtension01_01_02LowerWeightAtBinomialPole"
  shape := .antiderivRec
  x := "x"
  body := body
  result := result
  integrals := [("I1", lowerOrder), ("I2", sameOrder)]
  conditions := conditions
  independent := ["a", "b", "c", "d", "e", "f", "m", "p", "q", "r"]
  priority := 899997
  description := "Move the monomial order toward zero or raise the selected binomial exponent"
  provenance := ⟨.derived, []⟩

private theorem extension_holds {K : Type} [RCLike K] {I : FieldInterpretation K} {P : PowerExtension I}
    (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" conditions body result
      [("I1", lowerOrder), ("I2", sameOrder)] := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc t hF => ?_
  let a := env "a"; let b := env "b"; let c := env "c"; let d := env "d"
  let e := env "e"; let f := env "f"
  let mm := env "m"; let pp := env "p"; let qq := env "q"; let rr := env "r"
  let u := a+b*t^2; let w := c+d*t^2; let z := e+f*t^2
  let T := P.pow w qq * P.pow z rr
  have hk : b ≠ 0 := by simpa [exprValue,b] using hc.2.1.2.2
  have hu : P.powDefined u pp := by
    simpa [exprValue, Expr.closed, Function.update, L.pow.pow_two,u,a,b,pp] using hF.1.2.2.2
  have hnext : TermIsDefined I P (Function.update env "x" t) (pwr U nextOrder) := by
    simpa [TermIsDefined, exprValue, Expr.closed, Function.update, L.pow.pow_two,u,a,b,pp] using L.pow.defined_add_one hu
  have hm : P.powDefined t mm := by
    simpa [exprValue, Expr.closed, Function.update, mm] using hF.1.1.2.2
  have hmShift : P.powDefined t (mm - 2) :=
    L.pow.defined_of_eq_add_int (-2) hm (by push_cast; ring)
  have hwt : P.pow t mm = P.pow t (mm - 2) * t^2 := by
    simpa using L.pow.pow_eq_pow_mul_zpow 2 (L.pow.ne_zero _ _ hmShift) (show mm = (mm-2)+(2:ℤ) by push_cast; ring)
  have hx₂ : TermIsDefined I P (Function.update env "x" t) (pwr x shifted) := by
    simpa [TermIsDefined, Expr.closed, exprValue, Function.update, mm, sub_eq_add_neg] using hmShift
  refine ⟨⟨⟨hx₂, hnext, hF.2⟩, ⟨⟨hx₂, hF.1.2⟩, hF.2⟩, trivial⟩, ?_, ?_⟩
  · simp [TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,b,hk]
  · suffices b⁻¹*(P.pow t (mm - 2)*(P.pow u (pp+1)*T) - a*(P.pow t (mm - 2)*P.pow u pp*T)) = P.pow t mm*P.pow u pp*T by
      simpa [exprValue, assignmentWithIntegrals, Function.update, L.pow.pow_two, L.pow.pow_neg_one,
        a,b,c,d,e,f,mm,pp,qq,rr,u,w,z,T, sub_eq_add_neg] using this
    rw [L.pow.pow_add_one _ (L.pow.ne_zero _ _ hu), hwt]
    field_simp [hk]
    dsimp [u]
    ring

theorem rubiExtension01_01_02LowerWeightAtBinomialPole_holds_real :
    rubiExtension01_01_02LowerWeightAtBinomialPole.HoldsForAllExponents .real := extension_holds InterpretationLaws.real

theorem rubiExtension01_01_02LowerWeightAtBinomialPole_holds_complex :
    rubiExtension01_01_02LowerWeightAtBinomialPole.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (extension_holds InterpretationLaws.complex)

end OSR.RubiExtension.LowerWeightAtBinomialPole
