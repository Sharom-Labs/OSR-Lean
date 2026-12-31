module

public import OSR.FractionalPower.PrincipalValues.Statement
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LinearCombination

@[expose] public section

/-! # Move one positive binomial order into the ordinary polynomial weight -/
namespace OSR.RubiExtension.LowerUnweightedBinomialOrder

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

abbrev v := Expr.var
abbrev i := Expr.int
abbrev x := v "x"
abbrev add := Expr.app2 .add
abbrev sub := Expr.app2 .sub
abbrev mul := Expr.app2 .mul
abbrev pwr := Expr.pow
abbrev two := i 2
abbrev xx := pwr x two
abbrev quadU := add (v "a") (mul (v "b") xx)
abbrev quadV := add (v "c") (mul (v "d") xx)
abbrev quadW := add (v "e") (mul (v "f") xx)
abbrev p := v "p"
abbrev shifted := sub p (i 1)
abbrev product (s : Expr) := mul (mul (pwr quadU s) (pwr quadV (v "q"))) (pwr quadW (v "r"))
abbrev body := product p
abbrev leftResidual := product shifted
abbrev rightResidual := mul xx (product shifted)
abbrev result := add (mul (v "a") (v "I1")) (mul (v "b") (v "I2"))
abbrev conditions : List Condition := [.ge p (pwr two (i (-1)))]

def rubiExtension01_01_02LowerUnweightedBinomialOrder : CalculusRule where
  id := "integration.rubiExtension01_01_02LowerUnweightedBinomialOrder"
  shape := .antiderivRec
  x := "x"
  body := body
  result := result
  integrals := [("I1", leftResidual), ("I2", rightResidual)]
  conditions := conditions
  independent := ["a", "b", "c", "d", "e", "f", "p", "q", "r"]
  priority := 899999
  description := "Move a positive binomial power into the polynomial weight without adding a finite pole"
  provenance := ⟨.derived, []⟩

private theorem extension_holds {K : Type} [RCLike K] {I : FieldInterpretation K} {P : PowerExtension I}
    (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" conditions body result
      [("I1", leftResidual), ("I2", rightResidual)] := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env _ t hF => ?_
  let a := env "a"; let b := env "b"; let c := env "c"; let d := env "d"
  let e := env "e"; let f := env "f"
  let pp := env "p"; let qq := env "q"; let rr := env "r"

  let u := a+b*t^2; let w := c+d*t^2; let z := e+f*t^2
  let F := P.pow u (pp-1) * P.pow w qq * P.pow z rr
  have hp : P.powDefined u pp := by
    simpa [exprValue, Expr.closed, Function.update, L.pow.pow_two, u,a,b,pp] using hF.1.1.2.2
  have hS := L.pow.defined_sub_one hp
  have hv := hF.1.2
  have hw := hF.2
  have hkey : P.pow u pp = P.pow u (pp-1)*u := by
    rw [L.pow.pow_sub_one pp (L.pow.ne_zero _ _ hp), div_mul_cancel₀ _ (L.pow.ne_zero _ _ hp)]
  have hs : TermIsDefined I P (Function.update env "x" t) (pwr quadU shifted) := by
    simpa [TermIsDefined, Expr.closed, exprValue, Function.update, L.pow.pow_two, u,a,b,pp] using hS
  have hprod : TermIsDefined I P (Function.update env "x" t) (product shifted) :=
    ⟨⟨hs, hv⟩, hw⟩
  have hx₂ : TermIsDefined I P (Function.update env "x" t) xx := by
    simp [TermIsDefined]
  refine ⟨⟨hprod, ⟨hx₂, hprod⟩, trivial⟩, ?_, ?_⟩
  · simp [TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed]
  ·
    suffices a*F + b*(t^2*F) = P.pow u pp * P.pow w qq * P.pow z rr by
      simpa [exprValue, assignmentWithIntegrals, Function.update, L.pow.pow_two,
        a,b,c,d,e,f,u,w,z,pp,qq,rr,F] using this
    rw [hkey]
    dsimp [F,u]
    ring

theorem rubiExtension01_01_02LowerUnweightedBinomialOrder_holds_real :
    rubiExtension01_01_02LowerUnweightedBinomialOrder.HoldsForAllExponents .real := extension_holds InterpretationLaws.real

theorem rubiExtension01_01_02LowerUnweightedBinomialOrder_holds_complex :
    rubiExtension01_01_02LowerUnweightedBinomialOrder.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (extension_holds InterpretationLaws.complex)

end OSR.RubiExtension.LowerUnweightedBinomialOrder
