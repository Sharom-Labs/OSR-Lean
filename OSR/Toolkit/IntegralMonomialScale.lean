module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.HeadSemantics
import OSR.FractionalPower.WithExt
import OSR.Toolkit.ConstantFactor

@[expose] public section

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower

/-- An integral order lets a nonzero monomial scale factor out without a cut on the coordinate. -/
theorem complex_integral_monomial_scale_holds (E : HeadInterpretation ℂ) (scale : String)
    (hs : scale ≠ "x") (hs' : scale ≠ "I1") (W : Expr) :
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let c := Expr.var scale
    let x := Expr.var "x"
    let m := Expr.var "m"
    ReductionHoldsForAllExponents I P "x" [.int m, .ne c (.int 0)]
      (.app2 .mul (.pow (.app2 .mul c x) m) W)
      (.app2 .mul (.pow c m) (.var "I1")) [("I1", .app2 .mul (.pow x m) W)] := by
  dsimp only
  let L := InterpretationLaws.complexWithHeads E
  let K := PowerDerivativeLaws.complexWithHeads E
  refine L.reduction_holds_of_constant_quotient ?_ ?_ ?_
  · simp [containsNoIntegral, Expr.varList, hs', Ne.symm hs']
  · intro env hc t hF
    simp only [AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, Expr.closed, true_and, and_true,
      Int.cast_zero, (FieldInterpretation.complex.withHeadInterpretation E).toInt?_eq] at hc
    obtain ⟨⟨m, hm⟩, hc⟩ := hc
    simp only [TermIsDefined, exprValue, Expr.closed, Function.update_self, Function.update_of_ne hs,
      Function.update_of_ne (by decide : "m" ≠ "x"), Bool.false_eq_true, false_and, false_or, true_and] at hF
    have ht := right_ne_zero_of_mul (K.ne_zero _ _ hF.1)
    simp only [AllIntegrandsDefined, TermIsDefined, exprValue, Expr.closed, Function.update_self, Function.update_of_ne hs,
      Function.update_of_ne (by decide : "m" ≠ "x"), Bool.false_eq_true, false_and, false_or, true_and, and_true]
    refine ⟨⟨.inr ⟨ht, m, hm⟩, hF.2⟩, .inr ⟨hc, m, hm⟩, ?_⟩
    rw [hm]
    change env scale ^ (m : ℂ) * (t ^ (m : ℂ) * _) = (env scale * t) ^ (m : ℂ) * _
    simp only [Complex.cpow_intCast, mul_zpow, mul_assoc]
  · intro env _ t u _ _
    simp [exprValue, Function.update_of_ne hs]

end OSR.Toolkit
