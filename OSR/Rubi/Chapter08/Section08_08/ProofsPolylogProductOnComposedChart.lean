module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter08.Section08_08.StatedRules027To028
public import OSR.Toolkit.ComposedReductionSlopes
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt

@[expose] public noncomputable section

/-! # A logarithm times a polylogarithm on its written source chart -/

namespace OSR.Rubi
open OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Toolkit.ComposedReductionSlopes Filter Topology

namespace Section08_08

abbrev polylogProduct : Expr := (.app2 .mul (.app2 .mul (.var "q") (.app1 .ln (.fn "w" (.args [(.var "x")])))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.app2 .add (.var "n") (.int 1)), (.fn "v" (.args [(.var "x")]))])))
abbrev polylogSource : Expr := rubi08_08Rule028DerivativeTimesLogOfFunctionTimesPolylogOfFunctionOverFunctionReduction.body
abbrev polylogResidual : Expr := (rubi08_08Rule028DerivativeTimesLogOfFunctionTimesPolylogOfFunctionOverFunctionReduction.integrals.head!).2
abbrev polylogSlopeError : Expr := slopeError polylogSource polylogProduct (.int (-1)) polylogResidual

end Section08_08

open Section08_08

/-- Check the derivative of the complete explicit product and retain the literal residual.
A stationary logarithm is permitted even on the negative real axis. -/
def rubi08_08Rule028DerivativeTimesLogOfFunctionTimesPolylogOfFunctionOverFunctionReductionOnComposedProductChart : CalculusRule :=
  { rubi08_08Rule028DerivativeTimesLogOfFunctionTimesPolylogOfFunctionOverFunctionReduction with
    id := "integration.rubi08_08Rule028DerivativeTimesLogOfFunctionTimesPolylogOfFunctionOverFunctionReductionOnComposedProductChart"
    legacyId := some "rubi:8 Special functions/8.8 Polylogarithm function:26"
    conditions := [zeroOnSource polylogSource polylogSlopeError] }

noncomputable def rubi08_08Rule028DerivativeTimesLogOfFunctionTimesPolylogOfFunctionOverFunctionReductionOnComposedProductChart.heads : List HeadSemantics :=
  [Heads.polyLog, Heads.derivative, Heads.rewrites]

theorem rubi08_08Rule028DerivativeTimesLogOfFunctionTimesPolylogOfFunctionOverFunctionReductionOnComposedProductChart_holds_complex :
    rubi08_08Rule028DerivativeTimesLogOfFunctionTimesPolylogOfFunctionOverFunctionReductionOnComposedProductChart.HoldsForAllExponentsWithHeads rubi08_08Rule028DerivativeTimesLogOfFunctionTimesPolylogOfFunctionOverFunctionReductionOnComposedProductChart.heads .complex :=
  .of_off_all_cuts (by decide) <| by
    refine ⟨by simp [AllHeadsHaveMeaning, rubi08_08Rule028DerivativeTimesLogOfFunctionTimesPolylogOfFunctionOverFunctionReductionOnComposedProductChart.heads,
      Heads.polyLog, Heads.derivative, Heads.rewrites, Heads.rewritesSymbol], fun E hE => ?_⟩
    have rw := reads_rewrites_complex (by simp [rubi08_08Rule028DerivativeTimesLogOfFunctionTimesPolylogOfFunctionOverFunctionReductionOnComposedProductChart.heads]) hE
    have rd := derivativeHeadHasItsMeaning_complex (by simp [rubi08_08Rule028DerivativeTimesLogOfFunctionTimesPolylogOfFunctionOverFunctionReductionOnComposedProductChart.heads]) hE
    have K := PowerDerivativeLaws.complexWithHeads E
    change ReductionHoldsForAllExponents _ _ "x" [zeroOnSource polylogSource polylogSlopeError] polylogSource
      (.app2 .add polylogProduct (.app2 .mul (.int (-1)) (.var "I1"))) [("I1", polylogResidual)]
    refine reduction_of_derivative_data (by decide) (by decide) fun env hc t hF => ?_
    have hz := zero_on_source rw (hc _ List.mem_cons_self) hF
    have hJ := hz.mono fun _ h => h.1.2.2.2.2.2
    let value := evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) (Function.update env "x" t)
    have hs : value (diffX polylogProduct) = value polylogSource - value (.int (-1)) * value polylogResidual := by
      have he := hz.self_of_nhds.2
      change value polylogSlopeError = 0 at he
      simp only [polylogSlopeError, slopeError, value, evalWithPowers, Int.cast_neg, Int.cast_one] at he ⊢
      linear_combination he
    obtain ⟨hA, hA'⟩ := read_slope K (by decide) rd hz.self_of_nhds.1.1 hs
    exact ⟨hJ, hA, .of_forall fun _ => trivial, hA', hasDerivAt_const t _⟩

/-- Once a primitive of the written residual is taken, the product slope is necessary as well
as sufficient: adding that primitive back recovers the product. No slope of the logarithm
on its own is forced, for example when the other factor vanishes. -/
theorem polylogProduct_slope_necessary {A R : ℂ → ℂ} {t f j : ℂ}
    (hresult : HasDerivAt (fun v => A v - R v) f t) (hresidual : HasDerivAt R j t) :
    HasDerivAt A (f + j) t := by
  refine (hresult.fun_add hresidual).congr_of_eventuallyEq (.of_forall fun v => ?_)
  exact (sub_add_cancel (A v) (R v)).symm

private noncomputable def stationaryPolylogHeads : HeadInterpretation ℂ :=
  { HeadInterpretation.ofList [(⟨"calculus1", "diff"⟩, Heads.derivativeMeaning),
      (Heads.rewritesSymbol, Heads.rewritesMeaning), (Heads.polyLog.sym, .point
        (fun xs => match xs with | [s, z] => Heads.complexPolyLog s z | _ => 0)
        (fun xs => match xs with | [_, z] => z ∈ Heads.polyLogPlane | _ => False))] with
    fn := fun f _ => if f = "w" then -2 else 1 / 2
    fnDefined := fun _ _ => True }

/-- The log on the negative axis is constant for `w(x) = -2`; no transverse cut condition applies. -/
example :
    let I := FieldInterpretation.complex.withHeadInterpretation stationaryPolylogHeads
    let P := PowerExtension.complexWithHeads stationaryPolylogHeads
    let r := rubi08_08Rule028DerivativeTimesLogOfFunctionTimesPolylogOfFunctionOverFunctionReductionOnComposedProductChart
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P (fun _ => 1) c) ∧
      DefinedWithPowers I P (fun _ => 1) r.body := by
  have ni : intValue? (-1 : ℂ) = some (-1) := (FieldInterpretation.complex.toInt?_eq (-1 : ℂ) (-1)).2 (by norm_num)
  have dom : (1 / 2 : ℂ) ∈ Heads.polyLogPlane := by norm_num [Heads.polyLogPlane, Complex.div_re, Complex.normSq]
  simp [rubi08_08Rule028DerivativeTimesLogOfFunctionTimesPolylogOfFunctionOverFunctionReductionOnComposedProductChart, rubi08_08Rule028DerivativeTimesLogOfFunctionTimesPolylogOfFunctionOverFunctionReduction, zeroOnSource, slopeError, diffX, ConditionHoldsWithPowers, DefinedWithPowers,
    polylogSource, polylogProduct, polylogResidual, polylogSlopeError, evalWithPowers, DefinedSomewhereWithPowers, DefinedArgumentsWithPowers, evalArgumentsWithPowers,
    evalBodiesAsFunctionsWithPowers, Expr.args, DefinedArguments, evalArguments, DefinedSomewhere,
    Defined, eval, evalBodies, evalBodiesAsFunctions, Heads.rewritesSymbol, Heads.rewritesMeaning,
    Heads.derivativeMeaning, Heads.polyLog, stationaryPolylogHeads, HeadInterpretation.ofList, lookupMeaning,
    FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads,
    PowerExtension.complex, ni, dom]; simpa only [one_div] using dom

end OSR.Rubi
