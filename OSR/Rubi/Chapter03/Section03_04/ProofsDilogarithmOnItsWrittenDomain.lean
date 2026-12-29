module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Heads.Rewrites
public import OSR.Rubi.Chapter03.Section03_04.StatedRules001To038AndUnreleasedRule039
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter03.Section03_04.ProofsRules001To034OfPowerOfLinearInLogOfBinomialPowerAndXPowerBySubstitution
import OSR.Toolkit.BranchCutPolyLog
import OSR.Toolkit.Nonconstant
import OSR.Toolkit.PowerSubstitution
import OSR.Toolkit.RewrittenFunctions

@[expose] public section
noncomputable section

/-! The polynomial-quotient rule needs the written dilogarithm to have a value, not a moving quotient. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

namespace DilogarithmDomain

abbrev original := rubi03_04Rule001PolynomialPowerTimesLogOfQuotientOfPolynomialByPolynomialClosedForm

def quotient : Expr := .app2 .mul (.fn "p" (.args [.var "x"]))
  (.pow (.fn "q" (.args [.var "x"])) (.int (-1)))

def resultDomain : Condition := .pred Heads.rewritesSymbol "x" (.args
  [.app2 .mul (.int 0) original.body, .app2 .mul (.int 0) original.result]) .nil

end DilogarithmDomain

open DilogarithmDomain

/-- Require exactly the literal dilogarithm domain on the written source, including stationary quotients. -/
def rubi03_04Rule001PolynomialPowerTimesLogOfQuotientOfPolynomialByPolynomialClosedFormOnWrittenDilogarithmDomain : CalculusRule := { original with
  id := "integration.rubi03_04Rule001PolynomialPowerTimesLogOfQuotientOfPolynomialByPolynomialClosedFormOnWrittenDilogarithmDomain"
  legacyId := some "rubi:3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p:30"
  conditions := [.int (.var "m"),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "p" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "q" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"osr1", "agree"⟩ "x" (.args [(.app2 .mul (.pow (.fn "Pq" (.args [(.var "x")])) (.var "m")) (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .mul (.fn "p" (.args [(.var "x")])) (.pow (.fn "q" (.args [(.var "x")])) (.int (-1))))))), (.app2 .mul (.fn "k" (.args [(.var "m")])) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.app2 .mul (.fn "p" (.args [(.var "x")])) (.pow (.fn "q" (.args [(.var "x")])) (.int (-1))))]) (.args [(.var "x")])))]) (.args []),
    .ne (.var "m") (.int 0),
    .pred ⟨"osr1", "rewrites"⟩ "x" (.args [(.app2 .mul (.int 0) (.app2 .mul (.pow (.fn "Pq" (.args [(.var "x")])) (.var "m")) (.app1 .ln (.app2 .mul (.fn "p" (.args [(.var "x")])) (.pow (.fn "q" (.args [(.var "x")])) (.int (-1))))))), (.app2 .mul (.int 0) (.app2 .mul (.fn "k" (.args [(.var "m")])) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .mul (.fn "p" (.args [(.var "x")])) (.pow (.fn "q" (.args [(.var "x")])) (.int (-1))))))]))))]) (.args [])] }

noncomputable def rubi03_04Rule001PolynomialPowerTimesLogOfQuotientOfPolynomialByPolynomialClosedFormOnWrittenDilogarithmDomain.heads : List HeadSemantics := rubi03_04Rule001PolynomialPowerTimesLogOfQuotientOfPolynomialByPolynomialClosedForm.heads ++ [Heads.rewrites]

private theorem result_defined_near {E : HeadInterpretation ℂ}
    (hE : E.Admits HeadSemantics.complex rubi03_04Rule001PolynomialPowerTimesLogOfQuotientOfPolynomialByPolynomialClosedFormOnWrittenDilogarithmDomain.heads)
    {env : String → ℂ} {t : ℂ}
    (hc : ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) env resultDomain)
    (hF : ∀ᶠ v in 𝓝 t, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) (Function.update env "x" v) original.body) :
    ∀ᶠ v in 𝓝 t, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) (Function.update env "x" v) original.result := by
  have hR := reads_rewrites_complex (by simp [rubi03_04Rule001PolynomialPowerTimesLogOfQuotientOfPolynomialByPolynomialClosedFormOnWrittenDilogarithmDomain.heads, rubi03_04Rule001PolynomialPowerTimesLogOfQuotientOfPolynomialByPolynomialClosedForm.heads]) hE
  exact (hR _ _ hc.2.2 t (hF.mono fun _ hv => ⟨trivial, hv⟩)).mono fun _ hv => hv.1.2

private theorem slit_plane_of_dilogarithm_domain {z : ℂ} (h : 1 + -1 * z ∈ Heads.polyLogPlane) :
    z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  simpa [Heads.polyLogPlane, Set.mem_ofPred_eq, sub_pos, or_comm] using h

/-- The written result supplies the entire logarithm chart, even for constant quotients. -/
theorem rubi03_04Rule001PolynomialPowerTimesLogOfQuotientOfPolynomialByPolynomialClosedFormOnWrittenDilogarithmDomain_holds_complex :
    rubi03_04Rule001PolynomialPowerTimesLogOfQuotientOfPolynomialByPolynomialClosedFormOnWrittenDilogarithmDomain.HoldsForAllExponentsWithHeads rubi03_04Rule001PolynomialPowerTimesLogOfQuotientOfPolynomialByPolynomialClosedFormOnWrittenDilogarithmDomain.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi03_04Rule001PolynomialPowerTimesLogOfQuotientOfPolynomialByPolynomialClosedFormOnWrittenDilogarithmDomain.heads, rubi03_04Rule001PolynomialPowerTimesLogOfQuotientOfPolynomialByPolynomialClosedForm.heads, Heads.isPolynomial,
    Heads.polyLog, Heads.derivative, Heads.agree, Heads.rewrites, Heads.rewritesSymbol], fun E hE => ?_⟩
  change AntiderivativeHoldsForAllExponents _ _ "x" (original.conditions ++ [resultDomain]) original.body original.result
  have hOld := rubi03_04Rule001PolynomialPowerTimesLogOfQuotientOfPolynomialByPolynomialClosedForm_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E).pow
      (PolyLogDerivativeLaws.complex_away_from_log_cut (hE.of_single_head (by simp [rubi03_04Rule001PolynomialPowerTimesLogOfQuotientOfPolynomialByPolynomialClosedFormOnWrittenDilogarithmDomain.heads, rubi03_04Rule001PolynomialPowerTimesLogOfQuotientOfPolynomialByPolynomialClosedForm.heads])))
      (derivativeHeadHasItsMeaning_complex (by simp [rubi03_04Rule001PolynomialPowerTimesLogOfQuotientOfPolynomialByPolynomialClosedFormOnWrittenDilogarithmDomain.heads, rubi03_04Rule001PolynomialPowerTimesLogOfQuotientOfPolynomialByPolynomialClosedForm.heads]) hE).complex_away_from_log_cut
      (agreeHeadHasItsMeaning_complex (by simp [rubi03_04Rule001PolynomialPowerTimesLogOfQuotientOfPolynomialByPolynomialClosedFormOnWrittenDilogarithmDomain.heads, rubi03_04Rule001PolynomialPowerTimesLogOfQuotientOfPolynomialByPolynomialClosedForm.heads]) hE).complex_away_from_log_cut
      (fun f => hE Heads.isPolynomial (by simp [rubi03_04Rule001PolynomialPowerTimesLogOfQuotientOfPolynomialByPolynomialClosedFormOnWrittenDilogarithmDomain.heads, rubi03_04Rule001PolynomialPowerTimesLogOfQuotientOfPolynomialByPolynomialClosedForm.heads]) _ rfl [f] [])
      (fun z hz => ⟨(hasDerivAt_ln_complexAwayFromLogCut_and_one_sub_mem_polyLogPlane z hz).1, (hasDerivAt_ln_complexAwayFromLogCut_and_one_sub_mem_polyLogPlane z hz).2.1⟩)
      (Heads.differentiableAt_complexPolyLog 2 (.inr (by simp)))
  have K := PowerDerivativeLaws.complexWithHeads E
  have hD := PolyLogDerivativeLaws.complex (hE.of_single_head (by simp [rubi03_04Rule001PolynomialPowerTimesLogOfQuotientOfPolynomialByPolynomialClosedFormOnWrittenDilogarithmDomain.heads, original, rubi03_04Rule001PolynomialPowerTimesLogOfQuotientOfPolynomialByPolynomialClosedForm.heads]))
  intro env hc t ht
  have hG := result_defined_near hE (hc _ (List.mem_append_right _ List.mem_cons_self)) ht
  have hCut : ∀ᶠ v in 𝓝 t, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) (Function.update env "x" v)
      (undefinedOnBranchCutsOf original.body [quotient]) := by
    refine (ht.and hG).mono fun v ⟨hv, hg⟩ => (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).2 ⟨hv, ?_⟩
    intro e he
    obtain rfl := List.mem_singleton.1 he
    have hh : DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      (Function.update env "x" v) quotient ∧
      1 + -1 * evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
        (Function.update env "x" v) quotient ∈ Heads.polyLogPlane := by
      simpa [original, rubi03_04Rule001PolynomialPowerTimesLogOfQuotientOfPolynomialByPolynomialClosedForm, quotient, DefinedWithPowers, DefinedArgumentsWithPowers,
        evalWithPowers, evalArgumentsWithPowers, K.pow_neg_one, hD.dom] using hg.2
    exact ⟨hh.1, slit_plane_of_dilogarithm_domain hh.2⟩
  have h := antiderivativeHoldsForAllExponents_awayFromBranchCuts (es := [quotient])
    (by decide) (by decide) (by decide) (by decide) hOld env
    (fun c hm => hc c (List.mem_append_left _ hm)) t hCut
  exact ⟨h.1, by simpa only [evalWithPowers_undefinedOnBranchCutsOf] using h.2⟩

private def stationaryDilogarithmInterpretation : HeadInterpretation ℂ :=
  { HeadInterpretation.ofList [(⟨"rubi1", "PolyQ"⟩, Heads.isPolynomialMeaning),
      (⟨"rubi1", "PolyLog"⟩, Heads.polyLog.complex.get (by rfl)),
      (⟨"calculus1", "diff"⟩, Heads.derivativeMeaning), (⟨"osr1", "agree"⟩, Heads.agreeMeaning),
      (Heads.rewritesSymbol, Heads.rewritesMeaning)] with
    fn := fun name _ => if name = "k" then 2 else 1, fnDefined := fun _ _ => True }

/-- At `m=1`, `p=q=Pq=1`, `k=2`, the constant quotient is admitted on the whole source. -/
example :
    let E := stationaryDilogarithmInterpretation
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let r := rubi03_04Rule001PolynomialPowerTimesLogOfQuotientOfPolynomialByPolynomialClosedFormOnWrittenDilogarithmDomain
    let env : String → ℂ := fun _ => 1
    AllConditionsHold I P env r.conditions ∧ TermIsDefined I P env r.body ∧ TermIsDefined I P env r.result := by
  norm_num [rubi03_04Rule001PolynomialPowerTimesLogOfQuotientOfPolynomialByPolynomialClosedFormOnWrittenDilogarithmDomain, original, rubi03_04Rule001PolynomialPowerTimesLogOfQuotientOfPolynomialByPolynomialClosedForm, resultDomain, stationaryDilogarithmInterpretation,
    AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, TermIsDefined, exprValue,
    evalWithPowers, evalArgumentsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, Expr.args,
    DefinedSomewhereWithPowers, evalBodiesAsFunctionsWithPowers, evalBodiesAsFunctions, evalBodies,
    HeadInterpretation.ofList, lookupMeaning, Heads.isPolynomialMeaning, Heads.IsPolynomialFunction,
    Heads.rewritesSymbol, Heads.rewritesMeaning, Heads.agreeMeaning, Heads.derivativeMeaning,
    Heads.polyLog, DefinedSomewhere, Defined, DefinedArguments, eval, evalArguments, Heads.polyLogPlane, FieldInterpretation.complex,
    FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, Complex.cpow_one,
    intValue?_eq_some_iff]
  exact ⟨⟨(1 : ℤ), by simp⟩, ⟨1, by simp⟩⟩

end OSR.Rubi
