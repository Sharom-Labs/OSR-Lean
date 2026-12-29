module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Heads.OffCutComplex
public import OSR.Rubi.Chapter04.Section04_05_07.StatedRules005To031
import OSR.FractionalPower.PrincipalValues.ConditionsOffCuts
import OSR.FractionalPower.PrincipalValues.Laws
import OSR.Toolkit.IntegralScaledReciprocalBinomial

@[expose] public section
noncomputable section

/-! # The scaled cos binomial rewrite uses the reciprocal power on its source -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- On a stationary source the literal scalar scale factor can be checked at the fixed phase. -/
def rubi04_05_07Rule017CosPowerTimesPowerOfBinomialInSecRewritingAtStationaryReciprocalScale : CalculusRule := { rubi04_05_07Rule017CosPowerTimesPowerOfBinomialInSecRewriting with
  id := "integration.rubi04_05_07Rule017CosPowerTimesPowerOfBinomialInSecRewritingAtStationaryReciprocalScale"
  legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.7 (d trig)^m (a+b (c sec)^n)^p:9"
  conditions := [.int (.var "p"), .eq (.var "f") (.int 0),
    .or (.int (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.var "n")) (.var "p")))) (.offCutComplex (.app2 .mul (.var "d") (.app1 .cos (.var "e")))),
    .eq (.app2 .mul (.app2 .mul (.pow (.var "d") (.app2 .mul (.var "n") (.var "p"))) (.pow (.app2 .mul (.var "d") (.app1 .cos (.var "e"))) (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.var "n")) (.var "p"))))) (.pow (.app1 .cos (.var "e")) (.app2 .mul (.var "n") (.var "p")))) (.pow (.app2 .mul (.var "d") (.app1 .cos (.var "e"))) (.var "m"))] }

noncomputable def rubi04_05_07Rule017CosPowerTimesPowerOfBinomialInSecRewritingAtStationaryReciprocalScale.heads : List HeadSemantics := [Heads.offCutComplex]

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 600000 in
theorem rubi04_05_07Rule017CosPowerTimesPowerOfBinomialInSecRewritingAtStationaryReciprocalScale_holds_complex :
    rubi04_05_07Rule017CosPowerTimesPowerOfBinomialInSecRewritingAtStationaryReciprocalScale.HoldsForAllExponentsWithHeads rubi04_05_07Rule017CosPowerTimesPowerOfBinomialInSecRewritingAtStationaryReciprocalScale.heads .complex := by
  refine ⟨by simp [rubi04_05_07Rule017CosPowerTimesPowerOfBinomialInSecRewritingAtStationaryReciprocalScale.heads, AllHeadsHaveMeaning], fun E hE => ?_⟩
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  let L := InterpretationLaws.complexWithHeads E
  let J := PowerIdentities.complexWithHeads E
  have hdH := hE Heads.offCutComplex (by simp [rubi04_05_07Rule017CosPowerTimesPowerOfBinomialInSecRewritingAtStationaryReciprocalScale.heads]) _ rfl
  refine ⟨by simp [rubi04_05_07Rule017CosPowerTimesPowerOfBinomialInSecRewritingAtStationaryReciprocalScale, rubi04_05_07Rule017CosPowerTimesPowerOfBinomialInSecRewriting], ?_, ?_⟩
  · intro _ _ _ _ e he
    simp [rubi04_05_07Rule017CosPowerTimesPowerOfBinomialInSecRewritingAtStationaryReciprocalScale, rubi04_05_07Rule017CosPowerTimesPowerOfBinomialInSecRewriting] at he
  simp only [rubi04_05_07Rule017CosPowerTimesPowerOfBinomialInSecRewritingAtStationaryReciprocalScale, rubi04_05_07Rule017CosPowerTimesPowerOfBinomialInSecRewriting, CalculusRule.HoldsOnDomain, undefinedAtZerosOf, undefinedOnBranchCutsOf,
    CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles]
  intro env hc t hF
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hc
  rcases hc with ⟨hp, hf, hD, hM⟩
  obtain ⟨k, hk⟩ := hp.2
  have hp' : env "p" = (k:ℂ) := (I.toInt?_eq _ _).1 hk
  have hf' : env "f" = 0 := by simpa [evalWithPowers] using hf.2.2
  simp only [HasValueOffCuts, Expr.variesWith, Expr.varList, Expr.closed, String.reduceEq, String.reduceBEq, Bool.and_false, List.any_cons,
    List.any_nil, List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.contains_cons, List.contains_nil, Bool.or_false, Bool.false_or, Bool.or_true,
    Bool.false_eq_true, false_and, false_or, true_and, and_true, evalWithPowers, Function.update,
    ite_true, ite_false, dite_true, dite_false, hf', zero_mul, add_zero, Int.cast_neg, Int.cast_one, neg_mul, one_mul, ← sub_eq_add_neg] at hF
  have source := hF.self_of_nhds
  obtain ⟨hm, ⟨hinv, hn⟩, hsrc⟩ := source
  have hrec : (FieldInterpretation.complex.withHeadInterpretation E).fn .sec (env "e") = ((FieldInterpretation.complex.withHeadInterpretation E).cos (env "e"))⁻¹ := L.fn.sec_eq _
  have hDN : P.powDefined (env "d" * I.cos (env "e")) (env "m" - env "n" * env "p") := by
    rcases hD with hD | hD
    · obtain ⟨j, hj⟩ := hD.2
      have hj' := (I.toInt?_eq _ _).1 hj
      simp only [evalWithPowers, Int.cast_neg, Int.cast_one, neg_mul, one_mul, ← sub_eq_add_neg] at hj'
      rw [hj']
      exact L.pow.int_defined _ _ (L.pow.ne_zero _ _ hm)
    · have h := (off_cut_of_offCutComplex hdH (conditionHoldsWithPowers_of_conditionHoldsWithPrincipalValues
          (PrincipalValueLaws.complexWithHeads E) (by decide) hD)).2
      exact .inl h
  have hscale := hM.2.2
  simp only [evalWithPowers, Int.cast_neg, Int.cast_one, neg_mul, one_mul, ← sub_eq_add_neg] at hscale
  have kv := scaled_reciprocal_binomial_of_written_scale L J k (hrec ▸ hn)
    (L.pow.ne_zero _ _ (hrec ▸ hsrc)) (by simpa only [hp'] using hscale)
  refine ⟨?_, ?_⟩
  · intro i hi
    have hi' := List.mem_singleton.1 hi
    subst i
    refine .of_forall fun x => ?_
    simp only [HasValueOffCuts, Expr.variesWith, Expr.varList, Expr.closed, String.reduceEq, String.reduceBEq, Bool.and_false, List.any_cons,
      List.any_nil, List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.contains_cons, List.contains_nil, Bool.or_false, Bool.false_or, Bool.or_true,
      Bool.false_eq_true, false_and, false_or, true_and, and_true, evalWithPowers, Function.update,
      ite_true, ite_false, dite_true, dite_false, hf', zero_mul, add_zero, Int.cast_neg, Int.cast_one, neg_mul, one_mul, ← sub_eq_add_neg]
    exact ⟨hDN, kv.1, hp' ▸ L.pow.int_defined _ _ kv.2.1⟩
  · intro Φ hd
    have hd' := hd _ (List.mem_singleton_self _)
    simp only [HasValueOffCuts, Expr.variesWith, Expr.varList, Expr.closed, String.reduceEq, String.reduceBEq, Bool.and_false, List.any_cons,
      List.any_nil, List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.contains_cons, List.contains_nil, Bool.or_false, Bool.false_or, Bool.or_true,
      Bool.false_eq_true, false_and, false_or, true_and, and_true, evalWithPowers, Function.update,
      ite_true, ite_false, dite_true, dite_false, hf', zero_mul, add_zero, Int.cast_neg, Int.cast_one, neg_mul, one_mul, ← sub_eq_add_neg] at hd'
    refine ⟨.of_forall fun x => ?_, ?_⟩
    · simp only [HasValueOffCuts, Expr.variesWith, Expr.varList, Expr.closed, String.reduceEq, String.reduceBEq, Bool.and_false, List.any_cons,
        List.any_nil, List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.contains_cons, List.contains_nil, Bool.or_false, Bool.false_or, Bool.false_eq_true,
        false_and, false_or, true_and, and_true, evalWithPowers, assignmentWithIntegralValues,
        assignmentWithConstantIntegralValues, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, ite_true, ite_false, dite_true, dite_false,
        Function.update, or_false, String.reduceBEq, Bool.and_false, PrincipalDomain.complex]
      exact left_ne_zero_of_mul (L.pow.ne_zero _ _ hm)
    · simp only [evalWithPowers, assignmentWithIntegralValues, assignmentWithConstantIntegralValues,
        List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, String.reduceEq, ite_true, ite_false, dite_true, dite_false,
        Function.update, hf', zero_mul, add_zero]
      refine (hd'.const_mul (P.pow (env "d") (env "n" * env "p"))).congr_deriv ?_
      change _ = P.pow (env "d" * _) (env "m") * P.pow (env "a" + env "b" * P.pow (I.fn .sec (env "e")) (env "n")) (env "p")
      dsimp only [I, P]
      simpa only [hp', L.pow.pow_int, hrec] using kv.2.2

/-- At a phase with reciprocal value one, the written scale splits even for `d = i` and `np = 1/2`. -/
private theorem checked_stationary_instance (E : HeadInterpretation ℂ) :
    let r := rubi04_05_07Rule017CosPowerTimesPowerOfBinomialInSecRewritingAtStationaryReciprocalScale
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let env : String → ℂ := fun s => if s = "n" ∨ s = "m" then 1 / 2 else
      if s = "d" then Complex.I else if s = "e" then 0 else if s = "f" ∨ s = "b" then 0 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPrincipalValues I P .complex env c) ∧
      HasValueOffCuts I P .complex r.varyingVariables (Function.update env "x" 0) r.body := by
  norm_num [rubi04_05_07Rule017CosPowerTimesPowerOfBinomialInSecRewritingAtStationaryReciprocalScale, rubi04_05_07Rule017CosPowerTimesPowerOfBinomialInSecRewriting,
    ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, Expr.closed, Expr.variesWith,
    Expr.varList, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Function.update,
    FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, PowerExtension.complexWithHeads,
    PrincipalDomain.complex, intValue?_eq_some_iff, Complex.mem_slitPlane_iff,
    Complex.cpow_ne_zero_iff, ComplexFunctions.sec]

end OSR.Rubi
