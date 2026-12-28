module

public import OSR.FractionalPower.LiteralPowers
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_03_04.StatedPolynomialAbsoluteValues
public import OSR.Rubi.Chapter01.Section01_03_04.StatedRules017To021
public import OSR.Toolkit.CutResultLaws
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.InverseTangentSubstitution
import OSR.Toolkit.LinearCombinationPolynomials
import OSR.Toolkit.LogAbs
import OSR.Toolkit.PolynomialDerivative
import OSR.Toolkit.PolynomialFactors
import OSR.Toolkit.PolynomialReduction
import OSR.Toolkit.ReductionTwoIntegrals

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! # Rubi section 1.3.4: polynomials, with logarithms and inverse functions in the result -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Heads OSR.Rubi.Stated.Common Polynomial Filter Topology

theorem rubi01_03_04Rule017PolynomialOverPolynomialReduction_result_hasDerivAt_integrand {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (hP : I.ext.GivesMeaning isPolynomial.sym isPolynomialMeaning)
    (hC : I.ext.GivesMeaning polynomialCoefficient.sym polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning polynomialDegree.sym polynomialDegreeMeaning)
    (hK : I.ext.GivesMeaning Heads.constant.sym Heads.constantMeaning)
    (hD : I.ext.GivesMeaning Heads.derivative.sym Heads.derivativeMeaning)
    {S : 𝕜 → Prop} (G : IsLogarithmOn I.ln S) (hS : ∀ u, S u → I.lnDefined u) (env : String → 𝕜)
    (hc : AllConditionsHold I P env rubi01_03_04Rule017PolynomialOverPolynomialReduction.conditions) (t : 𝕜) (hF : TermIsDefined I P (Function.update env "x" t) rubi01_03_04Rule017PolynomialOverPolynomialReduction.body)
    (hcut : S (exprValue I P (Function.update env "x" t) (.fn "Qn" (.args [(.var "x")])))) :
    ∃ (A φ : 𝕜 → 𝕜) (A' : 𝕜),
      (∀ v z : 𝕜, exprValue I P (Function.update (fun k => if k = "I1" then z else env k) "x" v) rubi01_03_04Rule017PolynomialOverPolynomialReduction.result = A v + φ v * z) ∧
      HasDerivAt A A' t ∧ HasDerivAt φ 0 t ∧
      (∀ i ∈ rubi01_03_04Rule017PolynomialOverPolynomialReduction.integrals, TermIsDefined I P (Function.update env "x" t) i.2) ∧
      (∀ z : 𝕜, TermIsDefined I P (Function.update (fun k => if k = "I1" then z else env k) "x" t) rubi01_03_04Rule017PolynomialOverPolynomialReduction.result) ∧
      ∀ i ∈ rubi01_03_04Rule017PolynomialOverPolynomialReduction.integrals, A' + φ t * exprValue I P (Function.update env "x" t) i.2 = exprValue I P (Function.update env "x" t) rubi01_03_04Rule017PolynomialOverPolynomialReduction.body := by
  simp only [rubi01_03_04Rule017PolynomialOverPolynomialReduction, List.mem_singleton, forall_eq, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents L.pow, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents L.pow, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const] at hc hF hcut ⊢
  obtain ⟨⟨s1, h1⟩, ⟨s2, h2⟩, ⟨s3, h3⟩, ⟨⟨_, eN⟩, c2⟩, ⟨⟨⟨_, _⟩, _⟩, c3⟩, ⟨⟨_, eM⟩, _⟩⟩ := hc
  obtain ⟨-, -, H⟩ := hF
  have hp := (hP _ _).1 h1
  have hq := (hP _ _).1 h2
  have hdp : ∀ v, I.ext.fnDefined "Pm" [v] := fun v => (hp.choose_spec v).1
  have hdq : ∀ v, I.ext.fnDefined "Qn" [v] := fun v => (hq.choose_spec v).1
  obtain ⟨M, KM, hM, hKM⟩ := degree_and_leading hC hX hp eM
  obtain ⟨N, KN, hN, hKN⟩ := degree_and_leading hC hX hq eN
  obtain ⟨D, hD1, hD2⟩ := polynomial_derivative hD (IsPolynomialFunction.everywhere hq) t
  dsimp only [polynomialCoefficient, polynomialDegree, Heads.derivative] at hM hKM hN hKN hD1 hD2
  have Hn := G.ne _ hcut
  simp only [hN, hKN] at c2 c3
  have hk := (hK _ _).1 h3
  have hc0 := (hasDerivAt_const t _).congr_of_eventuallyEq (.of_forall fun v => (hk v t).2)
  dsimp only at hc0
  have hA := (((G.comp hD2 hcut).const_mul KM).mul_const (N * KN)⁻¹)
  simp only [hN, hKN, hM, hKM, toInt_neg_one, zpow_neg_one] at hc0 ⊢
  refine ⟨_, _, _, fun v z => rfl, hA, hc0, ?_, ?_, ?_⟩
  · simp only [AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents L.pow, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents L.pow, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const, hdp, hdq, hD1, hD2, Filter.eventually_true, hN, hKN, hM, hKM, Hn, not_false_eq_true, and_self, or_true]
  · simp only [AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents L.pow, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents L.pow, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const, hdp, hdq, hD1, hD2, Filter.eventually_true, hN, hKN, hM, hKM, Hn, c2, c3, hS _ hcut, mul_eq_zero, or_self, not_false_eq_true, and_self, or_true, implies_true]
  · simp only [hD1, hN]
    field_simp
    ring

/-- Off the branch cut of the logarithm. -/
theorem rubi01_03_04Rule017PolynomialOverPolynomialReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_04Rule017PolynomialOverPolynomialReduction.heads rubi01_03_04Rule017PolynomialOverPolynomialReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_one_integral_near_point (n := "I1") (by decide) rfl (by simp [AllHeadsHaveMeaning, rubi01_03_04Rule017PolynomialOverPolynomialReduction.heads, isPolynomial, polynomialCoefficient, polynomialDegree, Heads.constant, Heads.derivative])
    (fun E hE => branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hcs t hF e he => by
      have L := InterpretationLaws.complexWithHeads E
      have hc := L.allConditionsHold_of_conditions hcs
      have hP := hE isPolynomial (by simp [rubi01_03_04Rule017PolynomialOverPolynomialReduction.heads]) _ rfl
      have hX := hE polynomialDegree (by simp [rubi01_03_04Rule017PolynomialOverPolynomialReduction.heads]) _ rfl
      obtain rfl := List.mem_singleton.1 he
      simp only [rubi01_03_04Rule017PolynomialOverPolynomialReduction, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents L.pow, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents L.pow, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const] at hc
      have hq := (hP _ _).1 hc.2.1.2
      refine ⟨.of_forall fun v => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_, ?_⟩
      · simp only [AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents L.pow, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents L.pow, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const]
        exact (hq.choose_spec v).1
      · refine HasNonzeroDerivativeNear.congr ?_ fun v => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1
        exact (IsPolynomialFunction.hasNonzeroDerivativeNear hX hq hc.2.2.2.1.2 t).congr fun v => by simp only [rubi01_03_04Rule017PolynomialOverPolynomialReduction, exprValue, assignmentWithIntegrals, evalArgumentsWithPowers, evalWithPowers, Function.update_self]
    ) fun E hE env hc t hF => by
    obtain ⟨A, φ, A', h1, h2, h3, h4, h5, h6⟩ := rubi01_03_04Rule017PolynomialOverPolynomialReduction_result_hasDerivAt_integrand (InterpretationLaws.complex_away_from_log_cut E) (hE isPolynomial (by simp [rubi01_03_04Rule017PolynomialOverPolynomialReduction.heads]) _ rfl) (hE polynomialCoefficient (by simp [rubi01_03_04Rule017PolynomialOverPolynomialReduction.heads]) _ rfl) (hE polynomialDegree (by simp [rubi01_03_04Rule017PolynomialOverPolynomialReduction.heads]) _ rfl) (hE Heads.constant (by simp [rubi01_03_04Rule017PolynomialOverPolynomialReduction.heads]) _ rfl) (hE Heads.derivative (by simp [rubi01_03_04Rule017PolynomialOverPolynomialReduction.heads]) _ rfl) (IsLogarithmOn.complex_away_from_log_cut E) (fun u hu => hu)
      env hc t hF.self_of_nhds.1 (hF.self_of_nhds.2 _ (.head _))
    exact ⟨A, φ, A', h1, h2, h3, h4 _ (List.mem_singleton_self _), h5, h6 _ (List.mem_singleton_self _)⟩

theorem rubi01_03_04Rule017PolynomialOverPolynomialReductionCorrected_result_hasDerivAt_integrand {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (hP : I.ext.GivesMeaning isPolynomial.sym isPolynomialMeaning)
    (hC : I.ext.GivesMeaning polynomialCoefficient.sym polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning polynomialDegree.sym polynomialDegreeMeaning)
    (hK : I.ext.GivesMeaning Heads.constant.sym Heads.constantMeaning)
    (hD : I.ext.GivesMeaning Heads.derivative.sym Heads.derivativeMeaning)
    {S : 𝕜 → Prop} (G : IsLogarithmOn (fun v => I.ln (I.fn .abs v)) S) (hS : ∀ u, S u → I.fnDefined .abs u ∧ I.lnDefined (I.fn .abs u)) (env : String → 𝕜)
    (hc : AllConditionsHold I P env rubi01_03_04Rule017PolynomialOverPolynomialReductionCorrected.conditions) (t : 𝕜) (hF : TermIsDefined I P (Function.update env "x" t) rubi01_03_04Rule017PolynomialOverPolynomialReductionCorrected.body)
    (hcut : S (exprValue I P (Function.update env "x" t) (.fn "Qn" (.args [(.var "x")])))) :
    ∃ (A φ : 𝕜 → 𝕜) (A' : 𝕜),
      (∀ v z : 𝕜, exprValue I P (Function.update (fun k => if k = "I1" then z else env k) "x" v) rubi01_03_04Rule017PolynomialOverPolynomialReductionCorrected.result = A v + φ v * z) ∧
      HasDerivAt A A' t ∧ HasDerivAt φ 0 t ∧
      (∀ i ∈ rubi01_03_04Rule017PolynomialOverPolynomialReductionCorrected.integrals, TermIsDefined I P (Function.update env "x" t) i.2) ∧
      (∀ z : 𝕜, TermIsDefined I P (Function.update (fun k => if k = "I1" then z else env k) "x" t) rubi01_03_04Rule017PolynomialOverPolynomialReductionCorrected.result) ∧
      ∀ i ∈ rubi01_03_04Rule017PolynomialOverPolynomialReductionCorrected.integrals, A' + φ t * exprValue I P (Function.update env "x" t) i.2 = exprValue I P (Function.update env "x" t) rubi01_03_04Rule017PolynomialOverPolynomialReductionCorrected.body := by
  simp only [rubi01_03_04Rule017PolynomialOverPolynomialReductionCorrected, List.mem_singleton, forall_eq, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents L.pow, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents L.pow, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const] at hc hF hcut ⊢
  obtain ⟨⟨s1, h1⟩, ⟨s2, h2⟩, ⟨s3, h3⟩, ⟨⟨_, eN⟩, c2⟩, ⟨⟨⟨_, _⟩, _⟩, c3⟩, ⟨⟨_, eM⟩, _⟩⟩ := hc
  obtain ⟨-, -, H⟩ := hF
  have hp := (hP _ _).1 h1
  have hq := (hP _ _).1 h2
  have hdp : ∀ v, I.ext.fnDefined "Pm" [v] := fun v => (hp.choose_spec v).1
  have hdq : ∀ v, I.ext.fnDefined "Qn" [v] := fun v => (hq.choose_spec v).1
  obtain ⟨M, KM, hM, hKM⟩ := degree_and_leading hC hX hp eM
  obtain ⟨N, KN, hN, hKN⟩ := degree_and_leading hC hX hq eN
  obtain ⟨D, hD1, hD2⟩ := polynomial_derivative hD (IsPolynomialFunction.everywhere hq) t
  dsimp only [polynomialCoefficient, polynomialDegree, Heads.derivative] at hM hKM hN hKN hD1 hD2
  have Hn := G.ne _ hcut
  simp only [hN, hKN] at c2 c3
  have hk := (hK _ _).1 h3
  have hc0 := (hasDerivAt_const t _).congr_of_eventuallyEq (.of_forall fun v => (hk v t).2)
  dsimp only at hc0
  have hA := (((G.comp hD2 hcut).const_mul KM).mul_const (N * KN)⁻¹)
  simp only [hN, hKN, hM, hKM, toInt_neg_one, zpow_neg_one] at hc0 ⊢
  refine ⟨_, _, _, fun v z => rfl, hA, hc0, ?_, ?_, ?_⟩
  · simp only [AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents L.pow, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents L.pow, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const, hdp, hdq, hD1, hD2, Filter.eventually_true, hN, hKN, hM, hKM, Hn, not_false_eq_true, and_self, or_true]
  · simp only [AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents L.pow, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents L.pow, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const, hdp, hdq, hD1, hD2, Filter.eventually_true, hN, hKN, hM, hKM, Hn, c2, c3, hS _ hcut, mul_eq_zero, or_self, not_false_eq_true, and_self, or_true, implies_true]
  · simp only [hD1, hN]
    field_simp
    ring

theorem rubi01_03_04Rule017PolynomialOverPolynomialReductionCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_04Rule017PolynomialOverPolynomialReductionCorrected.heads rubi01_03_04Rule017PolynomialOverPolynomialReductionCorrected .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_03_04Rule017PolynomialOverPolynomialReductionCorrected.heads, isPolynomial, polynomialCoefficient, polynomialDegree, Heads.constant, Heads.derivative], fun E hE => (InterpretationLaws.realWithHeads E).one_integral_reduction_holds fun env hc t hF => by
    obtain ⟨A, φ, A', h1, h2, h3, h4, h5, h6⟩ := rubi01_03_04Rule017PolynomialOverPolynomialReductionCorrected_result_hasDerivAt_integrand (InterpretationLaws.realWithHeads E) (hE isPolynomial (by simp [rubi01_03_04Rule017PolynomialOverPolynomialReductionCorrected.heads]) _ rfl) (hE polynomialCoefficient (by simp [rubi01_03_04Rule017PolynomialOverPolynomialReductionCorrected.heads]) _ rfl) (hE polynomialDegree (by simp [rubi01_03_04Rule017PolynomialOverPolynomialReductionCorrected.heads]) _ rfl) (hE Heads.constant (by simp [rubi01_03_04Rule017PolynomialOverPolynomialReductionCorrected.heads]) _ rfl) (hE Heads.derivative (by simp [rubi01_03_04Rule017PolynomialOverPolynomialReductionCorrected.heads]) _ rfl) (IsLogarithmOn.real_ln_abs E)
      (fun u hu => ⟨abs_defined_real E u, (ln_defined_abs_real E u).2 hu⟩) env hc t hF.self_of_nhds (by
        have hF := hF.self_of_nhds
        simp only [rubi01_03_04Rule017PolynomialOverPolynomialReductionCorrected, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents (PowerDerivativeLaws.realWithHeads E), hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents (PowerDerivativeLaws.realWithHeads E), Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const] at hF ⊢
        exact hF.2.2)
    exact ⟨A, φ, A', h1, h2, h3, h4 _ (List.mem_singleton_self _), h5, h6 _ (List.mem_singleton_self _)⟩⟩

theorem rubi01_03_04Rule019PolynomialOverPolynomialReduction_result_hasDerivAt_integrand {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (hP : I.ext.GivesMeaning isPolynomial.sym isPolynomialMeaning)
    (hC : I.ext.GivesMeaning polynomialCoefficient.sym polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning polynomialDegree.sym polynomialDegreeMeaning)
    (hD : I.ext.GivesMeaning Heads.derivative.sym Heads.derivativeMeaning)
    {S : 𝕜 → Prop} (G : IsLogarithmOn I.ln S) (hS : ∀ u, S u → I.lnDefined u) (env : String → 𝕜)
    (hc : AllConditionsHold I P env rubi01_03_04Rule019PolynomialOverPolynomialReduction.conditions) (t : 𝕜) (hF : TermIsDefined I P (Function.update env "x" t) rubi01_03_04Rule019PolynomialOverPolynomialReduction.body)
    (hcut : S (exprValue I P (Function.update env "x" t) (.fn "Qn" (.args [(.var "x")])))) :
    ∃ (A φ : 𝕜 → 𝕜) (A' : 𝕜),
      (∀ v z : 𝕜, exprValue I P (Function.update (fun k => if k = "I1" then z else env k) "x" v) rubi01_03_04Rule019PolynomialOverPolynomialReduction.result = A v + φ v * z) ∧
      HasDerivAt A A' t ∧ HasDerivAt φ 0 t ∧
      (∀ i ∈ rubi01_03_04Rule019PolynomialOverPolynomialReduction.integrals, TermIsDefined I P (Function.update env "x" t) i.2) ∧
      (∀ z : 𝕜, TermIsDefined I P (Function.update (fun k => if k = "I1" then z else env k) "x" t) rubi01_03_04Rule019PolynomialOverPolynomialReduction.result) ∧
      ∀ i ∈ rubi01_03_04Rule019PolynomialOverPolynomialReduction.integrals, A' + φ t * exprValue I P (Function.update env "x" t) i.2 = exprValue I P (Function.update env "x" t) rubi01_03_04Rule019PolynomialOverPolynomialReduction.body := by
  simp only [rubi01_03_04Rule019PolynomialOverPolynomialReduction, List.mem_singleton, forall_eq, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents L.pow, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents L.pow, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const] at hc hF hcut ⊢
  obtain ⟨⟨s1, h1⟩, ⟨s2, h2⟩, ⟨⟨_, eN⟩, c2⟩, ⟨⟨⟨_, _⟩, _⟩, c3⟩, ⟨⟨_, eM⟩, _⟩⟩ := hc
  obtain ⟨-, -, H⟩ := hF
  have hp := (hP _ _).1 h1
  have hq := (hP _ _).1 h2
  have hdp : ∀ v, I.ext.fnDefined "Pm" [v] := fun v => (hp.choose_spec v).1
  have hdq : ∀ v, I.ext.fnDefined "Qn" [v] := fun v => (hq.choose_spec v).1
  obtain ⟨M, KM, hM, hKM⟩ := degree_and_leading hC hX hp eM
  obtain ⟨N, KN, hN, hKN⟩ := degree_and_leading hC hX hq eN
  obtain ⟨D, hD1, hD2⟩ := polynomial_derivative hD (IsPolynomialFunction.everywhere hq) t
  dsimp only [polynomialCoefficient, polynomialDegree, Heads.derivative] at hM hKM hN hKN hD1 hD2
  have Hn := G.ne _ hcut
  simp only [hN, hKN] at c2 c3
  have hA := (((G.comp hD2 hcut).const_mul KM).mul_const (N * KN)⁻¹)
  simp only [hN, hKN, hM, hKM, toInt_neg_one, zpow_neg_one] at ⊢
  refine ⟨_, _, _, fun v z => rfl, hA, hasDerivAt_const t _, ?_, ?_, ?_⟩
  · simp only [AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents L.pow, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents L.pow, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const, hdp, hdq, hD1, hD2, Filter.eventually_true, hN, hKN, hM, hKM, Hn, not_false_eq_true, and_self, or_true]
  · simp only [AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents L.pow, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents L.pow, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const, hdp, hdq, hD1, hD2, Filter.eventually_true, hN, hKN, hM, hKM, Hn, c2, c3, hS _ hcut, mul_eq_zero, or_self, not_false_eq_true, and_self, or_true, implies_true]
  · simp only [hD1, hN]
    field_simp
    ring

/-- Off the branch cut of the logarithm. -/
theorem rubi01_03_04Rule019PolynomialOverPolynomialReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_04Rule019PolynomialOverPolynomialReduction.heads rubi01_03_04Rule019PolynomialOverPolynomialReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_one_integral_near_point (n := "I1") (by decide) rfl (by simp [AllHeadsHaveMeaning, rubi01_03_04Rule019PolynomialOverPolynomialReduction.heads, isPolynomial, polynomialCoefficient, polynomialDegree, Heads.derivative])
    (fun E hE => branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hcs t hF e he => by
      have L := InterpretationLaws.complexWithHeads E
      have hc := L.allConditionsHold_of_conditions hcs
      have hP := hE isPolynomial (by simp [rubi01_03_04Rule019PolynomialOverPolynomialReduction.heads]) _ rfl
      have hX := hE polynomialDegree (by simp [rubi01_03_04Rule019PolynomialOverPolynomialReduction.heads]) _ rfl
      obtain rfl := List.mem_singleton.1 he
      simp only [rubi01_03_04Rule019PolynomialOverPolynomialReduction, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents L.pow, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents L.pow, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const] at hc
      have hq := (hP _ _).1 hc.2.1.2
      refine ⟨.of_forall fun v => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_, ?_⟩
      · simp only [AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents L.pow, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents L.pow, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const]
        exact (hq.choose_spec v).1
      · refine HasNonzeroDerivativeNear.congr ?_ fun v => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1
        exact (IsPolynomialFunction.hasNonzeroDerivativeNear hX hq hc.2.2.1.2 t).congr fun v => by simp only [rubi01_03_04Rule019PolynomialOverPolynomialReduction, exprValue, assignmentWithIntegrals, evalArgumentsWithPowers, evalWithPowers, Function.update_self]
    ) fun E hE env hc t hF => by
    obtain ⟨A, φ, A', h1, h2, h3, h4, h5, h6⟩ := rubi01_03_04Rule019PolynomialOverPolynomialReduction_result_hasDerivAt_integrand (InterpretationLaws.complex_away_from_log_cut E) (hE isPolynomial (by simp [rubi01_03_04Rule019PolynomialOverPolynomialReduction.heads]) _ rfl) (hE polynomialCoefficient (by simp [rubi01_03_04Rule019PolynomialOverPolynomialReduction.heads]) _ rfl) (hE polynomialDegree (by simp [rubi01_03_04Rule019PolynomialOverPolynomialReduction.heads]) _ rfl) (hE Heads.derivative (by simp [rubi01_03_04Rule019PolynomialOverPolynomialReduction.heads]) _ rfl) (IsLogarithmOn.complex_away_from_log_cut E) (fun u hu => hu)
      env hc t hF.self_of_nhds.1 (hF.self_of_nhds.2 _ (.head _))
    exact ⟨A, φ, A', h1, h2, h3, h4 _ (List.mem_singleton_self _), h5, h6 _ (List.mem_singleton_self _)⟩

theorem rubi01_03_04Rule019PolynomialOverPolynomialReductionCorrected_result_hasDerivAt_integrand {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (hP : I.ext.GivesMeaning isPolynomial.sym isPolynomialMeaning)
    (hC : I.ext.GivesMeaning polynomialCoefficient.sym polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning polynomialDegree.sym polynomialDegreeMeaning)
    (hD : I.ext.GivesMeaning Heads.derivative.sym Heads.derivativeMeaning)
    {S : 𝕜 → Prop} (G : IsLogarithmOn (fun v => I.ln (I.fn .abs v)) S) (hS : ∀ u, S u → I.fnDefined .abs u ∧ I.lnDefined (I.fn .abs u)) (env : String → 𝕜)
    (hc : AllConditionsHold I P env rubi01_03_04Rule019PolynomialOverPolynomialReductionCorrected.conditions) (t : 𝕜) (hF : TermIsDefined I P (Function.update env "x" t) rubi01_03_04Rule019PolynomialOverPolynomialReductionCorrected.body)
    (hcut : S (exprValue I P (Function.update env "x" t) (.fn "Qn" (.args [(.var "x")])))) :
    ∃ (A φ : 𝕜 → 𝕜) (A' : 𝕜),
      (∀ v z : 𝕜, exprValue I P (Function.update (fun k => if k = "I1" then z else env k) "x" v) rubi01_03_04Rule019PolynomialOverPolynomialReductionCorrected.result = A v + φ v * z) ∧
      HasDerivAt A A' t ∧ HasDerivAt φ 0 t ∧
      (∀ i ∈ rubi01_03_04Rule019PolynomialOverPolynomialReductionCorrected.integrals, TermIsDefined I P (Function.update env "x" t) i.2) ∧
      (∀ z : 𝕜, TermIsDefined I P (Function.update (fun k => if k = "I1" then z else env k) "x" t) rubi01_03_04Rule019PolynomialOverPolynomialReductionCorrected.result) ∧
      ∀ i ∈ rubi01_03_04Rule019PolynomialOverPolynomialReductionCorrected.integrals, A' + φ t * exprValue I P (Function.update env "x" t) i.2 = exprValue I P (Function.update env "x" t) rubi01_03_04Rule019PolynomialOverPolynomialReductionCorrected.body := by
  simp only [rubi01_03_04Rule019PolynomialOverPolynomialReductionCorrected, List.mem_singleton, forall_eq, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents L.pow, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents L.pow, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const] at hc hF hcut ⊢
  obtain ⟨⟨s1, h1⟩, ⟨s2, h2⟩, ⟨⟨_, eN⟩, c2⟩, ⟨⟨⟨_, _⟩, _⟩, c3⟩, ⟨⟨_, eM⟩, _⟩⟩ := hc
  obtain ⟨-, -, H⟩ := hF
  have hp := (hP _ _).1 h1
  have hq := (hP _ _).1 h2
  have hdp : ∀ v, I.ext.fnDefined "Pm" [v] := fun v => (hp.choose_spec v).1
  have hdq : ∀ v, I.ext.fnDefined "Qn" [v] := fun v => (hq.choose_spec v).1
  obtain ⟨M, KM, hM, hKM⟩ := degree_and_leading hC hX hp eM
  obtain ⟨N, KN, hN, hKN⟩ := degree_and_leading hC hX hq eN
  obtain ⟨D, hD1, hD2⟩ := polynomial_derivative hD (IsPolynomialFunction.everywhere hq) t
  dsimp only [polynomialCoefficient, polynomialDegree, Heads.derivative] at hM hKM hN hKN hD1 hD2
  have Hn := G.ne _ hcut
  simp only [hN, hKN] at c2 c3
  have hA := (((G.comp hD2 hcut).const_mul KM).mul_const (N * KN)⁻¹)
  simp only [hN, hKN, hM, hKM, toInt_neg_one, zpow_neg_one] at ⊢
  refine ⟨_, _, _, fun v z => rfl, hA, hasDerivAt_const t _, ?_, ?_, ?_⟩
  · simp only [AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents L.pow, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents L.pow, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const, hdp, hdq, hD1, hD2, Filter.eventually_true, hN, hKN, hM, hKM, Hn, not_false_eq_true, and_self, or_true]
  · simp only [AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents L.pow, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents L.pow, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const, hdp, hdq, hD1, hD2, Filter.eventually_true, hN, hKN, hM, hKM, Hn, c2, c3, hS _ hcut, mul_eq_zero, or_self, not_false_eq_true, and_self, or_true, implies_true]
  · simp only [hD1, hN]
    field_simp
    ring

theorem rubi01_03_04Rule019PolynomialOverPolynomialReductionCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_04Rule019PolynomialOverPolynomialReductionCorrected.heads rubi01_03_04Rule019PolynomialOverPolynomialReductionCorrected .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_03_04Rule019PolynomialOverPolynomialReductionCorrected.heads, isPolynomial, polynomialCoefficient, polynomialDegree, Heads.derivative], fun E hE => (InterpretationLaws.realWithHeads E).one_integral_reduction_holds fun env hc t hF => by
    obtain ⟨A, φ, A', h1, h2, h3, h4, h5, h6⟩ := rubi01_03_04Rule019PolynomialOverPolynomialReductionCorrected_result_hasDerivAt_integrand (InterpretationLaws.realWithHeads E) (hE isPolynomial (by simp [rubi01_03_04Rule019PolynomialOverPolynomialReductionCorrected.heads]) _ rfl) (hE polynomialCoefficient (by simp [rubi01_03_04Rule019PolynomialOverPolynomialReductionCorrected.heads]) _ rfl) (hE polynomialDegree (by simp [rubi01_03_04Rule019PolynomialOverPolynomialReductionCorrected.heads]) _ rfl) (hE Heads.derivative (by simp [rubi01_03_04Rule019PolynomialOverPolynomialReductionCorrected.heads]) _ rfl) (IsLogarithmOn.real_ln_abs E)
      (fun u hu => ⟨abs_defined_real E u, (ln_defined_abs_real E u).2 hu⟩) env hc t hF.self_of_nhds (by
        have hF := hF.self_of_nhds
        simp only [rubi01_03_04Rule019PolynomialOverPolynomialReductionCorrected, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents (PowerDerivativeLaws.realWithHeads E), hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents (PowerDerivativeLaws.realWithHeads E), Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const] at hF ⊢
        exact hF.2.2)
    exact ⟨A, φ, A', h1, h2, h3, h4 _ (List.mem_singleton_self _), h5, h6 _ (List.mem_singleton_self _)⟩⟩

end OSR.Rubi
