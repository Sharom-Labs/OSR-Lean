module

public import OSR.FractionalPower.PrincipalValues.RulesWithCutConditions
public import OSR.Rubi.Chapter01.Section01_02_03_05.StatedRules001To022
public import OSR.Rubi.Chapter01.Section01_02_03_05.StatedPolynomialAbsoluteValues
public import OSR.Toolkit.CutResultLaws
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.InverseTangentSubstitution
import OSR.Toolkit.LinearCombinationPolynomials
import OSR.Toolkit.LogAbs
import OSR.Toolkit.Nonconstant
import OSR.Toolkit.PolynomialFactors
import OSR.Toolkit.PolynomialReduction
import OSR.Toolkit.QuadraticRootQuotient
import OSR.Toolkit.ReductionTwoIntegrals

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! # Rubi section 1.2.3.5: polynomials, with logarithms and inverse functions in the result -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Heads OSR.Rubi.Stated.Common Polynomial Filter Topology

theorem rubi01_02_03_05Rule012PolynomialTimesQuadraticPowerReduction_result_hasDerivAt_integrand {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (hP : I.ext.GivesMeaning isPolynomial.sym isPolynomialMeaning)
    (hC : I.ext.GivesMeaning polynomialCoefficient.sym polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning polynomialDegree.sym polynomialDegreeMeaning)
    {S : 𝕜 → Prop} (G : IsLogarithmOn I.ln S) (hS : ∀ u, S u → I.lnDefined u) (env : String → 𝕜)
    (hc : AllConditionsHold I P env rubi01_02_03_05Rule012PolynomialTimesQuadraticPowerReduction.conditions) (t : 𝕜) (hF : TermIsDefined I P (Function.update env "x" t) rubi01_02_03_05Rule012PolynomialTimesQuadraticPowerReduction.body)
    (hcut : S (exprValue I P (Function.update env "x" t) (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))) :
    ∃ (A φ : 𝕜 → 𝕜) (A' : 𝕜),
      (∀ v z : 𝕜, exprValue I P (Function.update (fun k => if k = "I1" then z else env k) "x" v) rubi01_02_03_05Rule012PolynomialTimesQuadraticPowerReduction.result = A v + φ v * z) ∧
      HasDerivAt A A' t ∧ HasDerivAt φ 0 t ∧
      (∀ i ∈ rubi01_02_03_05Rule012PolynomialTimesQuadraticPowerReduction.integrals, TermIsDefined I P (Function.update env "x" t) i.2) ∧
      (∀ z : 𝕜, TermIsDefined I P (Function.update (fun k => if k = "I1" then z else env k) "x" t) rubi01_02_03_05Rule012PolynomialTimesQuadraticPowerReduction.result) ∧
      ∀ i ∈ rubi01_02_03_05Rule012PolynomialTimesQuadraticPowerReduction.integrals, A' + φ t * exprValue I P (Function.update env "x" t) i.2 = exprValue I P (Function.update env "x" t) rubi01_02_03_05Rule012PolynomialTimesQuadraticPowerReduction.body := by
  simp only [rubi01_02_03_05Rule012PolynomialTimesQuadraticPowerReduction, List.mem_singleton, forall_eq, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const] at hc hF hcut ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨⟨s1, h1⟩, hcp, ⟨⟨_, eM⟩, _⟩⟩ := hc
  obtain ⟨-, H⟩ := hF
  have hp := (hP _ _).1 h1
  have hdp : ∀ v, I.ext.fnDefined "Pq" [v] := fun v => (hp.choose_spec v).1
  obtain ⟨M, KM, hM, hKM⟩ := degree_and_leading hC hX hp eM
  dsimp only [polynomialCoefficient, polynomialDegree] at hM hKM
  have Hn := G.ne _ hcut
  have hT : HasDerivAt (fun v => a + b * v + c * v ^ 2) (b + 2 * c * t) t := by
    refine ((((hasDerivAt_id' t).const_mul b).const_add a).fun_add ((hasDerivAt_pow 2 t).const_mul c)).congr_deriv ?_
    push_cast
    ring
  have p1 := L.shift (v := a + b * t + c * t ^ 2) (e := p + 1) (r := P.pow (a + b * t + c * t ^ 2) p * (a + b * t + c * t ^ 2)) 1 1 H (by ring)
    (by push_cast; ring) (by rw [zpow_one, zpow_one])
  have hA := (((G.comp hT hcut).const_mul (P.pow c p * KM)).mul_const (2 : 𝕜)⁻¹)
  have H2 := L.alg.ne_zero _ _ H
  simp only [hM, hKM] at ⊢
  refine ⟨_, _, _, fun v z => rfl, hA, hasDerivAt_const t _, ?_, ?_, ?_⟩
  · simp only [AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const, hdp, hM, hKM, hcp, H, p1, mul_ne_zero H2 Hn, not_false_eq_true, and_self, or_true]
  · simp only [AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const, hdp, hM, hKM, hcp, Hn, hS _ hcut, two_ne_zero, not_false_eq_true, and_self, or_true, implies_true]
  · simp only [p1]
    generalize a + b * t + c * t ^ 2 = T at *
    field_simp
    ring

/-- Off the branch cut of the logarithm. -/
theorem rubi01_02_03_05Rule012PolynomialTimesQuadraticPowerReduction_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_03_05Rule012PolynomialTimesQuadraticPowerReduction.heads rubi01_02_03_05Rule012PolynomialTimesQuadraticPowerReduction .complex :=
  holdsOffAllCutsWithHeads_awayFromBranchCuts_one_integral_near_point (n := "I1") (by decide) rfl (by simp [AllHeadsHaveMeaning, rubi01_02_03_05Rule012PolynomialTimesQuadraticPowerReduction.heads, isPolynomial, polynomialCoefficient, polynomialDegree])
    (fun E hE => branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hcs t hF e he => by
      have L := InterpretationLaws.complexWithHeads E
      have hc := L.allConditionsHold_of_conditions hcs
      have hP := hE isPolynomial (by simp [rubi01_02_03_05Rule012PolynomialTimesQuadraticPowerReduction.heads]) _ rfl
      have hX := hE polynomialDegree (by simp [rubi01_02_03_05Rule012PolynomialTimesQuadraticPowerReduction.heads]) _ rfl
      obtain rfl := List.mem_singleton.1 he
      have hc0 : env "c" ≠ 0 := by
        simp only [rubi01_02_03_05Rule012PolynomialTimesQuadraticPowerReduction, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const] at hc
        exact L.pow.ne_zero _ _ hc.2.1
      refine ⟨.of_forall fun v => ?_, ?_⟩
      · simp only [DefinedWithPowers, true_and, and_true]
        exact .inl ⟨rfl, 2, by simp [evalWithPowers], fun h => by omega⟩
      · refine HasNonzeroDerivativeNear.congr ?_ fun v => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1
        exact (hasNonzeroDerivativeNear_polynomial (p := C (env "c") * X ^ 2 + C (env "b") * X + C (env "a")) (by rw [natDegree_quadratic hc0]; decide) t).congr fun v => by simp only [rubi01_02_03_05Rule012PolynomialTimesQuadraticPowerReduction, exprValue, Function.update_self, Function.update_of_ne, ne_eq, String.reduceEq, not_false_eq_true, zpow_ofNat]; simp; ring
    ) fun E hE env hc t hF => by
    obtain ⟨A, φ, A', h1, h2, h3, h4, h5, h6⟩ := rubi01_02_03_05Rule012PolynomialTimesQuadraticPowerReduction_result_hasDerivAt_integrand (InterpretationLaws.complex_away_from_log_cut E) (hE isPolynomial (by simp [rubi01_02_03_05Rule012PolynomialTimesQuadraticPowerReduction.heads]) _ rfl) (hE polynomialCoefficient (by simp [rubi01_02_03_05Rule012PolynomialTimesQuadraticPowerReduction.heads]) _ rfl) (hE polynomialDegree (by simp [rubi01_02_03_05Rule012PolynomialTimesQuadraticPowerReduction.heads]) _ rfl) (IsLogarithmOn.complex_away_from_log_cut E) (fun u hu => hu)
      env hc t hF.self_of_nhds.1 (hF.self_of_nhds.2 _ (.head _))
    exact ⟨A, φ, A', h1, h2, h3, h4 _ (List.mem_singleton_self _), h5, h6 _ (List.mem_singleton_self _)⟩

open OSR.Calculus in
/-- `rubi01_02_03_05Rule012PolynomialTimesQuadraticPowerReduction`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi01_02_03_05Rule012PolynomialTimesQuadraticPowerReductionWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi01_02_03_05Rule012PolynomialTimesQuadraticPowerReduction.withConstantsOffCut with id := "integration.rubi01_02_03_05Rule012PolynomialTimesQuadraticPowerReductionWithConstantsOffCut" }

/-- The heads of `rubi01_02_03_05Rule012PolynomialTimesQuadraticPowerReductionWithConstantsOffCut`. -/
noncomputable def rubi01_02_03_05Rule012PolynomialTimesQuadraticPowerReductionWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi01_02_03_05Rule012PolynomialTimesQuadraticPowerReduction.heads

theorem rubi01_02_03_05Rule012PolynomialTimesQuadraticPowerReductionWithConstantsOffCut_holds_complex : OSR.Rubi.rubi01_02_03_05Rule012PolynomialTimesQuadraticPowerReductionWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi01_02_03_05Rule012PolynomialTimesQuadraticPowerReductionWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi01_02_03_05Rule012PolynomialTimesQuadraticPowerReduction.heads] <;> decide) rubi01_02_03_05Rule012PolynomialTimesQuadraticPowerReduction_holds_off_all_cuts

theorem rubi01_02_03_05Rule012PolynomialTimesQuadraticPowerReductionCorrected_result_hasDerivAt_integrand {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (hP : I.ext.GivesMeaning isPolynomial.sym isPolynomialMeaning)
    (hC : I.ext.GivesMeaning polynomialCoefficient.sym polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning polynomialDegree.sym polynomialDegreeMeaning)
    {S : 𝕜 → Prop} (G : IsLogarithmOn (fun v => I.ln (I.fn .abs v)) S) (hS : ∀ u, S u → I.fnDefined .abs u ∧ I.lnDefined (I.fn .abs u)) (env : String → 𝕜)
    (hc : AllConditionsHold I P env rubi01_02_03_05Rule012PolynomialTimesQuadraticPowerReductionCorrected.conditions) (t : 𝕜) (hF : TermIsDefined I P (Function.update env "x" t) rubi01_02_03_05Rule012PolynomialTimesQuadraticPowerReductionCorrected.body)
    (hcut : S (exprValue I P (Function.update env "x" t) (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))) :
    ∃ (A φ : 𝕜 → 𝕜) (A' : 𝕜),
      (∀ v z : 𝕜, exprValue I P (Function.update (fun k => if k = "I1" then z else env k) "x" v) rubi01_02_03_05Rule012PolynomialTimesQuadraticPowerReductionCorrected.result = A v + φ v * z) ∧
      HasDerivAt A A' t ∧ HasDerivAt φ 0 t ∧
      (∀ i ∈ rubi01_02_03_05Rule012PolynomialTimesQuadraticPowerReductionCorrected.integrals, TermIsDefined I P (Function.update env "x" t) i.2) ∧
      (∀ z : 𝕜, TermIsDefined I P (Function.update (fun k => if k = "I1" then z else env k) "x" t) rubi01_02_03_05Rule012PolynomialTimesQuadraticPowerReductionCorrected.result) ∧
      ∀ i ∈ rubi01_02_03_05Rule012PolynomialTimesQuadraticPowerReductionCorrected.integrals, A' + φ t * exprValue I P (Function.update env "x" t) i.2 = exprValue I P (Function.update env "x" t) rubi01_02_03_05Rule012PolynomialTimesQuadraticPowerReductionCorrected.body := by
  simp only [rubi01_02_03_05Rule012PolynomialTimesQuadraticPowerReductionCorrected, List.mem_singleton, forall_eq, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const] at hc hF hcut ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨⟨s1, h1⟩, hcp, ⟨⟨_, eM⟩, _⟩⟩ := hc
  obtain ⟨-, H⟩ := hF
  have hp := (hP _ _).1 h1
  have hdp : ∀ v, I.ext.fnDefined "Pq" [v] := fun v => (hp.choose_spec v).1
  obtain ⟨M, KM, hM, hKM⟩ := degree_and_leading hC hX hp eM
  dsimp only [polynomialCoefficient, polynomialDegree] at hM hKM
  have Hn := G.ne _ hcut
  have hT : HasDerivAt (fun v => a + b * v + c * v ^ 2) (b + 2 * c * t) t := by
    refine ((((hasDerivAt_id' t).const_mul b).const_add a).fun_add ((hasDerivAt_pow 2 t).const_mul c)).congr_deriv ?_
    push_cast
    ring
  have p1 := L.shift (v := a + b * t + c * t ^ 2) (e := p + 1) (r := P.pow (a + b * t + c * t ^ 2) p * (a + b * t + c * t ^ 2)) 1 1 H (by ring)
    (by push_cast; ring) (by rw [zpow_one, zpow_one])
  have hA := (((G.comp hT hcut).const_mul (P.pow c p * KM)).mul_const (2 : 𝕜)⁻¹)
  have H2 := L.alg.ne_zero _ _ H
  simp only [hM, hKM] at ⊢
  refine ⟨_, _, _, fun v z => rfl, hA, hasDerivAt_const t _, ?_, ?_, ?_⟩
  · simp only [AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const, hdp, hM, hKM, hcp, H, p1, mul_ne_zero H2 Hn, not_false_eq_true, and_self, or_true]
  · simp only [AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const, hdp, hM, hKM, hcp, Hn, hS _ hcut, two_ne_zero, not_false_eq_true, and_self, or_true, implies_true]
  · simp only [p1]
    generalize a + b * t + c * t ^ 2 = T at *
    field_simp
    ring

theorem rubi01_02_03_05Rule012PolynomialTimesQuadraticPowerReductionCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_05Rule012PolynomialTimesQuadraticPowerReductionCorrected.heads rubi01_02_03_05Rule012PolynomialTimesQuadraticPowerReductionCorrected .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_05Rule012PolynomialTimesQuadraticPowerReductionCorrected.heads, isPolynomial, polynomialCoefficient, polynomialDegree], fun E hE => (InterpretationLaws.realWithHeads E).one_integral_reduction_holds fun env hc t hF => by
    obtain ⟨A, φ, A', h1, h2, h3, h4, h5, h6⟩ := rubi01_02_03_05Rule012PolynomialTimesQuadraticPowerReductionCorrected_result_hasDerivAt_integrand (InterpretationLaws.realWithHeads E) (hE isPolynomial (by simp [rubi01_02_03_05Rule012PolynomialTimesQuadraticPowerReductionCorrected.heads]) _ rfl) (hE polynomialCoefficient (by simp [rubi01_02_03_05Rule012PolynomialTimesQuadraticPowerReductionCorrected.heads]) _ rfl) (hE polynomialDegree (by simp [rubi01_02_03_05Rule012PolynomialTimesQuadraticPowerReductionCorrected.heads]) _ rfl) (IsLogarithmOn.real_ln_abs E)
      (fun u hu => ⟨abs_defined_real E u, (ln_defined_abs_real E u).2 hu⟩) env hc t hF.self_of_nhds (by
        have hF := hF.self_of_nhds
        simp only [rubi01_02_03_05Rule012PolynomialTimesQuadraticPowerReductionCorrected, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const] at hF ⊢
        exact (InterpretationLaws.realWithHeads E).pow.ne_zero _ _ hF.2)
    exact ⟨A, φ, A', h1, h2, h3, h4 _ (List.mem_singleton_self _), h5, h6 _ (List.mem_singleton_self _)⟩⟩

theorem Section01_02_03_05.one_sub_ne_zero_of_sq_ne_one {𝕜 : Type} [Field 𝕜] {w : 𝕜} (h : 1 - w ^ 2 ≠ 0) : 1 + -1 * w ≠ 0 := fun e =>
  h (by linear_combination (1 + w) * e)

theorem Section01_02_03_05.one_add_div_one_sub_ne_zero {𝕜 : Type} [Field 𝕜] {w : 𝕜} (h : 1 - w ^ 2 ≠ 0) : (1 + w) * (1 + -1 * w)⁻¹ ≠ 0 :=
  mul_ne_zero (fun e => h (by linear_combination (1 - w) * e)) (inv_ne_zero (one_sub_ne_zero_of_sq_ne_one h))

theorem rubi01_02_03_05Rule013PolynomialTimesQuadraticPowerReduction_result_hasDerivAt_integrand {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (hP : I.ext.GivesMeaning isPolynomial.sym isPolynomialMeaning) (hC : I.ext.GivesMeaning polynomialCoefficient.sym polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning polynomialDegree.sym polynomialDegreeMeaning) (ic : InverseFunctionDerivativeLaws I)
    (hr : ∀ u p : 𝕜, (¬∃ k : ℤ, p = k) → P.powDefined u p → I.rootDefined u 2) (env : String → 𝕜)
    (hc : AllConditionsHold I P env rubi01_02_03_05Rule013PolynomialTimesQuadraticPowerReduction.conditions) (t : 𝕜) (hF : TermIsDefined I P (Function.update env "x" t) rubi01_02_03_05Rule013PolynomialTimesQuadraticPowerReduction.body)
    (hg : ∀ w : 𝕜, w = (env "b" + 2 * env "c" * t) * (2 * I.root (env "c") 2 * I.root (env "a" + env "b" * t + env "c" * t ^ 2) 2)⁻¹ →
      1 - w ^ 2 ≠ 0 → (I.fnDefined .arctanh w) ∧ HasDerivAt (I.fn .arctanh) (1 - w ^ 2)⁻¹ w) :
    ∃ (A φ : 𝕜 → 𝕜) (A' : 𝕜),
      (∀ v z : 𝕜, exprValue I P (Function.update (fun k => if k = "I1" then z else env k) "x" v) rubi01_02_03_05Rule013PolynomialTimesQuadraticPowerReduction.result = A v + φ v * z) ∧
      HasDerivAt A A' t ∧ HasDerivAt φ 0 t ∧
      (∀ i ∈ rubi01_02_03_05Rule013PolynomialTimesQuadraticPowerReduction.integrals, TermIsDefined I P (Function.update env "x" t) i.2) ∧
      (∀ z : 𝕜, TermIsDefined I P (Function.update (fun k => if k = "I1" then z else env k) "x" t) rubi01_02_03_05Rule013PolynomialTimesQuadraticPowerReduction.result) ∧
      ∀ i ∈ rubi01_02_03_05Rule013PolynomialTimesQuadraticPowerReduction.integrals, A' + φ t * exprValue I P (Function.update env "x" t) i.2 = exprValue I P (Function.update env "x" t) rubi01_02_03_05Rule013PolynomialTimesQuadraticPowerReduction.body := by
  simp only [rubi01_02_03_05Rule013PolynomialTimesQuadraticPowerReduction, List.mem_singleton, forall_eq, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨⟨s1, h1⟩, np, hbc, hcp, ⟨⟨_, eM⟩, _⟩⟩ := hc
  obtain ⟨-, H⟩ := hF
  have hp := (hP _ _).1 h1
  have hdp : ∀ v, I.ext.fnDefined "Pq" [v] := fun v => (hp.choose_spec v).1
  obtain ⟨M, KM, hM, hKM⟩ := degree_and_leading hC hX hp eM
  dsimp only [polynomialCoefficient, polynomialDegree] at hM hKM
  have r1 := hr _ _ np hcp
  have r2 := hr _ _ np H
  obtain ⟨c1, c2, c3⟩ := L.pow_add_half hcp r1
  obtain ⟨t1, t2, t3⟩ := L.pow_add_half H r2
  have hT := L.pow.ne_zero _ _ H
  have hc0 : c ≠ 0 := L.pow.ne_zero _ _ hcp
  have H2 := L.alg.ne_zero _ _ H
  have H3 := L.alg.ne_zero _ _ t1
  obtain ⟨q1, q2⟩ := InverseFunctionDerivativeLaws.hasDerivAt_quadratic_root_quotient ic (a := a) (b := b) (c := c) (s := 1) (t := t) (by norm_num) hc0 (by rwa [one_mul]) r2 hT
  simp only [one_mul] at q1 q2
  have q3 : 1 - ((b + 2 * c * t) * (2 * I.root (c) 2 * I.root (a + b * t + c * t ^ 2) 2)⁻¹) ^ 2 ≠ 0 := by
    rw [q1]
    exact mul_ne_zero (fun h => hbc (by linear_combination -h)) (inv_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hc0) hT))
  obtain ⟨g1, g2⟩ := hg _ rfl q3
  have hA := (HasDerivAt.comp t g2 q2).const_mul (P.pow c p * KM)
  simp only [hM, hKM] at ⊢
  refine ⟨_, fun _ => 1, _, fun v z => (by rw [one_mul]; rfl), hA, hasDerivAt_const t _, ?_, ?_, ?_⟩
  · simp only [AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const, hdp, hM, hKM, H, c1, t1, H3, not_false_eq_true, and_self, or_true]
  · have h2 : 2 * I.root (c) 2 * I.root (a + b * t + c * t ^ 2) 2 ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero c3) t3
    simp only [AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const, hdp, hM, hKM, hcp, r1, r2, h2, g1, two_ne_zero, not_false_eq_true, and_self, or_true, implies_true]
  · simp only [c2, t2]
    generalize (1 - ((b + 2 * c * t) * (2 * I.root (c) 2 * I.root (a + b * t + c * t ^ 2) 2)⁻¹) ^ 2) = Q at *
    generalize I.root (c) 2 = S at *
    generalize I.root (a + b * t + c * t ^ 2) 2 = R at *
    generalize P.pow (a + b * t + c * t ^ 2) p = Y at *
    field_simp
    ring

/-- Off the branch cut of the inverse hyperbolic tangent. -/
theorem rubi01_02_03_05Rule013PolynomialTimesQuadraticPowerReduction_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_03_05Rule013PolynomialTimesQuadraticPowerReduction.heads rubi01_02_03_05Rule013PolynomialTimesQuadraticPowerReduction .complex :=
  holdsOffAllCutsWithHeads_awayFromBranchCuts_one_integral_near_point (n := "I1") (by decide) rfl (by simp [AllHeadsHaveMeaning, rubi01_02_03_05Rule013PolynomialTimesQuadraticPowerReduction.heads, isPolynomial, polynomialCoefficient, polynomialDegree])
    (fun E hE => branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hcs t hF e he => by
      obtain rfl := List.mem_singleton.1 he
      have L := InterpretationLaws.complexWithHeads E
      have hc := L.allConditionsHold_of_conditions hcs
      have hF' := hF.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hv
      clear hF
      simp only [rubi01_02_03_05Rule013PolynomialTimesQuadraticPowerReduction, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const] at hc hF'
      obtain ⟨-, np, hbc, hcp, -⟩ := hc
      have r1 := complex_root_defined_of_power np hcp
      have c3 := (L.pow_add_half hcp r1).2.2
      have hc0 : env "c" ≠ 0 := L.pow.ne_zero _ _ hcp
      have h2 := hF'.mono fun v hv => And.intro (complex_root_defined_of_power np hv.2) (L.pow.ne_zero _ _ hv.2)
      refine ⟨h2.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_, ?_⟩
      · have h3 := mul_ne_zero (mul_ne_zero two_ne_zero c3) (L.root_ne_zero hv.1 hv.2)
        simp only [rubi01_02_03_05Rule013PolynomialTimesQuadraticPowerReduction, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const, r1, hv.1, h3, not_false_eq_true, and_self, or_true]
      · refine HasNonzeroDerivativeNear.congr (hasNonzeroDerivativeNear_quadratic_root_quotient (E := E) (a := env "a") (b := env "b") (c := env "c") (s := 1)
          (by norm_num) hc0 (fun h => hbc (by linear_combination -h)) (by rwa [one_mul]) h2) fun v => ?_
        rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
        simp only [rubi01_02_03_05Rule013PolynomialTimesQuadraticPowerReduction, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const]
        rw [one_mul (env "c")]; ring) fun E hE env hc t hF => by
    have hcut := hF.self_of_nhds.2 _ (.head _)
    simp only [rubi01_02_03_05Rule013PolynomialTimesQuadraticPowerReduction, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const] at hcut
    rw [show ∀ z : ℂ, 1 + -1 * z ^ 2 = 1 - z ^ 2 from fun z => by ring] at hcut
    obtain ⟨A, φ, A', h1, h2, h3, h4, h5, h6⟩ := rubi01_02_03_05Rule013PolynomialTimesQuadraticPowerReduction_result_hasDerivAt_integrand (InterpretationLaws.complex_away_from_log_cut E) (hE isPolynomial (by simp [rubi01_02_03_05Rule013PolynomialTimesQuadraticPowerReduction.heads]) _ rfl) (hE polynomialCoefficient (by simp [rubi01_02_03_05Rule013PolynomialTimesQuadraticPowerReduction.heads]) _ rfl) (hE polynomialDegree (by simp [rubi01_02_03_05Rule013PolynomialTimesQuadraticPowerReduction.heads]) _ rfl) (inverseFunctionDerivativeLaws_complexAwayFromLogCut E)
      (fun u p h1 h2 => complex_root_defined_of_power (E := E) h1 h2) env hc t hF.self_of_nhds.1 (fun w e _ => have h := arctanh_defined_of_one_sub_sq (E := E) (z := w) (by rw [e]; exact hcut); ⟨h, (inverseFunctionDerivativeLaws_complexAwayFromLogCut E).arctanh w h⟩)
    exact ⟨A, φ, A', h1, h2, h3, h4 _ (List.mem_singleton_self _), h5, h6 _ (List.mem_singleton_self _)⟩

theorem rubi01_02_03_05Rule013PolynomialTimesQuadraticPowerReductionCorrected_result_hasDerivAt_integrand {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (hP : I.ext.GivesMeaning isPolynomial.sym isPolynomialMeaning) (hC : I.ext.GivesMeaning polynomialCoefficient.sym polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning polynomialDegree.sym polynomialDegreeMeaning) (ic : InverseFunctionDerivativeLaws I)
    (hr : ∀ u p : 𝕜, (¬∃ k : ℤ, p = k) → P.powDefined u p → I.rootDefined u 2) (env : String → 𝕜)
    (hc : AllConditionsHold I P env rubi01_02_03_05Rule013PolynomialTimesQuadraticPowerReductionCorrected.conditions) (t : 𝕜) (hF : TermIsDefined I P (Function.update env "x" t) rubi01_02_03_05Rule013PolynomialTimesQuadraticPowerReductionCorrected.body)
    (hg : ∀ w : 𝕜, w = (env "b" + 2 * env "c" * t) * (2 * I.root (env "c") 2 * I.root (env "a" + env "b" * t + env "c" * t ^ 2) 2)⁻¹ →
      1 - w ^ 2 ≠ 0 → (I.fnDefined .abs ((1 + w) * (1 + -1 * w)⁻¹) ∧ I.lnDefined (I.fn .abs ((1 + w) * (1 + -1 * w)⁻¹))) ∧ HasDerivAt (fun w => 2⁻¹ * I.ln (I.fn .abs ((1 + w) * (1 + -1 * w)⁻¹))) (1 - w ^ 2)⁻¹ w) :
    ∃ (A φ : 𝕜 → 𝕜) (A' : 𝕜),
      (∀ v z : 𝕜, exprValue I P (Function.update (fun k => if k = "I1" then z else env k) "x" v) rubi01_02_03_05Rule013PolynomialTimesQuadraticPowerReductionCorrected.result = A v + φ v * z) ∧
      HasDerivAt A A' t ∧ HasDerivAt φ 0 t ∧
      (∀ i ∈ rubi01_02_03_05Rule013PolynomialTimesQuadraticPowerReductionCorrected.integrals, TermIsDefined I P (Function.update env "x" t) i.2) ∧
      (∀ z : 𝕜, TermIsDefined I P (Function.update (fun k => if k = "I1" then z else env k) "x" t) rubi01_02_03_05Rule013PolynomialTimesQuadraticPowerReductionCorrected.result) ∧
      ∀ i ∈ rubi01_02_03_05Rule013PolynomialTimesQuadraticPowerReductionCorrected.integrals, A' + φ t * exprValue I P (Function.update env "x" t) i.2 = exprValue I P (Function.update env "x" t) rubi01_02_03_05Rule013PolynomialTimesQuadraticPowerReductionCorrected.body := by
  simp only [rubi01_02_03_05Rule013PolynomialTimesQuadraticPowerReductionCorrected, List.mem_singleton, forall_eq, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨⟨s1, h1⟩, np, hbc, hcp, ⟨⟨_, eM⟩, _⟩⟩ := hc
  obtain ⟨-, H⟩ := hF
  have hp := (hP _ _).1 h1
  have hdp : ∀ v, I.ext.fnDefined "Pq" [v] := fun v => (hp.choose_spec v).1
  obtain ⟨M, KM, hM, hKM⟩ := degree_and_leading hC hX hp eM
  dsimp only [polynomialCoefficient, polynomialDegree] at hM hKM
  have r1 := hr _ _ np hcp
  have r2 := hr _ _ np H
  obtain ⟨c1, c2, c3⟩ := L.pow_add_half hcp r1
  obtain ⟨t1, t2, t3⟩ := L.pow_add_half H r2
  have hT := L.pow.ne_zero _ _ H
  have hc0 : c ≠ 0 := L.pow.ne_zero _ _ hcp
  have H2 := L.alg.ne_zero _ _ H
  have H3 := L.alg.ne_zero _ _ t1
  obtain ⟨q1, q2⟩ := InverseFunctionDerivativeLaws.hasDerivAt_quadratic_root_quotient ic (a := a) (b := b) (c := c) (s := 1) (t := t) (by norm_num) hc0 (by rwa [one_mul]) r2 hT
  simp only [one_mul] at q1 q2
  have q3 : 1 - ((b + 2 * c * t) * (2 * I.root (c) 2 * I.root (a + b * t + c * t ^ 2) 2)⁻¹) ^ 2 ≠ 0 := by
    rw [q1]
    exact mul_ne_zero (fun h => hbc (by linear_combination -h)) (inv_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hc0) hT))
  obtain ⟨g1, g2⟩ := hg _ rfl q3
  have hA := (HasDerivAt.comp t g2 q2).const_mul (P.pow c p * KM)
  simp only [hM, hKM] at ⊢
  refine ⟨_, fun _ => 1, _, fun v z => (by rw [one_mul]; rfl), hA, hasDerivAt_const t _, ?_, ?_, ?_⟩
  · simp only [AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const, hdp, hM, hKM, H, c1, t1, H3, not_false_eq_true, and_self, or_true]
  · have h2 : 2 * I.root (c) 2 * I.root (a + b * t + c * t ^ 2) 2 ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero c3) t3
    simp only [AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const, hdp, hM, hKM, hcp, r1, r2, h2, g1, Section01_02_03_05.one_sub_ne_zero_of_sq_ne_one q3, two_ne_zero, not_false_eq_true, and_self, or_true, implies_true]
  · simp only [c2, t2]
    generalize (1 - ((b + 2 * c * t) * (2 * I.root (c) 2 * I.root (a + b * t + c * t ^ 2) 2)⁻¹) ^ 2) = Q at *
    generalize I.root (c) 2 = S at *
    generalize I.root (a + b * t + c * t ^ 2) 2 = R at *
    generalize P.pow (a + b * t + c * t ^ 2) p = Y at *
    field_simp
    ring

theorem rubi01_02_03_05Rule013PolynomialTimesQuadraticPowerReductionCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_05Rule013PolynomialTimesQuadraticPowerReductionCorrected.heads rubi01_02_03_05Rule013PolynomialTimesQuadraticPowerReductionCorrected .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_05Rule013PolynomialTimesQuadraticPowerReductionCorrected.heads, isPolynomial, polynomialCoefficient, polynomialDegree], fun E hE => (InterpretationLaws.realWithHeads E).one_integral_reduction_holds fun env hc t hF => by
    obtain ⟨A, φ, A', h1, h2, h3, h4, h5, h6⟩ := rubi01_02_03_05Rule013PolynomialTimesQuadraticPowerReductionCorrected_result_hasDerivAt_integrand (InterpretationLaws.realWithHeads E) (hE isPolynomial (by simp [rubi01_02_03_05Rule013PolynomialTimesQuadraticPowerReductionCorrected.heads]) _ rfl) (hE polynomialCoefficient (by simp [rubi01_02_03_05Rule013PolynomialTimesQuadraticPowerReductionCorrected.heads]) _ rfl) (hE polynomialDegree (by simp [rubi01_02_03_05Rule013PolynomialTimesQuadraticPowerReductionCorrected.heads]) _ rfl) (InverseFunctionDerivativeLaws.real_with_heads E)
      (fun u p h1 h2 => real_root_defined_of_power h1 h2) env hc t hF.self_of_nhds (fun w _ hw => ⟨⟨abs_defined_real E _, (ln_defined_abs_real E _).2 (Section01_02_03_05.one_add_div_one_sub_ne_zero hw)⟩, hasDerivAt_half_ln_abs_one_add_div_one_sub hw⟩)
    exact ⟨A, φ, A', h1, h2, h3, h4 _ (List.mem_singleton_self _), h5, h6 _ (List.mem_singleton_self _)⟩⟩

theorem rubi01_02_03_05Rule014PolynomialTimesQuadraticPowerReduction_result_hasDerivAt_integrand {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (hP : I.ext.GivesMeaning isPolynomial.sym isPolynomialMeaning) (hC : I.ext.GivesMeaning polynomialCoefficient.sym polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning polynomialDegree.sym polynomialDegreeMeaning) (ic : InverseFunctionDerivativeLaws I)
    (hr : ∀ u p : 𝕜, (¬∃ k : ℤ, p = k) → P.powDefined u p → I.rootDefined u 2) (env : String → 𝕜)
    (hc : AllConditionsHold I P env rubi01_02_03_05Rule014PolynomialTimesQuadraticPowerReduction.conditions) (t : 𝕜) (hF : TermIsDefined I P (Function.update env "x" t) rubi01_02_03_05Rule014PolynomialTimesQuadraticPowerReduction.body)
    (hg : ∀ w : 𝕜, w = (env "b" + 2 * env "c" * t) * (2 * I.root (-1 * env "c") 2 * I.root (env "a" + env "b" * t + env "c" * t ^ 2) 2)⁻¹ →
      1 + w ^ 2 ≠ 0 → (I.arctanDefined w) ∧ HasDerivAt I.arctan (1 + w ^ 2)⁻¹ w) :
    ∃ (A φ : 𝕜 → 𝕜) (A' : 𝕜),
      (∀ v z : 𝕜, exprValue I P (Function.update (fun k => if k = "I1" then z else env k) "x" v) rubi01_02_03_05Rule014PolynomialTimesQuadraticPowerReduction.result = A v + φ v * z) ∧
      HasDerivAt A A' t ∧ HasDerivAt φ 0 t ∧
      (∀ i ∈ rubi01_02_03_05Rule014PolynomialTimesQuadraticPowerReduction.integrals, TermIsDefined I P (Function.update env "x" t) i.2) ∧
      (∀ z : 𝕜, TermIsDefined I P (Function.update (fun k => if k = "I1" then z else env k) "x" t) rubi01_02_03_05Rule014PolynomialTimesQuadraticPowerReduction.result) ∧
      ∀ i ∈ rubi01_02_03_05Rule014PolynomialTimesQuadraticPowerReduction.integrals, A' + φ t * exprValue I P (Function.update env "x" t) i.2 = exprValue I P (Function.update env "x" t) rubi01_02_03_05Rule014PolynomialTimesQuadraticPowerReduction.body := by
  simp only [rubi01_02_03_05Rule014PolynomialTimesQuadraticPowerReduction, List.mem_singleton, forall_eq, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨⟨s1, h1⟩, np, hbc, hcp, ⟨⟨_, eM⟩, _⟩⟩ := hc
  obtain ⟨-, H⟩ := hF
  have hp := (hP _ _).1 h1
  have hdp : ∀ v, I.ext.fnDefined "Pq" [v] := fun v => (hp.choose_spec v).1
  obtain ⟨M, KM, hM, hKM⟩ := degree_and_leading hC hX hp eM
  dsimp only [polynomialCoefficient, polynomialDegree] at hM hKM
  have r1 := hr _ _ np hcp
  have r2 := hr _ _ np H
  obtain ⟨c1, c2, c3⟩ := L.pow_add_half hcp r1
  obtain ⟨t1, t2, t3⟩ := L.pow_add_half H r2
  have hT := L.pow.ne_zero _ _ H
  have hc0 : c ≠ 0 := fun h => L.pow.ne_zero _ _ hcp (by rw [h, mul_zero])
  have H2 := L.alg.ne_zero _ _ H
  have H3 := L.alg.ne_zero _ _ t1
  obtain ⟨q1, q2⟩ := InverseFunctionDerivativeLaws.hasDerivAt_quadratic_root_quotient ic (a := a) (b := b) (c := c) (s := -1) (t := t) (by norm_num) hc0 r1 r2 hT
  have q3 : 1 - -1 * ((b + 2 * c * t) * (2 * I.root (-1 * c) 2 * I.root (a + b * t + c * t ^ 2) 2)⁻¹) ^ 2 ≠ 0 := by
    rw [q1]
    exact mul_ne_zero (fun h => hbc (by linear_combination -h)) (inv_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hc0) hT))
  rw [show 1 - -1 * ((b + 2 * c * t) * (2 * I.root (-1 * c) 2 * I.root (a + b * t + c * t ^ 2) 2)⁻¹) ^ 2 = 1 + ((b + 2 * c * t) * (2 * I.root (-1 * c) 2 * I.root (a + b * t + c * t ^ 2) 2)⁻¹) ^ 2 by ring] at q2 q3
  obtain ⟨g1, g2⟩ := hg _ rfl q3
  have hA := (HasDerivAt.comp t g2 q2).const_mul (-1 * P.pow (-1 * c) p * KM)
  simp only [hM, hKM] at ⊢
  refine ⟨_, fun _ => 1, _, fun v z => (by rw [one_mul]; rfl), hA, hasDerivAt_const t _, ?_, ?_, ?_⟩
  · simp only [AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const, hdp, hM, hKM, H, c1, t1, H3, not_false_eq_true, and_self, or_true]
  · have h2 : 2 * I.root (-1 * c) 2 * I.root (a + b * t + c * t ^ 2) 2 ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero c3) t3
    simp only [AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const, hdp, hM, hKM, hcp, r1, r2, h2, g1, two_ne_zero, not_false_eq_true, and_self, or_true, implies_true]
  · simp only [c2, t2]
    generalize (1 + ((b + 2 * c * t) * (2 * I.root (-1 * c) 2 * I.root (a + b * t + c * t ^ 2) 2)⁻¹) ^ 2) = Q at *
    generalize I.root (-1 * c) 2 = S at *
    generalize I.root (a + b * t + c * t ^ 2) 2 = R at *
    generalize P.pow (a + b * t + c * t ^ 2) p = Y at *
    field_simp
    ring

theorem rubi01_02_03_05Rule014PolynomialTimesQuadraticPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_05Rule014PolynomialTimesQuadraticPowerReduction.heads rubi01_02_03_05Rule014PolynomialTimesQuadraticPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_05Rule014PolynomialTimesQuadraticPowerReduction.heads, isPolynomial, polynomialCoefficient, polynomialDegree], fun E hE => (InterpretationLaws.realWithHeads E).one_integral_reduction_holds fun env hc t hF => by
    obtain ⟨A, φ, A', h1, h2, h3, h4, h5, h6⟩ := rubi01_02_03_05Rule014PolynomialTimesQuadraticPowerReduction_result_hasDerivAt_integrand (InterpretationLaws.realWithHeads E) (hE isPolynomial (by simp [rubi01_02_03_05Rule014PolynomialTimesQuadraticPowerReduction.heads]) _ rfl) (hE polynomialCoefficient (by simp [rubi01_02_03_05Rule014PolynomialTimesQuadraticPowerReduction.heads]) _ rfl) (hE polynomialDegree (by simp [rubi01_02_03_05Rule014PolynomialTimesQuadraticPowerReduction.heads]) _ rfl) (InverseFunctionDerivativeLaws.real_with_heads E)
      (fun u p h1 h2 => real_root_defined_of_power h1 h2) env hc t hF.self_of_nhds (fun w _ hw => ⟨trivial, (ArctanDerivativeLaws.real_with_heads E).arctan w trivial⟩)
    exact ⟨A, φ, A', h1, h2, h3, h4 _ (List.mem_singleton_self _), h5, h6 _ (List.mem_singleton_self _)⟩⟩

/-- Off the branch cut of the arctangent. -/
theorem rubi01_02_03_05Rule014PolynomialTimesQuadraticPowerReduction_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_03_05Rule014PolynomialTimesQuadraticPowerReduction.heads rubi01_02_03_05Rule014PolynomialTimesQuadraticPowerReduction .complex :=
  holdsOffAllCutsWithHeads_awayFromBranchCuts_one_integral_near_point (n := "I1") (by decide) rfl (by simp [AllHeadsHaveMeaning, rubi01_02_03_05Rule014PolynomialTimesQuadraticPowerReduction.heads, isPolynomial, polynomialCoefficient, polynomialDegree])
    (fun E hE => branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hcs t hF e he => by
      obtain rfl := List.mem_singleton.1 he
      have L := InterpretationLaws.complexWithHeads E
      have hc := L.allConditionsHold_of_conditions hcs
      have hF' := hF.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hv
      clear hF
      simp only [rubi01_02_03_05Rule014PolynomialTimesQuadraticPowerReduction, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const] at hc hF'
      obtain ⟨-, np, hbc, hcp, -⟩ := hc
      have r1 := complex_root_defined_of_power np hcp
      have c3 := (L.pow_add_half hcp r1).2.2
      have hc0 : env "c" ≠ 0 := fun h => L.pow.ne_zero _ _ hcp (by rw [h, mul_zero])
      have h2 := hF'.mono fun v hv => And.intro (complex_root_defined_of_power np hv.2) (L.pow.ne_zero _ _ hv.2)
      refine ⟨h2.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_, ?_⟩
      · have h3 := mul_ne_zero (mul_ne_zero two_ne_zero c3) (L.root_ne_zero hv.1 hv.2)
        simp only [rubi01_02_03_05Rule014PolynomialTimesQuadraticPowerReduction, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const, r1, hv.1, h3, not_false_eq_true, and_self, or_true]
      · refine HasNonzeroDerivativeNear.congr (hasNonzeroDerivativeNear_quadratic_root_quotient (E := E) (a := env "a") (b := env "b") (c := env "c") (s := (-1))
          (by norm_num) hc0 (fun h => hbc (by linear_combination -h)) r1 h2) fun v => ?_
        rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
        simp only [rubi01_02_03_05Rule014PolynomialTimesQuadraticPowerReduction, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const]
        ring) fun E hE env hc t hF => by
    have hcut := hF.self_of_nhds.2 _ (.head _)
    simp only [rubi01_02_03_05Rule014PolynomialTimesQuadraticPowerReduction, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const] at hcut
    obtain ⟨A, φ, A', h1, h2, h3, h4, h5, h6⟩ := rubi01_02_03_05Rule014PolynomialTimesQuadraticPowerReduction_result_hasDerivAt_integrand (InterpretationLaws.complex_away_from_log_cut E) (hE isPolynomial (by simp [rubi01_02_03_05Rule014PolynomialTimesQuadraticPowerReduction.heads]) _ rfl) (hE polynomialCoefficient (by simp [rubi01_02_03_05Rule014PolynomialTimesQuadraticPowerReduction.heads]) _ rfl) (hE polynomialDegree (by simp [rubi01_02_03_05Rule014PolynomialTimesQuadraticPowerReduction.heads]) _ rfl) (inverseFunctionDerivativeLaws_complexAwayFromLogCut E)
      (fun u p h1 h2 => complex_root_defined_of_power (E := E) h1 h2) env hc t hF.self_of_nhds.1 (fun w e _ => ⟨by rw [e]; exact hcut, (ArctanDerivativeLaws.complex_away_from_log_cut E).arctan w (by rw [e]; exact hcut)⟩)
    exact ⟨A, φ, A', h1, h2, h3, h4 _ (List.mem_singleton_self _), h5, h6 _ (List.mem_singleton_self _)⟩

end OSR.Rubi
