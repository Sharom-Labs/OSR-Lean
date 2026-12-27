module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_07.StatedRules002To048
public import OSR.Toolkit.LinearCombinationPolynomials
import Mathlib.Data.String.Basic
import OSR.Toolkit.CubeRootConstants
import OSR.Toolkit.DefinedCondition
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.PolynomialCoefficients
import OSR.Toolkit.PolynomialReduction
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! # Cubic partial fractions with a defined cube root -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Use the principal cube root wherever it has a value. -/
def rubi01_01_03_07Rule026PolynomialOverCubicBinomialExpansionDefinedCubeRoot : CalculusRule := { rubi01_01_03_07Rule026PolynomialOverCubicBinomialExpansion with
  id := "integration.rubi01_01_03_07Rule026PolynomialOverCubicBinomialExpansionDefinedCubeRoot"
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args []),
    .ge (.int 2) (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [])),
    .defined (.pow (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))] }

/-- The polynomial recognition and coefficient heads are unchanged. -/
def rubi01_01_03_07Rule026PolynomialOverCubicBinomialExpansionDefinedCubeRoot.heads : List HeadSemantics :=
  [Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree]

theorem rubi01_01_03_07Rule026PolynomialOverCubicBinomialExpansionDefinedCubeRoot_holds_of_laws [CharZero 𝕜] (LP : PolynomialLawsNearPoint I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning Heads.polynomialDegree.sym Heads.polynomialDegreeMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_07Rule026PolynomialOverCubicBinomialExpansionDefinedCubeRoot.conditions rubi01_01_03_07Rule026PolynomialOverCubicBinomialExpansionDefinedCubeRoot.body rubi01_01_03_07Rule026PolynomialOverCubicBinomialExpansionDefinedCubeRoot.result rubi01_01_03_07Rule026PolynomialOverCubicBinomialExpansionDefinedCubeRoot.integrals := by
  have L : InterpretationLaws I P := LP.toInterpretationLawsNearPoint.toInterpretationLaws
  refine L.reduction_holds (derivative% rubi01_01_03_07Rule026PolynomialOverCubicBinomialExpansionDefinedCubeRoot) rfl (by decide) fun env hc x hF => ?_
  have hCD := L.definednessConditionsHold_of_allConditionsHold env _ hc
  simp only [rubi01_01_03_07Rule026PolynomialOverCubicBinomialExpansionDefinedCubeRoot, rubi01_01_03_07Rule026PolynomialOverCubicBinomialExpansion, DefinednessConditionsHold] at hCD
  simp only [rubi01_01_03_07Rule026PolynomialOverCubicBinomialExpansionDefinedCubeRoot, rubi01_01_03_07Rule026PolynomialOverCubicBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF hCD ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨⟨s1, h1⟩, ⟨⟨_, e0⟩, c1⟩, _⟩ := hc
  obtain ⟨hf0, V1⟩ := hF
  have hf := (hP _ _).1 h1
  have hdf : ∀ v, I.ext.fnDefined "P2" [v] := fun v => (hf.choose_spec v).1
  obtain ⟨k0, k1, k2, hk0, hk1, hk2, hv⟩ := coefficients_two LP hC hX hf c1
  dsimp only [Heads.polynomialCoefficient] at hk0 hk1 hk2 hv
  obtain ⟨c4, hu⟩ := hCD
  rw [one_third_int_or_iff] at hu
  have z0 := L.pow.ne_zero _ _ hu
  have c3 : a ≠ 0 := by intro h; exact z0 (by simp [h])
  obtain ⟨u3, u0⟩ := LP.pow_one_third_cubed_and_ne_zero hu
  simp only [hk0, hk1, hk2]
  simp only [hv x, hdf, hk0, hk1, hk2, hu, c4, c3, V1, hf0, one_third_int_or_iff, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize P.pow (a * b⁻¹) (1 * 3⁻¹) = q at *
  obtain rfl : a = q ^ 3 * b := by
    field_simp at u3
    linear_combination -u3
  have n1 : q + x ≠ 0 := fun h => V1 (by linear_combination (b * (q ^ 2 + -1 * q * x + x ^ 2)) * h)
  have n2 : q ^ 2 + -1 * q * x + x ^ 2 ≠ 0 := fun h => V1 (by linear_combination (b * (q + x)) * h)
  have e : q ^ 3 * b + b * x ^ 3 = b * ((q + x) * (q ^ 2 + -1 * q * x + x ^ 2)) := by ring
  simp only [e]
  refine ⟨⟨n1, n2⟩, ?_⟩
  simp only [mul_inv, mul_inv_rev]
  ring_nf at n2 ⊢
  generalize hN : -(q * x) + q ^ 2 + x ^ 2 = N at *
  field_simp
  subst hN
  ring

theorem rubi01_01_03_07Rule026PolynomialOverCubicBinomialExpansionDefinedCubeRoot_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_07Rule026PolynomialOverCubicBinomialExpansionDefinedCubeRoot.heads rubi01_01_03_07Rule026PolynomialOverCubicBinomialExpansionDefinedCubeRoot .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_07Rule026PolynomialOverCubicBinomialExpansionDefinedCubeRoot.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_01_03_07Rule026PolynomialOverCubicBinomialExpansionDefinedCubeRoot_holds_of_laws (PolynomialLawsNearPoint.realWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_01_03_07Rule026PolynomialOverCubicBinomialExpansionDefinedCubeRoot.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_01_03_07Rule026PolynomialOverCubicBinomialExpansionDefinedCubeRoot.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_01_03_07Rule026PolynomialOverCubicBinomialExpansionDefinedCubeRoot.heads]) _ rfl)⟩

theorem rubi01_01_03_07Rule026PolynomialOverCubicBinomialExpansionDefinedCubeRoot_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_01_03_07Rule026PolynomialOverCubicBinomialExpansionDefinedCubeRoot.heads rubi01_01_03_07Rule026PolynomialOverCubicBinomialExpansionDefinedCubeRoot .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_07Rule026PolynomialOverCubicBinomialExpansionDefinedCubeRoot.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_01_03_07Rule026PolynomialOverCubicBinomialExpansionDefinedCubeRoot_holds_of_laws (PolynomialLawsNearPoint.complexWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_01_03_07Rule026PolynomialOverCubicBinomialExpansionDefinedCubeRoot.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_01_03_07Rule026PolynomialOverCubicBinomialExpansionDefinedCubeRoot.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_01_03_07Rule026PolynomialOverCubicBinomialExpansionDefinedCubeRoot.heads]) _ rfl)⟩

/-- Use the principal cube root wherever it has a value. -/
def rubi01_01_03_07Rule027PolynomialOverCubicBinomialExpansionDefinedCubeRoot : CalculusRule := { rubi01_01_03_07Rule027PolynomialOverCubicBinomialExpansion with
  id := "integration.rubi01_01_03_07Rule027PolynomialOverCubicBinomialExpansionDefinedCubeRoot"
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args []),
    .ge (.int 2) (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "P2" (.args [(.var "x")]))]) (.args [])),
    .defined (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))] }

/-- The polynomial recognition and coefficient heads are unchanged. -/
def rubi01_01_03_07Rule027PolynomialOverCubicBinomialExpansionDefinedCubeRoot.heads : List HeadSemantics :=
  [Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree]

theorem rubi01_01_03_07Rule027PolynomialOverCubicBinomialExpansionDefinedCubeRoot_holds_of_laws [CharZero 𝕜] (LP : PolynomialLawsNearPoint I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning Heads.polynomialDegree.sym Heads.polynomialDegreeMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_07Rule027PolynomialOverCubicBinomialExpansionDefinedCubeRoot.conditions rubi01_01_03_07Rule027PolynomialOverCubicBinomialExpansionDefinedCubeRoot.body rubi01_01_03_07Rule027PolynomialOverCubicBinomialExpansionDefinedCubeRoot.result rubi01_01_03_07Rule027PolynomialOverCubicBinomialExpansionDefinedCubeRoot.integrals := by
  have L : InterpretationLaws I P := LP.toInterpretationLawsNearPoint.toInterpretationLaws
  refine L.reduction_holds (derivative% rubi01_01_03_07Rule027PolynomialOverCubicBinomialExpansionDefinedCubeRoot) rfl (by decide) fun env hc x hF => ?_
  have hCD := L.definednessConditionsHold_of_allConditionsHold env _ hc
  simp only [rubi01_01_03_07Rule027PolynomialOverCubicBinomialExpansionDefinedCubeRoot, rubi01_01_03_07Rule027PolynomialOverCubicBinomialExpansion, DefinednessConditionsHold] at hCD
  simp only [rubi01_01_03_07Rule027PolynomialOverCubicBinomialExpansionDefinedCubeRoot, rubi01_01_03_07Rule027PolynomialOverCubicBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF hCD ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨⟨s1, h1⟩, ⟨⟨_, e0⟩, c1⟩, _⟩ := hc
  obtain ⟨hf0, V1⟩ := hF
  have hf := (hP _ _).1 h1
  have hdf : ∀ v, I.ext.fnDefined "P2" [v] := fun v => (hf.choose_spec v).1
  obtain ⟨k0, k1, k2, hk0, hk1, hk2, hv⟩ := coefficients_two LP hC hX hf c1
  dsimp only [Heads.polynomialCoefficient] at hk0 hk1 hk2 hv
  obtain ⟨c4, hu⟩ := hCD
  rw [one_third_int_or_iff] at hu
  have z0 := L.pow.ne_zero _ _ hu
  have c3 : a ≠ 0 := by intro h; exact z0 (by simp [h])
  obtain ⟨u3, u0⟩ := LP.pow_one_third_cubed_and_ne_zero hu
  simp only [hk0, hk1, hk2]
  simp only [hv x, hdf, hk0, hk1, hk2, hu, c4, c3, V1, hf0, one_third_int_or_iff, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize P.pow (-1 * a * b⁻¹) (1 * 3⁻¹) = q at *
  obtain rfl : a = -q ^ 3 * b := by
    field_simp at u3
    linear_combination u3
  have n1 : q + -1 * x ≠ 0 := fun h => V1 (by linear_combination (b * (q ^ 2 + q * x + x ^ 2) * -1) * h)
  have n2 : q ^ 2 + q * x + x ^ 2 ≠ 0 := fun h => V1 (by linear_combination (b * (x - q)) * h)
  have e : -q ^ 3 * b + b * x ^ 3 = b * ((q + -1 * x) * (q ^ 2 + q * x + x ^ 2)) * -1 := by ring
  simp only [e]
  refine ⟨⟨n1, n2⟩, ?_⟩
  simp only [mul_inv, mul_inv_rev]
  ring_nf at n1 n2 ⊢
  generalize hN : q * x + q ^ 2 + x ^ 2 = N at *
  field_simp
  subst hN
  ring

theorem rubi01_01_03_07Rule027PolynomialOverCubicBinomialExpansionDefinedCubeRoot_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_07Rule027PolynomialOverCubicBinomialExpansionDefinedCubeRoot.heads rubi01_01_03_07Rule027PolynomialOverCubicBinomialExpansionDefinedCubeRoot .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_07Rule027PolynomialOverCubicBinomialExpansionDefinedCubeRoot.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_01_03_07Rule027PolynomialOverCubicBinomialExpansionDefinedCubeRoot_holds_of_laws (PolynomialLawsNearPoint.realWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_01_03_07Rule027PolynomialOverCubicBinomialExpansionDefinedCubeRoot.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_01_03_07Rule027PolynomialOverCubicBinomialExpansionDefinedCubeRoot.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_01_03_07Rule027PolynomialOverCubicBinomialExpansionDefinedCubeRoot.heads]) _ rfl)⟩

theorem rubi01_01_03_07Rule027PolynomialOverCubicBinomialExpansionDefinedCubeRoot_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_01_03_07Rule027PolynomialOverCubicBinomialExpansionDefinedCubeRoot.heads rubi01_01_03_07Rule027PolynomialOverCubicBinomialExpansionDefinedCubeRoot .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_07Rule027PolynomialOverCubicBinomialExpansionDefinedCubeRoot.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_01_03_07Rule027PolynomialOverCubicBinomialExpansionDefinedCubeRoot_holds_of_laws (PolynomialLawsNearPoint.complexWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_01_03_07Rule027PolynomialOverCubicBinomialExpansionDefinedCubeRoot.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_01_03_07Rule027PolynomialOverCubicBinomialExpansionDefinedCubeRoot.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_01_03_07Rule027PolynomialOverCubicBinomialExpansionDefinedCubeRoot.heads]) _ rfl)⟩

def cubicConstantHeads : HeadInterpretation ℂ :=
  { HeadInterpretation.ofList [(Heads.isPolynomial.sym, Heads.isPolynomialMeaning),
      (Heads.polynomialDegree.sym, Heads.polynomialDegreeMeaning),
      (Heads.polynomialCoefficient.sym, Heads.polynomialCoefficientMeaning)] with
    fn := fun _ _ => 1
    fnDefined := fun _ _ => True }

private theorem cubic_constant_polynomial : Heads.polynomialOfFunction (fun _ : ℂ => (1 : ℂ)) = 1 :=
  Heads.polynomialOfFunction_eq (fun _ => by simp)

private theorem cubic_constant_is_polynomial : Heads.IsPolynomialFunction
    (⟨fun _ : ℂ => 1, fun _ => True⟩ : PartialFunction ℂ) := ⟨1, by simp⟩

/-- The complex cubic may have a nonreal constant term. -/
theorem rubi01_01_03_07Rule026PolynomialOverCubicBinomialExpansionDefinedCubeRoot_instance :
    let E := cubicConstantHeads
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let env : String → ℂ := fun k => if k = "a" then Complex.I else if k = "x" then 0 else 1
    AllConditionsHold I P env rubi01_01_03_07Rule026PolynomialOverCubicBinomialExpansionDefinedCubeRoot.conditions ∧ TermIsDefined I P env rubi01_01_03_07Rule026PolynomialOverCubicBinomialExpansionDefinedCubeRoot.body := by
  norm_num [rubi01_01_03_07Rule026PolynomialOverCubicBinomialExpansionDefinedCubeRoot, rubi01_01_03_07Rule026PolynomialOverCubicBinomialExpansion, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    conditionHoldsWithPowers_pred, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, DefinedArgumentsWithPowers, evalArgumentsWithPowers, DefinedSomewhereWithPowers, eval, evalArguments, DefinedSomewhere, Defined, DefinedArguments,
    evalBodiesAsFunctionsWithPowers, evalBodiesAsFunctions, evalBodies, cubicConstantHeads, HeadInterpretation.ofList, lookupMeaning, Heads.isPolynomial,
    Heads.polynomialDegree, Heads.isPolynomialMeaning, Heads.polynomialDegreeMeaning, cubic_constant_polynomial, cubic_constant_is_polynomial,
    FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, PowerExtension.complexWithHeads,
    PowerExtension.complex, Complex.mem_slitPlane_iff, Expr.closed, Function.update, one_third_int_or_iff]

/-- The complex cubic may have a nonreal constant term. -/
theorem rubi01_01_03_07Rule027PolynomialOverCubicBinomialExpansionDefinedCubeRoot_instance :
    let E := cubicConstantHeads
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let env : String → ℂ := fun k => if k = "a" then Complex.I else if k = "x" then 0 else 1
    AllConditionsHold I P env rubi01_01_03_07Rule027PolynomialOverCubicBinomialExpansionDefinedCubeRoot.conditions ∧ TermIsDefined I P env rubi01_01_03_07Rule027PolynomialOverCubicBinomialExpansionDefinedCubeRoot.body := by
  norm_num [rubi01_01_03_07Rule027PolynomialOverCubicBinomialExpansionDefinedCubeRoot, rubi01_01_03_07Rule027PolynomialOverCubicBinomialExpansion, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    conditionHoldsWithPowers_pred, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, DefinedArgumentsWithPowers, evalArgumentsWithPowers, DefinedSomewhereWithPowers, eval, evalArguments, DefinedSomewhere, Defined, DefinedArguments,
    evalBodiesAsFunctionsWithPowers, evalBodiesAsFunctions, evalBodies, cubicConstantHeads, HeadInterpretation.ofList, lookupMeaning, Heads.isPolynomial,
    Heads.polynomialDegree, Heads.isPolynomialMeaning, Heads.polynomialDegreeMeaning, cubic_constant_polynomial, cubic_constant_is_polynomial,
    FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, PowerExtension.complexWithHeads,
    PowerExtension.complex, Complex.mem_slitPlane_iff, Expr.closed, Function.update, one_third_int_or_iff]

end OSR.Rubi
