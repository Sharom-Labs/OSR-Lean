module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_04.StatedRules007To163AndUnreleasedRules148To161
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ComplexArctanDerivative
import OSR.Toolkit.SharedIntegrals

@[expose] public section
noncomputable section

/-! # Integration by parts differentiating the inverse tangent factor -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def rubi05_03_04Rule156XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByPartsWithoutSelectionConditions : CalculusRule := { rubi05_03_04Rule156XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByParts with
  id := "integration.rubi05_03_04Rule156XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByPartsWithoutSelectionConditions"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m:156"
  offCutComplex := []
  conditions := [] }

def rubi05_03_04Rule156XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByPartsWithoutSelectionConditions.heads : List HeadSemantics := []

theorem rubi05_03_04Rule156XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ac : ArctanDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi05_03_04Rule156XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByPartsWithoutSelectionConditions.conditions rubi05_03_04Rule156XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByPartsWithoutSelectionConditions.body rubi05_03_04Rule156XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByPartsWithoutSelectionConditions.result rubi05_03_04Rule156XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByPartsWithoutSelectionConditions.integrals
        := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan
      (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {rubi05_03_04Rule156XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var
          "c") (.var "x")))))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2"))))
    (T' := derivative% {rubi05_03_04Rule156XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByParts with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi05_03_04Rule156XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByPartsWithoutSelectionConditions, rubi05_03_04Rule156XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, IsEmpty.forall_iff, IsDifferentiableTerm, Expr.varList, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.arctanDefined (env "c" * x) := by tauto
  have z0 : 1 + (env "c" * x) ^ 2 ≠ 0 := ac.ne _ l0
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.arctan ac l0 rfl
  have e0 : 1 + (env "c" * x) ^ 2 = (1 + (env "c" ^ 2 * x ^ 2)) := by ring
  have g0 : (1 + (env "c" ^ 2 * x ^ 2)) ≠ 0 := fun h => z0 (.trans (by ring) h)
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [e0]; field_simp; ring1)

theorem rubi05_03_04Rule156XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByPartsWithoutSelectionConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule156XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByPartsWithoutSelectionConditions.heads rubi05_03_04Rule156XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule156XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByPartsWithoutSelectionConditions.heads], fun E _ => rubi05_03_04Rule156XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E)
      (ArctanDerivativeLaws.real_with_heads E)⟩

theorem rubi05_03_04Rule156XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByPartsWithoutSelectionConditions_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule156XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByPartsWithoutSelectionConditions.heads rubi05_03_04Rule156XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByPartsWithoutSelectionConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule156XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByPartsWithoutSelectionConditions.heads],
    fun E _ => rubi05_03_04Rule156XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByPartsWithoutSelectionConditions_holds_of_laws (.complexWithHeads E) (ArctanDerivativeLaws.complex_with_heads E)⟩

def rubi05_03_04Rule157XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByPartsWithoutSelectionConditions : CalculusRule := { rubi05_03_04Rule157XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByParts with
  id := "integration.rubi05_03_04Rule157XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByPartsWithoutSelectionConditions"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m:157"
  offCutComplex := []
  conditions := [] }

def rubi05_03_04Rule157XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByPartsWithoutSelectionConditions.heads : List HeadSemantics := []

theorem rubi05_03_04Rule157XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ac : ArctanDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi05_03_04Rule157XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByPartsWithoutSelectionConditions.conditions rubi05_03_04Rule157XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByPartsWithoutSelectionConditions.body rubi05_03_04Rule157XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByPartsWithoutSelectionConditions.result rubi05_03_04Rule157XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByPartsWithoutSelectionConditions.integrals
        := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan
      (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
    (V' := derivative% {rubi05_03_04Rule157XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul
          (.var "c") (.var "x")) (.int (-1))))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2")))
    (T' := derivative% {rubi05_03_04Rule157XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByParts with
      result := (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi05_03_04Rule157XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByPartsWithoutSelectionConditions, rubi05_03_04Rule157XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, IsEmpty.forall_iff, IsDifferentiableTerm, Expr.varList, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.arctanDefined ((env "c" * x)⁻¹) := by tauto
  have z0 : 1 + (env "c" * x)⁻¹ ^ 2 ≠ 0 := ac.ne _ l0
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.arctan ac l0 rfl
  have q0 : env "c" * x ≠ 0 := by tauto
  have q1 : env "c" ≠ 0 := left_ne_zero_of_mul q0
  have q2 : x ≠ 0 := right_ne_zero_of_mul q0
  have e0 : 1 + (env "c" * x)⁻¹ ^ 2 = (1 + (env "c" ^ 2 * x ^ 2)) * ((env "c" * x) ^ 2)⁻¹ := by
    field_simp
    ring
  have g0 : (1 + (env "c" ^ 2 * x ^ 2)) ≠ 0 := fun h => z0 ((e0.trans (by rw [h]; ring)))
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [e0]; field_simp; ring1)

theorem rubi05_03_04Rule157XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByPartsWithoutSelectionConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule157XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByPartsWithoutSelectionConditions.heads rubi05_03_04Rule157XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule157XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByPartsWithoutSelectionConditions.heads], fun E _ => rubi05_03_04Rule157XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E)
      (ArctanDerivativeLaws.real_with_heads E)⟩

theorem rubi05_03_04Rule157XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByPartsWithoutSelectionConditions_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule157XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByPartsWithoutSelectionConditions.heads rubi05_03_04Rule157XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByPartsWithoutSelectionConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule157XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByPartsWithoutSelectionConditions.heads],
    fun E _ => rubi05_03_04Rule157XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByPartsWithoutSelectionConditions_holds_of_laws (.complexWithHeads E) (ArctanDerivativeLaws.complex_with_heads E)⟩

def rubi05_03_04UnreleasedRule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByPartsWithoutSelectionConditions : CalculusRule := { rubi05_03_04UnreleasedRule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByParts with
  id := "integration.rubi05_03_04UnreleasedRule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByPartsWithoutSelectionConditions"
  legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:158"
  offCutComplex := []
  conditions := [] }

def rubi05_03_04UnreleasedRule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByPartsWithoutSelectionConditions.heads : List HeadSemantics := []

theorem rubi05_03_04UnreleasedRule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ac : ArctanDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi05_03_04UnreleasedRule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByPartsWithoutSelectionConditions.conditions rubi05_03_04UnreleasedRule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByPartsWithoutSelectionConditions.body rubi05_03_04UnreleasedRule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByPartsWithoutSelectionConditions.result
        rubi05_03_04UnreleasedRule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByPartsWithoutSelectionConditions.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan
      (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {rubi05_03_04UnreleasedRule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var
          "c") (.var "x")))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2")))
    (T' := derivative% {rubi05_03_04UnreleasedRule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByParts with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi05_03_04UnreleasedRule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByPartsWithoutSelectionConditions, rubi05_03_04UnreleasedRule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, IsEmpty.forall_iff, IsDifferentiableTerm, Expr.varList, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.arctanDefined (env "c" * x) := by tauto
  have z0 : 1 + (env "c" * x) ^ 2 ≠ 0 := ac.ne _ l0
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.arctan ac l0 rfl
  have e0 : 1 + (env "c" * x) ^ 2 = (1 + (env "c" ^ 2 * x ^ 2)) := by ring
  have g0 : (1 + (env "c" ^ 2 * x ^ 2)) ≠ 0 := fun h => z0 (.trans (by ring) h)
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [e0]; field_simp; ring1)

theorem rubi05_03_04UnreleasedRule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByPartsWithoutSelectionConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04UnreleasedRule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByPartsWithoutSelectionConditions.heads rubi05_03_04UnreleasedRule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04UnreleasedRule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByPartsWithoutSelectionConditions.heads], fun E _ => rubi05_03_04UnreleasedRule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E)
      (ArctanDerivativeLaws.real_with_heads E)⟩

theorem rubi05_03_04UnreleasedRule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByPartsWithoutSelectionConditions_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04UnreleasedRule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByPartsWithoutSelectionConditions.heads rubi05_03_04UnreleasedRule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByPartsWithoutSelectionConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04UnreleasedRule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByPartsWithoutSelectionConditions.heads],
    fun E _ => rubi05_03_04UnreleasedRule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByPartsWithoutSelectionConditions_holds_of_laws (.complexWithHeads E) (ArctanDerivativeLaws.complex_with_heads E)⟩

def rubi05_03_04UnreleasedRule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByPartsWithoutSelectionConditions : CalculusRule := { rubi05_03_04UnreleasedRule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByParts with
  id := "integration.rubi05_03_04UnreleasedRule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByPartsWithoutSelectionConditions"
  legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:159"
  offCutComplex := []
  conditions := [] }

def rubi05_03_04UnreleasedRule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByPartsWithoutSelectionConditions.heads : List HeadSemantics := []

theorem rubi05_03_04UnreleasedRule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ac : ArctanDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi05_03_04UnreleasedRule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByPartsWithoutSelectionConditions.conditions rubi05_03_04UnreleasedRule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByPartsWithoutSelectionConditions.body rubi05_03_04UnreleasedRule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByPartsWithoutSelectionConditions.result
        rubi05_03_04UnreleasedRule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByPartsWithoutSelectionConditions.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan
      (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
    (V' := derivative% {rubi05_03_04UnreleasedRule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul
          (.var "c") (.var "x")) (.int (-1))))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2")))
    (T' := derivative% {rubi05_03_04UnreleasedRule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByParts with
      result := (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi05_03_04UnreleasedRule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByPartsWithoutSelectionConditions, rubi05_03_04UnreleasedRule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, IsEmpty.forall_iff, IsDifferentiableTerm, Expr.varList, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.arctanDefined ((env "c" * x)⁻¹) := by tauto
  have z0 : 1 + (env "c" * x)⁻¹ ^ 2 ≠ 0 := ac.ne _ l0
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.arctan ac l0 rfl
  have q0 : env "c" * x ≠ 0 := by tauto
  have q1 : env "c" ≠ 0 := left_ne_zero_of_mul q0
  have q2 : x ≠ 0 := right_ne_zero_of_mul q0
  have e0 : 1 + (env "c" * x)⁻¹ ^ 2 = (1 + (env "c" ^ 2 * x ^ 2)) * ((env "c" * x) ^ 2)⁻¹ := by
    field_simp
    ring
  have g0 : (1 + (env "c" ^ 2 * x ^ 2)) ≠ 0 := fun h => z0 ((e0.trans (by rw [h]; ring)))
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [e0]; field_simp; ring1)

theorem rubi05_03_04UnreleasedRule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByPartsWithoutSelectionConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04UnreleasedRule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByPartsWithoutSelectionConditions.heads rubi05_03_04UnreleasedRule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04UnreleasedRule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByPartsWithoutSelectionConditions.heads], fun E _ => rubi05_03_04UnreleasedRule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E)
      (ArctanDerivativeLaws.real_with_heads E)⟩

theorem rubi05_03_04UnreleasedRule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByPartsWithoutSelectionConditions_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04UnreleasedRule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByPartsWithoutSelectionConditions.heads rubi05_03_04UnreleasedRule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByPartsWithoutSelectionConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04UnreleasedRule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByPartsWithoutSelectionConditions.heads],
    fun E _ => rubi05_03_04UnreleasedRule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByPartsWithoutSelectionConditions_holds_of_laws (.complexWithHeads E) (ArctanDerivativeLaws.complex_with_heads E)⟩

end OSR.Rubi
