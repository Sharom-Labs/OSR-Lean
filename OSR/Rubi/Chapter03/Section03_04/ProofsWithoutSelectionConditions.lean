module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_04.StatedRules001To038AndUnreleasedRule039
public import OSR.Rubi.Chapter03.Section03_04.StatedRules006To027
public import OSR.Toolkit.LinearCombination
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.SharedIntegrals

/-!
# Integration by parts without the selection tests

Rubi 4.17.3.0 3.4 #25 and #38 and the unreleased rules #39 test their parameters to decide when to use the formula.
The variants `WithoutSelectionConditions` drop these tests: the formulas hold wherever the integrand has values.
-/

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Rubi 4.17.3.0 3.4 #25, without its selection tests: no condition is left. -/
def rubi03_04Rule025LinearInLogOfBinomialPowerOverQuadraticBinomialByPartsWithoutSelectionConditions : CalculusRule := { rubi03_04Rule025LinearInLogOfBinomialPowerOverQuadraticBinomialByParts with
  id := rubi03_04Rule025LinearInLogOfBinomialPowerOverQuadraticBinomialByParts.id ++ "WithoutSelectionConditions"
  description := "Rubi 4.17.3.0 3.4 #25, without its selection tests"
  conditions := [] }

/-- The heads this rule uses, with their registered meanings. -/
def rubi03_04Rule025LinearInLogOfBinomialPowerOverQuadraticBinomialByPartsWithoutSelectionConditions.heads : List HeadSemantics := rubi03_04Rule025LinearInLogOfBinomialPowerOverQuadraticBinomialByParts.heads

theorem rubi03_04Rule025LinearInLogOfBinomialPowerOverQuadraticBinomialByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi03_04Rule025LinearInLogOfBinomialPowerOverQuadraticBinomialByPartsWithoutSelectionConditions.conditions rubi03_04Rule025LinearInLogOfBinomialPowerOverQuadraticBinomialByPartsWithoutSelectionConditions.body rubi03_04Rule025LinearInLogOfBinomialPowerOverQuadraticBinomialByPartsWithoutSelectionConditions.result rubi03_04Rule025LinearInLogOfBinomialPowerOverQuadraticBinomialByPartsWithoutSelectionConditions.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2
      .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var
      "n")))) (.var "p")))))))
    (V' := derivative% {rubi03_04Rule025LinearInLogOfBinomialPowerOverQuadraticBinomialByPartsWithoutSelectionConditions with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c")
          (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var
          "p"))))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b"))
        (.var "e")) (.var "n")) (.var "p")) (.var "I2")))
    (T' := derivative% {rubi03_04Rule025LinearInLogOfBinomialPowerOverQuadraticBinomialByPartsWithoutSelectionConditions with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var
          "b")) (.var "e")) (.var "n")) (.var "p")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inr rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi03_04Rule025LinearInLogOfBinomialPowerOverQuadraticBinomialByPartsWithoutSelectionConditions, rubi03_04Rule025LinearInLogOfBinomialPowerOverQuadraticBinomialByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, one_mul, mul_one, IsEmpty.forall_iff, IsDifferentiableTerm,
    Expr.varList, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.lnDefined (env "c" * P.pow (env "d" + (env "e" * P.pow x (env "n"))) (env "p")) :=
      by tauto
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.ln lc l0 rfl
  have n0 := lc.ln_ne _ l0
  have a0 := left_ne_zero_of_mul n0
  have b0 := right_ne_zero_of_mul n0
  have d5 : P.powDefined (env "d" + (env "e" * P.pow x (env "n"))) (env "p") := by tauto
  have n5 := L.pow.ne_zero _ _ d5
  have m5 := L.alg.ne_zero _ _ d5
  have t5 := L.pow.shift_defined _ _ (-1) d5
  have r5 : P.pow (env "d" + (env "e" * P.pow x (env "n"))) (env "p" + -1) = P.pow (env "d" + (env
      "e" * P.pow x (env "n"))) (env "p") * (env "d" + (env "e" * P.pow x (env "n")))⁻¹ := by
    have := L.pow.pow_eq_pow_mul_zpow (-1) n5 (rfl : (env "p" + ((-1 : ℤ) : 𝕜)) = env "p" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t5
  have d11 : P.powDefined x (env "n") := by tauto
  have n11 := L.pow.ne_zero _ _ d11
  have m11 := L.alg.ne_zero _ _ d11
  have t11 := L.pow.shift_defined _ _ (-1) d11
  have r11 : P.pow x (env "n" + -1) = P.pow x (env "n") * x⁻¹ := by
    have := L.pow.pow_eq_pow_mul_zpow (-1) n11 (rfl : (env "n" + ((-1 : ℤ) : 𝕜)) = env "n" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t11
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [r5, r11]; field_simp <;> ring1)

theorem rubi03_04Rule025LinearInLogOfBinomialPowerOverQuadraticBinomialByPartsWithoutSelectionConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_04Rule025LinearInLogOfBinomialPowerOverQuadraticBinomialByPartsWithoutSelectionConditions.heads rubi03_04Rule025LinearInLogOfBinomialPowerOverQuadraticBinomialByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_04Rule025LinearInLogOfBinomialPowerOverQuadraticBinomialByPartsWithoutSelectionConditions.heads, rubi03_04Rule025LinearInLogOfBinomialPowerOverQuadraticBinomialByParts.heads], fun E _ => rubi03_04Rule025LinearInLogOfBinomialPowerOverQuadraticBinomialByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩

/-- Rubi 4.17.3.0 3.4 #38, without its selection tests: no condition is left. -/
def rubi03_04Rule038PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByPartsWithoutSelectionConditions : CalculusRule := { rubi03_04Rule038PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByParts with
  id := rubi03_04Rule038PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByParts.id ++ "WithoutSelectionConditions"
  description := "Rubi 4.17.3.0 3.4 #38, without its selection tests"
  conditions := [] }

/-- The heads this rule uses, with their registered meanings. -/
def rubi03_04Rule038PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByPartsWithoutSelectionConditions.heads : List HeadSemantics := rubi03_04Rule038PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByParts.heads

theorem rubi03_04Rule038PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi03_04Rule038PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByPartsWithoutSelectionConditions.conditions rubi03_04Rule038PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByPartsWithoutSelectionConditions.body rubi03_04Rule038PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByPartsWithoutSelectionConditions.result rubi03_04Rule038PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByPartsWithoutSelectionConditions.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2
      .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var
      "n")))) (.var "p")))))))
    (V' := derivative% {rubi03_04Rule038PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByPartsWithoutSelectionConditions with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c")
          (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var
          "p"))))))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var
        "e")) (.var "n")) (.var "p")) (.var "I2"))))
    (T' := derivative% {rubi03_04Rule038PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByPartsWithoutSelectionConditions with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b")
          (.var "e")) (.var "n")) (.var "p")) (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi03_04Rule038PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByPartsWithoutSelectionConditions, rubi03_04Rule038PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, mul_one, IsDifferentiableTerm, evalWithPowers, evalArgumentsWithPowers, DefinedWithPowers,
    DefinedArgumentsWithPowers, Expr.varList, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    or_true] at hF hN hz ⊢
  have l0 : I.lnDefined (env "c" * P.pow (env "d" + (env "e" * P.pow x (env "n"))) (env "p")) :=
      by tauto
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.ln lc l0 rfl
  have n0 := lc.ln_ne _ l0
  have a0 := left_ne_zero_of_mul n0
  have b0 := right_ne_zero_of_mul n0
  have d5 : P.powDefined (env "d" + (env "e" * P.pow x (env "n"))) (env "p") := by tauto
  have n5 := L.pow.ne_zero _ _ d5
  have m5 := L.alg.ne_zero _ _ d5
  have t5 := L.pow.shift_defined _ _ (-1) d5
  have r5 : P.pow (env "d" + (env "e" * P.pow x (env "n"))) (env "p" + -1) = P.pow (env "d" + (env
      "e" * P.pow x (env "n"))) (env "p") * (env "d" + (env "e" * P.pow x (env "n")))⁻¹ := by
    have := L.pow.pow_eq_pow_mul_zpow (-1) n5 (rfl : (env "p" + ((-1 : ℤ) : 𝕜)) = env "p" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t5
  have d11 : P.powDefined x (env "n") := by tauto
  have n11 := L.pow.ne_zero _ _ d11
  have m11 := L.alg.ne_zero _ _ d11
  have t11 := L.pow.shift_defined _ _ (-1) d11
  have r11 : P.pow x (env "n" + -1) = P.pow x (env "n") * x⁻¹ := by
    have := L.pow.pow_eq_pow_mul_zpow (-1) n11 (rfl : (env "n" + ((-1 : ℤ) : 𝕜)) = env "n" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t11
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [r5, r11]; field_simp <;> ring1)

theorem rubi03_04Rule038PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByPartsWithoutSelectionConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_04Rule038PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByPartsWithoutSelectionConditions.heads rubi03_04Rule038PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_04Rule038PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByPartsWithoutSelectionConditions.heads, rubi03_04Rule038PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByParts.heads], fun E _ => rubi03_04Rule038PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩

/-- The unreleased Rubi rule 3.4 #39, without its selection tests: no condition is left. -/
def rubi03_04UnreleasedRule039PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByPartsWithoutSelectionConditions : CalculusRule := { rubi03_04UnreleasedRule039PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByParts with
  id := rubi03_04UnreleasedRule039PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByParts.id ++ "WithoutSelectionConditions"
  description := "The unreleased Rubi rule 3.4 #39, without its selection tests"
  conditions := [] }

/-- The heads this rule uses, with their registered meanings. -/
def rubi03_04UnreleasedRule039PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByPartsWithoutSelectionConditions.heads : List HeadSemantics := rubi03_04UnreleasedRule039PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByParts.heads

theorem rubi03_04UnreleasedRule039PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi03_04UnreleasedRule039PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByPartsWithoutSelectionConditions.conditions rubi03_04UnreleasedRule039PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByPartsWithoutSelectionConditions.body rubi03_04UnreleasedRule039PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByPartsWithoutSelectionConditions.result
        rubi03_04UnreleasedRule039PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByPartsWithoutSelectionConditions.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2
      .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var
      "n")))) (.var "p")))))))
    (V' := derivative% {rubi03_04UnreleasedRule039PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByPartsWithoutSelectionConditions with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c")
          (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var
          "p"))))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b"))
        (.var "e")) (.var "n")) (.var "p")) (.var "I2")))
    (T' := derivative% {rubi03_04UnreleasedRule039PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByPartsWithoutSelectionConditions with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var
          "b")) (.var "e")) (.var "n")) (.var "p")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi03_04UnreleasedRule039PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByPartsWithoutSelectionConditions, rubi03_04UnreleasedRule039PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, mul_one, IsDifferentiableTerm, evalWithPowers, evalArgumentsWithPowers, DefinedWithPowers,
    DefinedArgumentsWithPowers, Expr.varList, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    or_true] at hF hN hz ⊢
  have l0 : I.lnDefined (env "c" * P.pow (env "d" + (env "e" * P.pow x (env "n"))) (env "p")) :=
      by tauto
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.ln lc l0 rfl
  have n0 := lc.ln_ne _ l0
  have a0 := left_ne_zero_of_mul n0
  have b0 := right_ne_zero_of_mul n0
  have d5 : P.powDefined (env "d" + (env "e" * P.pow x (env "n"))) (env "p") := by tauto
  have n5 := L.pow.ne_zero _ _ d5
  have m5 := L.alg.ne_zero _ _ d5
  have t5 := L.pow.shift_defined _ _ (-1) d5
  have r5 : P.pow (env "d" + (env "e" * P.pow x (env "n"))) (env "p" + -1) = P.pow (env "d" + (env
      "e" * P.pow x (env "n"))) (env "p") * (env "d" + (env "e" * P.pow x (env "n")))⁻¹ := by
    have := L.pow.pow_eq_pow_mul_zpow (-1) n5 (rfl : (env "p" + ((-1 : ℤ) : 𝕜)) = env "p" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t5
  have d11 : P.powDefined x (env "n") := by tauto
  have n11 := L.pow.ne_zero _ _ d11
  have m11 := L.alg.ne_zero _ _ d11
  have t11 := L.pow.shift_defined _ _ (-1) d11
  have r11 : P.pow x (env "n" + -1) = P.pow x (env "n") * x⁻¹ := by
    have := L.pow.pow_eq_pow_mul_zpow (-1) n11 (rfl : (env "n" + ((-1 : ℤ) : 𝕜)) = env "n" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t11
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [r5, r11]; field_simp <;> ring1)

theorem rubi03_04UnreleasedRule039PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByPartsWithoutSelectionConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_04UnreleasedRule039PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByPartsWithoutSelectionConditions.heads rubi03_04UnreleasedRule039PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_04UnreleasedRule039PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByPartsWithoutSelectionConditions.heads, rubi03_04UnreleasedRule039PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByParts.heads], fun E _ => rubi03_04UnreleasedRule039PowerOfFunctionOfXTimesLinearInLogOfBinomialPowerByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E)
      (LogDerivativeLaws.real_with_heads E)⟩

end OSR.Rubi
