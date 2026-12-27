module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_01_04.StatedRules002To029AndUnreleasedRules024To027
public import OSR.Toolkit.LinearCombination
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.SharedIntegrals

/-!
# Integration by parts without the selection tests

Rubi 4.17.3.0 3.1.4 #2, #3, #16, #24 and #26 and the unreleased rules #24, #25, #26 and #27 test their parameters to decide when to use the formula.
The variants `WithoutSelectionConditions` drop these tests: the formulas hold wherever the integrand has values.
-/

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Rubi 4.17.3.0 3.1.4 #2, without its selection tests: no condition is left. -/
def rubi03_01_04Rule002XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions : CalculusRule := { rubi03_01_04Rule002XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts with
  id := rubi03_01_04Rule002XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts.id ++ "WithoutSelectionConditions"
  description := "Rubi 4.17.3.0 3.1.4 #2, without its selection tests"
  conditions := [] }

/-- The heads this rule uses, with their registered meanings. -/
def rubi03_01_04Rule002XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.heads : List HeadSemantics := rubi03_01_04Rule002XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts.heads

theorem rubi03_01_04Rule002XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi03_01_04Rule002XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.conditions rubi03_01_04Rule002XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.body rubi03_01_04Rule002XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.result rubi03_01_04Rule002XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2
      .mul (.var "c") (.pow (.var "x") (.var "n")))))))
    (V' := derivative% {rubi03_01_04Rule002XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c")
          (.pow (.var "x") (.var "n"))))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.var "I2")))
    (T' := derivative% {rubi03_01_04Rule002XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inr rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi03_01_04Rule002XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions, rubi03_01_04Rule002XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, IsDifferentiableTerm, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.lnDefined (env "c" * P.pow x (env "n")) := by tauto
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.ln lc l0 rfl
  have n0 := lc.ln_ne _ l0
  have a0 := left_ne_zero_of_mul n0
  have b0 := right_ne_zero_of_mul n0
  have d5 : P.powDefined x (env "n") := by tauto
  have n5 := L.pow.ne_zero _ _ d5
  have m5 := L.alg.ne_zero _ _ d5
  have t5 := L.pow.shift_defined _ _ (-1) d5
  have r5 : P.pow x (env "n" + -1) = P.pow x (env "n") * x⁻¹ := by
    have := L.pow.pow_eq_pow_mul_zpow (-1) n5 (rfl : (env "n" + ((-1 : ℤ) : 𝕜)) = env "n" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t5
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [r5]; field_simp <;> ring1)

theorem rubi03_01_04Rule002XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_04Rule002XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.heads rubi03_01_04Rule002XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_04Rule002XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.heads, rubi03_01_04Rule002XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts.heads], fun E _ => rubi03_01_04Rule002XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩

/-- Rubi 4.17.3.0 3.1.4 #3, without its selection tests: no condition is left. -/
def rubi03_01_04Rule003XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions : CalculusRule := { rubi03_01_04Rule003XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts with
  id := rubi03_01_04Rule003XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts.id ++ "WithoutSelectionConditions"
  description := "Rubi 4.17.3.0 3.1.4 #3, without its selection tests"
  conditions := [] }

/-- The heads this rule uses, with their registered meanings. -/
def rubi03_01_04Rule003XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.heads : List HeadSemantics := rubi03_01_04Rule003XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts.heads

theorem rubi03_01_04Rule003XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi03_01_04Rule003XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.conditions rubi03_01_04Rule003XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.body rubi03_01_04Rule003XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.result rubi03_01_04Rule003XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2
      .mul (.var "c") (.pow (.var "x") (.var "n")))))))
    (V' := derivative% {rubi03_01_04Rule003XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c")
          (.pow (.var "x") (.var "n"))))))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "I2"))))
    (T' := derivative% {rubi03_01_04Rule003XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi03_01_04Rule003XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions, rubi03_01_04Rule003XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, IsDifferentiableTerm, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.lnDefined (env "c" * P.pow x (env "n")) := by tauto
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.ln lc l0 rfl
  have n0 := lc.ln_ne _ l0
  have a0 := left_ne_zero_of_mul n0
  have b0 := right_ne_zero_of_mul n0
  have d5 : P.powDefined x (env "n") := by tauto
  have n5 := L.pow.ne_zero _ _ d5
  have m5 := L.alg.ne_zero _ _ d5
  have t5 := L.pow.shift_defined _ _ (-1) d5
  have r5 : P.pow x (env "n" + -1) = P.pow x (env "n") * x⁻¹ := by
    have := L.pow.pow_eq_pow_mul_zpow (-1) n5 (rfl : (env "n" + ((-1 : ℤ) : 𝕜)) = env "n" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t5
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [r5]; field_simp <;> ring1)

theorem rubi03_01_04Rule003XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_04Rule003XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.heads rubi03_01_04Rule003XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_04Rule003XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.heads, rubi03_01_04Rule003XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts.heads], fun E _ => rubi03_01_04Rule003XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩

/-- Rubi 4.17.3.0 3.1.4 #16, without its selection tests: no condition is left. -/
def rubi03_01_04Rule016XPowerTimesLinearPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions : CalculusRule := { rubi03_01_04Rule016XPowerTimesLinearPowerTimesLinearInLogOfXPowerByParts with
  id := rubi03_01_04Rule016XPowerTimesLinearPowerTimesLinearInLogOfXPowerByParts.id ++ "WithoutSelectionConditions"
  description := "Rubi 4.17.3.0 3.1.4 #16, without its selection tests"
  conditions := [] }

/-- The heads this rule uses, with their registered meanings. -/
def rubi03_01_04Rule016XPowerTimesLinearPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.heads : List HeadSemantics := rubi03_01_04Rule016XPowerTimesLinearPowerTimesLinearInLogOfXPowerByParts.heads

theorem rubi03_01_04Rule016XPowerTimesLinearPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi03_01_04Rule016XPowerTimesLinearPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.conditions rubi03_01_04Rule016XPowerTimesLinearPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.body rubi03_01_04Rule016XPowerTimesLinearPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.result rubi03_01_04Rule016XPowerTimesLinearPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2
      .mul (.var "c") (.pow (.var "x") (.var "n")))))))
    (V' := derivative% {rubi03_01_04Rule016XPowerTimesLinearPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c")
          (.pow (.var "x") (.var "n"))))))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "I2"))))
    (T' := derivative% {rubi03_01_04Rule016XPowerTimesLinearPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi03_01_04Rule016XPowerTimesLinearPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions, rubi03_01_04Rule016XPowerTimesLinearPowerTimesLinearInLogOfXPowerByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, IsDifferentiableTerm, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.lnDefined (env "c" * P.pow x (env "n")) := by tauto
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.ln lc l0 rfl
  have n0 := lc.ln_ne _ l0
  have a0 := left_ne_zero_of_mul n0
  have b0 := right_ne_zero_of_mul n0
  have d5 : P.powDefined x (env "n") := by tauto
  have n5 := L.pow.ne_zero _ _ d5
  have m5 := L.alg.ne_zero _ _ d5
  have t5 := L.pow.shift_defined _ _ (-1) d5
  have r5 : P.pow x (env "n" + -1) = P.pow x (env "n") * x⁻¹ := by
    have := L.pow.pow_eq_pow_mul_zpow (-1) n5 (rfl : (env "n" + ((-1 : ℤ) : 𝕜)) = env "n" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t5
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [r5]; field_simp <;> ring1)

theorem rubi03_01_04Rule016XPowerTimesLinearPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_04Rule016XPowerTimesLinearPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.heads rubi03_01_04Rule016XPowerTimesLinearPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_04Rule016XPowerTimesLinearPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.heads, rubi03_01_04Rule016XPowerTimesLinearPowerTimesLinearInLogOfXPowerByParts.heads], fun E _ => rubi03_01_04Rule016XPowerTimesLinearPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩

/-- Rubi 4.17.3.0 3.1.4 #24, without its selection tests: no condition is left. -/
def rubi03_01_04Rule024BinomialPowerTimesLinearInLogOfXPowerOverXByPartsWithoutSelectionConditions : CalculusRule := { rubi03_01_04Rule024BinomialPowerTimesLinearInLogOfXPowerOverXByParts with
  id := rubi03_01_04Rule024BinomialPowerTimesLinearInLogOfXPowerOverXByParts.id ++ "WithoutSelectionConditions"
  description := "Rubi 4.17.3.0 3.1.4 #24, without its selection tests"
  conditions := [] }

/-- The heads this rule uses, with their registered meanings. -/
def rubi03_01_04Rule024BinomialPowerTimesLinearInLogOfXPowerOverXByPartsWithoutSelectionConditions.heads : List HeadSemantics := rubi03_01_04Rule024BinomialPowerTimesLinearInLogOfXPowerOverXByParts.heads

theorem rubi03_01_04Rule024BinomialPowerTimesLinearInLogOfXPowerOverXByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi03_01_04Rule024BinomialPowerTimesLinearInLogOfXPowerOverXByPartsWithoutSelectionConditions.conditions rubi03_01_04Rule024BinomialPowerTimesLinearInLogOfXPowerOverXByPartsWithoutSelectionConditions.body rubi03_01_04Rule024BinomialPowerTimesLinearInLogOfXPowerOverXByPartsWithoutSelectionConditions.result rubi03_01_04Rule024BinomialPowerTimesLinearInLogOfXPowerOverXByPartsWithoutSelectionConditions.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2
      .mul (.var "c") (.pow (.var "x") (.var "n")))))))
    (V' := derivative% {rubi03_01_04Rule024BinomialPowerTimesLinearInLogOfXPowerOverXByPartsWithoutSelectionConditions with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c")
          (.pow (.var "x") (.var "n"))))))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "I2"))))
    (T' := derivative% {rubi03_01_04Rule024BinomialPowerTimesLinearInLogOfXPowerOverXByPartsWithoutSelectionConditions with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inr rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi03_01_04Rule024BinomialPowerTimesLinearInLogOfXPowerOverXByPartsWithoutSelectionConditions, rubi03_01_04Rule024BinomialPowerTimesLinearInLogOfXPowerOverXByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, one_mul, IsDifferentiableTerm, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.lnDefined (env "c" * P.pow x (env "n")) := by tauto
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.ln lc l0 rfl
  have n0 := lc.ln_ne _ l0
  have a0 := left_ne_zero_of_mul n0
  have b0 := right_ne_zero_of_mul n0
  have d5 : P.powDefined x (env "n") := by tauto
  have n5 := L.pow.ne_zero _ _ d5
  have m5 := L.alg.ne_zero _ _ d5
  have t5 := L.pow.shift_defined _ _ (-1) d5
  have r5 : P.pow x (env "n" + -1) = P.pow x (env "n") * x⁻¹ := by
    have := L.pow.pow_eq_pow_mul_zpow (-1) n5 (rfl : (env "n" + ((-1 : ℤ) : 𝕜)) = env "n" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t5
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [r5]; field_simp <;> ring1)

theorem rubi03_01_04Rule024BinomialPowerTimesLinearInLogOfXPowerOverXByPartsWithoutSelectionConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_04Rule024BinomialPowerTimesLinearInLogOfXPowerOverXByPartsWithoutSelectionConditions.heads rubi03_01_04Rule024BinomialPowerTimesLinearInLogOfXPowerOverXByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_04Rule024BinomialPowerTimesLinearInLogOfXPowerOverXByPartsWithoutSelectionConditions.heads, rubi03_01_04Rule024BinomialPowerTimesLinearInLogOfXPowerOverXByParts.heads], fun E _ => rubi03_01_04Rule024BinomialPowerTimesLinearInLogOfXPowerOverXByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩

/-- Rubi 4.17.3.0 3.1.4 #26, without its selection tests: no condition is left. -/
def rubi03_01_04Rule026XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions : CalculusRule := { rubi03_01_04Rule026XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts with
  id := rubi03_01_04Rule026XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts.id ++ "WithoutSelectionConditions"
  description := "Rubi 4.17.3.0 3.1.4 #26, without its selection tests"
  conditions := [] }

/-- The heads this rule uses, with their registered meanings. -/
def rubi03_01_04Rule026XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.heads : List HeadSemantics := rubi03_01_04Rule026XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts.heads

theorem rubi03_01_04Rule026XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi03_01_04Rule026XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.conditions rubi03_01_04Rule026XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.body rubi03_01_04Rule026XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.result rubi03_01_04Rule026XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2
      .mul (.var "c") (.pow (.var "x") (.var "n")))))))
    (V' := derivative% {rubi03_01_04Rule026XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c")
          (.pow (.var "x") (.var "n"))))))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "I2"))))
    (T' := derivative% {rubi03_01_04Rule026XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi03_01_04Rule026XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions, rubi03_01_04Rule026XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, IsDifferentiableTerm, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.lnDefined (env "c" * P.pow x (env "n")) := by tauto
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.ln lc l0 rfl
  have n0 := lc.ln_ne _ l0
  have a0 := left_ne_zero_of_mul n0
  have b0 := right_ne_zero_of_mul n0
  have d5 : P.powDefined x (env "n") := by tauto
  have n5 := L.pow.ne_zero _ _ d5
  have m5 := L.alg.ne_zero _ _ d5
  have t5 := L.pow.shift_defined _ _ (-1) d5
  have r5 : P.pow x (env "n" + -1) = P.pow x (env "n") * x⁻¹ := by
    have := L.pow.pow_eq_pow_mul_zpow (-1) n5 (rfl : (env "n" + ((-1 : ℤ) : 𝕜)) = env "n" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t5
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [r5]; field_simp <;> ring1)

theorem rubi03_01_04Rule026XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_04Rule026XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.heads rubi03_01_04Rule026XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_04Rule026XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.heads, rubi03_01_04Rule026XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts.heads], fun E _ => rubi03_01_04Rule026XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩

/-- The unreleased Rubi rule 3.1.4 #24, without its selection tests: no condition is left. -/
def rubi03_01_04UnreleasedRule024XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions : CalculusRule := { rubi03_01_04UnreleasedRule024XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts with
  id := rubi03_01_04UnreleasedRule024XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts.id ++ "WithoutSelectionConditions"
  description := "The unreleased Rubi rule 3.1.4 #24, without its selection tests"
  conditions := [] }

/-- The heads this rule uses, with their registered meanings. -/
def rubi03_01_04UnreleasedRule024XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.heads : List HeadSemantics := rubi03_01_04UnreleasedRule024XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts.heads

theorem rubi03_01_04UnreleasedRule024XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi03_01_04UnreleasedRule024XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.conditions rubi03_01_04UnreleasedRule024XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.body rubi03_01_04UnreleasedRule024XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.result
        rubi03_01_04UnreleasedRule024XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2
      .mul (.var "c") (.pow (.var "x") (.var "n")))))))
    (V' := derivative% {rubi03_01_04UnreleasedRule024XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c")
          (.pow (.var "x") (.var "n"))))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.var "I2")))
    (T' := derivative% {rubi03_01_04UnreleasedRule024XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi03_01_04UnreleasedRule024XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions, rubi03_01_04UnreleasedRule024XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, IsDifferentiableTerm, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.lnDefined (env "c" * P.pow x (env "n")) := by tauto
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.ln lc l0 rfl
  have n0 := lc.ln_ne _ l0
  have a0 := left_ne_zero_of_mul n0
  have b0 := right_ne_zero_of_mul n0
  have d5 : P.powDefined x (env "n") := by tauto
  have n5 := L.pow.ne_zero _ _ d5
  have m5 := L.alg.ne_zero _ _ d5
  have t5 := L.pow.shift_defined _ _ (-1) d5
  have r5 : P.pow x (env "n" + -1) = P.pow x (env "n") * x⁻¹ := by
    have := L.pow.pow_eq_pow_mul_zpow (-1) n5 (rfl : (env "n" + ((-1 : ℤ) : 𝕜)) = env "n" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t5
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [r5]; field_simp <;> ring1)

theorem rubi03_01_04UnreleasedRule024XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_04UnreleasedRule024XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.heads rubi03_01_04UnreleasedRule024XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_04UnreleasedRule024XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.heads, rubi03_01_04UnreleasedRule024XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts.heads], fun E _ => rubi03_01_04UnreleasedRule024XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E)
      (LogDerivativeLaws.real_with_heads E)⟩

/-- The unreleased Rubi rule 3.1.4 #25, without its selection tests: no condition is left. -/
def rubi03_01_04UnreleasedRule025XPowerTimesLinearPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions : CalculusRule := { rubi03_01_04UnreleasedRule025XPowerTimesLinearPowerTimesLinearInLogOfXPowerByParts with
  id := rubi03_01_04UnreleasedRule025XPowerTimesLinearPowerTimesLinearInLogOfXPowerByParts.id ++ "WithoutSelectionConditions"
  description := "The unreleased Rubi rule 3.1.4 #25, without its selection tests"
  conditions := [] }

/-- The heads this rule uses, with their registered meanings. -/
def rubi03_01_04UnreleasedRule025XPowerTimesLinearPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.heads : List HeadSemantics := rubi03_01_04UnreleasedRule025XPowerTimesLinearPowerTimesLinearInLogOfXPowerByParts.heads

theorem rubi03_01_04UnreleasedRule025XPowerTimesLinearPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi03_01_04UnreleasedRule025XPowerTimesLinearPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.conditions rubi03_01_04UnreleasedRule025XPowerTimesLinearPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.body rubi03_01_04UnreleasedRule025XPowerTimesLinearPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.result
        rubi03_01_04UnreleasedRule025XPowerTimesLinearPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2
      .mul (.var "c") (.pow (.var "x") (.var "n")))))))
    (V' := derivative% {rubi03_01_04UnreleasedRule025XPowerTimesLinearPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c")
          (.pow (.var "x") (.var "n"))))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.var "I2")))
    (T' := derivative% {rubi03_01_04UnreleasedRule025XPowerTimesLinearPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi03_01_04UnreleasedRule025XPowerTimesLinearPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions, rubi03_01_04UnreleasedRule025XPowerTimesLinearPowerTimesLinearInLogOfXPowerByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, IsDifferentiableTerm, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.lnDefined (env "c" * P.pow x (env "n")) := by tauto
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.ln lc l0 rfl
  have n0 := lc.ln_ne _ l0
  have a0 := left_ne_zero_of_mul n0
  have b0 := right_ne_zero_of_mul n0
  have d5 : P.powDefined x (env "n") := by tauto
  have n5 := L.pow.ne_zero _ _ d5
  have m5 := L.alg.ne_zero _ _ d5
  have t5 := L.pow.shift_defined _ _ (-1) d5
  have r5 : P.pow x (env "n" + -1) = P.pow x (env "n") * x⁻¹ := by
    have := L.pow.pow_eq_pow_mul_zpow (-1) n5 (rfl : (env "n" + ((-1 : ℤ) : 𝕜)) = env "n" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t5
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [r5]; field_simp <;> ring1)

theorem rubi03_01_04UnreleasedRule025XPowerTimesLinearPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_04UnreleasedRule025XPowerTimesLinearPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.heads rubi03_01_04UnreleasedRule025XPowerTimesLinearPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_04UnreleasedRule025XPowerTimesLinearPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.heads, rubi03_01_04UnreleasedRule025XPowerTimesLinearPowerTimesLinearInLogOfXPowerByParts.heads], fun E _ => rubi03_01_04UnreleasedRule025XPowerTimesLinearPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E)
      (LogDerivativeLaws.real_with_heads E)⟩

/-- The unreleased Rubi rule 3.1.4 #26, without its selection tests: no condition is left. -/
def rubi03_01_04UnreleasedRule026BinomialPowerTimesLinearInLogOfXPowerOverXByPartsWithoutSelectionConditions : CalculusRule := { rubi03_01_04UnreleasedRule026BinomialPowerTimesLinearInLogOfXPowerOverXByParts with
  id := rubi03_01_04UnreleasedRule026BinomialPowerTimesLinearInLogOfXPowerOverXByParts.id ++ "WithoutSelectionConditions"
  description := "The unreleased Rubi rule 3.1.4 #26, without its selection tests"
  conditions := [] }

/-- The heads this rule uses, with their registered meanings. -/
def rubi03_01_04UnreleasedRule026BinomialPowerTimesLinearInLogOfXPowerOverXByPartsWithoutSelectionConditions.heads : List HeadSemantics := rubi03_01_04UnreleasedRule026BinomialPowerTimesLinearInLogOfXPowerOverXByParts.heads

theorem rubi03_01_04UnreleasedRule026BinomialPowerTimesLinearInLogOfXPowerOverXByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi03_01_04UnreleasedRule026BinomialPowerTimesLinearInLogOfXPowerOverXByPartsWithoutSelectionConditions.conditions rubi03_01_04UnreleasedRule026BinomialPowerTimesLinearInLogOfXPowerOverXByPartsWithoutSelectionConditions.body rubi03_01_04UnreleasedRule026BinomialPowerTimesLinearInLogOfXPowerOverXByPartsWithoutSelectionConditions.result
        rubi03_01_04UnreleasedRule026BinomialPowerTimesLinearInLogOfXPowerOverXByPartsWithoutSelectionConditions.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2
      .mul (.var "c") (.pow (.var "x") (.var "n")))))))
    (V' := derivative% {rubi03_01_04UnreleasedRule026BinomialPowerTimesLinearInLogOfXPowerOverXByPartsWithoutSelectionConditions with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c")
          (.pow (.var "x") (.var "n"))))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.var "I2")))
    (T' := derivative% {rubi03_01_04UnreleasedRule026BinomialPowerTimesLinearInLogOfXPowerOverXByPartsWithoutSelectionConditions with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inr rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi03_01_04UnreleasedRule026BinomialPowerTimesLinearInLogOfXPowerOverXByPartsWithoutSelectionConditions, rubi03_01_04UnreleasedRule026BinomialPowerTimesLinearInLogOfXPowerOverXByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, one_mul, IsDifferentiableTerm, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.lnDefined (env "c" * P.pow x (env "n")) := by tauto
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.ln lc l0 rfl
  have n0 := lc.ln_ne _ l0
  have a0 := left_ne_zero_of_mul n0
  have b0 := right_ne_zero_of_mul n0
  have d5 : P.powDefined x (env "n") := by tauto
  have n5 := L.pow.ne_zero _ _ d5
  have m5 := L.alg.ne_zero _ _ d5
  have t5 := L.pow.shift_defined _ _ (-1) d5
  have r5 : P.pow x (env "n" + -1) = P.pow x (env "n") * x⁻¹ := by
    have := L.pow.pow_eq_pow_mul_zpow (-1) n5 (rfl : (env "n" + ((-1 : ℤ) : 𝕜)) = env "n" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t5
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [r5]; field_simp <;> ring1)

theorem rubi03_01_04UnreleasedRule026BinomialPowerTimesLinearInLogOfXPowerOverXByPartsWithoutSelectionConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_04UnreleasedRule026BinomialPowerTimesLinearInLogOfXPowerOverXByPartsWithoutSelectionConditions.heads rubi03_01_04UnreleasedRule026BinomialPowerTimesLinearInLogOfXPowerOverXByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_04UnreleasedRule026BinomialPowerTimesLinearInLogOfXPowerOverXByPartsWithoutSelectionConditions.heads, rubi03_01_04UnreleasedRule026BinomialPowerTimesLinearInLogOfXPowerOverXByParts.heads], fun E _ => rubi03_01_04UnreleasedRule026BinomialPowerTimesLinearInLogOfXPowerOverXByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E)
      (LogDerivativeLaws.real_with_heads E)⟩

/-- The unreleased Rubi rule 3.1.4 #27, without its selection tests: no condition is left. -/
def rubi03_01_04UnreleasedRule027XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions : CalculusRule := { rubi03_01_04UnreleasedRule027XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts with
  id := rubi03_01_04UnreleasedRule027XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts.id ++ "WithoutSelectionConditions"
  description := "The unreleased Rubi rule 3.1.4 #27, without its selection tests"
  conditions := [] }

/-- The heads this rule uses, with their registered meanings. -/
def rubi03_01_04UnreleasedRule027XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.heads : List HeadSemantics := rubi03_01_04UnreleasedRule027XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts.heads

theorem rubi03_01_04UnreleasedRule027XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi03_01_04UnreleasedRule027XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.conditions rubi03_01_04UnreleasedRule027XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.body rubi03_01_04UnreleasedRule027XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.result
        rubi03_01_04UnreleasedRule027XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2
      .mul (.var "c") (.pow (.var "x") (.var "n")))))))
    (V' := derivative% {rubi03_01_04UnreleasedRule027XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c")
          (.pow (.var "x") (.var "n"))))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.var "I2")))
    (T' := derivative% {rubi03_01_04UnreleasedRule027XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi03_01_04UnreleasedRule027XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions, rubi03_01_04UnreleasedRule027XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, IsDifferentiableTerm, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.lnDefined (env "c" * P.pow x (env "n")) := by tauto
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.ln lc l0 rfl
  have n0 := lc.ln_ne _ l0
  have a0 := left_ne_zero_of_mul n0
  have b0 := right_ne_zero_of_mul n0
  have d5 : P.powDefined x (env "n") := by tauto
  have n5 := L.pow.ne_zero _ _ d5
  have m5 := L.alg.ne_zero _ _ d5
  have t5 := L.pow.shift_defined _ _ (-1) d5
  have r5 : P.pow x (env "n" + -1) = P.pow x (env "n") * x⁻¹ := by
    have := L.pow.pow_eq_pow_mul_zpow (-1) n5 (rfl : (env "n" + ((-1 : ℤ) : 𝕜)) = env "n" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t5
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [r5]; field_simp <;> ring1)

theorem rubi03_01_04UnreleasedRule027XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_04UnreleasedRule027XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.heads rubi03_01_04UnreleasedRule027XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_04UnreleasedRule027XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.heads, rubi03_01_04UnreleasedRule027XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts.heads], fun E _ => rubi03_01_04UnreleasedRule027XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E)
      (LogDerivativeLaws.real_with_heads E)⟩

end OSR.Rubi
