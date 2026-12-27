module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_01_03.StatedRules001To020AndUnreleasedRules018To020
public import OSR.Toolkit.LinearCombination
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.SharedIntegrals

/-!
# Integration by parts without the selection tests

Rubi 4.17.3.0 3.1.3 #1 and #19 and the unreleased rules #18 and #20 test their parameters to decide when to use the formula.
The variants `WithoutSelectionConditions` drop these tests: the formulas hold wherever the integrand has values.
-/

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Rubi 4.17.3.0 3.1.3 #1, without its selection tests: no condition is left. -/
def rubi03_01_03Rule001BinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions : CalculusRule := { rubi03_01_03Rule001BinomialPowerTimesLinearInLogOfXPowerByParts with
  id := rubi03_01_03Rule001BinomialPowerTimesLinearInLogOfXPowerByParts.id ++ "WithoutSelectionConditions"
  description := "Rubi 4.17.3.0 3.1.3 #1, without its selection tests"
  conditions := [] }

/-- The heads this rule uses, with their registered meanings. -/
def rubi03_01_03Rule001BinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.heads : List HeadSemantics := rubi03_01_03Rule001BinomialPowerTimesLinearInLogOfXPowerByParts.heads

theorem rubi03_01_03Rule001BinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi03_01_03Rule001BinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.conditions rubi03_01_03Rule001BinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.body rubi03_01_03Rule001BinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.result rubi03_01_03Rule001BinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2
      .mul (.var "c") (.pow (.var "x") (.var "n")))))))
    (V' := derivative% {rubi03_01_03Rule001BinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c")
          (.pow (.var "x") (.var "n"))))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.var "I2")))
    (T' := derivative% {rubi03_01_03Rule001BinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inr rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi03_01_03Rule001BinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions, rubi03_01_03Rule001BinomialPowerTimesLinearInLogOfXPowerByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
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

theorem rubi03_01_03Rule001BinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_03Rule001BinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.heads rubi03_01_03Rule001BinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_03Rule001BinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.heads, rubi03_01_03Rule001BinomialPowerTimesLinearInLogOfXPowerByParts.heads], fun E _ => rubi03_01_03Rule001BinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩

/-- Rubi 4.17.3.0 3.1.3 #19, without its selection tests: no condition is left. -/
def rubi03_01_03Rule019BinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions : CalculusRule := { rubi03_01_03Rule019BinomialPowerTimesLinearInLogOfXPowerByParts with
  id := rubi03_01_03Rule019BinomialPowerTimesLinearInLogOfXPowerByParts.id ++ "WithoutSelectionConditions"
  description := "Rubi 4.17.3.0 3.1.3 #19, without its selection tests"
  conditions := [] }

/-- The heads this rule uses, with their registered meanings. -/
def rubi03_01_03Rule019BinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.heads : List HeadSemantics := rubi03_01_03Rule019BinomialPowerTimesLinearInLogOfXPowerByParts.heads

theorem rubi03_01_03Rule019BinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi03_01_03Rule019BinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.conditions rubi03_01_03Rule019BinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.body rubi03_01_03Rule019BinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.result rubi03_01_03Rule019BinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2
      .mul (.var "c") (.pow (.var "x") (.var "n")))))))
    (V' := derivative% {rubi03_01_03Rule019BinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c")
          (.pow (.var "x") (.var "n"))))))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "I2"))))
    (T' := derivative% {rubi03_01_03Rule019BinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi03_01_03Rule019BinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions, rubi03_01_03Rule019BinomialPowerTimesLinearInLogOfXPowerByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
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

theorem rubi03_01_03Rule019BinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_03Rule019BinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.heads rubi03_01_03Rule019BinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_03Rule019BinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.heads, rubi03_01_03Rule019BinomialPowerTimesLinearInLogOfXPowerByParts.heads], fun E _ => rubi03_01_03Rule019BinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩

/-- The unreleased Rubi rule 3.1.3 #18, without its selection tests: no condition is left. -/
def rubi03_01_03UnreleasedRule018BinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions : CalculusRule := { rubi03_01_03UnreleasedRule018BinomialPowerTimesLinearInLogOfXPowerByParts with
  id := rubi03_01_03UnreleasedRule018BinomialPowerTimesLinearInLogOfXPowerByParts.id ++ "WithoutSelectionConditions"
  description := "The unreleased Rubi rule 3.1.3 #18, without its selection tests"
  conditions := [] }

/-- The heads this rule uses, with their registered meanings. -/
def rubi03_01_03UnreleasedRule018BinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.heads : List HeadSemantics := rubi03_01_03UnreleasedRule018BinomialPowerTimesLinearInLogOfXPowerByParts.heads

theorem rubi03_01_03UnreleasedRule018BinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi03_01_03UnreleasedRule018BinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.conditions rubi03_01_03UnreleasedRule018BinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.body rubi03_01_03UnreleasedRule018BinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.result
        rubi03_01_03UnreleasedRule018BinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2
      .mul (.var "c") (.pow (.var "x") (.var "n")))))))
    (V' := derivative% {rubi03_01_03UnreleasedRule018BinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c")
          (.pow (.var "x") (.var "n"))))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.var "I2")))
    (T' := derivative% {rubi03_01_03UnreleasedRule018BinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi03_01_03UnreleasedRule018BinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions, rubi03_01_03UnreleasedRule018BinomialPowerTimesLinearInLogOfXPowerByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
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

theorem rubi03_01_03UnreleasedRule018BinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_03UnreleasedRule018BinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.heads rubi03_01_03UnreleasedRule018BinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_03UnreleasedRule018BinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.heads, rubi03_01_03UnreleasedRule018BinomialPowerTimesLinearInLogOfXPowerByParts.heads], fun E _ => rubi03_01_03UnreleasedRule018BinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E)
      (LogDerivativeLaws.real_with_heads E)⟩

/-- The unreleased Rubi rule 3.1.3 #20, without its selection tests: no condition is left. -/
def rubi03_01_03UnreleasedRule020BinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions : CalculusRule := { rubi03_01_03UnreleasedRule020BinomialPowerTimesLinearInLogOfXPowerByParts with
  id := rubi03_01_03UnreleasedRule020BinomialPowerTimesLinearInLogOfXPowerByParts.id ++ "WithoutSelectionConditions"
  description := "The unreleased Rubi rule 3.1.3 #20, without its selection tests"
  conditions := [] }

/-- The heads this rule uses, with their registered meanings. -/
def rubi03_01_03UnreleasedRule020BinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.heads : List HeadSemantics := rubi03_01_03UnreleasedRule020BinomialPowerTimesLinearInLogOfXPowerByParts.heads

theorem rubi03_01_03UnreleasedRule020BinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi03_01_03UnreleasedRule020BinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.conditions rubi03_01_03UnreleasedRule020BinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.body rubi03_01_03UnreleasedRule020BinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.result
        rubi03_01_03UnreleasedRule020BinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2
      .mul (.var "c") (.pow (.var "x") (.var "n")))))))
    (V' := derivative% {rubi03_01_03UnreleasedRule020BinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c")
          (.pow (.var "x") (.var "n"))))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.var "I2")))
    (T' := derivative% {rubi03_01_03UnreleasedRule020BinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi03_01_03UnreleasedRule020BinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions, rubi03_01_03UnreleasedRule020BinomialPowerTimesLinearInLogOfXPowerByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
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

theorem rubi03_01_03UnreleasedRule020BinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_03UnreleasedRule020BinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.heads rubi03_01_03UnreleasedRule020BinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_03UnreleasedRule020BinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.heads, rubi03_01_03UnreleasedRule020BinomialPowerTimesLinearInLogOfXPowerByParts.heads], fun E _ => rubi03_01_03UnreleasedRule020BinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E)
      (LogDerivativeLaws.real_with_heads E)⟩

end OSR.Rubi
