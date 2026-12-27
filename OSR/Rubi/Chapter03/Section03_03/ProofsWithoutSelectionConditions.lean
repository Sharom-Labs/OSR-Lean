module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_03.StatedRules016To062AndUnreleasedRules055To060
public import OSR.Toolkit.LinearCombination
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.SharedIntegrals

/-!
# Integration by parts without the selection tests

Rubi 4.17.3.0 3.3 #26, #35 and #40 and the unreleased rules #55, #59 and #60 test their parameters to decide when to use the formula.
The variants `WithoutSelectionConditions` drop these tests: the formulas hold wherever the integrand has values.
-/

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Rubi 4.17.3.0 3.3 #26, without its selection tests: no condition is left. -/
def rubi03_03Rule026XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByPartsWithoutSelectionConditions : CalculusRule := { rubi03_03Rule026XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByParts with
  id := rubi03_03Rule026XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByParts.id ++ "WithoutSelectionConditions"
  description := "Rubi 4.17.3.0 3.3 #26, without its selection tests"
  conditions := [] }

/-- The heads this rule uses, with their registered meanings. -/
def rubi03_03Rule026XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByPartsWithoutSelectionConditions.heads : List HeadSemantics := rubi03_03Rule026XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByParts.heads

theorem rubi03_03Rule026XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi03_03Rule026XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByPartsWithoutSelectionConditions.conditions rubi03_03Rule026XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByPartsWithoutSelectionConditions.body rubi03_03Rule026XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByPartsWithoutSelectionConditions.result rubi03_03Rule026XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByPartsWithoutSelectionConditions.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2
      .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var
      "n")))))))
    (V' := derivative% {rubi03_03Rule026XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByPartsWithoutSelectionConditions with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c")
          (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n"))))))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.var
        "n")) (.var "I2"))))
    (T' := derivative% {rubi03_03Rule026XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByPartsWithoutSelectionConditions with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "e"))
          (.var "n")) (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi03_03Rule026XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByPartsWithoutSelectionConditions, rubi03_03Rule026XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, IsDifferentiableTerm, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.lnDefined (env "c" * P.pow (env "d" + (env "e" * x)) (env "n")) := by tauto
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.ln lc l0 rfl
  have n0 := lc.ln_ne _ l0
  have a0 := left_ne_zero_of_mul n0
  have b0 := right_ne_zero_of_mul n0
  have d5 : P.powDefined (env "d" + (env "e" * x)) (env "n") := by tauto
  have n5 := L.pow.ne_zero _ _ d5
  have m5 := L.alg.ne_zero _ _ d5
  have t5 := L.pow.shift_defined _ _ (-1) d5
  have r5 : P.pow (env "d" + (env "e" * x)) (env "n" + -1) = P.pow (env "d" + (env "e" * x)) (env
      "n") * (env "d" + (env "e" * x))⁻¹ := by
    have := L.pow.pow_eq_pow_mul_zpow (-1) n5 (rfl : (env "n" + ((-1 : ℤ) : 𝕜)) = env "n" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t5
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [r5]; field_simp <;> ring1)

theorem rubi03_03Rule026XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByPartsWithoutSelectionConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_03Rule026XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByPartsWithoutSelectionConditions.heads rubi03_03Rule026XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_03Rule026XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByPartsWithoutSelectionConditions.heads, rubi03_03Rule026XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByParts.heads], fun E _ => rubi03_03Rule026XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩

/-- Rubi 4.17.3.0 3.3 #35, without its selection tests: no condition is left. -/
def rubi03_03Rule035LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithoutSelectionConditions : CalculusRule := { rubi03_03Rule035LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByParts with
  id := rubi03_03Rule035LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByParts.id ++ "WithoutSelectionConditions"
  description := "Rubi 4.17.3.0 3.3 #35, without its selection tests"
  conditions := [] }

/-- The heads this rule uses, with their registered meanings. -/
def rubi03_03Rule035LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithoutSelectionConditions.heads : List HeadSemantics := rubi03_03Rule035LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByParts.heads

theorem rubi03_03Rule035LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi03_03Rule035LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithoutSelectionConditions.conditions rubi03_03Rule035LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithoutSelectionConditions.body rubi03_03Rule035LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithoutSelectionConditions.result rubi03_03Rule035LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithoutSelectionConditions.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))))
    (V' := derivative% {rubi03_03Rule035LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithoutSelectionConditions with
      result := (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "m"))))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.var "m") (.var "I2"))))
    (T' := derivative% {rubi03_03Rule035LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithoutSelectionConditions with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.var "m") (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi03_03Rule035LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithoutSelectionConditions, rubi03_03Rule035LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, one_mul, IsDifferentiableTerm, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.lnDefined (env "f" * P.pow x (env "m")) := by tauto
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.ln lc l0 rfl
  have n0 := lc.ln_ne _ l0
  have a0 := left_ne_zero_of_mul n0
  have b0 := right_ne_zero_of_mul n0
  have d5 : P.powDefined x (env "m") := by tauto
  have n5 := L.pow.ne_zero _ _ d5
  have m5 := L.alg.ne_zero _ _ d5
  have t5 := L.pow.shift_defined _ _ (-1) d5
  have r5 : P.pow x (env "m" + -1) = P.pow x (env "m") * x⁻¹ := by
    have := L.pow.pow_eq_pow_mul_zpow (-1) n5 (rfl : (env "m" + ((-1 : ℤ) : 𝕜)) = env "m" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t5
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [r5]; field_simp <;> ring1)

theorem rubi03_03Rule035LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithoutSelectionConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_03Rule035LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithoutSelectionConditions.heads rubi03_03Rule035LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_03Rule035LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithoutSelectionConditions.heads, rubi03_03Rule035LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByParts.heads], fun E _ => rubi03_03Rule035LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩

/-- Rubi 4.17.3.0 3.3 #40, without its selection tests: no condition is left. -/
def rubi03_03Rule040XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithoutSelectionConditions : CalculusRule := { rubi03_03Rule040XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByParts with
  id := rubi03_03Rule040XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByParts.id ++ "WithoutSelectionConditions"
  description := "Rubi 4.17.3.0 3.3 #40, without its selection tests"
  conditions := [] }

/-- The heads this rule uses, with their registered meanings. -/
def rubi03_03Rule040XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithoutSelectionConditions.heads : List HeadSemantics := rubi03_03Rule040XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByParts.heads

theorem rubi03_03Rule040XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi03_03Rule040XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithoutSelectionConditions.conditions rubi03_03Rule040XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithoutSelectionConditions.body rubi03_03Rule040XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithoutSelectionConditions.result rubi03_03Rule040XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithoutSelectionConditions.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))))
    (V' := derivative% {rubi03_03Rule040XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithoutSelectionConditions with
      result := (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "m"))))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.var "m") (.var "I2"))))
    (T' := derivative% {rubi03_03Rule040XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithoutSelectionConditions with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.var "m") (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi03_03Rule040XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithoutSelectionConditions, rubi03_03Rule040XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, one_mul, IsDifferentiableTerm, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.lnDefined (env "f" * P.pow x (env "m")) := by tauto
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.ln lc l0 rfl
  have n0 := lc.ln_ne _ l0
  have a0 := left_ne_zero_of_mul n0
  have b0 := right_ne_zero_of_mul n0
  have d5 : P.powDefined x (env "m") := by tauto
  have n5 := L.pow.ne_zero _ _ d5
  have m5 := L.alg.ne_zero _ _ d5
  have t5 := L.pow.shift_defined _ _ (-1) d5
  have r5 : P.pow x (env "m" + -1) = P.pow x (env "m") * x⁻¹ := by
    have := L.pow.pow_eq_pow_mul_zpow (-1) n5 (rfl : (env "m" + ((-1 : ℤ) : 𝕜)) = env "m" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t5
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [r5]; field_simp <;> ring1)

theorem rubi03_03Rule040XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithoutSelectionConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_03Rule040XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithoutSelectionConditions.heads rubi03_03Rule040XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_03Rule040XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithoutSelectionConditions.heads, rubi03_03Rule040XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByParts.heads], fun E _ => rubi03_03Rule040XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩

/-- The unreleased Rubi rule 3.3 #55, without its selection tests: no condition is left. -/
def rubi03_03UnreleasedRule055XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByPartsWithoutSelectionConditions : CalculusRule := { rubi03_03UnreleasedRule055XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByParts with
  id := rubi03_03UnreleasedRule055XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByParts.id ++ "WithoutSelectionConditions"
  description := "The unreleased Rubi rule 3.3 #55, without its selection tests"
  conditions := [] }

/-- The heads this rule uses, with their registered meanings. -/
def rubi03_03UnreleasedRule055XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByPartsWithoutSelectionConditions.heads : List HeadSemantics := rubi03_03UnreleasedRule055XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByParts.heads

theorem rubi03_03UnreleasedRule055XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi03_03UnreleasedRule055XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByPartsWithoutSelectionConditions.conditions rubi03_03UnreleasedRule055XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByPartsWithoutSelectionConditions.body rubi03_03UnreleasedRule055XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByPartsWithoutSelectionConditions.result
        rubi03_03UnreleasedRule055XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByPartsWithoutSelectionConditions.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2
      .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var
      "n")))))))
    (V' := derivative% {rubi03_03UnreleasedRule055XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByPartsWithoutSelectionConditions with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c")
          (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n"))))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))
        (.var "n")) (.var "I2")))
    (T' := derivative% {rubi03_03UnreleasedRule055XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByPartsWithoutSelectionConditions with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var
          "e")) (.var "n")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi03_03UnreleasedRule055XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByPartsWithoutSelectionConditions, rubi03_03UnreleasedRule055XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, IsDifferentiableTerm, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.lnDefined (env "c" * P.pow (env "d" + (env "e" * x)) (env "n")) := by tauto
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.ln lc l0 rfl
  have n0 := lc.ln_ne _ l0
  have a0 := left_ne_zero_of_mul n0
  have b0 := right_ne_zero_of_mul n0
  have d5 : P.powDefined (env "d" + (env "e" * x)) (env "n") := by tauto
  have n5 := L.pow.ne_zero _ _ d5
  have m5 := L.alg.ne_zero _ _ d5
  have t5 := L.pow.shift_defined _ _ (-1) d5
  have r5 : P.pow (env "d" + (env "e" * x)) (env "n" + -1) = P.pow (env "d" + (env "e" * x)) (env
      "n") * (env "d" + (env "e" * x))⁻¹ := by
    have := L.pow.pow_eq_pow_mul_zpow (-1) n5 (rfl : (env "n" + ((-1 : ℤ) : 𝕜)) = env "n" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t5
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [r5]; field_simp <;> ring1)

theorem rubi03_03UnreleasedRule055XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByPartsWithoutSelectionConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_03UnreleasedRule055XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByPartsWithoutSelectionConditions.heads rubi03_03UnreleasedRule055XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_03UnreleasedRule055XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByPartsWithoutSelectionConditions.heads, rubi03_03UnreleasedRule055XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByParts.heads], fun E _ => rubi03_03UnreleasedRule055XPowerTimesBinomialPowerTimesLinearInLogOfLinearPowerByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E)
      (LogDerivativeLaws.real_with_heads E)⟩

/-- The unreleased Rubi rule 3.3 #59, without its selection tests: no condition is left. -/
def rubi03_03UnreleasedRule059LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithoutSelectionConditions : CalculusRule := { rubi03_03UnreleasedRule059LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByParts with
  id := rubi03_03UnreleasedRule059LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByParts.id ++ "WithoutSelectionConditions"
  description := "The unreleased Rubi rule 3.3 #59, without its selection tests"
  conditions := [] }

/-- The heads this rule uses, with their registered meanings. -/
def rubi03_03UnreleasedRule059LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithoutSelectionConditions.heads : List HeadSemantics := rubi03_03UnreleasedRule059LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByParts.heads

theorem rubi03_03UnreleasedRule059LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi03_03UnreleasedRule059LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithoutSelectionConditions.conditions rubi03_03UnreleasedRule059LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithoutSelectionConditions.body rubi03_03UnreleasedRule059LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithoutSelectionConditions.result
        rubi03_03UnreleasedRule059LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithoutSelectionConditions.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))))
    (V' := derivative% {rubi03_03UnreleasedRule059LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithoutSelectionConditions with
      result := (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "m"))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.int (-1)) (.var "m")) (.var "I2")))
    (T' := derivative% {rubi03_03UnreleasedRule059LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithoutSelectionConditions with
      result := (.app2 .mul (.app2 .mul (.int (-1)) (.var "m")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi03_03UnreleasedRule059LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithoutSelectionConditions, rubi03_03UnreleasedRule059LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, one_mul, IsDifferentiableTerm, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.lnDefined (env "f" * P.pow x (env "m")) := by tauto
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.ln lc l0 rfl
  have n0 := lc.ln_ne _ l0
  have a0 := left_ne_zero_of_mul n0
  have b0 := right_ne_zero_of_mul n0
  have d5 : P.powDefined x (env "m") := by tauto
  have n5 := L.pow.ne_zero _ _ d5
  have m5 := L.alg.ne_zero _ _ d5
  have t5 := L.pow.shift_defined _ _ (-1) d5
  have r5 : P.pow x (env "m" + -1) = P.pow x (env "m") * x⁻¹ := by
    have := L.pow.pow_eq_pow_mul_zpow (-1) n5 (rfl : (env "m" + ((-1 : ℤ) : 𝕜)) = env "m" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t5
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [r5]; field_simp <;> ring1)

theorem rubi03_03UnreleasedRule059LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithoutSelectionConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_03UnreleasedRule059LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithoutSelectionConditions.heads rubi03_03UnreleasedRule059LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_03UnreleasedRule059LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithoutSelectionConditions.heads, rubi03_03UnreleasedRule059LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByParts.heads], fun E _ => rubi03_03UnreleasedRule059LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E)
      (LogDerivativeLaws.real_with_heads E)⟩

/-- The unreleased Rubi rule 3.3 #60, without its selection tests: no condition is left. -/
def rubi03_03UnreleasedRule060XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithoutSelectionConditions : CalculusRule := { rubi03_03UnreleasedRule060XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByParts with
  id := rubi03_03UnreleasedRule060XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByParts.id ++ "WithoutSelectionConditions"
  description := "The unreleased Rubi rule 3.3 #60, without its selection tests"
  conditions := [] }

/-- The heads this rule uses, with their registered meanings. -/
def rubi03_03UnreleasedRule060XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithoutSelectionConditions.heads : List HeadSemantics := rubi03_03UnreleasedRule060XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByParts.heads

theorem rubi03_03UnreleasedRule060XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi03_03UnreleasedRule060XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithoutSelectionConditions.conditions rubi03_03UnreleasedRule060XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithoutSelectionConditions.body rubi03_03UnreleasedRule060XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithoutSelectionConditions.result
        rubi03_03UnreleasedRule060XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithoutSelectionConditions.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))))
    (V' := derivative% {rubi03_03UnreleasedRule060XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithoutSelectionConditions with
      result := (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "m"))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.int (-1)) (.var "m")) (.var "I2")))
    (T' := derivative% {rubi03_03UnreleasedRule060XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithoutSelectionConditions with
      result := (.app2 .mul (.app2 .mul (.int (-1)) (.var "m")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi03_03UnreleasedRule060XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithoutSelectionConditions, rubi03_03UnreleasedRule060XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, one_mul, IsDifferentiableTerm, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.lnDefined (env "f" * P.pow x (env "m")) := by tauto
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.ln lc l0 rfl
  have n0 := lc.ln_ne _ l0
  have a0 := left_ne_zero_of_mul n0
  have b0 := right_ne_zero_of_mul n0
  have d5 : P.powDefined x (env "m") := by tauto
  have n5 := L.pow.ne_zero _ _ d5
  have m5 := L.alg.ne_zero _ _ d5
  have t5 := L.pow.shift_defined _ _ (-1) d5
  have r5 : P.pow x (env "m" + -1) = P.pow x (env "m") * x⁻¹ := by
    have := L.pow.pow_eq_pow_mul_zpow (-1) n5 (rfl : (env "m" + ((-1 : ℤ) : 𝕜)) = env "m" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t5
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [r5]; field_simp <;> ring1)

theorem rubi03_03UnreleasedRule060XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithoutSelectionConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_03UnreleasedRule060XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithoutSelectionConditions.heads rubi03_03UnreleasedRule060XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_03UnreleasedRule060XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithoutSelectionConditions.heads, rubi03_03UnreleasedRule060XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByParts.heads], fun E _ => rubi03_03UnreleasedRule060XPowerTimesLogOfXPowerTimesPowerOfLinearInLogOfLinearPowerByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E)
      (LogDerivativeLaws.real_with_heads E)⟩

end OSR.Rubi
