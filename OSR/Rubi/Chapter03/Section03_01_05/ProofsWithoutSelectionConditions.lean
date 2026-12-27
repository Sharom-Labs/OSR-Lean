module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_01_05.StatedRules003To050AndUnreleasedRules042To057
public import OSR.Toolkit.LinearCombination
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.SharedIntegrals

/-!
# Integration by parts without the selection tests

Rubi 4.17.3.0 3.1.5 #3, #4, #38, #42, #43, #48, #49 and #50 and the unreleased rules #42, #51, #53, #54, #55, #56 and #57 test their parameters to decide when to use the formula.
The variants `WithoutSelectionConditions` drop these tests: the formulas hold wherever the integrand has values.
-/

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Rubi 4.17.3.0 3.1.5 #50, without its selection tests: no condition is left. -/
def rubi03_01_05Rule050XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions : CalculusRule := { rubi03_01_05Rule050XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts with
  id := rubi03_01_05Rule050XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts.id ++ "WithoutSelectionConditions"
  description := "Rubi 4.17.3.0 3.1.5 #50, without its selection tests"
  conditions := [] }

/-- The heads this rule uses, with their registered meanings. -/
def rubi03_01_05Rule050XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions.heads : List HeadSemantics := rubi03_01_05Rule050XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts.heads

theorem rubi03_01_05Rule050XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi03_01_05Rule050XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions.conditions rubi03_01_05Rule050XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions.body rubi03_01_05Rule050XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions.result rubi03_01_05Rule050XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app1 .ln (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e")
      (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))) (.var "r")))))
    (V' := derivative% {rubi03_01_05Rule050XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions with
      result := (.app1 .ln (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var
          "f") (.pow (.var "x") (.var "m")))) (.var "r"))))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "f") (.var "m")) (.var
        "r")) (.var "I2"))))
    (T' := derivative% {rubi03_01_05Rule050XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "f") (.var "m"))
          (.var "r")) (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi03_01_05Rule050XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions, rubi03_01_05Rule050XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, mul_one, IsDifferentiableTerm, Expr.varList, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.lnDefined (env "d" * P.pow (env "e" + (env "f" * P.pow x (env "m"))) (env "r")) :=
      by tauto
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.ln lc l0 rfl
  have n0 := lc.ln_ne _ l0
  have a0 := left_ne_zero_of_mul n0
  have b0 := right_ne_zero_of_mul n0
  have d5 : P.powDefined (env "e" + (env "f" * P.pow x (env "m"))) (env "r") := by tauto
  have n5 := L.pow.ne_zero _ _ d5
  have m5 := L.alg.ne_zero _ _ d5
  have t5 := L.pow.shift_defined _ _ (-1) d5
  have r5 : P.pow (env "e" + (env "f" * P.pow x (env "m"))) (env "r" + -1) = P.pow (env "e" + (env
      "f" * P.pow x (env "m"))) (env "r") * (env "e" + (env "f" * P.pow x (env "m")))⁻¹ := by
    have := L.pow.pow_eq_pow_mul_zpow (-1) n5 (rfl : (env "r" + ((-1 : ℤ) : 𝕜)) = env "r" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t5
  have d11 : P.powDefined x (env "m") := by tauto
  have n11 := L.pow.ne_zero _ _ d11
  have m11 := L.alg.ne_zero _ _ d11
  have t11 := L.pow.shift_defined _ _ (-1) d11
  have r11 : P.pow x (env "m" + -1) = P.pow x (env "m") * x⁻¹ := by
    have := L.pow.pow_eq_pow_mul_zpow (-1) n11 (rfl : (env "m" + ((-1 : ℤ) : 𝕜)) = env "m" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t11
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [r5, r11]; field_simp <;> ring1)

theorem rubi03_01_05Rule050XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_05Rule050XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions.heads rubi03_01_05Rule050XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_05Rule050XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions.heads, rubi03_01_05Rule050XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts.heads], fun E _ => rubi03_01_05Rule050XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩

/-- The unreleased Rubi rule 3.1.5 #42, without its selection tests: no condition is left. -/
def rubi03_01_05UnreleasedRule042XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithoutSelectionConditions : CalculusRule := { rubi03_01_05UnreleasedRule042XPowerTimesBinomialPowerTimesLogOfXPowerByParts with
  id := rubi03_01_05UnreleasedRule042XPowerTimesBinomialPowerTimesLogOfXPowerByParts.id ++ "WithoutSelectionConditions"
  description := "The unreleased Rubi rule 3.1.5 #42, without its selection tests"
  conditions := [] }

/-- The heads this rule uses, with their registered meanings. -/
def rubi03_01_05UnreleasedRule042XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithoutSelectionConditions.heads : List HeadSemantics := rubi03_01_05UnreleasedRule042XPowerTimesBinomialPowerTimesLogOfXPowerByParts.heads

theorem rubi03_01_05UnreleasedRule042XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi03_01_05UnreleasedRule042XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithoutSelectionConditions.conditions rubi03_01_05UnreleasedRule042XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithoutSelectionConditions.body rubi03_01_05UnreleasedRule042XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithoutSelectionConditions.result
        rubi03_01_05UnreleasedRule042XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithoutSelectionConditions.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))
    (V' := derivative% {rubi03_01_05UnreleasedRule042XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithoutSelectionConditions with
      result := (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.int (-1)) (.var "n")) (.var "I2")))
    (T' := derivative% {rubi03_01_05UnreleasedRule042XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithoutSelectionConditions with
      result := (.app2 .mul (.app2 .mul (.int (-1)) (.var "n")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi03_01_05UnreleasedRule042XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithoutSelectionConditions, rubi03_01_05UnreleasedRule042XPowerTimesBinomialPowerTimesLogOfXPowerByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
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

theorem rubi03_01_05UnreleasedRule042XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithoutSelectionConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_05UnreleasedRule042XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithoutSelectionConditions.heads rubi03_01_05UnreleasedRule042XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_05UnreleasedRule042XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithoutSelectionConditions.heads, rubi03_01_05UnreleasedRule042XPowerTimesBinomialPowerTimesLogOfXPowerByParts.heads], fun E _ => rubi03_01_05UnreleasedRule042XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E)
      (LogDerivativeLaws.real_with_heads E)⟩

/-- The unreleased Rubi rule 3.1.5 #51, without its selection tests: no condition is left. -/
def rubi03_01_05UnreleasedRule051XPowerTimesPowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions : CalculusRule := { rubi03_01_05UnreleasedRule051XPowerTimesPowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByParts with
  id := rubi03_01_05UnreleasedRule051XPowerTimesPowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByParts.id ++ "WithoutSelectionConditions"
  description := "The unreleased Rubi rule 3.1.5 #51, without its selection tests"
  conditions := [] }

/-- The heads this rule uses, with their registered meanings. -/
def rubi03_01_05UnreleasedRule051XPowerTimesPowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.heads : List HeadSemantics := rubi03_01_05UnreleasedRule051XPowerTimesPowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByParts.heads

theorem rubi03_01_05UnreleasedRule051XPowerTimesPowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi03_01_05UnreleasedRule051XPowerTimesPowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.conditions rubi03_01_05UnreleasedRule051XPowerTimesPowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.body rubi03_01_05UnreleasedRule051XPowerTimesPowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.result
        rubi03_01_05UnreleasedRule051XPowerTimesPowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2
      .mul (.var "f") (.pow (.var "x") (.var "r")))))))
    (V' := derivative% {rubi03_01_05UnreleasedRule051XPowerTimesPowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions with
      result := (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .mul (.var "f")
          (.pow (.var "x") (.var "r"))))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "r")) (.var "I2")))
    (T' := derivative% {rubi03_01_05UnreleasedRule051XPowerTimesPowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "r")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi03_01_05UnreleasedRule051XPowerTimesPowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions, rubi03_01_05UnreleasedRule051XPowerTimesPowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, IsDifferentiableTerm, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.lnDefined (env "f" * P.pow x (env "r")) := by tauto
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.ln lc l0 rfl
  have n0 := lc.ln_ne _ l0
  have a0 := left_ne_zero_of_mul n0
  have b0 := right_ne_zero_of_mul n0
  have d5 : P.powDefined x (env "r") := by tauto
  have n5 := L.pow.ne_zero _ _ d5
  have m5 := L.alg.ne_zero _ _ d5
  have t5 := L.pow.shift_defined _ _ (-1) d5
  have r5 : P.pow x (env "r" + -1) = P.pow x (env "r") * x⁻¹ := by
    have := L.pow.pow_eq_pow_mul_zpow (-1) n5 (rfl : (env "r" + ((-1 : ℤ) : 𝕜)) = env "r" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t5
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [r5]; field_simp <;> ring1)

theorem rubi03_01_05UnreleasedRule051XPowerTimesPowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_05UnreleasedRule051XPowerTimesPowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.heads rubi03_01_05UnreleasedRule051XPowerTimesPowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_05UnreleasedRule051XPowerTimesPowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.heads, rubi03_01_05UnreleasedRule051XPowerTimesPowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByParts.heads], fun E _ => rubi03_01_05UnreleasedRule051XPowerTimesPowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E)
      (LogDerivativeLaws.real_with_heads E)⟩

/-- The unreleased Rubi rule 3.1.5 #53, without its selection tests: no condition is left. -/
def rubi03_01_05UnreleasedRule053LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions : CalculusRule := { rubi03_01_05UnreleasedRule053LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts with
  id := rubi03_01_05UnreleasedRule053LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts.id ++ "WithoutSelectionConditions"
  description := "The unreleased Rubi rule 3.1.5 #53, without its selection tests"
  conditions := [] }

/-- The heads this rule uses, with their registered meanings. -/
def rubi03_01_05UnreleasedRule053LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions.heads : List HeadSemantics := rubi03_01_05UnreleasedRule053LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts.heads

theorem rubi03_01_05UnreleasedRule053LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi03_01_05UnreleasedRule053LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions.conditions rubi03_01_05UnreleasedRule053LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions.body rubi03_01_05UnreleasedRule053LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions.result
        rubi03_01_05UnreleasedRule053LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions.integrals := by
  refine L.shared_integral_reduction_holds (V := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln
      (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")))
    (V' := derivative% {rubi03_01_05UnreleasedRule053LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions with
      result := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var
          "c") (.pow (.var "x") (.var "n")))))) (.var "p"))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n"))
        (.var "p")) (.var "I2")))
    (T' := derivative% {rubi03_01_05UnreleasedRule053LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var
          "n")) (.var "p")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi03_01_05UnreleasedRule053LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions, rubi03_01_05UnreleasedRule053LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, mul_one, IsDifferentiableTerm, Expr.varList, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have d0 : P.powDefined (env "a" + (env "b" * I.ln (env "c" * P.pow x (env "n")))) (env "p") :=
      by tauto
  have n0 := L.pow.ne_zero _ _ d0
  have m0 := L.alg.ne_zero _ _ d0
  have t0 := L.pow.shift_defined _ _ (-1) d0
  have r0 : P.pow (env "a" + (env "b" * I.ln (env "c" * P.pow x (env "n")))) (env "p" + -1) =
      P.pow (env "a" + (env "b" * I.ln (env "c" * P.pow x (env "n")))) (env "p") * (env "a" + (env
      "b" * I.ln (env "c" * P.pow x (env "n"))))⁻¹ := by
    have := L.pow.pow_eq_pow_mul_zpow (-1) n0 (rfl : (env "p" + ((-1 : ℤ) : 𝕜)) = env "p" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t0
  have l6 : I.lnDefined (env "c" * P.pow x (env "n")) := by tauto
  obtain ⟨s6, o6⟩ := FunctionHasDerivativeAt.ln lc l6 rfl
  have n6 := lc.ln_ne _ l6
  have a6 := left_ne_zero_of_mul n6
  have b6 := right_ne_zero_of_mul n6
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
  all_goals first | assumption | tauto | ring1 | (simp only [r0, r11]; field_simp <;> ring1)

theorem rubi03_01_05UnreleasedRule053LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_05UnreleasedRule053LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions.heads rubi03_01_05UnreleasedRule053LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_05UnreleasedRule053LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions.heads, rubi03_01_05UnreleasedRule053LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts.heads], fun E _ => rubi03_01_05UnreleasedRule053LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E)
      (LogDerivativeLaws.real_with_heads E)⟩

/-- The unreleased Rubi rule 3.1.5 #54, without its selection tests: no condition is left. -/
def rubi03_01_05UnreleasedRule054LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions : CalculusRule := { rubi03_01_05UnreleasedRule054LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts with
  id := rubi03_01_05UnreleasedRule054LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts.id ++ "WithoutSelectionConditions"
  description := "The unreleased Rubi rule 3.1.5 #54, without its selection tests"
  conditions := [] }

/-- The heads this rule uses, with their registered meanings. -/
def rubi03_01_05UnreleasedRule054LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions.heads : List HeadSemantics := rubi03_01_05UnreleasedRule054LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts.heads

theorem rubi03_01_05UnreleasedRule054LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi03_01_05UnreleasedRule054LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions.conditions rubi03_01_05UnreleasedRule054LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions.body rubi03_01_05UnreleasedRule054LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions.result
        rubi03_01_05UnreleasedRule054LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app1 .ln (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e")
      (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))) (.var "r")))))
    (V' := derivative% {rubi03_01_05UnreleasedRule054LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions with
      result := (.app1 .ln (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var
          "f") (.pow (.var "x") (.var "m")))) (.var "r"))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.var "m"))
        (.var "r")) (.var "I2")))
    (T' := derivative% {rubi03_01_05UnreleasedRule054LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.var
          "m")) (.var "r")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi03_01_05UnreleasedRule054LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions, rubi03_01_05UnreleasedRule054LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, mul_one, IsDifferentiableTerm, Expr.varList, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.lnDefined (env "d" * P.pow (env "e" + (env "f" * P.pow x (env "m"))) (env "r")) :=
      by tauto
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.ln lc l0 rfl
  have n0 := lc.ln_ne _ l0
  have a0 := left_ne_zero_of_mul n0
  have b0 := right_ne_zero_of_mul n0
  have d5 : P.powDefined (env "e" + (env "f" * P.pow x (env "m"))) (env "r") := by tauto
  have n5 := L.pow.ne_zero _ _ d5
  have m5 := L.alg.ne_zero _ _ d5
  have t5 := L.pow.shift_defined _ _ (-1) d5
  have r5 : P.pow (env "e" + (env "f" * P.pow x (env "m"))) (env "r" + -1) = P.pow (env "e" + (env
      "f" * P.pow x (env "m"))) (env "r") * (env "e" + (env "f" * P.pow x (env "m")))⁻¹ := by
    have := L.pow.pow_eq_pow_mul_zpow (-1) n5 (rfl : (env "r" + ((-1 : ℤ) : 𝕜)) = env "r" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t5
  have d11 : P.powDefined x (env "m") := by tauto
  have n11 := L.pow.ne_zero _ _ d11
  have m11 := L.alg.ne_zero _ _ d11
  have t11 := L.pow.shift_defined _ _ (-1) d11
  have r11 : P.pow x (env "m" + -1) = P.pow x (env "m") * x⁻¹ := by
    have := L.pow.pow_eq_pow_mul_zpow (-1) n11 (rfl : (env "m" + ((-1 : ℤ) : 𝕜)) = env "m" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t11
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [r5, r11]; field_simp <;> ring1)

theorem rubi03_01_05UnreleasedRule054LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_05UnreleasedRule054LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions.heads rubi03_01_05UnreleasedRule054LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_05UnreleasedRule054LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions.heads, rubi03_01_05UnreleasedRule054LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts.heads], fun E _ => rubi03_01_05UnreleasedRule054LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E)
      (LogDerivativeLaws.real_with_heads E)⟩

/-- The unreleased Rubi rule 3.1.5 #55, without its selection tests: no condition is left. -/
def rubi03_01_05UnreleasedRule055XPowerTimesLogOfBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions : CalculusRule := { rubi03_01_05UnreleasedRule055XPowerTimesLogOfBinomialPowerTimesLinearInLogOfXPowerByParts with
  id := rubi03_01_05UnreleasedRule055XPowerTimesLogOfBinomialPowerTimesLinearInLogOfXPowerByParts.id ++ "WithoutSelectionConditions"
  description := "The unreleased Rubi rule 3.1.5 #55, without its selection tests"
  conditions := [] }

/-- The heads this rule uses, with their registered meanings. -/
def rubi03_01_05UnreleasedRule055XPowerTimesLogOfBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.heads : List HeadSemantics := rubi03_01_05UnreleasedRule055XPowerTimesLogOfBinomialPowerTimesLinearInLogOfXPowerByParts.heads

theorem rubi03_01_05UnreleasedRule055XPowerTimesLogOfBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi03_01_05UnreleasedRule055XPowerTimesLogOfBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.conditions rubi03_01_05UnreleasedRule055XPowerTimesLogOfBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.body rubi03_01_05UnreleasedRule055XPowerTimesLogOfBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.result
        rubi03_01_05UnreleasedRule055XPowerTimesLogOfBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2
      .mul (.var "c") (.pow (.var "x") (.var "n")))))))
    (V' := derivative% {rubi03_01_05UnreleasedRule055XPowerTimesLogOfBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c")
          (.pow (.var "x") (.var "n"))))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.var "I2")))
    (T' := derivative% {rubi03_01_05UnreleasedRule055XPowerTimesLogOfBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi03_01_05UnreleasedRule055XPowerTimesLogOfBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions, rubi03_01_05UnreleasedRule055XPowerTimesLogOfBinomialPowerTimesLinearInLogOfXPowerByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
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

theorem rubi03_01_05UnreleasedRule055XPowerTimesLogOfBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_05UnreleasedRule055XPowerTimesLogOfBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.heads rubi03_01_05UnreleasedRule055XPowerTimesLogOfBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_05UnreleasedRule055XPowerTimesLogOfBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.heads, rubi03_01_05UnreleasedRule055XPowerTimesLogOfBinomialPowerTimesLinearInLogOfXPowerByParts.heads], fun E _ => rubi03_01_05UnreleasedRule055XPowerTimesLogOfBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E)
      (LogDerivativeLaws.real_with_heads E)⟩

/-- The unreleased Rubi rule 3.1.5 #56, without its selection tests: no condition is left. -/
def rubi03_01_05UnreleasedRule056XPowerTimesLogOfBinomialTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions : CalculusRule := { rubi03_01_05UnreleasedRule056XPowerTimesLogOfBinomialTimesPowerOfLinearInLogOfXPowerByParts with
  id := rubi03_01_05UnreleasedRule056XPowerTimesLogOfBinomialTimesPowerOfLinearInLogOfXPowerByParts.id ++ "WithoutSelectionConditions"
  description := "The unreleased Rubi rule 3.1.5 #56, without its selection tests"
  conditions := [] }

/-- The heads this rule uses, with their registered meanings. -/
def rubi03_01_05UnreleasedRule056XPowerTimesLogOfBinomialTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions.heads : List HeadSemantics := rubi03_01_05UnreleasedRule056XPowerTimesLogOfBinomialTimesPowerOfLinearInLogOfXPowerByParts.heads

theorem rubi03_01_05UnreleasedRule056XPowerTimesLogOfBinomialTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi03_01_05UnreleasedRule056XPowerTimesLogOfBinomialTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions.conditions rubi03_01_05UnreleasedRule056XPowerTimesLogOfBinomialTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions.body rubi03_01_05UnreleasedRule056XPowerTimesLogOfBinomialTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions.result
        rubi03_01_05UnreleasedRule056XPowerTimesLogOfBinomialTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions.integrals := by
  refine L.shared_integral_reduction_holds (V := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln
      (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")))
    (V' := derivative% {rubi03_01_05UnreleasedRule056XPowerTimesLogOfBinomialTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions with
      result := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var
          "c") (.pow (.var "x") (.var "n")))))) (.var "p"))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n"))
        (.var "p")) (.var "I2")))
    (T' := derivative% {rubi03_01_05UnreleasedRule056XPowerTimesLogOfBinomialTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var
          "n")) (.var "p")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi03_01_05UnreleasedRule056XPowerTimesLogOfBinomialTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions, rubi03_01_05UnreleasedRule056XPowerTimesLogOfBinomialTimesPowerOfLinearInLogOfXPowerByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, mul_one, IsDifferentiableTerm, Expr.varList, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have d0 : P.powDefined (env "a" + (env "b" * I.ln (env "c" * P.pow x (env "n")))) (env "p") :=
      by tauto
  have n0 := L.pow.ne_zero _ _ d0
  have m0 := L.alg.ne_zero _ _ d0
  have t0 := L.pow.shift_defined _ _ (-1) d0
  have r0 : P.pow (env "a" + (env "b" * I.ln (env "c" * P.pow x (env "n")))) (env "p" + -1) =
      P.pow (env "a" + (env "b" * I.ln (env "c" * P.pow x (env "n")))) (env "p") * (env "a" + (env
      "b" * I.ln (env "c" * P.pow x (env "n"))))⁻¹ := by
    have := L.pow.pow_eq_pow_mul_zpow (-1) n0 (rfl : (env "p" + ((-1 : ℤ) : 𝕜)) = env "p" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t0
  have l6 : I.lnDefined (env "c" * P.pow x (env "n")) := by tauto
  obtain ⟨s6, o6⟩ := FunctionHasDerivativeAt.ln lc l6 rfl
  have n6 := lc.ln_ne _ l6
  have a6 := left_ne_zero_of_mul n6
  have b6 := right_ne_zero_of_mul n6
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
  all_goals first | assumption | tauto | ring1 | (simp only [r0, r11]; field_simp <;> ring1)

theorem rubi03_01_05UnreleasedRule056XPowerTimesLogOfBinomialTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_05UnreleasedRule056XPowerTimesLogOfBinomialTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions.heads rubi03_01_05UnreleasedRule056XPowerTimesLogOfBinomialTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_05UnreleasedRule056XPowerTimesLogOfBinomialTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions.heads, rubi03_01_05UnreleasedRule056XPowerTimesLogOfBinomialTimesPowerOfLinearInLogOfXPowerByParts.heads], fun E _ => rubi03_01_05UnreleasedRule056XPowerTimesLogOfBinomialTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E)
      (LogDerivativeLaws.real_with_heads E)⟩

/-- Rubi 4.17.3.0 3.1.5 #3, without its selection tests: no condition is left. -/
def rubi03_01_05Rule003XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithoutSelectionConditions : CalculusRule := { rubi03_01_05Rule003XPowerTimesBinomialPowerTimesLogOfXPowerByParts with
  id := rubi03_01_05Rule003XPowerTimesBinomialPowerTimesLogOfXPowerByParts.id ++ "WithoutSelectionConditions"
  description := "Rubi 4.17.3.0 3.1.5 #3, without its selection tests"
  conditions := [] }

/-- The heads this rule uses, with their registered meanings. -/
def rubi03_01_05Rule003XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithoutSelectionConditions.heads : List HeadSemantics := rubi03_01_05Rule003XPowerTimesBinomialPowerTimesLogOfXPowerByParts.heads

theorem rubi03_01_05Rule003XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi03_01_05Rule003XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithoutSelectionConditions.conditions rubi03_01_05Rule003XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithoutSelectionConditions.body rubi03_01_05Rule003XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithoutSelectionConditions.result rubi03_01_05Rule003XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithoutSelectionConditions.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))
    (V' := derivative% {rubi03_01_05Rule003XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithoutSelectionConditions with
      result := (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.var "n") (.var "I2"))))
    (T' := derivative% {rubi03_01_05Rule003XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithoutSelectionConditions with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.var "n") (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi03_01_05Rule003XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithoutSelectionConditions, rubi03_01_05Rule003XPowerTimesBinomialPowerTimesLogOfXPowerByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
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

theorem rubi03_01_05Rule003XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithoutSelectionConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_05Rule003XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithoutSelectionConditions.heads rubi03_01_05Rule003XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_05Rule003XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithoutSelectionConditions.heads, rubi03_01_05Rule003XPowerTimesBinomialPowerTimesLogOfXPowerByParts.heads], fun E _ => rubi03_01_05Rule003XPowerTimesBinomialPowerTimesLogOfXPowerByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩

/-- Rubi 4.17.3.0 3.1.5 #4, without its selection tests: no condition is left. -/
def rubi03_01_05Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions : CalculusRule := { rubi03_01_05Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts with
  id := rubi03_01_05Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts.id ++ "WithoutSelectionConditions"
  description := "Rubi 4.17.3.0 3.1.5 #4, without its selection tests"
  conditions := [] }

/-- The heads this rule uses, with their registered meanings. -/
def rubi03_01_05Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.heads : List HeadSemantics := rubi03_01_05Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts.heads

theorem rubi03_01_05Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi03_01_05Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.conditions rubi03_01_05Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.body rubi03_01_05Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.result rubi03_01_05Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2
      .mul (.var "c") (.pow (.var "x") (.var "n")))))))
    (V' := derivative% {rubi03_01_05Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c")
          (.pow (.var "x") (.var "n"))))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.var "I2")))
    (T' := derivative% {rubi03_01_05Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inr rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi03_01_05Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions, rubi03_01_05Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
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

theorem rubi03_01_05Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_05Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.heads rubi03_01_05Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_05Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.heads, rubi03_01_05Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByParts.heads], fun E _ => rubi03_01_05Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩

/-- Rubi 4.17.3.0 3.1.5 #38, without its selection tests: no condition is left. -/
def rubi03_01_05Rule038XPowerTimesPowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions : CalculusRule := { rubi03_01_05Rule038XPowerTimesPowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByParts with
  id := rubi03_01_05Rule038XPowerTimesPowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByParts.id ++ "WithoutSelectionConditions"
  description := "Rubi 4.17.3.0 3.1.5 #38, without its selection tests"
  conditions := [] }

/-- The heads this rule uses, with their registered meanings. -/
def rubi03_01_05Rule038XPowerTimesPowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.heads : List HeadSemantics := rubi03_01_05Rule038XPowerTimesPowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByParts.heads

theorem rubi03_01_05Rule038XPowerTimesPowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi03_01_05Rule038XPowerTimesPowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.conditions rubi03_01_05Rule038XPowerTimesPowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.body rubi03_01_05Rule038XPowerTimesPowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.result rubi03_01_05Rule038XPowerTimesPowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2
      .mul (.var "f") (.pow (.var "x") (.var "r")))))))
    (V' := derivative% {rubi03_01_05Rule038XPowerTimesPowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions with
      result := (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .mul (.var "f")
          (.pow (.var "x") (.var "r"))))))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "e") (.var "r")) (.var "I2"))))
    (T' := derivative% {rubi03_01_05Rule038XPowerTimesPowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "e") (.var "r")) (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi03_01_05Rule038XPowerTimesPowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions, rubi03_01_05Rule038XPowerTimesPowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, IsDifferentiableTerm, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.lnDefined (env "f" * P.pow x (env "r")) := by tauto
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.ln lc l0 rfl
  have n0 := lc.ln_ne _ l0
  have a0 := left_ne_zero_of_mul n0
  have b0 := right_ne_zero_of_mul n0
  have d5 : P.powDefined x (env "r") := by tauto
  have n5 := L.pow.ne_zero _ _ d5
  have m5 := L.alg.ne_zero _ _ d5
  have t5 := L.pow.shift_defined _ _ (-1) d5
  have r5 : P.pow x (env "r" + -1) = P.pow x (env "r") * x⁻¹ := by
    have := L.pow.pow_eq_pow_mul_zpow (-1) n5 (rfl : (env "r" + ((-1 : ℤ) : 𝕜)) = env "r" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t5
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [r5]; field_simp <;> ring1)

theorem rubi03_01_05Rule038XPowerTimesPowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_05Rule038XPowerTimesPowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.heads rubi03_01_05Rule038XPowerTimesPowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_05Rule038XPowerTimesPowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.heads, rubi03_01_05Rule038XPowerTimesPowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByParts.heads], fun E _ => rubi03_01_05Rule038XPowerTimesPowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩

/-- Rubi 4.17.3.0 3.1.5 #42, without its selection tests: no condition is left. -/
def rubi03_01_05Rule042LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions : CalculusRule := { rubi03_01_05Rule042LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts with
  id := rubi03_01_05Rule042LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts.id ++ "WithoutSelectionConditions"
  description := "Rubi 4.17.3.0 3.1.5 #42, without its selection tests"
  conditions := [] }

/-- The heads this rule uses, with their registered meanings. -/
def rubi03_01_05Rule042LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions.heads : List HeadSemantics := rubi03_01_05Rule042LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts.heads

theorem rubi03_01_05Rule042LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi03_01_05Rule042LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions.conditions rubi03_01_05Rule042LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions.body rubi03_01_05Rule042LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions.result rubi03_01_05Rule042LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions.integrals := by
  refine L.shared_integral_reduction_holds (V := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln
      (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")))
    (V' := derivative% {rubi03_01_05Rule042LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions with
      result := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var
          "c") (.pow (.var "x") (.var "n")))))) (.var "p"))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var
        "p")) (.var "I2"))))
    (T' := derivative% {rubi03_01_05Rule042LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "n"))
          (.var "p")) (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi03_01_05Rule042LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions, rubi03_01_05Rule042LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, mul_one, IsDifferentiableTerm, Expr.varList, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have d0 : P.powDefined (env "a" + (env "b" * I.ln (env "c" * P.pow x (env "n")))) (env "p") :=
      by tauto
  have n0 := L.pow.ne_zero _ _ d0
  have m0 := L.alg.ne_zero _ _ d0
  have t0 := L.pow.shift_defined _ _ (-1) d0
  have r0 : P.pow (env "a" + (env "b" * I.ln (env "c" * P.pow x (env "n")))) (env "p" + -1) =
      P.pow (env "a" + (env "b" * I.ln (env "c" * P.pow x (env "n")))) (env "p") * (env "a" + (env
      "b" * I.ln (env "c" * P.pow x (env "n"))))⁻¹ := by
    have := L.pow.pow_eq_pow_mul_zpow (-1) n0 (rfl : (env "p" + ((-1 : ℤ) : 𝕜)) = env "p" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t0
  have l6 : I.lnDefined (env "c" * P.pow x (env "n")) := by tauto
  obtain ⟨s6, o6⟩ := FunctionHasDerivativeAt.ln lc l6 rfl
  have n6 := lc.ln_ne _ l6
  have a6 := left_ne_zero_of_mul n6
  have b6 := right_ne_zero_of_mul n6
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
  all_goals first | assumption | tauto | ring1 | (simp only [r0, r11]; field_simp <;> ring1)

theorem rubi03_01_05Rule042LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_05Rule042LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions.heads rubi03_01_05Rule042LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_05Rule042LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions.heads, rubi03_01_05Rule042LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts.heads], fun E _ => rubi03_01_05Rule042LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩

/-- Rubi 4.17.3.0 3.1.5 #43, without its selection tests: no condition is left. -/
def rubi03_01_05Rule043LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions : CalculusRule := { rubi03_01_05Rule043LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts with
  id := rubi03_01_05Rule043LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts.id ++ "WithoutSelectionConditions"
  description := "Rubi 4.17.3.0 3.1.5 #43, without its selection tests"
  conditions := [] }

/-- The heads this rule uses, with their registered meanings. -/
def rubi03_01_05Rule043LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions.heads : List HeadSemantics := rubi03_01_05Rule043LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts.heads

theorem rubi03_01_05Rule043LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi03_01_05Rule043LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions.conditions rubi03_01_05Rule043LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions.body rubi03_01_05Rule043LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions.result rubi03_01_05Rule043LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app1 .ln (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e")
      (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))) (.var "r")))))
    (V' := derivative% {rubi03_01_05Rule043LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions with
      result := (.app1 .ln (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var
          "f") (.pow (.var "x") (.var "m")))) (.var "r"))))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "f") (.var "m")) (.var
        "r")) (.var "I2"))))
    (T' := derivative% {rubi03_01_05Rule043LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "f") (.var "m"))
          (.var "r")) (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi03_01_05Rule043LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions, rubi03_01_05Rule043LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, mul_one, IsDifferentiableTerm, Expr.varList, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.lnDefined (env "d" * P.pow (env "e" + (env "f" * P.pow x (env "m"))) (env "r")) :=
      by tauto
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.ln lc l0 rfl
  have n0 := lc.ln_ne _ l0
  have a0 := left_ne_zero_of_mul n0
  have b0 := right_ne_zero_of_mul n0
  have d5 : P.powDefined (env "e" + (env "f" * P.pow x (env "m"))) (env "r") := by tauto
  have n5 := L.pow.ne_zero _ _ d5
  have m5 := L.alg.ne_zero _ _ d5
  have t5 := L.pow.shift_defined _ _ (-1) d5
  have r5 : P.pow (env "e" + (env "f" * P.pow x (env "m"))) (env "r" + -1) = P.pow (env "e" + (env
      "f" * P.pow x (env "m"))) (env "r") * (env "e" + (env "f" * P.pow x (env "m")))⁻¹ := by
    have := L.pow.pow_eq_pow_mul_zpow (-1) n5 (rfl : (env "r" + ((-1 : ℤ) : 𝕜)) = env "r" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t5
  have d11 : P.powDefined x (env "m") := by tauto
  have n11 := L.pow.ne_zero _ _ d11
  have m11 := L.alg.ne_zero _ _ d11
  have t11 := L.pow.shift_defined _ _ (-1) d11
  have r11 : P.pow x (env "m" + -1) = P.pow x (env "m") * x⁻¹ := by
    have := L.pow.pow_eq_pow_mul_zpow (-1) n11 (rfl : (env "m" + ((-1 : ℤ) : 𝕜)) = env "m" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t11
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [r5, r11]; field_simp <;> ring1)

theorem rubi03_01_05Rule043LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_05Rule043LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions.heads rubi03_01_05Rule043LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_05Rule043LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions.heads, rubi03_01_05Rule043LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts.heads], fun E _ => rubi03_01_05Rule043LogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩

/-- Rubi 4.17.3.0 3.1.5 #48, without its selection tests: no condition is left. -/
def rubi03_01_05Rule048XPowerTimesLogOfBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions : CalculusRule := { rubi03_01_05Rule048XPowerTimesLogOfBinomialPowerTimesLinearInLogOfXPowerByParts with
  id := rubi03_01_05Rule048XPowerTimesLogOfBinomialPowerTimesLinearInLogOfXPowerByParts.id ++ "WithoutSelectionConditions"
  description := "Rubi 4.17.3.0 3.1.5 #48, without its selection tests"
  conditions := [] }

/-- The heads this rule uses, with their registered meanings. -/
def rubi03_01_05Rule048XPowerTimesLogOfBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.heads : List HeadSemantics := rubi03_01_05Rule048XPowerTimesLogOfBinomialPowerTimesLinearInLogOfXPowerByParts.heads

theorem rubi03_01_05Rule048XPowerTimesLogOfBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi03_01_05Rule048XPowerTimesLogOfBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.conditions rubi03_01_05Rule048XPowerTimesLogOfBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.body rubi03_01_05Rule048XPowerTimesLogOfBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.result rubi03_01_05Rule048XPowerTimesLogOfBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2
      .mul (.var "c") (.pow (.var "x") (.var "n")))))))
    (V' := derivative% {rubi03_01_05Rule048XPowerTimesLogOfBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c")
          (.pow (.var "x") (.var "n"))))))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "I2"))))
    (T' := derivative% {rubi03_01_05Rule048XPowerTimesLogOfBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi03_01_05Rule048XPowerTimesLogOfBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions, rubi03_01_05Rule048XPowerTimesLogOfBinomialPowerTimesLinearInLogOfXPowerByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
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

theorem rubi03_01_05Rule048XPowerTimesLogOfBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_05Rule048XPowerTimesLogOfBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.heads rubi03_01_05Rule048XPowerTimesLogOfBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_05Rule048XPowerTimesLogOfBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions.heads, rubi03_01_05Rule048XPowerTimesLogOfBinomialPowerTimesLinearInLogOfXPowerByParts.heads], fun E _ => rubi03_01_05Rule048XPowerTimesLogOfBinomialPowerTimesLinearInLogOfXPowerByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩

/-- Rubi 4.17.3.0 3.1.5 #49, without its selection tests: no condition is left. -/
def rubi03_01_05Rule049XPowerTimesLogOfBinomialTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions : CalculusRule := { rubi03_01_05Rule049XPowerTimesLogOfBinomialTimesPowerOfLinearInLogOfXPowerByParts with
  id := rubi03_01_05Rule049XPowerTimesLogOfBinomialTimesPowerOfLinearInLogOfXPowerByParts.id ++ "WithoutSelectionConditions"
  description := "Rubi 4.17.3.0 3.1.5 #49, without its selection tests"
  conditions := [] }

/-- The heads this rule uses, with their registered meanings. -/
def rubi03_01_05Rule049XPowerTimesLogOfBinomialTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions.heads : List HeadSemantics := rubi03_01_05Rule049XPowerTimesLogOfBinomialTimesPowerOfLinearInLogOfXPowerByParts.heads

theorem rubi03_01_05Rule049XPowerTimesLogOfBinomialTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi03_01_05Rule049XPowerTimesLogOfBinomialTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions.conditions rubi03_01_05Rule049XPowerTimesLogOfBinomialTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions.body rubi03_01_05Rule049XPowerTimesLogOfBinomialTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions.result rubi03_01_05Rule049XPowerTimesLogOfBinomialTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions.integrals := by
  refine L.shared_integral_reduction_holds (V := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln
      (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")))
    (V' := derivative% {rubi03_01_05Rule049XPowerTimesLogOfBinomialTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions with
      result := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var
          "c") (.pow (.var "x") (.var "n")))))) (.var "p"))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var
        "p")) (.var "I2"))))
    (T' := derivative% {rubi03_01_05Rule049XPowerTimesLogOfBinomialTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "n"))
          (.var "p")) (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi03_01_05Rule049XPowerTimesLogOfBinomialTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions, rubi03_01_05Rule049XPowerTimesLogOfBinomialTimesPowerOfLinearInLogOfXPowerByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, mul_one, IsDifferentiableTerm, Expr.varList, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have d0 : P.powDefined (env "a" + (env "b" * I.ln (env "c" * P.pow x (env "n")))) (env "p") :=
      by tauto
  have n0 := L.pow.ne_zero _ _ d0
  have m0 := L.alg.ne_zero _ _ d0
  have t0 := L.pow.shift_defined _ _ (-1) d0
  have r0 : P.pow (env "a" + (env "b" * I.ln (env "c" * P.pow x (env "n")))) (env "p" + -1) =
      P.pow (env "a" + (env "b" * I.ln (env "c" * P.pow x (env "n")))) (env "p") * (env "a" + (env
      "b" * I.ln (env "c" * P.pow x (env "n"))))⁻¹ := by
    have := L.pow.pow_eq_pow_mul_zpow (-1) n0 (rfl : (env "p" + ((-1 : ℤ) : 𝕜)) = env "p" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t0
  have l6 : I.lnDefined (env "c" * P.pow x (env "n")) := by tauto
  obtain ⟨s6, o6⟩ := FunctionHasDerivativeAt.ln lc l6 rfl
  have n6 := lc.ln_ne _ l6
  have a6 := left_ne_zero_of_mul n6
  have b6 := right_ne_zero_of_mul n6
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
  all_goals first | assumption | tauto | ring1 | (simp only [r0, r11]; field_simp <;> ring1)

theorem rubi03_01_05Rule049XPowerTimesLogOfBinomialTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_05Rule049XPowerTimesLogOfBinomialTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions.heads rubi03_01_05Rule049XPowerTimesLogOfBinomialTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_05Rule049XPowerTimesLogOfBinomialTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions.heads, rubi03_01_05Rule049XPowerTimesLogOfBinomialTimesPowerOfLinearInLogOfXPowerByParts.heads], fun E _ => rubi03_01_05Rule049XPowerTimesLogOfBinomialTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩

/-- The unreleased Rubi rule 3.1.5 #57, without its selection tests: no condition is left. -/
def rubi03_01_05UnreleasedRule057XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions : CalculusRule := { rubi03_01_05UnreleasedRule057XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts with
  id := rubi03_01_05UnreleasedRule057XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts.id ++ "WithoutSelectionConditions"
  description := "The unreleased Rubi rule 3.1.5 #57, without its selection tests"
  conditions := [] }

/-- The heads this rule uses, with their registered meanings. -/
def rubi03_01_05UnreleasedRule057XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions.heads : List HeadSemantics := rubi03_01_05UnreleasedRule057XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts.heads

theorem rubi03_01_05UnreleasedRule057XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi03_01_05UnreleasedRule057XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions.conditions rubi03_01_05UnreleasedRule057XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions.body rubi03_01_05UnreleasedRule057XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions.result
        rubi03_01_05UnreleasedRule057XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app1 .ln (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e")
      (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))) (.var "r")))))
    (V' := derivative% {rubi03_01_05UnreleasedRule057XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions with
      result := (.app1 .ln (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var
          "f") (.pow (.var "x") (.var "m")))) (.var "r"))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.var "m"))
        (.var "r")) (.var "I2")))
    (T' := derivative% {rubi03_01_05UnreleasedRule057XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.var
          "m")) (.var "r")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi03_01_05UnreleasedRule057XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions, rubi03_01_05UnreleasedRule057XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, mul_one, IsDifferentiableTerm, Expr.varList, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.lnDefined (env "d" * P.pow (env "e" + (env "f" * P.pow x (env "m"))) (env "r")) :=
      by tauto
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.ln lc l0 rfl
  have n0 := lc.ln_ne _ l0
  have a0 := left_ne_zero_of_mul n0
  have b0 := right_ne_zero_of_mul n0
  have d5 : P.powDefined (env "e" + (env "f" * P.pow x (env "m"))) (env "r") := by tauto
  have n5 := L.pow.ne_zero _ _ d5
  have m5 := L.alg.ne_zero _ _ d5
  have t5 := L.pow.shift_defined _ _ (-1) d5
  have r5 : P.pow (env "e" + (env "f" * P.pow x (env "m"))) (env "r" + -1) = P.pow (env "e" + (env
      "f" * P.pow x (env "m"))) (env "r") * (env "e" + (env "f" * P.pow x (env "m")))⁻¹ := by
    have := L.pow.pow_eq_pow_mul_zpow (-1) n5 (rfl : (env "r" + ((-1 : ℤ) : 𝕜)) = env "r" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t5
  have d11 : P.powDefined x (env "m") := by tauto
  have n11 := L.pow.ne_zero _ _ d11
  have m11 := L.alg.ne_zero _ _ d11
  have t11 := L.pow.shift_defined _ _ (-1) d11
  have r11 : P.pow x (env "m" + -1) = P.pow x (env "m") * x⁻¹ := by
    have := L.pow.pow_eq_pow_mul_zpow (-1) n11 (rfl : (env "m" + ((-1 : ℤ) : 𝕜)) = env "m" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t11
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [r5, r11]; field_simp <;> ring1)

theorem rubi03_01_05UnreleasedRule057XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_05UnreleasedRule057XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions.heads rubi03_01_05UnreleasedRule057XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_05UnreleasedRule057XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions.heads, rubi03_01_05UnreleasedRule057XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts.heads], fun E _ => rubi03_01_05UnreleasedRule057XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E)
      (LogDerivativeLaws.real_with_heads E)⟩

end OSR.Rubi
