module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_04.StatedRules007To163AndUnreleasedRules148To161
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.SharedIntegrals

/-!
# Integration by parts without the selection tests

Rubi 4.17.3.0 7.3.4 #156, #157, #158 and #159 and the unreleased rules #158, #159, #160 and #161 test their parameters to decide when to use the formula.
The variants `WithoutSelectionConditions` drop these tests: the formulas hold wherever the integrand has values.
-/

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Rubi 4.17.3.0 7.3.4 #156, without its selection tests: no condition is left. -/
def rubi07_03_04Rule156XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsWithoutSelectionConditions : CalculusRule := { rubi07_03_04Rule156XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByParts with
  id := rubi07_03_04Rule156XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByParts.id ++ "WithoutSelectionConditions"
  description := "Rubi 4.17.3.0 7.3.4 #156, without its selection tests"
  conditions := [] }

/-- The heads this rule uses, with their registered meanings. -/
def rubi07_03_04Rule156XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsWithoutSelectionConditions.heads : List HeadSemantics := rubi07_03_04Rule156XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByParts.heads

theorem rubi07_03_04Rule156XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_03_04Rule156XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsWithoutSelectionConditions.conditions rubi07_03_04Rule156XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsWithoutSelectionConditions.body rubi07_03_04Rule156XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsWithoutSelectionConditions.result rubi07_03_04Rule156XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsWithoutSelectionConditions.integrals
        := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh
      (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {rubi07_03_04Rule156XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsWithoutSelectionConditions with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var
          "c") (.var "x")))))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2"))))
    (T' := derivative% {rubi07_03_04Rule156XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsWithoutSelectionConditions with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi07_03_04Rule156XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsWithoutSelectionConditions, rubi07_03_04Rule156XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, IsEmpty.forall_iff, IsDifferentiableTerm, Expr.varList, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.fnDefined .arctanh (env "c" * x) := by tauto
  have z0 : 1 - (env "c" * x) ^ 2 ≠ 0 := ic.arctanh_ne _ l0
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.arctanh ic l0 rfl
  have e0 : 1 + -(env "c" * x) ^ 2 = (1 + (((-1) * env "c" ^ 2) * x ^ 2)) := by ring
  have g0 : (1 + (((-1) * env "c" ^ 2) * x ^ 2)) ≠ 0 := fun h => z0 (.trans (by ring) h)
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [e0]; field_simp <;> ring1)

theorem rubi07_03_04Rule156XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsWithoutSelectionConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule156XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsWithoutSelectionConditions.heads rubi07_03_04Rule156XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule156XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsWithoutSelectionConditions.heads, rubi07_03_04Rule156XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByParts.heads], fun E _ => rubi07_03_04Rule156XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads
      E)⟩

theorem rubi07_03_04Rule156XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsWithoutSelectionConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule156XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsWithoutSelectionConditions.heads rubi07_03_04Rule156XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsWithoutSelectionConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule156XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsWithoutSelectionConditions.heads, rubi07_03_04Rule156XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByParts.heads], fun E _ => rubi07_03_04Rule156XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsWithoutSelectionConditions_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

/-- Rubi 4.17.3.0 7.3.4 #157, without its selection tests: no condition is left. -/
def rubi07_03_04Rule157XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsWithoutSelectionConditions : CalculusRule := { rubi07_03_04Rule157XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByParts with
  id := rubi07_03_04Rule157XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByParts.id ++ "WithoutSelectionConditions"
  description := "Rubi 4.17.3.0 7.3.4 #157, without its selection tests"
  conditions := [] }

/-- The heads this rule uses, with their registered meanings. -/
def rubi07_03_04Rule157XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsWithoutSelectionConditions.heads : List HeadSemantics := rubi07_03_04Rule157XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByParts.heads

theorem rubi07_03_04Rule157XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_03_04Rule157XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsWithoutSelectionConditions.conditions rubi07_03_04Rule157XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsWithoutSelectionConditions.body rubi07_03_04Rule157XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsWithoutSelectionConditions.result rubi07_03_04Rule157XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsWithoutSelectionConditions.integrals
        := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh
      (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
    (V' := derivative% {rubi07_03_04Rule157XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsWithoutSelectionConditions with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul
          (.var "c") (.var "x")) (.int (-1))))))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2"))))
    (T' := derivative% {rubi07_03_04Rule157XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsWithoutSelectionConditions with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi07_03_04Rule157XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsWithoutSelectionConditions, rubi07_03_04Rule157XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, IsEmpty.forall_iff, IsDifferentiableTerm, Expr.varList, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.fnDefined .arctanh ((env "c" * x)⁻¹) := by tauto
  have z0 : 1 - (env "c" * x)⁻¹ ^ 2 ≠ 0 := ic.arctanh_ne _ l0
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.arctanh ic l0 rfl
  have q0 : env "c" * x ≠ 0 := by tauto
  have q1 : env "c" ≠ 0 := left_ne_zero_of_mul q0
  have q2 : x ≠ 0 := right_ne_zero_of_mul q0
  have e0 : 1 + -(env "c" * x)⁻¹ ^ 2 = -(1 + (((-1) * env "c" ^ 2) * x ^ 2)) * ((env "c" * x) ^
      2)⁻¹ := by
    field_simp
    ring
  have g0 : (1 + (((-1) * env "c" ^ 2) * x ^ 2)) ≠ 0 := fun h => z0 ((sub_eq_add_neg _ _).trans
      (e0.trans (by rw [h]; ring)))
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [e0]; field_simp <;> ring1)

theorem rubi07_03_04Rule157XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsWithoutSelectionConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule157XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsWithoutSelectionConditions.heads rubi07_03_04Rule157XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule157XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsWithoutSelectionConditions.heads, rubi07_03_04Rule157XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByParts.heads], fun E _ => rubi07_03_04Rule157XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads
      E)⟩

theorem rubi07_03_04Rule157XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsWithoutSelectionConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule157XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsWithoutSelectionConditions.heads rubi07_03_04Rule157XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsWithoutSelectionConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule157XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsWithoutSelectionConditions.heads, rubi07_03_04Rule157XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByParts.heads], fun E _ => rubi07_03_04Rule157XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsWithoutSelectionConditions_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

/-- Rubi 4.17.3.0 7.3.4 #158, without its selection tests: no condition is left. -/
def rubi07_03_04Rule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsWithoutSelectionConditions : CalculusRule := { rubi07_03_04Rule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByParts with
  id := rubi07_03_04Rule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByParts.id ++ "WithoutSelectionConditions"
  description := "Rubi 4.17.3.0 7.3.4 #158, without its selection tests"
  conditions := [] }

/-- The heads this rule uses, with their registered meanings. -/
def rubi07_03_04Rule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsWithoutSelectionConditions.heads : List HeadSemantics := rubi07_03_04Rule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByParts.heads

theorem rubi07_03_04Rule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_03_04Rule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsWithoutSelectionConditions.conditions rubi07_03_04Rule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsWithoutSelectionConditions.body rubi07_03_04Rule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsWithoutSelectionConditions.result rubi07_03_04Rule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsWithoutSelectionConditions.integrals
        := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2
      .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2))))))))
    (V' := derivative% {rubi07_03_04Rule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsWithoutSelectionConditions with
      result := (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f")
          (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))))))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.var
        "g")) (.var "I2"))))
    (T' := derivative% {rubi07_03_04Rule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsWithoutSelectionConditions with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "e"))
          (.var "g")) (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi07_03_04Rule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsWithoutSelectionConditions, rubi07_03_04Rule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, IsEmpty.forall_iff, IsDifferentiableTerm, Expr.varList,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.lnDefined (env "f" + (env "g" * x ^ 2)) := by tauto
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.ln lc l0 rfl
  have n0 := lc.ln_ne _ l0
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (field_simp <;> ring1)

theorem rubi07_03_04Rule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsWithoutSelectionConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsWithoutSelectionConditions.heads rubi07_03_04Rule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsWithoutSelectionConditions.heads, rubi07_03_04Rule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByParts.heads], fun E _ => rubi07_03_04Rule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E) (LogDerivativeLaws.real_with_heads
      E)⟩

/-- Rubi 4.17.3.0 7.3.4 #159, without its selection tests: no condition is left. -/
def rubi07_03_04Rule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsWithoutSelectionConditions : CalculusRule := { rubi07_03_04Rule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByParts with
  id := rubi07_03_04Rule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByParts.id ++ "WithoutSelectionConditions"
  description := "Rubi 4.17.3.0 7.3.4 #159, without its selection tests"
  conditions := [] }

/-- The heads this rule uses, with their registered meanings. -/
def rubi07_03_04Rule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsWithoutSelectionConditions.heads : List HeadSemantics := rubi07_03_04Rule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByParts.heads

theorem rubi07_03_04Rule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_03_04Rule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsWithoutSelectionConditions.conditions rubi07_03_04Rule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsWithoutSelectionConditions.body rubi07_03_04Rule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsWithoutSelectionConditions.result rubi07_03_04Rule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsWithoutSelectionConditions.integrals
        := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2
      .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2))))))))
    (V' := derivative% {rubi07_03_04Rule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsWithoutSelectionConditions with
      result := (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f")
          (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))))))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.var
        "g")) (.var "I2"))))
    (T' := derivative% {rubi07_03_04Rule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsWithoutSelectionConditions with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "e"))
          (.var "g")) (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi07_03_04Rule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsWithoutSelectionConditions, rubi07_03_04Rule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, IsEmpty.forall_iff, IsDifferentiableTerm, Expr.varList,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.lnDefined (env "f" + (env "g" * x ^ 2)) := by tauto
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.ln lc l0 rfl
  have n0 := lc.ln_ne _ l0
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (field_simp <;> ring1)

theorem rubi07_03_04Rule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsWithoutSelectionConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsWithoutSelectionConditions.heads rubi07_03_04Rule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsWithoutSelectionConditions.heads, rubi07_03_04Rule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByParts.heads], fun E _ => rubi07_03_04Rule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E) (LogDerivativeLaws.real_with_heads
      E)⟩

/-- The unreleased Rubi rule 7.3.4 #158, without its selection tests: no condition is left. -/
def rubi07_03_04UnreleasedRule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsWithoutSelectionConditions : CalculusRule := { rubi07_03_04UnreleasedRule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByParts with
  id := rubi07_03_04UnreleasedRule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByParts.id ++ "WithoutSelectionConditions"
  description := "The unreleased Rubi rule 7.3.4 #158, without its selection tests"
  conditions := [] }

/-- The heads this rule uses, with their registered meanings. -/
def rubi07_03_04UnreleasedRule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsWithoutSelectionConditions.heads : List HeadSemantics := rubi07_03_04UnreleasedRule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByParts.heads

theorem rubi07_03_04UnreleasedRule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_03_04UnreleasedRule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsWithoutSelectionConditions.conditions rubi07_03_04UnreleasedRule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsWithoutSelectionConditions.body rubi07_03_04UnreleasedRule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsWithoutSelectionConditions.result
        rubi07_03_04UnreleasedRule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsWithoutSelectionConditions.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh
      (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {rubi07_03_04UnreleasedRule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsWithoutSelectionConditions with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var
          "c") (.var "x")))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2")))
    (T' := derivative% {rubi07_03_04UnreleasedRule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsWithoutSelectionConditions with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi07_03_04UnreleasedRule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsWithoutSelectionConditions, rubi07_03_04UnreleasedRule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, IsEmpty.forall_iff, IsDifferentiableTerm, Expr.varList, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.fnDefined .arctanh (env "c" * x) := by tauto
  have z0 : 1 - (env "c" * x) ^ 2 ≠ 0 := ic.arctanh_ne _ l0
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.arctanh ic l0 rfl
  have e0 : 1 + -(env "c" * x) ^ 2 = (1 + (((-1) * env "c" ^ 2) * x ^ 2)) := by ring
  have g0 : (1 + (((-1) * env "c" ^ 2) * x ^ 2)) ≠ 0 := fun h => z0 (.trans (by ring) h)
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [e0]; field_simp <;> ring1)

theorem rubi07_03_04UnreleasedRule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsWithoutSelectionConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04UnreleasedRule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsWithoutSelectionConditions.heads rubi07_03_04UnreleasedRule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04UnreleasedRule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsWithoutSelectionConditions.heads, rubi07_03_04UnreleasedRule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByParts.heads], fun E _ => rubi07_03_04UnreleasedRule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E)
      (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi07_03_04UnreleasedRule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsWithoutSelectionConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04UnreleasedRule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsWithoutSelectionConditions.heads rubi07_03_04UnreleasedRule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsWithoutSelectionConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04UnreleasedRule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsWithoutSelectionConditions.heads, rubi07_03_04UnreleasedRule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByParts.heads], fun E _ => rubi07_03_04UnreleasedRule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsWithoutSelectionConditions_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

/-- The unreleased Rubi rule 7.3.4 #159, without its selection tests: no condition is left. -/
def rubi07_03_04UnreleasedRule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsWithoutSelectionConditions : CalculusRule := { rubi07_03_04UnreleasedRule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByParts with
  id := rubi07_03_04UnreleasedRule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByParts.id ++ "WithoutSelectionConditions"
  description := "The unreleased Rubi rule 7.3.4 #159, without its selection tests"
  conditions := [] }

/-- The heads this rule uses, with their registered meanings. -/
def rubi07_03_04UnreleasedRule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsWithoutSelectionConditions.heads : List HeadSemantics := rubi07_03_04UnreleasedRule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByParts.heads

theorem rubi07_03_04UnreleasedRule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_03_04UnreleasedRule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsWithoutSelectionConditions.conditions rubi07_03_04UnreleasedRule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsWithoutSelectionConditions.body rubi07_03_04UnreleasedRule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsWithoutSelectionConditions.result
        rubi07_03_04UnreleasedRule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsWithoutSelectionConditions.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh
      (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
    (V' := derivative% {rubi07_03_04UnreleasedRule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsWithoutSelectionConditions with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul
          (.var "c") (.var "x")) (.int (-1))))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2")))
    (T' := derivative% {rubi07_03_04UnreleasedRule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsWithoutSelectionConditions with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi07_03_04UnreleasedRule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsWithoutSelectionConditions, rubi07_03_04UnreleasedRule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, IsEmpty.forall_iff, IsDifferentiableTerm, Expr.varList, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.fnDefined .arctanh ((env "c" * x)⁻¹) := by tauto
  have z0 : 1 - (env "c" * x)⁻¹ ^ 2 ≠ 0 := ic.arctanh_ne _ l0
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.arctanh ic l0 rfl
  have q0 : env "c" * x ≠ 0 := by tauto
  have q1 : env "c" ≠ 0 := left_ne_zero_of_mul q0
  have q2 : x ≠ 0 := right_ne_zero_of_mul q0
  have e0 : 1 + -(env "c" * x)⁻¹ ^ 2 = -(1 + (((-1) * env "c" ^ 2) * x ^ 2)) * ((env "c" * x) ^
      2)⁻¹ := by
    field_simp
    ring
  have g0 : (1 + (((-1) * env "c" ^ 2) * x ^ 2)) ≠ 0 := fun h => z0 ((sub_eq_add_neg _ _).trans
      (e0.trans (by rw [h]; ring)))
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [e0]; field_simp <;> ring1)

theorem rubi07_03_04UnreleasedRule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsWithoutSelectionConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04UnreleasedRule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsWithoutSelectionConditions.heads rubi07_03_04UnreleasedRule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04UnreleasedRule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsWithoutSelectionConditions.heads, rubi07_03_04UnreleasedRule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByParts.heads], fun E _ => rubi07_03_04UnreleasedRule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E)
      (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi07_03_04UnreleasedRule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsWithoutSelectionConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04UnreleasedRule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsWithoutSelectionConditions.heads rubi07_03_04UnreleasedRule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsWithoutSelectionConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04UnreleasedRule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsWithoutSelectionConditions.heads, rubi07_03_04UnreleasedRule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByParts.heads], fun E _ => rubi07_03_04UnreleasedRule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsWithoutSelectionConditions_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

/-- The unreleased Rubi rule 7.3.4 #160, without its selection tests: no condition is left. -/
def rubi07_03_04UnreleasedRule160XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsWithoutSelectionConditions : CalculusRule := { rubi07_03_04UnreleasedRule160XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByParts with
  id := rubi07_03_04UnreleasedRule160XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByParts.id ++ "WithoutSelectionConditions"
  description := "The unreleased Rubi rule 7.3.4 #160, without its selection tests"
  conditions := [] }

/-- The heads this rule uses, with their registered meanings. -/
def rubi07_03_04UnreleasedRule160XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsWithoutSelectionConditions.heads : List HeadSemantics := rubi07_03_04UnreleasedRule160XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByParts.heads

theorem rubi07_03_04UnreleasedRule160XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_03_04UnreleasedRule160XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsWithoutSelectionConditions.conditions rubi07_03_04UnreleasedRule160XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsWithoutSelectionConditions.body rubi07_03_04UnreleasedRule160XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsWithoutSelectionConditions.result
        rubi07_03_04UnreleasedRule160XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsWithoutSelectionConditions.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2
      .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2))))))))
    (V' := derivative% {rubi07_03_04UnreleasedRule160XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsWithoutSelectionConditions with
      result := (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f")
          (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "e")) (.var
        "g")) (.var "I2")))
    (T' := derivative% {rubi07_03_04UnreleasedRule160XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsWithoutSelectionConditions with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "e"))
          (.var "g")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi07_03_04UnreleasedRule160XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsWithoutSelectionConditions, rubi07_03_04UnreleasedRule160XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, IsEmpty.forall_iff, IsDifferentiableTerm, Expr.varList,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.lnDefined (env "f" + (env "g" * x ^ 2)) := by tauto
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.ln lc l0 rfl
  have n0 := lc.ln_ne _ l0
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (field_simp <;> ring1)

theorem rubi07_03_04UnreleasedRule160XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsWithoutSelectionConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04UnreleasedRule160XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsWithoutSelectionConditions.heads rubi07_03_04UnreleasedRule160XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04UnreleasedRule160XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsWithoutSelectionConditions.heads, rubi07_03_04UnreleasedRule160XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByParts.heads], fun E _ => rubi07_03_04UnreleasedRule160XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E)
      (LogDerivativeLaws.real_with_heads E)⟩

/-- The unreleased Rubi rule 7.3.4 #161, without its selection tests: no condition is left. -/
def rubi07_03_04UnreleasedRule161XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsWithoutSelectionConditions : CalculusRule := { rubi07_03_04UnreleasedRule161XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByParts with
  id := rubi07_03_04UnreleasedRule161XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByParts.id ++ "WithoutSelectionConditions"
  description := "The unreleased Rubi rule 7.3.4 #161, without its selection tests"
  conditions := [] }

/-- The heads this rule uses, with their registered meanings. -/
def rubi07_03_04UnreleasedRule161XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsWithoutSelectionConditions.heads : List HeadSemantics := rubi07_03_04UnreleasedRule161XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByParts.heads

theorem rubi07_03_04UnreleasedRule161XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_03_04UnreleasedRule161XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsWithoutSelectionConditions.conditions rubi07_03_04UnreleasedRule161XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsWithoutSelectionConditions.body rubi07_03_04UnreleasedRule161XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsWithoutSelectionConditions.result
        rubi07_03_04UnreleasedRule161XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsWithoutSelectionConditions.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2
      .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2))))))))
    (V' := derivative% {rubi07_03_04UnreleasedRule161XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsWithoutSelectionConditions with
      result := (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f")
          (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "e")) (.var
        "g")) (.var "I2")))
    (T' := derivative% {rubi07_03_04UnreleasedRule161XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsWithoutSelectionConditions with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "e"))
          (.var "g")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi07_03_04UnreleasedRule161XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsWithoutSelectionConditions, rubi07_03_04UnreleasedRule161XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, IsEmpty.forall_iff, IsDifferentiableTerm, Expr.varList,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.lnDefined (env "f" + (env "g" * x ^ 2)) := by tauto
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.ln lc l0 rfl
  have n0 := lc.ln_ne _ l0
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (field_simp <;> ring1)

theorem rubi07_03_04UnreleasedRule161XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsWithoutSelectionConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04UnreleasedRule161XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsWithoutSelectionConditions.heads rubi07_03_04UnreleasedRule161XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04UnreleasedRule161XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsWithoutSelectionConditions.heads, rubi07_03_04UnreleasedRule161XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByParts.heads], fun E _ => rubi07_03_04UnreleasedRule161XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E)
      (LogDerivativeLaws.real_with_heads E)⟩

end OSR.Rubi
