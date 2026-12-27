module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_04.StatedRules007To163AndUnreleasedRules148To161
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.BranchCutShapes
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.Nonconstant
import OSR.Toolkit.SharedIntegrals

@[expose] public section
noncomputable section

/-! # Integration by parts differentiating the logarithm factor -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def rubi05_03_04Rule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByPartsWithoutSelectionConditions : CalculusRule := { rubi05_03_04Rule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByParts with
  id := "integration.rubi05_03_04Rule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByPartsWithoutSelectionConditions"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m:158"
  offCutComplex := []
  conditions := [] }

def rubi05_03_04Rule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByPartsWithoutSelectionConditions.heads : List HeadSemantics := []

theorem rubi05_03_04Rule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi05_03_04Rule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByPartsWithoutSelectionConditions.conditions rubi05_03_04Rule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByPartsWithoutSelectionConditions.body rubi05_03_04Rule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByPartsWithoutSelectionConditions.result rubi05_03_04Rule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByPartsWithoutSelectionConditions.integrals
        := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2
      .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2))))))))
    (V' := derivative% {rubi05_03_04Rule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByParts with
      result := (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f")
          (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))))))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.var
        "g")) (.var "I2"))))
    (T' := derivative% {rubi05_03_04Rule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByParts with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "e"))
          (.var "g")) (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi05_03_04Rule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByPartsWithoutSelectionConditions, rubi05_03_04Rule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, IsEmpty.forall_iff, IsDifferentiableTerm, Expr.varList,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.lnDefined (env "f" + (env "g" * x ^ 2)) := by tauto
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.ln lc l0 rfl
  have n0 := lc.ln_ne _ l0
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (field_simp; ring1)

theorem rubi05_03_04Rule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByPartsWithoutSelectionConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByPartsWithoutSelectionConditions.heads rubi05_03_04Rule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByPartsWithoutSelectionConditions.heads], fun E _ => rubi05_03_04Rule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E) (LogDerivativeLaws.real_with_heads
      E)⟩

def rubi05_03_04Rule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByPartsWithoutSelectionConditions : CalculusRule := { rubi05_03_04Rule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByParts with
  id := "integration.rubi05_03_04Rule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByPartsWithoutSelectionConditions"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m:159"
  offCutComplex := []
  conditions := [] }

def rubi05_03_04Rule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByPartsWithoutSelectionConditions.heads : List HeadSemantics := []

theorem rubi05_03_04Rule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi05_03_04Rule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByPartsWithoutSelectionConditions.conditions rubi05_03_04Rule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByPartsWithoutSelectionConditions.body rubi05_03_04Rule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByPartsWithoutSelectionConditions.result rubi05_03_04Rule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByPartsWithoutSelectionConditions.integrals
        := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2
      .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2))))))))
    (V' := derivative% {rubi05_03_04Rule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByParts with
      result := (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f")
          (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))))))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.var
        "g")) (.var "I2"))))
    (T' := derivative% {rubi05_03_04Rule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByParts with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "e"))
          (.var "g")) (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi05_03_04Rule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByPartsWithoutSelectionConditions, rubi05_03_04Rule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, IsEmpty.forall_iff, IsDifferentiableTerm, Expr.varList,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.lnDefined (env "f" + (env "g" * x ^ 2)) := by tauto
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.ln lc l0 rfl
  have n0 := lc.ln_ne _ l0
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (field_simp; ring1)

theorem rubi05_03_04Rule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByPartsWithoutSelectionConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByPartsWithoutSelectionConditions.heads rubi05_03_04Rule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByPartsWithoutSelectionConditions.heads], fun E _ => rubi05_03_04Rule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E) (LogDerivativeLaws.real_with_heads
      E)⟩

def rubi05_03_04UnreleasedRule160XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByPartsWithoutSelectionConditions : CalculusRule := { rubi05_03_04UnreleasedRule160XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByParts with
  id := "integration.rubi05_03_04UnreleasedRule160XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByPartsWithoutSelectionConditions"
  legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:160"
  offCutComplex := []
  conditions := [] }

def rubi05_03_04UnreleasedRule160XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByPartsWithoutSelectionConditions.heads : List HeadSemantics := []

theorem rubi05_03_04UnreleasedRule160XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi05_03_04UnreleasedRule160XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByPartsWithoutSelectionConditions.conditions rubi05_03_04UnreleasedRule160XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByPartsWithoutSelectionConditions.body rubi05_03_04UnreleasedRule160XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByPartsWithoutSelectionConditions.result
        rubi05_03_04UnreleasedRule160XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByPartsWithoutSelectionConditions.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2
      .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2))))))))
    (V' := derivative% {rubi05_03_04UnreleasedRule160XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByParts with
      result := (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f")
          (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "e")) (.var
        "g")) (.var "I2")))
    (T' := derivative% {rubi05_03_04UnreleasedRule160XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByParts with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "e"))
          (.var "g")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi05_03_04UnreleasedRule160XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByPartsWithoutSelectionConditions, rubi05_03_04UnreleasedRule160XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, IsEmpty.forall_iff, IsDifferentiableTerm, Expr.varList,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.lnDefined (env "f" + (env "g" * x ^ 2)) := by tauto
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.ln lc l0 rfl
  have n0 := lc.ln_ne _ l0
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (field_simp; ring1)

theorem rubi05_03_04UnreleasedRule160XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByPartsWithoutSelectionConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04UnreleasedRule160XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByPartsWithoutSelectionConditions.heads rubi05_03_04UnreleasedRule160XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04UnreleasedRule160XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByPartsWithoutSelectionConditions.heads], fun E _ => rubi05_03_04UnreleasedRule160XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E)
      (LogDerivativeLaws.real_with_heads E)⟩

def rubi05_03_04UnreleasedRule161XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByPartsWithoutSelectionConditions : CalculusRule := { rubi05_03_04UnreleasedRule161XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByParts with
  id := "integration.rubi05_03_04UnreleasedRule161XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByPartsWithoutSelectionConditions"
  legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:161"
  offCutComplex := []
  conditions := [] }

def rubi05_03_04UnreleasedRule161XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByPartsWithoutSelectionConditions.heads : List HeadSemantics := []

theorem rubi05_03_04UnreleasedRule161XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi05_03_04UnreleasedRule161XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByPartsWithoutSelectionConditions.conditions rubi05_03_04UnreleasedRule161XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByPartsWithoutSelectionConditions.body rubi05_03_04UnreleasedRule161XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByPartsWithoutSelectionConditions.result
        rubi05_03_04UnreleasedRule161XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByPartsWithoutSelectionConditions.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2
      .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2))))))))
    (V' := derivative% {rubi05_03_04UnreleasedRule161XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByParts with
      result := (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .add (.var "f")
          (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "e")) (.var
        "g")) (.var "I2")))
    (T' := derivative% {rubi05_03_04UnreleasedRule161XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByParts with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "e"))
          (.var "g")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi05_03_04UnreleasedRule161XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByPartsWithoutSelectionConditions, rubi05_03_04UnreleasedRule161XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, IsEmpty.forall_iff, IsDifferentiableTerm, Expr.varList,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.lnDefined (env "f" + (env "g" * x ^ 2)) := by tauto
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.ln lc l0 rfl
  have n0 := lc.ln_ne _ l0
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (field_simp; ring1)

theorem rubi05_03_04UnreleasedRule161XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByPartsWithoutSelectionConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04UnreleasedRule161XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByPartsWithoutSelectionConditions.heads rubi05_03_04UnreleasedRule161XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04UnreleasedRule161XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByPartsWithoutSelectionConditions.heads], fun E _ => rubi05_03_04UnreleasedRule161XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E)
      (LogDerivativeLaws.real_with_heads E)⟩


def rubi05_03_04Rule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByPartsOffLogarithmCut : CalculusRule := { rubi05_03_04Rule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByParts with
  id := "integration.rubi05_03_04Rule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByPartsOffLogarithmCut"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m:158"
  offCutComplex := [(.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2))))]
  conditions := [.ne (.var "g") (.int 0)] }

def rubi05_03_04Rule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByPartsOffLogarithmCut.heads : List HeadSemantics := []

theorem rubi05_03_04Rule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByPartsOffLogarithmCut_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByPartsOffLogarithmCut.heads rubi05_03_04Rule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByPartsOffLogarithmCut .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide)
    (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByPartsOffLogarithmCut.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => sharedIntegralReductionHoldsForAllExponents_of_conditions_imp
      (rubi05_03_04Rule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByPartsWithoutSelectionConditions_holds_of_laws (.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E))
      (by simp [rubi05_03_04Rule158XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByPartsWithoutSelectionConditions])

def rubi05_03_04Rule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByPartsOffLogarithmCut : CalculusRule := { rubi05_03_04Rule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByParts with
  id := "integration.rubi05_03_04Rule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByPartsOffLogarithmCut"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m:159"
  offCutComplex := [(.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2))))]
  conditions := [.ne (.var "g") (.int 0)] }

def rubi05_03_04Rule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByPartsOffLogarithmCut.heads : List HeadSemantics := []

theorem rubi05_03_04Rule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByPartsOffLogarithmCut_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByPartsOffLogarithmCut.heads rubi05_03_04Rule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByPartsOffLogarithmCut .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide)
    (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByPartsOffLogarithmCut.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => sharedIntegralReductionHoldsForAllExponents_of_conditions_imp
      (rubi05_03_04Rule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByPartsWithoutSelectionConditions_holds_of_laws (.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E))
      (by simp [rubi05_03_04Rule159XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByPartsWithoutSelectionConditions])

def rubi05_03_04UnreleasedRule160XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByPartsOffLogarithmCut : CalculusRule := { rubi05_03_04UnreleasedRule160XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByParts with
  id := "integration.rubi05_03_04UnreleasedRule160XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByPartsOffLogarithmCut"
  legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:160"
  offCutComplex := [(.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2))))]
  conditions := [.ne (.var "g") (.int 0)] }

def rubi05_03_04UnreleasedRule160XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByPartsOffLogarithmCut.heads : List HeadSemantics := []

theorem rubi05_03_04UnreleasedRule160XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByPartsOffLogarithmCut_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04UnreleasedRule160XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByPartsOffLogarithmCut.heads rubi05_03_04UnreleasedRule160XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByPartsOffLogarithmCut .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide)
    (by simp [AllHeadsHaveMeaning, rubi05_03_04UnreleasedRule160XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByPartsOffLogarithmCut.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => sharedIntegralReductionHoldsForAllExponents_of_conditions_imp
      (rubi05_03_04UnreleasedRule160XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByPartsWithoutSelectionConditions_holds_of_laws (.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E))
      (by simp [rubi05_03_04UnreleasedRule160XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanByPartsWithoutSelectionConditions])

def rubi05_03_04UnreleasedRule161XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByPartsOffLogarithmCut : CalculusRule := { rubi05_03_04UnreleasedRule161XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByParts with
  id := "integration.rubi05_03_04UnreleasedRule161XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByPartsOffLogarithmCut"
  legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:161"
  offCutComplex := [(.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2))))]
  conditions := [.ne (.var "g") (.int 0)] }

def rubi05_03_04UnreleasedRule161XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByPartsOffLogarithmCut.heads : List HeadSemantics := []

theorem rubi05_03_04UnreleasedRule161XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByPartsOffLogarithmCut_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04UnreleasedRule161XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByPartsOffLogarithmCut.heads rubi05_03_04UnreleasedRule161XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByPartsOffLogarithmCut .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide)
    (by simp [AllHeadsHaveMeaning, rubi05_03_04UnreleasedRule161XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByPartsOffLogarithmCut.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => sharedIntegralReductionHoldsForAllExponents_of_conditions_imp
      (rubi05_03_04UnreleasedRule161XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByPartsWithoutSelectionConditions_holds_of_laws (.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E))
      (by simp [rubi05_03_04UnreleasedRule161XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccotByPartsWithoutSelectionConditions])

end OSR.Rubi
