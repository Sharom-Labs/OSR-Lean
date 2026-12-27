module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_04.StatedRules007To163AndUnreleasedRules148To161
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.BranchCutConstants
import OSR.Toolkit.Nonconstant
import OSR.Toolkit.SharedIntegrals

@[expose] public section
noncomputable section

/-! # Integration by parts with affine inverse tangent -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def rubi05_03_04Rule007XPowerTimesLinearPowerTimesLinearInArctanByPartsWithoutSelectionConditions : CalculusRule := { rubi05_03_04Rule007XPowerTimesLinearPowerTimesLinearInArctanByParts with
  id := "integration.rubi05_03_04Rule007XPowerTimesLinearPowerTimesLinearInArctanByPartsWithoutSelectionConditions"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m:7"
  conditions := [] }

def rubi05_03_04Rule007XPowerTimesLinearPowerTimesLinearInArctanByPartsWithoutSelectionConditions.heads : List HeadSemantics := []

theorem rubi05_03_04Rule007XPowerTimesLinearPowerTimesLinearInArctanByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ac : ArctanDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi05_03_04Rule007XPowerTimesLinearPowerTimesLinearInArctanByPartsWithoutSelectionConditions.conditions rubi05_03_04Rule007XPowerTimesLinearPowerTimesLinearInArctanByPartsWithoutSelectionConditions.body rubi05_03_04Rule007XPowerTimesLinearPowerTimesLinearInArctanByPartsWithoutSelectionConditions.result rubi05_03_04Rule007XPowerTimesLinearPowerTimesLinearInArctanByPartsWithoutSelectionConditions.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan
      (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {rubi05_03_04Rule007XPowerTimesLinearPowerTimesLinearInArctanByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var
          "c") (.var "x")))))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2"))))
    (T' := derivative% {rubi05_03_04Rule007XPowerTimesLinearPowerTimesLinearInArctanByParts with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi05_03_04Rule007XPowerTimesLinearPowerTimesLinearInArctanByPartsWithoutSelectionConditions, rubi05_03_04Rule007XPowerTimesLinearPowerTimesLinearInArctanByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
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
  all_goals first | assumption | tauto | ring1

theorem rubi05_03_04Rule007XPowerTimesLinearPowerTimesLinearInArctanByPartsWithoutSelectionConditions_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule007XPowerTimesLinearPowerTimesLinearInArctanByPartsWithoutSelectionConditions.heads rubi05_03_04Rule007XPowerTimesLinearPowerTimesLinearInArctanByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule007XPowerTimesLinearPowerTimesLinearInArctanByPartsWithoutSelectionConditions.heads],
    fun E _ => rubi05_03_04Rule007XPowerTimesLinearPowerTimesLinearInArctanByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E)⟩

theorem rubi05_03_04Rule007XPowerTimesLinearPowerTimesLinearInArctanByPartsWithoutSelectionConditions_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule007XPowerTimesLinearPowerTimesLinearInArctanByPartsWithoutSelectionConditions.heads rubi05_03_04Rule007XPowerTimesLinearPowerTimesLinearInArctanByPartsWithoutSelectionConditions .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide)
    (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule007XPowerTimesLinearPowerTimesLinearInArctanByPartsWithoutSelectionConditions.heads])
    (fun _ _ => branchCutsAreThin_arctan (by decide) (by decide))
    fun E _ => rubi05_03_04Rule007XPowerTimesLinearPowerTimesLinearInArctanByPartsWithoutSelectionConditions_holds_of_laws (.complex_away_from_log_cut E)
      (ArctanDerivativeLaws.complex_away_from_log_cut E)

def rubi05_03_04Rule008XPowerTimesLinearPowerTimesLinearInArccotByPartsWithoutSelectionConditions : CalculusRule := { rubi05_03_04Rule008XPowerTimesLinearPowerTimesLinearInArccotByParts with
  id := "integration.rubi05_03_04Rule008XPowerTimesLinearPowerTimesLinearInArccotByPartsWithoutSelectionConditions"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m:8"
  conditions := [] }

def rubi05_03_04Rule008XPowerTimesLinearPowerTimesLinearInArccotByPartsWithoutSelectionConditions.heads : List HeadSemantics := []

theorem rubi05_03_04Rule008XPowerTimesLinearPowerTimesLinearInArccotByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ac : ArctanDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi05_03_04Rule008XPowerTimesLinearPowerTimesLinearInArccotByPartsWithoutSelectionConditions.conditions rubi05_03_04Rule008XPowerTimesLinearPowerTimesLinearInArccotByPartsWithoutSelectionConditions.body rubi05_03_04Rule008XPowerTimesLinearPowerTimesLinearInArccotByPartsWithoutSelectionConditions.result rubi05_03_04Rule008XPowerTimesLinearPowerTimesLinearInArccotByPartsWithoutSelectionConditions.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan
      (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
    (V' := derivative% {rubi05_03_04Rule008XPowerTimesLinearPowerTimesLinearInArccotByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul
          (.var "c") (.var "x")) (.int (-1))))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2")))
    (T' := derivative% {rubi05_03_04Rule008XPowerTimesLinearPowerTimesLinearInArccotByParts with
      result := (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi05_03_04Rule008XPowerTimesLinearPowerTimesLinearInArccotByPartsWithoutSelectionConditions, rubi05_03_04Rule008XPowerTimesLinearPowerTimesLinearInArccotByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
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

theorem rubi05_03_04Rule008XPowerTimesLinearPowerTimesLinearInArccotByPartsWithoutSelectionConditions_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule008XPowerTimesLinearPowerTimesLinearInArccotByPartsWithoutSelectionConditions.heads rubi05_03_04Rule008XPowerTimesLinearPowerTimesLinearInArccotByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule008XPowerTimesLinearPowerTimesLinearInArccotByPartsWithoutSelectionConditions.heads],
    fun E _ => rubi05_03_04Rule008XPowerTimesLinearPowerTimesLinearInArccotByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E)⟩

theorem rubi05_03_04Rule008XPowerTimesLinearPowerTimesLinearInArccotByPartsWithoutSelectionConditions_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule008XPowerTimesLinearPowerTimesLinearInArccotByPartsWithoutSelectionConditions.heads rubi05_03_04Rule008XPowerTimesLinearPowerTimesLinearInArccotByPartsWithoutSelectionConditions .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide)
    (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule008XPowerTimesLinearPowerTimesLinearInArccotByPartsWithoutSelectionConditions.heads])
    (fun _ _ => branchCutsAreThin_arctan_inv (by decide) (by decide))
    fun E _ => rubi05_03_04Rule008XPowerTimesLinearPowerTimesLinearInArccotByPartsWithoutSelectionConditions_holds_of_laws (.complex_away_from_log_cut E)
      (ArctanDerivativeLaws.complex_away_from_log_cut E)

def rubi05_03_04Rule049QuadraticBinomialPowerTimesLinearInArctanByPartsWithoutSelectionConditions : CalculusRule := { rubi05_03_04Rule049QuadraticBinomialPowerTimesLinearInArctanByParts with
  id := "integration.rubi05_03_04Rule049QuadraticBinomialPowerTimesLinearInArctanByPartsWithoutSelectionConditions"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m:49"
  conditions := [] }

def rubi05_03_04Rule049QuadraticBinomialPowerTimesLinearInArctanByPartsWithoutSelectionConditions.heads : List HeadSemantics := []

theorem rubi05_03_04Rule049QuadraticBinomialPowerTimesLinearInArctanByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ac : ArctanDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi05_03_04Rule049QuadraticBinomialPowerTimesLinearInArctanByPartsWithoutSelectionConditions.conditions rubi05_03_04Rule049QuadraticBinomialPowerTimesLinearInArctanByPartsWithoutSelectionConditions.body rubi05_03_04Rule049QuadraticBinomialPowerTimesLinearInArctanByPartsWithoutSelectionConditions.result rubi05_03_04Rule049QuadraticBinomialPowerTimesLinearInArctanByPartsWithoutSelectionConditions.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan
      (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {rubi05_03_04Rule049QuadraticBinomialPowerTimesLinearInArctanByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var
          "c") (.var "x")))))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2"))))
    (T' := derivative% {rubi05_03_04Rule049QuadraticBinomialPowerTimesLinearInArctanByParts with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi05_03_04Rule049QuadraticBinomialPowerTimesLinearInArctanByPartsWithoutSelectionConditions, rubi05_03_04Rule049QuadraticBinomialPowerTimesLinearInArctanByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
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
  all_goals first | assumption | tauto | ring1

theorem rubi05_03_04Rule049QuadraticBinomialPowerTimesLinearInArctanByPartsWithoutSelectionConditions_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule049QuadraticBinomialPowerTimesLinearInArctanByPartsWithoutSelectionConditions.heads rubi05_03_04Rule049QuadraticBinomialPowerTimesLinearInArctanByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule049QuadraticBinomialPowerTimesLinearInArctanByPartsWithoutSelectionConditions.heads],
    fun E _ => rubi05_03_04Rule049QuadraticBinomialPowerTimesLinearInArctanByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E)⟩

theorem rubi05_03_04Rule049QuadraticBinomialPowerTimesLinearInArctanByPartsWithoutSelectionConditions_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule049QuadraticBinomialPowerTimesLinearInArctanByPartsWithoutSelectionConditions.heads rubi05_03_04Rule049QuadraticBinomialPowerTimesLinearInArctanByPartsWithoutSelectionConditions .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide)
    (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule049QuadraticBinomialPowerTimesLinearInArctanByPartsWithoutSelectionConditions.heads])
    (fun _ _ => branchCutsAreThin_arctan (by decide) (by decide))
    fun E _ => rubi05_03_04Rule049QuadraticBinomialPowerTimesLinearInArctanByPartsWithoutSelectionConditions_holds_of_laws (.complex_away_from_log_cut E)
      (ArctanDerivativeLaws.complex_away_from_log_cut E)

def rubi05_03_04Rule050QuadraticBinomialPowerTimesLinearInArccotByPartsWithoutSelectionConditions : CalculusRule := { rubi05_03_04Rule050QuadraticBinomialPowerTimesLinearInArccotByParts with
  id := "integration.rubi05_03_04Rule050QuadraticBinomialPowerTimesLinearInArccotByPartsWithoutSelectionConditions"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m:50"
  conditions := [] }

def rubi05_03_04Rule050QuadraticBinomialPowerTimesLinearInArccotByPartsWithoutSelectionConditions.heads : List HeadSemantics := []

theorem rubi05_03_04Rule050QuadraticBinomialPowerTimesLinearInArccotByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ac : ArctanDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi05_03_04Rule050QuadraticBinomialPowerTimesLinearInArccotByPartsWithoutSelectionConditions.conditions rubi05_03_04Rule050QuadraticBinomialPowerTimesLinearInArccotByPartsWithoutSelectionConditions.body rubi05_03_04Rule050QuadraticBinomialPowerTimesLinearInArccotByPartsWithoutSelectionConditions.result rubi05_03_04Rule050QuadraticBinomialPowerTimesLinearInArccotByPartsWithoutSelectionConditions.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan
      (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
    (V' := derivative% {rubi05_03_04Rule050QuadraticBinomialPowerTimesLinearInArccotByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul
          (.var "c") (.var "x")) (.int (-1))))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2")))
    (T' := derivative% {rubi05_03_04Rule050QuadraticBinomialPowerTimesLinearInArccotByParts with
      result := (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi05_03_04Rule050QuadraticBinomialPowerTimesLinearInArccotByPartsWithoutSelectionConditions, rubi05_03_04Rule050QuadraticBinomialPowerTimesLinearInArccotByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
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

theorem rubi05_03_04Rule050QuadraticBinomialPowerTimesLinearInArccotByPartsWithoutSelectionConditions_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule050QuadraticBinomialPowerTimesLinearInArccotByPartsWithoutSelectionConditions.heads rubi05_03_04Rule050QuadraticBinomialPowerTimesLinearInArccotByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule050QuadraticBinomialPowerTimesLinearInArccotByPartsWithoutSelectionConditions.heads],
    fun E _ => rubi05_03_04Rule050QuadraticBinomialPowerTimesLinearInArccotByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E)⟩

theorem rubi05_03_04Rule050QuadraticBinomialPowerTimesLinearInArccotByPartsWithoutSelectionConditions_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule050QuadraticBinomialPowerTimesLinearInArccotByPartsWithoutSelectionConditions.heads rubi05_03_04Rule050QuadraticBinomialPowerTimesLinearInArccotByPartsWithoutSelectionConditions .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide)
    (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule050QuadraticBinomialPowerTimesLinearInArccotByPartsWithoutSelectionConditions.heads])
    (fun _ _ => branchCutsAreThin_arctan_inv (by decide) (by decide))
    fun E _ => rubi05_03_04Rule050QuadraticBinomialPowerTimesLinearInArccotByPartsWithoutSelectionConditions_holds_of_laws (.complex_away_from_log_cut E)
      (ArctanDerivativeLaws.complex_away_from_log_cut E)

end OSR.Rubi
