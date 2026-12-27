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

def rubi05_03_04UnreleasedRule148XPowerTimesLinearPowerTimesLinearInArctanByPartsWithoutSelectionConditions : CalculusRule := { rubi05_03_04UnreleasedRule148XPowerTimesLinearPowerTimesLinearInArctanByParts with
  id := "integration.rubi05_03_04UnreleasedRule148XPowerTimesLinearPowerTimesLinearInArctanByPartsWithoutSelectionConditions"
  legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:148"
  conditions := [] }

def rubi05_03_04UnreleasedRule148XPowerTimesLinearPowerTimesLinearInArctanByPartsWithoutSelectionConditions.heads : List HeadSemantics := []

theorem rubi05_03_04UnreleasedRule148XPowerTimesLinearPowerTimesLinearInArctanByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ac : ArctanDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi05_03_04UnreleasedRule148XPowerTimesLinearPowerTimesLinearInArctanByPartsWithoutSelectionConditions.conditions rubi05_03_04UnreleasedRule148XPowerTimesLinearPowerTimesLinearInArctanByPartsWithoutSelectionConditions.body rubi05_03_04UnreleasedRule148XPowerTimesLinearPowerTimesLinearInArctanByPartsWithoutSelectionConditions.result
        rubi05_03_04UnreleasedRule148XPowerTimesLinearPowerTimesLinearInArctanByPartsWithoutSelectionConditions.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan
      (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {rubi05_03_04UnreleasedRule148XPowerTimesLinearPowerTimesLinearInArctanByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var
          "c") (.var "x")))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2")))
    (T' := derivative% {rubi05_03_04UnreleasedRule148XPowerTimesLinearPowerTimesLinearInArctanByParts with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi05_03_04UnreleasedRule148XPowerTimesLinearPowerTimesLinearInArctanByPartsWithoutSelectionConditions, rubi05_03_04UnreleasedRule148XPowerTimesLinearPowerTimesLinearInArctanByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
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

theorem rubi05_03_04UnreleasedRule148XPowerTimesLinearPowerTimesLinearInArctanByPartsWithoutSelectionConditions_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04UnreleasedRule148XPowerTimesLinearPowerTimesLinearInArctanByPartsWithoutSelectionConditions.heads rubi05_03_04UnreleasedRule148XPowerTimesLinearPowerTimesLinearInArctanByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04UnreleasedRule148XPowerTimesLinearPowerTimesLinearInArctanByPartsWithoutSelectionConditions.heads],
    fun E _ => rubi05_03_04UnreleasedRule148XPowerTimesLinearPowerTimesLinearInArctanByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E)⟩

theorem rubi05_03_04UnreleasedRule148XPowerTimesLinearPowerTimesLinearInArctanByPartsWithoutSelectionConditions_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04UnreleasedRule148XPowerTimesLinearPowerTimesLinearInArctanByPartsWithoutSelectionConditions.heads rubi05_03_04UnreleasedRule148XPowerTimesLinearPowerTimesLinearInArctanByPartsWithoutSelectionConditions .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide)
    (by simp [AllHeadsHaveMeaning, rubi05_03_04UnreleasedRule148XPowerTimesLinearPowerTimesLinearInArctanByPartsWithoutSelectionConditions.heads])
    (fun _ _ => branchCutsAreThin_arctan (by decide) (by decide))
    fun E _ => rubi05_03_04UnreleasedRule148XPowerTimesLinearPowerTimesLinearInArctanByPartsWithoutSelectionConditions_holds_of_laws (.complex_away_from_log_cut E)
      (ArctanDerivativeLaws.complex_away_from_log_cut E)

def rubi05_03_04UnreleasedRule149XPowerTimesLinearPowerTimesLinearInArccotByPartsWithoutSelectionConditions : CalculusRule := { rubi05_03_04UnreleasedRule149XPowerTimesLinearPowerTimesLinearInArccotByParts with
  id := "integration.rubi05_03_04UnreleasedRule149XPowerTimesLinearPowerTimesLinearInArccotByPartsWithoutSelectionConditions"
  legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:149"
  conditions := [] }

def rubi05_03_04UnreleasedRule149XPowerTimesLinearPowerTimesLinearInArccotByPartsWithoutSelectionConditions.heads : List HeadSemantics := []

theorem rubi05_03_04UnreleasedRule149XPowerTimesLinearPowerTimesLinearInArccotByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ac : ArctanDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi05_03_04UnreleasedRule149XPowerTimesLinearPowerTimesLinearInArccotByPartsWithoutSelectionConditions.conditions rubi05_03_04UnreleasedRule149XPowerTimesLinearPowerTimesLinearInArccotByPartsWithoutSelectionConditions.body rubi05_03_04UnreleasedRule149XPowerTimesLinearPowerTimesLinearInArccotByPartsWithoutSelectionConditions.result
        rubi05_03_04UnreleasedRule149XPowerTimesLinearPowerTimesLinearInArccotByPartsWithoutSelectionConditions.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan
      (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
    (V' := derivative% {rubi05_03_04UnreleasedRule149XPowerTimesLinearPowerTimesLinearInArccotByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul
          (.var "c") (.var "x")) (.int (-1))))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2")))
    (T' := derivative% {rubi05_03_04UnreleasedRule149XPowerTimesLinearPowerTimesLinearInArccotByParts with
      result := (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi05_03_04UnreleasedRule149XPowerTimesLinearPowerTimesLinearInArccotByPartsWithoutSelectionConditions, rubi05_03_04UnreleasedRule149XPowerTimesLinearPowerTimesLinearInArccotByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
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

theorem rubi05_03_04UnreleasedRule149XPowerTimesLinearPowerTimesLinearInArccotByPartsWithoutSelectionConditions_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04UnreleasedRule149XPowerTimesLinearPowerTimesLinearInArccotByPartsWithoutSelectionConditions.heads rubi05_03_04UnreleasedRule149XPowerTimesLinearPowerTimesLinearInArccotByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04UnreleasedRule149XPowerTimesLinearPowerTimesLinearInArccotByPartsWithoutSelectionConditions.heads],
    fun E _ => rubi05_03_04UnreleasedRule149XPowerTimesLinearPowerTimesLinearInArccotByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E)⟩

theorem rubi05_03_04UnreleasedRule149XPowerTimesLinearPowerTimesLinearInArccotByPartsWithoutSelectionConditions_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04UnreleasedRule149XPowerTimesLinearPowerTimesLinearInArccotByPartsWithoutSelectionConditions.heads rubi05_03_04UnreleasedRule149XPowerTimesLinearPowerTimesLinearInArccotByPartsWithoutSelectionConditions .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide)
    (by simp [AllHeadsHaveMeaning, rubi05_03_04UnreleasedRule149XPowerTimesLinearPowerTimesLinearInArccotByPartsWithoutSelectionConditions.heads])
    (fun _ _ => branchCutsAreThin_arctan_inv (by decide) (by decide))
    fun E _ => rubi05_03_04UnreleasedRule149XPowerTimesLinearPowerTimesLinearInArccotByPartsWithoutSelectionConditions_holds_of_laws (.complex_away_from_log_cut E)
      (ArctanDerivativeLaws.complex_away_from_log_cut E)

def rubi05_03_04UnreleasedRule152QuadraticBinomialPowerTimesLinearInArctanByPartsWithoutSelectionConditions : CalculusRule := { rubi05_03_04UnreleasedRule152QuadraticBinomialPowerTimesLinearInArctanByParts with
  id := "integration.rubi05_03_04UnreleasedRule152QuadraticBinomialPowerTimesLinearInArctanByPartsWithoutSelectionConditions"
  legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:152"
  conditions := [] }

def rubi05_03_04UnreleasedRule152QuadraticBinomialPowerTimesLinearInArctanByPartsWithoutSelectionConditions.heads : List HeadSemantics := []

theorem rubi05_03_04UnreleasedRule152QuadraticBinomialPowerTimesLinearInArctanByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ac : ArctanDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi05_03_04UnreleasedRule152QuadraticBinomialPowerTimesLinearInArctanByPartsWithoutSelectionConditions.conditions rubi05_03_04UnreleasedRule152QuadraticBinomialPowerTimesLinearInArctanByPartsWithoutSelectionConditions.body rubi05_03_04UnreleasedRule152QuadraticBinomialPowerTimesLinearInArctanByPartsWithoutSelectionConditions.result
        rubi05_03_04UnreleasedRule152QuadraticBinomialPowerTimesLinearInArctanByPartsWithoutSelectionConditions.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan
      (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {rubi05_03_04UnreleasedRule152QuadraticBinomialPowerTimesLinearInArctanByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var
          "c") (.var "x")))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2")))
    (T' := derivative% {rubi05_03_04UnreleasedRule152QuadraticBinomialPowerTimesLinearInArctanByParts with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi05_03_04UnreleasedRule152QuadraticBinomialPowerTimesLinearInArctanByPartsWithoutSelectionConditions, rubi05_03_04UnreleasedRule152QuadraticBinomialPowerTimesLinearInArctanByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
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

theorem rubi05_03_04UnreleasedRule152QuadraticBinomialPowerTimesLinearInArctanByPartsWithoutSelectionConditions_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04UnreleasedRule152QuadraticBinomialPowerTimesLinearInArctanByPartsWithoutSelectionConditions.heads rubi05_03_04UnreleasedRule152QuadraticBinomialPowerTimesLinearInArctanByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04UnreleasedRule152QuadraticBinomialPowerTimesLinearInArctanByPartsWithoutSelectionConditions.heads],
    fun E _ => rubi05_03_04UnreleasedRule152QuadraticBinomialPowerTimesLinearInArctanByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E)⟩

theorem rubi05_03_04UnreleasedRule152QuadraticBinomialPowerTimesLinearInArctanByPartsWithoutSelectionConditions_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04UnreleasedRule152QuadraticBinomialPowerTimesLinearInArctanByPartsWithoutSelectionConditions.heads rubi05_03_04UnreleasedRule152QuadraticBinomialPowerTimesLinearInArctanByPartsWithoutSelectionConditions .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide)
    (by simp [AllHeadsHaveMeaning, rubi05_03_04UnreleasedRule152QuadraticBinomialPowerTimesLinearInArctanByPartsWithoutSelectionConditions.heads])
    (fun _ _ => branchCutsAreThin_arctan (by decide) (by decide))
    fun E _ => rubi05_03_04UnreleasedRule152QuadraticBinomialPowerTimesLinearInArctanByPartsWithoutSelectionConditions_holds_of_laws (.complex_away_from_log_cut E)
      (ArctanDerivativeLaws.complex_away_from_log_cut E)

def rubi05_03_04UnreleasedRule153QuadraticBinomialPowerTimesLinearInArccotByPartsWithoutSelectionConditions : CalculusRule := { rubi05_03_04UnreleasedRule153QuadraticBinomialPowerTimesLinearInArccotByParts with
  id := "integration.rubi05_03_04UnreleasedRule153QuadraticBinomialPowerTimesLinearInArccotByPartsWithoutSelectionConditions"
  legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:153"
  conditions := [] }

def rubi05_03_04UnreleasedRule153QuadraticBinomialPowerTimesLinearInArccotByPartsWithoutSelectionConditions.heads : List HeadSemantics := []

theorem rubi05_03_04UnreleasedRule153QuadraticBinomialPowerTimesLinearInArccotByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ac : ArctanDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi05_03_04UnreleasedRule153QuadraticBinomialPowerTimesLinearInArccotByPartsWithoutSelectionConditions.conditions rubi05_03_04UnreleasedRule153QuadraticBinomialPowerTimesLinearInArccotByPartsWithoutSelectionConditions.body rubi05_03_04UnreleasedRule153QuadraticBinomialPowerTimesLinearInArccotByPartsWithoutSelectionConditions.result
        rubi05_03_04UnreleasedRule153QuadraticBinomialPowerTimesLinearInArccotByPartsWithoutSelectionConditions.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan
      (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))
    (V' := derivative% {rubi05_03_04UnreleasedRule153QuadraticBinomialPowerTimesLinearInArccotByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul
          (.var "c") (.var "x")) (.int (-1))))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2")))
    (T' := derivative% {rubi05_03_04UnreleasedRule153QuadraticBinomialPowerTimesLinearInArccotByParts with
      result := (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi05_03_04UnreleasedRule153QuadraticBinomialPowerTimesLinearInArccotByPartsWithoutSelectionConditions, rubi05_03_04UnreleasedRule153QuadraticBinomialPowerTimesLinearInArccotByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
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

theorem rubi05_03_04UnreleasedRule153QuadraticBinomialPowerTimesLinearInArccotByPartsWithoutSelectionConditions_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04UnreleasedRule153QuadraticBinomialPowerTimesLinearInArccotByPartsWithoutSelectionConditions.heads rubi05_03_04UnreleasedRule153QuadraticBinomialPowerTimesLinearInArccotByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04UnreleasedRule153QuadraticBinomialPowerTimesLinearInArccotByPartsWithoutSelectionConditions.heads],
    fun E _ => rubi05_03_04UnreleasedRule153QuadraticBinomialPowerTimesLinearInArccotByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E)⟩

theorem rubi05_03_04UnreleasedRule153QuadraticBinomialPowerTimesLinearInArccotByPartsWithoutSelectionConditions_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04UnreleasedRule153QuadraticBinomialPowerTimesLinearInArccotByPartsWithoutSelectionConditions.heads rubi05_03_04UnreleasedRule153QuadraticBinomialPowerTimesLinearInArccotByPartsWithoutSelectionConditions .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide)
    (by simp [AllHeadsHaveMeaning, rubi05_03_04UnreleasedRule153QuadraticBinomialPowerTimesLinearInArccotByPartsWithoutSelectionConditions.heads])
    (fun _ _ => branchCutsAreThin_arctan_inv (by decide) (by decide))
    fun E _ => rubi05_03_04UnreleasedRule153QuadraticBinomialPowerTimesLinearInArccotByPartsWithoutSelectionConditions_holds_of_laws (.complex_away_from_log_cut E)
      (ArctanDerivativeLaws.complex_away_from_log_cut E)

end OSR.Rubi
