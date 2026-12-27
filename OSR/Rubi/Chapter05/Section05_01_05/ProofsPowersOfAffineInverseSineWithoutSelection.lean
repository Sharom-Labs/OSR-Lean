module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_01_05.StatedRules009To054AndUnreleasedRules041To054
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.SharedIntegrals

@[expose] public section
noncomputable section

/-! # Integration by parts without rule-selection tests -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def rubi05_01_05Rule017TwoLinearPowersTimesPowerOfLinearInArcsinByPartsWithoutSelectionConditions : CalculusRule := { rubi05_01_05Rule017TwoLinearPowersTimesPowerOfLinearInArcsinByParts with
  id := "integration.rubi05_01_05Rule017TwoLinearPowersTimesPowerOfLinearInArcsinByPartsWithoutSelectionConditions"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n.m:17"
  conditions := [] }

def rubi05_01_05Rule017TwoLinearPowersTimesPowerOfLinearInArcsinByPartsWithoutSelectionConditions.heads : List HeadSemantics := []

theorem rubi05_01_05Rule017TwoLinearPowersTimesPowerOfLinearInArcsinByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi05_01_05Rule017TwoLinearPowersTimesPowerOfLinearInArcsinByPartsWithoutSelectionConditions.conditions rubi05_01_05Rule017TwoLinearPowersTimesPowerOfLinearInArcsinByPartsWithoutSelectionConditions.body rubi05_01_05Rule017TwoLinearPowersTimesPowerOfLinearInArcsinByPartsWithoutSelectionConditions.result rubi05_01_05Rule017TwoLinearPowersTimesPowerOfLinearInArcsinByPartsWithoutSelectionConditions.integrals := by
  refine L.shared_integral_reduction_holds (V := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1
      .arcsin (.app2 .mul (.var "c") (.var "x"))))) (.var "n")))
    (V' := derivative% {rubi05_01_05Rule017TwoLinearPowersTimesPowerOfLinearInArcsinByParts with
      result := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul
          (.var "c") (.var "x"))))) (.var "n"))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var
        "n")) (.var "I2"))))
    (T' := derivative% {rubi05_01_05Rule017TwoLinearPowersTimesPowerOfLinearInArcsinByParts with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c"))
          (.var "n")) (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi05_01_05Rule017TwoLinearPowersTimesPowerOfLinearInArcsinByPartsWithoutSelectionConditions, rubi05_01_05Rule017TwoLinearPowersTimesPowerOfLinearInArcsinByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, mul_one, IsEmpty.forall_iff,
    IsDifferentiableTerm, Expr.varList, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    or_true] at hF hN hz ⊢
  have d0 : P.powDefined (env "a" + (env "b" * I.fn .arcsin (env "c" * x))) (env "n") := by tauto
  have n0 := L.pow.ne_zero _ _ d0
  have m0 := L.alg.ne_zero _ _ d0
  have t0 := L.pow.shift_defined _ _ (-1) d0
  have r0 : P.pow (env "a" + (env "b" * I.fn .arcsin (env "c" * x))) (env "n" + -1) = P.pow (env
      "a" + (env "b" * I.fn .arcsin (env "c" * x))) (env "n") * (env "a" + (env "b" * I.fn .arcsin
      (env "c" * x)))⁻¹ := by
    have := L.pow.pow_eq_pow_mul_zpow (-1) n0 (rfl : (env "n" + ((-1 : ℤ) : 𝕜)) = env "n" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t0
  have l6 : I.fnDefined .arcsin (env "c" * x) := by tauto
  obtain ⟨g1, g2⟩ := ic.eventually_root_defined_and_ne_zero_of_arcsin_mul (r := fun w => (1 + (((-1) * env "c" ^ 2) * w ^ 2))) (c :=
      env "c") (hN.mono fun v hv => by tauto)
    (fun w => by ring)
  replace g1 := g1.self_of_nhds
  replace g2 := g2.self_of_nhds
  have z6 : 1 - (env "c" * x) ^ 2 ≠ 0 := fun h => pow_ne_zero 2 g2
    ((ic.root_sq _ g1).trans ((by ring : (1 + (((-1) * env "c" ^ 2) * x ^ 2)) = 1 - (env "c" * x)
        ^ 2).trans h))
  obtain ⟨s6, o6⟩ := FunctionHasDerivativeAt.arcsin ic l6 z6 rfl
  have e6 : 1 + -(env "c" * x) ^ 2 = (1 + (((-1) * env "c" ^ 2) * x ^ 2)) := by ring
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [r0, e6]; field_simp; ring1)

theorem rubi05_01_05Rule017TwoLinearPowersTimesPowerOfLinearInArcsinByPartsWithoutSelectionConditions_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_05Rule017TwoLinearPowersTimesPowerOfLinearInArcsinByPartsWithoutSelectionConditions.heads rubi05_01_05Rule017TwoLinearPowersTimesPowerOfLinearInArcsinByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_05Rule017TwoLinearPowersTimesPowerOfLinearInArcsinByPartsWithoutSelectionConditions.heads],
    fun E _ => rubi05_01_05Rule017TwoLinearPowersTimesPowerOfLinearInArcsinByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E)
      (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi05_01_05Rule017TwoLinearPowersTimesPowerOfLinearInArcsinByPartsWithoutSelectionConditions_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_05Rule017TwoLinearPowersTimesPowerOfLinearInArcsinByPartsWithoutSelectionConditions.heads rubi05_01_05Rule017TwoLinearPowersTimesPowerOfLinearInArcsinByPartsWithoutSelectionConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_05Rule017TwoLinearPowersTimesPowerOfLinearInArcsinByPartsWithoutSelectionConditions.heads],
    fun E _ => rubi05_01_05Rule017TwoLinearPowersTimesPowerOfLinearInArcsinByPartsWithoutSelectionConditions_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

def rubi05_01_05Rule018TwoLinearPowersTimesPowerOfLinearInArccosByPartsWithoutSelectionConditions : CalculusRule := { rubi05_01_05Rule018TwoLinearPowersTimesPowerOfLinearInArccosByParts with
  id := "integration.rubi05_01_05Rule018TwoLinearPowersTimesPowerOfLinearInArccosByPartsWithoutSelectionConditions"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n.m:18"
  conditions := [] }

def rubi05_01_05Rule018TwoLinearPowersTimesPowerOfLinearInArccosByPartsWithoutSelectionConditions.heads : List HeadSemantics := []

theorem rubi05_01_05Rule018TwoLinearPowersTimesPowerOfLinearInArccosByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi05_01_05Rule018TwoLinearPowersTimesPowerOfLinearInArccosByPartsWithoutSelectionConditions.conditions rubi05_01_05Rule018TwoLinearPowersTimesPowerOfLinearInArccosByPartsWithoutSelectionConditions.body rubi05_01_05Rule018TwoLinearPowersTimesPowerOfLinearInArccosByPartsWithoutSelectionConditions.result rubi05_01_05Rule018TwoLinearPowersTimesPowerOfLinearInArccosByPartsWithoutSelectionConditions.integrals := by
  refine L.shared_integral_reduction_holds (V := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1
      .arccos (.app2 .mul (.var "c") (.var "x"))))) (.var "n")))
    (V' := derivative% {rubi05_01_05Rule018TwoLinearPowersTimesPowerOfLinearInArccosByParts with
      result := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul
          (.var "c") (.var "x"))))) (.var "n"))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "n")) (.var "I2")))
    (T' := derivative% {rubi05_01_05Rule018TwoLinearPowersTimesPowerOfLinearInArccosByParts with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "n")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi05_01_05Rule018TwoLinearPowersTimesPowerOfLinearInArccosByPartsWithoutSelectionConditions, rubi05_01_05Rule018TwoLinearPowersTimesPowerOfLinearInArccosByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, mul_one, IsEmpty.forall_iff,
    IsDifferentiableTerm, Expr.varList, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    or_true] at hF hN hz ⊢
  have d0 : P.powDefined (env "a" + (env "b" * I.fn .arccos (env "c" * x))) (env "n") := by tauto
  have n0 := L.pow.ne_zero _ _ d0
  have m0 := L.alg.ne_zero _ _ d0
  have t0 := L.pow.shift_defined _ _ (-1) d0
  have r0 : P.pow (env "a" + (env "b" * I.fn .arccos (env "c" * x))) (env "n" + -1) = P.pow (env
      "a" + (env "b" * I.fn .arccos (env "c" * x))) (env "n") * (env "a" + (env "b" * I.fn .arccos
      (env "c" * x)))⁻¹ := by
    have := L.pow.pow_eq_pow_mul_zpow (-1) n0 (rfl : (env "n" + ((-1 : ℤ) : 𝕜)) = env "n" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t0
  have l6 : I.fnDefined .arccos (env "c" * x) := by tauto
  obtain ⟨g1, g2⟩ := ic.eventually_root_defined_and_ne_zero_of_arcsin_mul (r := fun w => (1 + (((-1) * env "c" ^ 2) * w ^ 2))) (c :=
      env "c") (hN.mono fun v hv => (ic.arccos_iff _).1 (by tauto))
    (fun w => by ring)
  replace g1 := g1.self_of_nhds
  replace g2 := g2.self_of_nhds
  have z6 : 1 - (env "c" * x) ^ 2 ≠ 0 := fun h => pow_ne_zero 2 g2
    ((ic.root_sq _ g1).trans ((by ring : (1 + (((-1) * env "c" ^ 2) * x ^ 2)) = 1 - (env "c" * x)
        ^ 2).trans h))
  obtain ⟨s6, o6⟩ := FunctionHasDerivativeAt.arccos ic l6 z6 rfl
  have e6 : 1 + -(env "c" * x) ^ 2 = (1 + (((-1) * env "c" ^ 2) * x ^ 2)) := by ring
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [r0, e6]; field_simp; ring1)

theorem rubi05_01_05Rule018TwoLinearPowersTimesPowerOfLinearInArccosByPartsWithoutSelectionConditions_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_05Rule018TwoLinearPowersTimesPowerOfLinearInArccosByPartsWithoutSelectionConditions.heads rubi05_01_05Rule018TwoLinearPowersTimesPowerOfLinearInArccosByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_05Rule018TwoLinearPowersTimesPowerOfLinearInArccosByPartsWithoutSelectionConditions.heads],
    fun E _ => rubi05_01_05Rule018TwoLinearPowersTimesPowerOfLinearInArccosByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E)
      (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi05_01_05Rule018TwoLinearPowersTimesPowerOfLinearInArccosByPartsWithoutSelectionConditions_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_05Rule018TwoLinearPowersTimesPowerOfLinearInArccosByPartsWithoutSelectionConditions.heads rubi05_01_05Rule018TwoLinearPowersTimesPowerOfLinearInArccosByPartsWithoutSelectionConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_05Rule018TwoLinearPowersTimesPowerOfLinearInArccosByPartsWithoutSelectionConditions.heads],
    fun E _ => rubi05_01_05Rule018TwoLinearPowersTimesPowerOfLinearInArccosByPartsWithoutSelectionConditions_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

def rubi05_01_05Rule019QuadraticPowerTimesPowerOfLinearInArcsinOverLinearSquaredByPartsWithoutSelectionConditions : CalculusRule := { rubi05_01_05Rule019QuadraticPowerTimesPowerOfLinearInArcsinOverLinearSquaredByParts with
  id := "integration.rubi05_01_05Rule019QuadraticPowerTimesPowerOfLinearInArcsinOverLinearSquaredByPartsWithoutSelectionConditions"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n.m:19"
  conditions := [] }

def rubi05_01_05Rule019QuadraticPowerTimesPowerOfLinearInArcsinOverLinearSquaredByPartsWithoutSelectionConditions.heads : List HeadSemantics := []

theorem rubi05_01_05Rule019QuadraticPowerTimesPowerOfLinearInArcsinOverLinearSquaredByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi05_01_05Rule019QuadraticPowerTimesPowerOfLinearInArcsinOverLinearSquaredByPartsWithoutSelectionConditions.conditions rubi05_01_05Rule019QuadraticPowerTimesPowerOfLinearInArcsinOverLinearSquaredByPartsWithoutSelectionConditions.body rubi05_01_05Rule019QuadraticPowerTimesPowerOfLinearInArcsinOverLinearSquaredByPartsWithoutSelectionConditions.result rubi05_01_05Rule019QuadraticPowerTimesPowerOfLinearInArcsinOverLinearSquaredByPartsWithoutSelectionConditions.integrals := by
  refine L.shared_integral_reduction_holds (V := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1
      .arcsin (.app2 .mul (.var "c") (.var "x"))))) (.var "n")))
    (V' := derivative% {rubi05_01_05Rule019QuadraticPowerTimesPowerOfLinearInArcsinOverLinearSquaredByParts with
      result := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul
          (.var "c") (.var "x"))))) (.var "n"))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var
        "n")) (.var "I2"))))
    (T' := derivative% {rubi05_01_05Rule019QuadraticPowerTimesPowerOfLinearInArcsinOverLinearSquaredByParts with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c"))
          (.var "n")) (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi05_01_05Rule019QuadraticPowerTimesPowerOfLinearInArcsinOverLinearSquaredByPartsWithoutSelectionConditions, rubi05_01_05Rule019QuadraticPowerTimesPowerOfLinearInArcsinOverLinearSquaredByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, mul_one, IsEmpty.forall_iff,
    IsDifferentiableTerm, Expr.varList, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    or_true] at hF hN hz ⊢
  have d0 : P.powDefined (env "a" + (env "b" * I.fn .arcsin (env "c" * x))) (env "n") := by tauto
  have n0 := L.pow.ne_zero _ _ d0
  have m0 := L.alg.ne_zero _ _ d0
  have t0 := L.pow.shift_defined _ _ (-1) d0
  have r0 : P.pow (env "a" + (env "b" * I.fn .arcsin (env "c" * x))) (env "n" + -1) = P.pow (env
      "a" + (env "b" * I.fn .arcsin (env "c" * x))) (env "n") * (env "a" + (env "b" * I.fn .arcsin
      (env "c" * x)))⁻¹ := by
    have := L.pow.pow_eq_pow_mul_zpow (-1) n0 (rfl : (env "n" + ((-1 : ℤ) : 𝕜)) = env "n" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t0
  have l6 : I.fnDefined .arcsin (env "c" * x) := by tauto
  obtain ⟨g1, g2⟩ := ic.eventually_root_defined_and_ne_zero_of_arcsin_mul (r := fun w => (1 + (((-1) * env "c" ^ 2) * w ^ 2))) (c :=
      env "c") (hN.mono fun v hv => by tauto)
    (fun w => by ring)
  replace g1 := g1.self_of_nhds
  replace g2 := g2.self_of_nhds
  have z6 : 1 - (env "c" * x) ^ 2 ≠ 0 := fun h => pow_ne_zero 2 g2
    ((ic.root_sq _ g1).trans ((by ring : (1 + (((-1) * env "c" ^ 2) * x ^ 2)) = 1 - (env "c" * x)
        ^ 2).trans h))
  obtain ⟨s6, o6⟩ := FunctionHasDerivativeAt.arcsin ic l6 z6 rfl
  have e6 : 1 + -(env "c" * x) ^ 2 = (1 + (((-1) * env "c" ^ 2) * x ^ 2)) := by ring
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [r0, e6]; field_simp; ring1)

theorem rubi05_01_05Rule019QuadraticPowerTimesPowerOfLinearInArcsinOverLinearSquaredByPartsWithoutSelectionConditions_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_05Rule019QuadraticPowerTimesPowerOfLinearInArcsinOverLinearSquaredByPartsWithoutSelectionConditions.heads rubi05_01_05Rule019QuadraticPowerTimesPowerOfLinearInArcsinOverLinearSquaredByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_05Rule019QuadraticPowerTimesPowerOfLinearInArcsinOverLinearSquaredByPartsWithoutSelectionConditions.heads],
    fun E _ => rubi05_01_05Rule019QuadraticPowerTimesPowerOfLinearInArcsinOverLinearSquaredByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E)
      (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi05_01_05Rule019QuadraticPowerTimesPowerOfLinearInArcsinOverLinearSquaredByPartsWithoutSelectionConditions_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_05Rule019QuadraticPowerTimesPowerOfLinearInArcsinOverLinearSquaredByPartsWithoutSelectionConditions.heads rubi05_01_05Rule019QuadraticPowerTimesPowerOfLinearInArcsinOverLinearSquaredByPartsWithoutSelectionConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_05Rule019QuadraticPowerTimesPowerOfLinearInArcsinOverLinearSquaredByPartsWithoutSelectionConditions.heads],
    fun E _ => rubi05_01_05Rule019QuadraticPowerTimesPowerOfLinearInArcsinOverLinearSquaredByPartsWithoutSelectionConditions_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

def rubi05_01_05Rule020QuadraticPowerTimesPowerOfLinearInArccosOverLinearSquaredByPartsWithoutSelectionConditions : CalculusRule := { rubi05_01_05Rule020QuadraticPowerTimesPowerOfLinearInArccosOverLinearSquaredByParts with
  id := "integration.rubi05_01_05Rule020QuadraticPowerTimesPowerOfLinearInArccosOverLinearSquaredByPartsWithoutSelectionConditions"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n.m:20"
  conditions := [] }

def rubi05_01_05Rule020QuadraticPowerTimesPowerOfLinearInArccosOverLinearSquaredByPartsWithoutSelectionConditions.heads : List HeadSemantics := []

theorem rubi05_01_05Rule020QuadraticPowerTimesPowerOfLinearInArccosOverLinearSquaredByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi05_01_05Rule020QuadraticPowerTimesPowerOfLinearInArccosOverLinearSquaredByPartsWithoutSelectionConditions.conditions rubi05_01_05Rule020QuadraticPowerTimesPowerOfLinearInArccosOverLinearSquaredByPartsWithoutSelectionConditions.body rubi05_01_05Rule020QuadraticPowerTimesPowerOfLinearInArccosOverLinearSquaredByPartsWithoutSelectionConditions.result rubi05_01_05Rule020QuadraticPowerTimesPowerOfLinearInArccosOverLinearSquaredByPartsWithoutSelectionConditions.integrals := by
  refine L.shared_integral_reduction_holds (V := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1
      .arccos (.app2 .mul (.var "c") (.var "x"))))) (.var "n")))
    (V' := derivative% {rubi05_01_05Rule020QuadraticPowerTimesPowerOfLinearInArccosOverLinearSquaredByParts with
      result := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul
          (.var "c") (.var "x"))))) (.var "n"))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "n")) (.var "I2")))
    (T' := derivative% {rubi05_01_05Rule020QuadraticPowerTimesPowerOfLinearInArccosOverLinearSquaredByParts with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "n")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi05_01_05Rule020QuadraticPowerTimesPowerOfLinearInArccosOverLinearSquaredByPartsWithoutSelectionConditions, rubi05_01_05Rule020QuadraticPowerTimesPowerOfLinearInArccosOverLinearSquaredByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, mul_one, IsEmpty.forall_iff,
    IsDifferentiableTerm, Expr.varList, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    or_true] at hF hN hz ⊢
  have d0 : P.powDefined (env "a" + (env "b" * I.fn .arccos (env "c" * x))) (env "n") := by tauto
  have n0 := L.pow.ne_zero _ _ d0
  have m0 := L.alg.ne_zero _ _ d0
  have t0 := L.pow.shift_defined _ _ (-1) d0
  have r0 : P.pow (env "a" + (env "b" * I.fn .arccos (env "c" * x))) (env "n" + -1) = P.pow (env
      "a" + (env "b" * I.fn .arccos (env "c" * x))) (env "n") * (env "a" + (env "b" * I.fn .arccos
      (env "c" * x)))⁻¹ := by
    have := L.pow.pow_eq_pow_mul_zpow (-1) n0 (rfl : (env "n" + ((-1 : ℤ) : 𝕜)) = env "n" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t0
  have l6 : I.fnDefined .arccos (env "c" * x) := by tauto
  obtain ⟨g1, g2⟩ := ic.eventually_root_defined_and_ne_zero_of_arcsin_mul (r := fun w => (1 + (((-1) * env "c" ^ 2) * w ^ 2))) (c :=
      env "c") (hN.mono fun v hv => (ic.arccos_iff _).1 (by tauto))
    (fun w => by ring)
  replace g1 := g1.self_of_nhds
  replace g2 := g2.self_of_nhds
  have z6 : 1 - (env "c" * x) ^ 2 ≠ 0 := fun h => pow_ne_zero 2 g2
    ((ic.root_sq _ g1).trans ((by ring : (1 + (((-1) * env "c" ^ 2) * x ^ 2)) = 1 - (env "c" * x)
        ^ 2).trans h))
  obtain ⟨s6, o6⟩ := FunctionHasDerivativeAt.arccos ic l6 z6 rfl
  have e6 : 1 + -(env "c" * x) ^ 2 = (1 + (((-1) * env "c" ^ 2) * x ^ 2)) := by ring
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [r0, e6]; field_simp; ring1)

theorem rubi05_01_05Rule020QuadraticPowerTimesPowerOfLinearInArccosOverLinearSquaredByPartsWithoutSelectionConditions_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_05Rule020QuadraticPowerTimesPowerOfLinearInArccosOverLinearSquaredByPartsWithoutSelectionConditions.heads rubi05_01_05Rule020QuadraticPowerTimesPowerOfLinearInArccosOverLinearSquaredByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_05Rule020QuadraticPowerTimesPowerOfLinearInArccosOverLinearSquaredByPartsWithoutSelectionConditions.heads],
    fun E _ => rubi05_01_05Rule020QuadraticPowerTimesPowerOfLinearInArccosOverLinearSquaredByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E)
      (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi05_01_05Rule020QuadraticPowerTimesPowerOfLinearInArccosOverLinearSquaredByPartsWithoutSelectionConditions_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_05Rule020QuadraticPowerTimesPowerOfLinearInArccosOverLinearSquaredByPartsWithoutSelectionConditions.heads rubi05_01_05Rule020QuadraticPowerTimesPowerOfLinearInArccosOverLinearSquaredByPartsWithoutSelectionConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_05Rule020QuadraticPowerTimesPowerOfLinearInArccosOverLinearSquaredByPartsWithoutSelectionConditions.heads],
    fun E _ => rubi05_01_05Rule020QuadraticPowerTimesPowerOfLinearInArccosOverLinearSquaredByPartsWithoutSelectionConditions_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

end
