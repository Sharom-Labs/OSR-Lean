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

def rubi05_01_05UnreleasedRule045TwoLinearPowersTimesPowerOfLinearInArcsinByPartsWithoutSelectionConditions : CalculusRule := { rubi05_01_05UnreleasedRule045TwoLinearPowersTimesPowerOfLinearInArcsinByParts with
  id := "integration.rubi05_01_05UnreleasedRule045TwoLinearPowersTimesPowerOfLinearInArcsinByPartsWithoutSelectionConditions"
  legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n:45"
  conditions := [] }

def rubi05_01_05UnreleasedRule045TwoLinearPowersTimesPowerOfLinearInArcsinByPartsWithoutSelectionConditions.heads : List HeadSemantics := []

theorem rubi05_01_05UnreleasedRule045TwoLinearPowersTimesPowerOfLinearInArcsinByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi05_01_05UnreleasedRule045TwoLinearPowersTimesPowerOfLinearInArcsinByPartsWithoutSelectionConditions.conditions rubi05_01_05UnreleasedRule045TwoLinearPowersTimesPowerOfLinearInArcsinByPartsWithoutSelectionConditions.body rubi05_01_05UnreleasedRule045TwoLinearPowersTimesPowerOfLinearInArcsinByPartsWithoutSelectionConditions.result
        rubi05_01_05UnreleasedRule045TwoLinearPowersTimesPowerOfLinearInArcsinByPartsWithoutSelectionConditions.integrals := by
  refine L.shared_integral_reduction_holds (V := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1
      .arcsin (.app2 .mul (.var "c") (.var "x"))))) (.var "n")))
    (V' := derivative% {rubi05_01_05UnreleasedRule045TwoLinearPowersTimesPowerOfLinearInArcsinByParts with
      result := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul
          (.var "c") (.var "x"))))) (.var "n"))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c"))
        (.var "n")) (.var "I2")))
    (T' := derivative% {rubi05_01_05UnreleasedRule045TwoLinearPowersTimesPowerOfLinearInArcsinByParts with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var
          "c")) (.var "n")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi05_01_05UnreleasedRule045TwoLinearPowersTimesPowerOfLinearInArcsinByPartsWithoutSelectionConditions, rubi05_01_05UnreleasedRule045TwoLinearPowersTimesPowerOfLinearInArcsinByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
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

theorem rubi05_01_05UnreleasedRule045TwoLinearPowersTimesPowerOfLinearInArcsinByPartsWithoutSelectionConditions_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_05UnreleasedRule045TwoLinearPowersTimesPowerOfLinearInArcsinByPartsWithoutSelectionConditions.heads rubi05_01_05UnreleasedRule045TwoLinearPowersTimesPowerOfLinearInArcsinByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_05UnreleasedRule045TwoLinearPowersTimesPowerOfLinearInArcsinByPartsWithoutSelectionConditions.heads],
    fun E _ => rubi05_01_05UnreleasedRule045TwoLinearPowersTimesPowerOfLinearInArcsinByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E)
      (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi05_01_05UnreleasedRule045TwoLinearPowersTimesPowerOfLinearInArcsinByPartsWithoutSelectionConditions_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_05UnreleasedRule045TwoLinearPowersTimesPowerOfLinearInArcsinByPartsWithoutSelectionConditions.heads rubi05_01_05UnreleasedRule045TwoLinearPowersTimesPowerOfLinearInArcsinByPartsWithoutSelectionConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_05UnreleasedRule045TwoLinearPowersTimesPowerOfLinearInArcsinByPartsWithoutSelectionConditions.heads],
    fun E _ => rubi05_01_05UnreleasedRule045TwoLinearPowersTimesPowerOfLinearInArcsinByPartsWithoutSelectionConditions_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

def rubi05_01_05UnreleasedRule046TwoLinearPowersTimesPowerOfLinearInArccosByPartsWithoutSelectionConditions : CalculusRule := { rubi05_01_05UnreleasedRule046TwoLinearPowersTimesPowerOfLinearInArccosByParts with
  id := "integration.rubi05_01_05UnreleasedRule046TwoLinearPowersTimesPowerOfLinearInArccosByPartsWithoutSelectionConditions"
  legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n:46"
  conditions := [] }

def rubi05_01_05UnreleasedRule046TwoLinearPowersTimesPowerOfLinearInArccosByPartsWithoutSelectionConditions.heads : List HeadSemantics := []

theorem rubi05_01_05UnreleasedRule046TwoLinearPowersTimesPowerOfLinearInArccosByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi05_01_05UnreleasedRule046TwoLinearPowersTimesPowerOfLinearInArccosByPartsWithoutSelectionConditions.conditions rubi05_01_05UnreleasedRule046TwoLinearPowersTimesPowerOfLinearInArccosByPartsWithoutSelectionConditions.body rubi05_01_05UnreleasedRule046TwoLinearPowersTimesPowerOfLinearInArccosByPartsWithoutSelectionConditions.result
        rubi05_01_05UnreleasedRule046TwoLinearPowersTimesPowerOfLinearInArccosByPartsWithoutSelectionConditions.integrals := by
  refine L.shared_integral_reduction_holds (V := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1
      .arccos (.app2 .mul (.var "c") (.var "x"))))) (.var "n")))
    (V' := derivative% {rubi05_01_05UnreleasedRule046TwoLinearPowersTimesPowerOfLinearInArccosByParts with
      result := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul
          (.var "c") (.var "x"))))) (.var "n"))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "n")) (.var "I2")))
    (T' := derivative% {rubi05_01_05UnreleasedRule046TwoLinearPowersTimesPowerOfLinearInArccosByParts with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "n")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi05_01_05UnreleasedRule046TwoLinearPowersTimesPowerOfLinearInArccosByPartsWithoutSelectionConditions, rubi05_01_05UnreleasedRule046TwoLinearPowersTimesPowerOfLinearInArccosByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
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

theorem rubi05_01_05UnreleasedRule046TwoLinearPowersTimesPowerOfLinearInArccosByPartsWithoutSelectionConditions_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_05UnreleasedRule046TwoLinearPowersTimesPowerOfLinearInArccosByPartsWithoutSelectionConditions.heads rubi05_01_05UnreleasedRule046TwoLinearPowersTimesPowerOfLinearInArccosByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_05UnreleasedRule046TwoLinearPowersTimesPowerOfLinearInArccosByPartsWithoutSelectionConditions.heads],
    fun E _ => rubi05_01_05UnreleasedRule046TwoLinearPowersTimesPowerOfLinearInArccosByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E)
      (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi05_01_05UnreleasedRule046TwoLinearPowersTimesPowerOfLinearInArccosByPartsWithoutSelectionConditions_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_05UnreleasedRule046TwoLinearPowersTimesPowerOfLinearInArccosByPartsWithoutSelectionConditions.heads rubi05_01_05UnreleasedRule046TwoLinearPowersTimesPowerOfLinearInArccosByPartsWithoutSelectionConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_05UnreleasedRule046TwoLinearPowersTimesPowerOfLinearInArccosByPartsWithoutSelectionConditions.heads],
    fun E _ => rubi05_01_05UnreleasedRule046TwoLinearPowersTimesPowerOfLinearInArccosByPartsWithoutSelectionConditions_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

def rubi05_01_05UnreleasedRule047QuadraticPowerTimesPowerOfLinearInArcsinOverLinearSquaredByPartsWithoutSelectionConditions : CalculusRule := { rubi05_01_05UnreleasedRule047QuadraticPowerTimesPowerOfLinearInArcsinOverLinearSquaredByParts with
  id := "integration.rubi05_01_05UnreleasedRule047QuadraticPowerTimesPowerOfLinearInArcsinOverLinearSquaredByPartsWithoutSelectionConditions"
  legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n:47"
  conditions := [] }

def rubi05_01_05UnreleasedRule047QuadraticPowerTimesPowerOfLinearInArcsinOverLinearSquaredByPartsWithoutSelectionConditions.heads : List HeadSemantics := []

theorem rubi05_01_05UnreleasedRule047QuadraticPowerTimesPowerOfLinearInArcsinOverLinearSquaredByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi05_01_05UnreleasedRule047QuadraticPowerTimesPowerOfLinearInArcsinOverLinearSquaredByPartsWithoutSelectionConditions.conditions rubi05_01_05UnreleasedRule047QuadraticPowerTimesPowerOfLinearInArcsinOverLinearSquaredByPartsWithoutSelectionConditions.body rubi05_01_05UnreleasedRule047QuadraticPowerTimesPowerOfLinearInArcsinOverLinearSquaredByPartsWithoutSelectionConditions.result
        rubi05_01_05UnreleasedRule047QuadraticPowerTimesPowerOfLinearInArcsinOverLinearSquaredByPartsWithoutSelectionConditions.integrals := by
  refine L.shared_integral_reduction_holds (V := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1
      .arcsin (.app2 .mul (.var "c") (.var "x"))))) (.var "n")))
    (V' := derivative% {rubi05_01_05UnreleasedRule047QuadraticPowerTimesPowerOfLinearInArcsinOverLinearSquaredByParts with
      result := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul
          (.var "c") (.var "x"))))) (.var "n"))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c"))
        (.var "n")) (.var "I2")))
    (T' := derivative% {rubi05_01_05UnreleasedRule047QuadraticPowerTimesPowerOfLinearInArcsinOverLinearSquaredByParts with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var
          "c")) (.var "n")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi05_01_05UnreleasedRule047QuadraticPowerTimesPowerOfLinearInArcsinOverLinearSquaredByPartsWithoutSelectionConditions, rubi05_01_05UnreleasedRule047QuadraticPowerTimesPowerOfLinearInArcsinOverLinearSquaredByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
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

theorem rubi05_01_05UnreleasedRule047QuadraticPowerTimesPowerOfLinearInArcsinOverLinearSquaredByPartsWithoutSelectionConditions_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_05UnreleasedRule047QuadraticPowerTimesPowerOfLinearInArcsinOverLinearSquaredByPartsWithoutSelectionConditions.heads rubi05_01_05UnreleasedRule047QuadraticPowerTimesPowerOfLinearInArcsinOverLinearSquaredByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_05UnreleasedRule047QuadraticPowerTimesPowerOfLinearInArcsinOverLinearSquaredByPartsWithoutSelectionConditions.heads],
    fun E _ => rubi05_01_05UnreleasedRule047QuadraticPowerTimesPowerOfLinearInArcsinOverLinearSquaredByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E)
      (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi05_01_05UnreleasedRule047QuadraticPowerTimesPowerOfLinearInArcsinOverLinearSquaredByPartsWithoutSelectionConditions_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_05UnreleasedRule047QuadraticPowerTimesPowerOfLinearInArcsinOverLinearSquaredByPartsWithoutSelectionConditions.heads rubi05_01_05UnreleasedRule047QuadraticPowerTimesPowerOfLinearInArcsinOverLinearSquaredByPartsWithoutSelectionConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_05UnreleasedRule047QuadraticPowerTimesPowerOfLinearInArcsinOverLinearSquaredByPartsWithoutSelectionConditions.heads],
    fun E _ => rubi05_01_05UnreleasedRule047QuadraticPowerTimesPowerOfLinearInArcsinOverLinearSquaredByPartsWithoutSelectionConditions_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

def rubi05_01_05UnreleasedRule048QuadraticPowerTimesPowerOfLinearInArccosOverLinearSquaredByPartsWithoutSelectionConditions : CalculusRule := { rubi05_01_05UnreleasedRule048QuadraticPowerTimesPowerOfLinearInArccosOverLinearSquaredByParts with
  id := "integration.rubi05_01_05UnreleasedRule048QuadraticPowerTimesPowerOfLinearInArccosOverLinearSquaredByPartsWithoutSelectionConditions"
  legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n:48"
  conditions := [] }

def rubi05_01_05UnreleasedRule048QuadraticPowerTimesPowerOfLinearInArccosOverLinearSquaredByPartsWithoutSelectionConditions.heads : List HeadSemantics := []

theorem rubi05_01_05UnreleasedRule048QuadraticPowerTimesPowerOfLinearInArccosOverLinearSquaredByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi05_01_05UnreleasedRule048QuadraticPowerTimesPowerOfLinearInArccosOverLinearSquaredByPartsWithoutSelectionConditions.conditions rubi05_01_05UnreleasedRule048QuadraticPowerTimesPowerOfLinearInArccosOverLinearSquaredByPartsWithoutSelectionConditions.body rubi05_01_05UnreleasedRule048QuadraticPowerTimesPowerOfLinearInArccosOverLinearSquaredByPartsWithoutSelectionConditions.result
        rubi05_01_05UnreleasedRule048QuadraticPowerTimesPowerOfLinearInArccosOverLinearSquaredByPartsWithoutSelectionConditions.integrals := by
  refine L.shared_integral_reduction_holds (V := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1
      .arccos (.app2 .mul (.var "c") (.var "x"))))) (.var "n")))
    (V' := derivative% {rubi05_01_05UnreleasedRule048QuadraticPowerTimesPowerOfLinearInArccosOverLinearSquaredByParts with
      result := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul
          (.var "c") (.var "x"))))) (.var "n"))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "n")) (.var "I2")))
    (T' := derivative% {rubi05_01_05UnreleasedRule048QuadraticPowerTimesPowerOfLinearInArccosOverLinearSquaredByParts with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "n")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi05_01_05UnreleasedRule048QuadraticPowerTimesPowerOfLinearInArccosOverLinearSquaredByPartsWithoutSelectionConditions, rubi05_01_05UnreleasedRule048QuadraticPowerTimesPowerOfLinearInArccosOverLinearSquaredByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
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

theorem rubi05_01_05UnreleasedRule048QuadraticPowerTimesPowerOfLinearInArccosOverLinearSquaredByPartsWithoutSelectionConditions_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_05UnreleasedRule048QuadraticPowerTimesPowerOfLinearInArccosOverLinearSquaredByPartsWithoutSelectionConditions.heads rubi05_01_05UnreleasedRule048QuadraticPowerTimesPowerOfLinearInArccosOverLinearSquaredByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_05UnreleasedRule048QuadraticPowerTimesPowerOfLinearInArccosOverLinearSquaredByPartsWithoutSelectionConditions.heads],
    fun E _ => rubi05_01_05UnreleasedRule048QuadraticPowerTimesPowerOfLinearInArccosOverLinearSquaredByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E)
      (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi05_01_05UnreleasedRule048QuadraticPowerTimesPowerOfLinearInArccosOverLinearSquaredByPartsWithoutSelectionConditions_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_05UnreleasedRule048QuadraticPowerTimesPowerOfLinearInArccosOverLinearSquaredByPartsWithoutSelectionConditions.heads rubi05_01_05UnreleasedRule048QuadraticPowerTimesPowerOfLinearInArccosOverLinearSquaredByPartsWithoutSelectionConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_05UnreleasedRule048QuadraticPowerTimesPowerOfLinearInArccosOverLinearSquaredByPartsWithoutSelectionConditions.heads],
    fun E _ => rubi05_01_05UnreleasedRule048QuadraticPowerTimesPowerOfLinearInArccosOverLinearSquaredByPartsWithoutSelectionConditions_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

def rubi05_01_05UnreleasedRule049LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions : CalculusRule := { rubi05_01_05UnreleasedRule049LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByParts with
  id := "integration.rubi05_01_05UnreleasedRule049LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions"
  legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n:49"
  conditions := [] }

def rubi05_01_05UnreleasedRule049LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions.heads : List HeadSemantics := []

theorem rubi05_01_05UnreleasedRule049LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi05_01_05UnreleasedRule049LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions.conditions rubi05_01_05UnreleasedRule049LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions.body rubi05_01_05UnreleasedRule049LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions.result
        rubi05_01_05UnreleasedRule049LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin
      (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {rubi05_01_05UnreleasedRule049LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var
          "c") (.var "x")))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2")))
    (T' := derivative% {rubi05_01_05UnreleasedRule049LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByParts with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi05_01_05UnreleasedRule049LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions, rubi05_01_05UnreleasedRule049LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, one_mul, IsEmpty.forall_iff, IsDifferentiableTerm, Expr.varList,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.fnDefined .arcsin (env "c" * x) := by tauto
  obtain ⟨g1, g2⟩ := ic.eventually_root_defined_and_ne_zero_of_arcsin_mul (r := fun w => (1 + (((-1) * env "c" ^ 2) * w ^ 2))) (c :=
      env "c") (hN.mono fun v hv => by tauto)
    (fun w => by ring)
  replace g1 := g1.self_of_nhds
  replace g2 := g2.self_of_nhds
  have z0 : 1 - (env "c" * x) ^ 2 ≠ 0 := fun h => pow_ne_zero 2 g2
    ((ic.root_sq _ g1).trans ((by ring : (1 + (((-1) * env "c" ^ 2) * x ^ 2)) = 1 - (env "c" * x)
        ^ 2).trans h))
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.arcsin ic l0 z0 rfl
  have e0 : 1 + -(env "c" * x) ^ 2 = (1 + (((-1) * env "c" ^ 2) * x ^ 2)) := by ring
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [e0]; field_simp; ring1)

theorem rubi05_01_05UnreleasedRule049LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_05UnreleasedRule049LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions.heads rubi05_01_05UnreleasedRule049LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_05UnreleasedRule049LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions.heads],
    fun E _ => rubi05_01_05UnreleasedRule049LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E)
      (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi05_01_05UnreleasedRule049LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_05UnreleasedRule049LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions.heads rubi05_01_05UnreleasedRule049LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_05UnreleasedRule049LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions.heads],
    fun E _ => rubi05_01_05UnreleasedRule049LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsWithoutSelectionConditions_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

def rubi05_01_05UnreleasedRule050LinearPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions : CalculusRule := { rubi05_01_05UnreleasedRule050LinearPowerTimesQuadraticBinomialPowerTimesLinearInArccosByParts with
  id := "integration.rubi05_01_05UnreleasedRule050LinearPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions"
  legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.5 u (a+b arcsin(c x))^n:50"
  conditions := [] }

def rubi05_01_05UnreleasedRule050LinearPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions.heads : List HeadSemantics := []

theorem rubi05_01_05UnreleasedRule050LinearPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi05_01_05UnreleasedRule050LinearPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions.conditions rubi05_01_05UnreleasedRule050LinearPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions.body rubi05_01_05UnreleasedRule050LinearPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions.result
        rubi05_01_05UnreleasedRule050LinearPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos
      (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {rubi05_01_05UnreleasedRule050LinearPowerTimesQuadraticBinomialPowerTimesLinearInArccosByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var
          "c") (.var "x")))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2")))
    (T' := derivative% {rubi05_01_05UnreleasedRule050LinearPowerTimesQuadraticBinomialPowerTimesLinearInArccosByParts with
      result := (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi05_01_05UnreleasedRule050LinearPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions, rubi05_01_05UnreleasedRule050LinearPowerTimesQuadraticBinomialPowerTimesLinearInArccosByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, one_mul, IsEmpty.forall_iff, IsDifferentiableTerm, Expr.varList,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.fnDefined .arccos (env "c" * x) := by tauto
  obtain ⟨g1, g2⟩ := ic.eventually_root_defined_and_ne_zero_of_arcsin_mul (r := fun w => (1 + (((-1) * env "c" ^ 2) * w ^ 2))) (c :=
      env "c") (hN.mono fun v hv => (ic.arccos_iff _).1 (by tauto))
    (fun w => by ring)
  replace g1 := g1.self_of_nhds
  replace g2 := g2.self_of_nhds
  have z0 : 1 - (env "c" * x) ^ 2 ≠ 0 := fun h => pow_ne_zero 2 g2
    ((ic.root_sq _ g1).trans ((by ring : (1 + (((-1) * env "c" ^ 2) * x ^ 2)) = 1 - (env "c" * x)
        ^ 2).trans h))
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.arccos ic l0 z0 rfl
  have e0 : 1 + -(env "c" * x) ^ 2 = (1 + (((-1) * env "c" ^ 2) * x ^ 2)) := by ring
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [e0]; field_simp; ring1)

theorem rubi05_01_05UnreleasedRule050LinearPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_05UnreleasedRule050LinearPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions.heads rubi05_01_05UnreleasedRule050LinearPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_05UnreleasedRule050LinearPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions.heads],
    fun E _ => rubi05_01_05UnreleasedRule050LinearPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions_holds_of_laws (.realWithHeads E)
      (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi05_01_05UnreleasedRule050LinearPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_05UnreleasedRule050LinearPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions.heads rubi05_01_05UnreleasedRule050LinearPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_05UnreleasedRule050LinearPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions.heads],
    fun E _ => rubi05_01_05UnreleasedRule050LinearPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsWithoutSelectionConditions_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

end
