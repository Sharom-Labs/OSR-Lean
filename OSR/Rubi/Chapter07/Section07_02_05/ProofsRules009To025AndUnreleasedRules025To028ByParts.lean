module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_02_05.StatedRules005To029AndUnreleasedRules023To029
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionScale
import OSR.Toolkit.SharedIntegrals

@[expose] public section
noncomputable section

/-! # Rubi section 7.2.5: proofs by parts (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi07_02_05Rule009TwoLinearPowersTimesPowerOfLinearInArccoshByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (hc : ArccoshDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_02_05Rule009TwoLinearPowersTimesPowerOfLinearInArccoshByParts.conditions rubi07_02_05Rule009TwoLinearPowersTimesPowerOfLinearInArccoshByParts.body rubi07_02_05Rule009TwoLinearPowersTimesPowerOfLinearInArccoshByParts.result rubi07_02_05Rule009TwoLinearPowersTimesPowerOfLinearInArccoshByParts.integrals := by
  refine L.shared_integral_reduction_holds (V := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1
      .arccosh (.app2 .mul (.var "c") (.var "x"))))) (.var "n")))
    (V' := derivative% {rubi07_02_05Rule009TwoLinearPowersTimesPowerOfLinearInArccoshByParts with
      result := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul
          (.var "c") (.var "x"))))) (.var "n"))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var
        "n")) (.var "I2"))))
    (T' := derivative% {rubi07_02_05Rule009TwoLinearPowersTimesPowerOfLinearInArccoshByParts with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c"))
          (.var "n")) (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi07_02_05Rule009TwoLinearPowersTimesPowerOfLinearInArccoshByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, mul_one, IsDifferentiableTerm, Expr.varList,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have d0 : P.powDefined (env "a" + (env "b" * I.fn .arccosh (env "c" * x))) (env "n") := by tauto
  have n0 := L.pow.ne_zero _ _ d0
  have m0 := L.alg.ne_zero _ _ d0
  have t0 := L.pow.shift_defined _ _ (-1) d0
  have r0 : P.pow (env "a" + (env "b" * I.fn .arccosh (env "c" * x))) (env "n" + -1) = P.pow (env
      "a" + (env "b" * I.fn .arccosh (env "c" * x))) (env "n") * (env "a" + (env "b" * I.fn
      .arccosh (env "c" * x)))⁻¹ := by
    have := L.pow.pow_eq_pow_mul_zpow (-1) n0 (rfl : (env "n" + ((-1 : ℤ) : 𝕜)) = env "n" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t0
  have l6 : I.fnDefined .arccosh (env "c" * x) := by tauto
  obtain ⟨g1, g2⟩ := hc.eventually_sqrt_factors_defined_ne_zero ic (c := env "c") (hN.mono fun v hv => by tauto)
  replace g1 := g1.self_of_nhds
  replace g2 := g2.self_of_nhds
  obtain ⟨g3, g4⟩ := g2
  have g7 := mul_ne_zero g3 g4
  have g8 := mul_ne_zero g4 g3
  obtain ⟨g5, g6⟩ := g1
  have z6 : -1 + (env "c" * x) ≠ 0 := fun h => pow_ne_zero 2 g3 ((ic.root_sq _ g5).trans h)
  obtain ⟨s6, o6⟩ := FunctionHasDerivativeAt.arccosh hc l6 z6 rfl
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [r0]; field_simp <;> ring1)

theorem rubi07_02_05Rule009TwoLinearPowersTimesPowerOfLinearInArccoshByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_05Rule009TwoLinearPowersTimesPowerOfLinearInArccoshByParts.heads rubi07_02_05Rule009TwoLinearPowersTimesPowerOfLinearInArccoshByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_05Rule009TwoLinearPowersTimesPowerOfLinearInArccoshByParts.heads], fun E _ => rubi07_02_05Rule009TwoLinearPowersTimesPowerOfLinearInArccoshByParts_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)
      (ArccoshDerivativeLaws.real_with_heads E)⟩

theorem rubi07_02_05Rule009TwoLinearPowersTimesPowerOfLinearInArccoshByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_05Rule009TwoLinearPowersTimesPowerOfLinearInArccoshByParts.heads rubi07_02_05Rule009TwoLinearPowersTimesPowerOfLinearInArccoshByParts .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_05Rule009TwoLinearPowersTimesPowerOfLinearInArccoshByParts.heads], fun E _ => rubi07_02_05Rule009TwoLinearPowersTimesPowerOfLinearInArccoshByParts_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E) (ArccoshDerivativeLaws.complex_with_heads E)⟩

theorem rubi07_02_05Rule010QuadraticPowerTimesPowerOfLinearInArccoshOverLinearSquaredByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (hc : ArccoshDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_02_05Rule010QuadraticPowerTimesPowerOfLinearInArccoshOverLinearSquaredByParts.conditions rubi07_02_05Rule010QuadraticPowerTimesPowerOfLinearInArccoshOverLinearSquaredByParts.body rubi07_02_05Rule010QuadraticPowerTimesPowerOfLinearInArccoshOverLinearSquaredByParts.result rubi07_02_05Rule010QuadraticPowerTimesPowerOfLinearInArccoshOverLinearSquaredByParts.integrals := by
  refine L.shared_integral_reduction_holds (V := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1
      .arccosh (.app2 .mul (.var "c") (.var "x"))))) (.var "n")))
    (V' := derivative% {rubi07_02_05Rule010QuadraticPowerTimesPowerOfLinearInArccoshOverLinearSquaredByParts with
      result := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul
          (.var "c") (.var "x"))))) (.var "n"))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var
        "n")) (.var "I2"))))
    (T' := derivative% {rubi07_02_05Rule010QuadraticPowerTimesPowerOfLinearInArccoshOverLinearSquaredByParts with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c"))
          (.var "n")) (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi07_02_05Rule010QuadraticPowerTimesPowerOfLinearInArccoshOverLinearSquaredByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, mul_one, IsEmpty.forall_iff,
    IsDifferentiableTerm, Expr.varList, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    or_true] at hF hN hz ⊢
  have d0 : P.powDefined (env "a" + (env "b" * I.fn .arccosh (env "c" * x))) (env "n") := by tauto
  have n0 := L.pow.ne_zero _ _ d0
  have m0 := L.alg.ne_zero _ _ d0
  have t0 := L.pow.shift_defined _ _ (-1) d0
  have r0 : P.pow (env "a" + (env "b" * I.fn .arccosh (env "c" * x))) (env "n" + -1) = P.pow (env
      "a" + (env "b" * I.fn .arccosh (env "c" * x))) (env "n") * (env "a" + (env "b" * I.fn
      .arccosh (env "c" * x)))⁻¹ := by
    have := L.pow.pow_eq_pow_mul_zpow (-1) n0 (rfl : (env "n" + ((-1 : ℤ) : 𝕜)) = env "n" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t0
  have l6 : I.fnDefined .arccosh (env "c" * x) := by tauto
  obtain ⟨g1, g2⟩ := hc.eventually_sqrt_factors_defined_ne_zero ic (c := env "c") (hN.mono fun v hv => by tauto)
  replace g1 := g1.self_of_nhds
  replace g2 := g2.self_of_nhds
  obtain ⟨g3, g4⟩ := g2
  have g7 := mul_ne_zero g3 g4
  have g8 := mul_ne_zero g4 g3
  obtain ⟨g5, g6⟩ := g1
  have z6 : -1 + (env "c" * x) ≠ 0 := fun h => pow_ne_zero 2 g3 ((ic.root_sq _ g5).trans h)
  obtain ⟨s6, o6⟩ := FunctionHasDerivativeAt.arccosh hc l6 z6 rfl
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [r0]; field_simp <;> ring1)

theorem rubi07_02_05Rule010QuadraticPowerTimesPowerOfLinearInArccoshOverLinearSquaredByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_05Rule010QuadraticPowerTimesPowerOfLinearInArccoshOverLinearSquaredByParts.heads rubi07_02_05Rule010QuadraticPowerTimesPowerOfLinearInArccoshOverLinearSquaredByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_05Rule010QuadraticPowerTimesPowerOfLinearInArccoshOverLinearSquaredByParts.heads], fun E _ => rubi07_02_05Rule010QuadraticPowerTimesPowerOfLinearInArccoshOverLinearSquaredByParts_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads
      E) (ArccoshDerivativeLaws.real_with_heads E)⟩

theorem rubi07_02_05Rule010QuadraticPowerTimesPowerOfLinearInArccoshOverLinearSquaredByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_05Rule010QuadraticPowerTimesPowerOfLinearInArccoshOverLinearSquaredByParts.heads rubi07_02_05Rule010QuadraticPowerTimesPowerOfLinearInArccoshOverLinearSquaredByParts .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_05Rule010QuadraticPowerTimesPowerOfLinearInArccoshOverLinearSquaredByParts.heads], fun E _ => rubi07_02_05Rule010QuadraticPowerTimesPowerOfLinearInArccoshOverLinearSquaredByParts_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E) (ArccoshDerivativeLaws.complex_with_heads E)⟩

theorem rubi07_02_05Rule014ThreeLinearPowersTimesLinearInArccoshByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (hc : ArccoshDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_02_05Rule014ThreeLinearPowersTimesLinearInArccoshByParts.conditions rubi07_02_05Rule014ThreeLinearPowersTimesLinearInArccoshByParts.body rubi07_02_05Rule014ThreeLinearPowersTimesLinearInArccoshByParts.result rubi07_02_05Rule014ThreeLinearPowersTimesLinearInArccoshByParts.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh
      (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {rubi07_02_05Rule014ThreeLinearPowersTimesLinearInArccoshByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var
          "c") (.var "x")))))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2"))))
    (T' := derivative% {rubi07_02_05Rule014ThreeLinearPowersTimesLinearInArccoshByParts with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi07_02_05Rule014ThreeLinearPowersTimesLinearInArccoshByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, one_mul, IsDifferentiableTerm, Expr.varList, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.fnDefined .arccosh (env "c" * x) := by tauto
  obtain ⟨g1, g2⟩ := hc.eventually_sqrt_factors_defined_ne_zero ic (c := env "c") (hN.mono fun v hv => by tauto)
  replace g1 := g1.self_of_nhds
  replace g2 := g2.self_of_nhds
  obtain ⟨g3, g4⟩ := g2
  have g7 := mul_ne_zero g3 g4
  have g8 := mul_ne_zero g4 g3
  obtain ⟨g5, g6⟩ := g1
  have z0 : -1 + (env "c" * x) ≠ 0 := fun h => pow_ne_zero 2 g3 ((ic.root_sq _ g5).trans h)
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.arccosh hc l0 z0 rfl
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (field_simp <;> ring1)

theorem rubi07_02_05Rule014ThreeLinearPowersTimesLinearInArccoshByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_05Rule014ThreeLinearPowersTimesLinearInArccoshByParts.heads rubi07_02_05Rule014ThreeLinearPowersTimesLinearInArccoshByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_05Rule014ThreeLinearPowersTimesLinearInArccoshByParts.heads], fun E _ => rubi07_02_05Rule014ThreeLinearPowersTimesLinearInArccoshByParts_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads
      E) (ArccoshDerivativeLaws.real_with_heads E)⟩

theorem rubi07_02_05Rule014ThreeLinearPowersTimesLinearInArccoshByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_05Rule014ThreeLinearPowersTimesLinearInArccoshByParts.heads rubi07_02_05Rule014ThreeLinearPowersTimesLinearInArccoshByParts .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_05Rule014ThreeLinearPowersTimesLinearInArccoshByParts.heads], fun E _ => rubi07_02_05Rule014ThreeLinearPowersTimesLinearInArccoshByParts_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E) (ArccoshDerivativeLaws.complex_with_heads E)⟩

theorem rubi07_02_05Rule025TwoLinearPowersTimesLinearInArccoshByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (hc : ArccoshDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_02_05Rule025TwoLinearPowersTimesLinearInArccoshByParts.conditions rubi07_02_05Rule025TwoLinearPowersTimesLinearInArccoshByParts.body rubi07_02_05Rule025TwoLinearPowersTimesLinearInArccoshByParts.result rubi07_02_05Rule025TwoLinearPowersTimesLinearInArccoshByParts.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh
      (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {rubi07_02_05Rule025TwoLinearPowersTimesLinearInArccoshByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var
          "c") (.var "x")))))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2"))))
    (T' := derivative% {rubi07_02_05Rule025TwoLinearPowersTimesLinearInArccoshByParts with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi07_02_05Rule025TwoLinearPowersTimesLinearInArccoshByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, one_mul, IsDifferentiableTerm, Expr.varList, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.fnDefined .arccosh (env "c" * x) := by tauto
  obtain ⟨g1, g2⟩ := hc.eventually_sqrt_factors_defined_ne_zero ic (c := env "c") (hN.mono fun v hv => by tauto)
  replace g1 := g1.self_of_nhds
  replace g2 := g2.self_of_nhds
  obtain ⟨g3, g4⟩ := g2
  have g7 := mul_ne_zero g3 g4
  have g8 := mul_ne_zero g4 g3
  obtain ⟨g5, g6⟩ := g1
  have z0 : -1 + (env "c" * x) ≠ 0 := fun h => pow_ne_zero 2 g3 ((ic.root_sq _ g5).trans h)
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.arccosh hc l0 z0 rfl
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (field_simp <;> ring1)

theorem rubi07_02_05Rule025TwoLinearPowersTimesLinearInArccoshByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_05Rule025TwoLinearPowersTimesLinearInArccoshByParts.heads rubi07_02_05Rule025TwoLinearPowersTimesLinearInArccoshByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_05Rule025TwoLinearPowersTimesLinearInArccoshByParts.heads], fun E _ => rubi07_02_05Rule025TwoLinearPowersTimesLinearInArccoshByParts_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads
      E) (ArccoshDerivativeLaws.real_with_heads E)⟩

theorem rubi07_02_05Rule025TwoLinearPowersTimesLinearInArccoshByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_05Rule025TwoLinearPowersTimesLinearInArccoshByParts.heads rubi07_02_05Rule025TwoLinearPowersTimesLinearInArccoshByParts .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_05Rule025TwoLinearPowersTimesLinearInArccoshByParts.heads], fun E _ => rubi07_02_05Rule025TwoLinearPowersTimesLinearInArccoshByParts_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E) (ArccoshDerivativeLaws.complex_with_heads E)⟩

theorem rubi07_02_05UnreleasedRule025TwoLinearPowersTimesPowerOfLinearInArccoshByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (hc : ArccoshDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_02_05UnreleasedRule025TwoLinearPowersTimesPowerOfLinearInArccoshByParts.conditions rubi07_02_05UnreleasedRule025TwoLinearPowersTimesPowerOfLinearInArccoshByParts.body rubi07_02_05UnreleasedRule025TwoLinearPowersTimesPowerOfLinearInArccoshByParts.result
        rubi07_02_05UnreleasedRule025TwoLinearPowersTimesPowerOfLinearInArccoshByParts.integrals := by
  refine L.shared_integral_reduction_holds (V := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1
      .arccosh (.app2 .mul (.var "c") (.var "x"))))) (.var "n")))
    (V' := derivative% {rubi07_02_05UnreleasedRule025TwoLinearPowersTimesPowerOfLinearInArccoshByParts with
      result := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul
          (.var "c") (.var "x"))))) (.var "n"))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c"))
        (.var "n")) (.var "I2")))
    (T' := derivative% {rubi07_02_05UnreleasedRule025TwoLinearPowersTimesPowerOfLinearInArccoshByParts with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var
          "c")) (.var "n")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi07_02_05UnreleasedRule025TwoLinearPowersTimesPowerOfLinearInArccoshByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, mul_one, IsDifferentiableTerm, Expr.varList,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have d0 : P.powDefined (env "a" + (env "b" * I.fn .arccosh (env "c" * x))) (env "n") := by tauto
  have n0 := L.pow.ne_zero _ _ d0
  have m0 := L.alg.ne_zero _ _ d0
  have t0 := L.pow.shift_defined _ _ (-1) d0
  have r0 : P.pow (env "a" + (env "b" * I.fn .arccosh (env "c" * x))) (env "n" + -1) = P.pow (env
      "a" + (env "b" * I.fn .arccosh (env "c" * x))) (env "n") * (env "a" + (env "b" * I.fn
      .arccosh (env "c" * x)))⁻¹ := by
    have := L.pow.pow_eq_pow_mul_zpow (-1) n0 (rfl : (env "n" + ((-1 : ℤ) : 𝕜)) = env "n" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t0
  have l6 : I.fnDefined .arccosh (env "c" * x) := by tauto
  obtain ⟨g1, g2⟩ := hc.eventually_sqrt_factors_defined_ne_zero ic (c := env "c") (hN.mono fun v hv => by tauto)
  replace g1 := g1.self_of_nhds
  replace g2 := g2.self_of_nhds
  obtain ⟨g3, g4⟩ := g2
  have g7 := mul_ne_zero g3 g4
  have g8 := mul_ne_zero g4 g3
  obtain ⟨g5, g6⟩ := g1
  have z6 : -1 + (env "c" * x) ≠ 0 := fun h => pow_ne_zero 2 g3 ((ic.root_sq _ g5).trans h)
  obtain ⟨s6, o6⟩ := FunctionHasDerivativeAt.arccosh hc l6 z6 rfl
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [r0]; field_simp <;> ring1)

theorem rubi07_02_05UnreleasedRule025TwoLinearPowersTimesPowerOfLinearInArccoshByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_05UnreleasedRule025TwoLinearPowersTimesPowerOfLinearInArccoshByParts.heads rubi07_02_05UnreleasedRule025TwoLinearPowersTimesPowerOfLinearInArccoshByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_05UnreleasedRule025TwoLinearPowersTimesPowerOfLinearInArccoshByParts.heads], fun E _ => rubi07_02_05UnreleasedRule025TwoLinearPowersTimesPowerOfLinearInArccoshByParts_holds_of_laws (.realWithHeads E)
      (InverseFunctionDerivativeLaws.real_with_heads E) (ArccoshDerivativeLaws.real_with_heads E)⟩

theorem rubi07_02_05UnreleasedRule025TwoLinearPowersTimesPowerOfLinearInArccoshByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_05UnreleasedRule025TwoLinearPowersTimesPowerOfLinearInArccoshByParts.heads rubi07_02_05UnreleasedRule025TwoLinearPowersTimesPowerOfLinearInArccoshByParts .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_05UnreleasedRule025TwoLinearPowersTimesPowerOfLinearInArccoshByParts.heads], fun E _ => rubi07_02_05UnreleasedRule025TwoLinearPowersTimesPowerOfLinearInArccoshByParts_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E) (ArccoshDerivativeLaws.complex_with_heads E)⟩

theorem rubi07_02_05UnreleasedRule026QuadraticPowerTimesPowerOfLinearInArccoshOverLinearSquaredByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (hc : ArccoshDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_02_05UnreleasedRule026QuadraticPowerTimesPowerOfLinearInArccoshOverLinearSquaredByParts.conditions rubi07_02_05UnreleasedRule026QuadraticPowerTimesPowerOfLinearInArccoshOverLinearSquaredByParts.body rubi07_02_05UnreleasedRule026QuadraticPowerTimesPowerOfLinearInArccoshOverLinearSquaredByParts.result
        rubi07_02_05UnreleasedRule026QuadraticPowerTimesPowerOfLinearInArccoshOverLinearSquaredByParts.integrals := by
  refine L.shared_integral_reduction_holds (V := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1
      .arccosh (.app2 .mul (.var "c") (.var "x"))))) (.var "n")))
    (V' := derivative% {rubi07_02_05UnreleasedRule026QuadraticPowerTimesPowerOfLinearInArccoshOverLinearSquaredByParts with
      result := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul
          (.var "c") (.var "x"))))) (.var "n"))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c"))
        (.var "n")) (.var "I2")))
    (T' := derivative% {rubi07_02_05UnreleasedRule026QuadraticPowerTimesPowerOfLinearInArccoshOverLinearSquaredByParts with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var
          "c")) (.var "n")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi07_02_05UnreleasedRule026QuadraticPowerTimesPowerOfLinearInArccoshOverLinearSquaredByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, mul_one, IsEmpty.forall_iff,
    IsDifferentiableTerm, Expr.varList, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    or_true] at hF hN hz ⊢
  have d0 : P.powDefined (env "a" + (env "b" * I.fn .arccosh (env "c" * x))) (env "n") := by tauto
  have n0 := L.pow.ne_zero _ _ d0
  have m0 := L.alg.ne_zero _ _ d0
  have t0 := L.pow.shift_defined _ _ (-1) d0
  have r0 : P.pow (env "a" + (env "b" * I.fn .arccosh (env "c" * x))) (env "n" + -1) = P.pow (env
      "a" + (env "b" * I.fn .arccosh (env "c" * x))) (env "n") * (env "a" + (env "b" * I.fn
      .arccosh (env "c" * x)))⁻¹ := by
    have := L.pow.pow_eq_pow_mul_zpow (-1) n0 (rfl : (env "n" + ((-1 : ℤ) : 𝕜)) = env "n" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t0
  have l6 : I.fnDefined .arccosh (env "c" * x) := by tauto
  obtain ⟨g1, g2⟩ := hc.eventually_sqrt_factors_defined_ne_zero ic (c := env "c") (hN.mono fun v hv => by tauto)
  replace g1 := g1.self_of_nhds
  replace g2 := g2.self_of_nhds
  obtain ⟨g3, g4⟩ := g2
  have g7 := mul_ne_zero g3 g4
  have g8 := mul_ne_zero g4 g3
  obtain ⟨g5, g6⟩ := g1
  have z6 : -1 + (env "c" * x) ≠ 0 := fun h => pow_ne_zero 2 g3 ((ic.root_sq _ g5).trans h)
  obtain ⟨s6, o6⟩ := FunctionHasDerivativeAt.arccosh hc l6 z6 rfl
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [r0]; field_simp <;> ring1)

theorem rubi07_02_05UnreleasedRule026QuadraticPowerTimesPowerOfLinearInArccoshOverLinearSquaredByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_05UnreleasedRule026QuadraticPowerTimesPowerOfLinearInArccoshOverLinearSquaredByParts.heads rubi07_02_05UnreleasedRule026QuadraticPowerTimesPowerOfLinearInArccoshOverLinearSquaredByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_05UnreleasedRule026QuadraticPowerTimesPowerOfLinearInArccoshOverLinearSquaredByParts.heads], fun E _ => rubi07_02_05UnreleasedRule026QuadraticPowerTimesPowerOfLinearInArccoshOverLinearSquaredByParts_holds_of_laws (.realWithHeads E)
      (InverseFunctionDerivativeLaws.real_with_heads E) (ArccoshDerivativeLaws.real_with_heads E)⟩

theorem rubi07_02_05UnreleasedRule026QuadraticPowerTimesPowerOfLinearInArccoshOverLinearSquaredByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_05UnreleasedRule026QuadraticPowerTimesPowerOfLinearInArccoshOverLinearSquaredByParts.heads rubi07_02_05UnreleasedRule026QuadraticPowerTimesPowerOfLinearInArccoshOverLinearSquaredByParts .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_05UnreleasedRule026QuadraticPowerTimesPowerOfLinearInArccoshOverLinearSquaredByParts.heads], fun E _ => rubi07_02_05UnreleasedRule026QuadraticPowerTimesPowerOfLinearInArccoshOverLinearSquaredByParts_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E) (ArccoshDerivativeLaws.complex_with_heads E)⟩

theorem rubi07_02_05UnreleasedRule027ThreeLinearPowersTimesLinearInArccoshByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (hc : ArccoshDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_02_05UnreleasedRule027ThreeLinearPowersTimesLinearInArccoshByParts.conditions rubi07_02_05UnreleasedRule027ThreeLinearPowersTimesLinearInArccoshByParts.body rubi07_02_05UnreleasedRule027ThreeLinearPowersTimesLinearInArccoshByParts.result
        rubi07_02_05UnreleasedRule027ThreeLinearPowersTimesLinearInArccoshByParts.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh
      (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {rubi07_02_05UnreleasedRule027ThreeLinearPowersTimesLinearInArccoshByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var
          "c") (.var "x")))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2")))
    (T' := derivative% {rubi07_02_05UnreleasedRule027ThreeLinearPowersTimesLinearInArccoshByParts with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi07_02_05UnreleasedRule027ThreeLinearPowersTimesLinearInArccoshByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, one_mul, IsDifferentiableTerm, Expr.varList, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.fnDefined .arccosh (env "c" * x) := by tauto
  obtain ⟨g1, g2⟩ := hc.eventually_sqrt_factors_defined_ne_zero ic (c := env "c") (hN.mono fun v hv => by tauto)
  replace g1 := g1.self_of_nhds
  replace g2 := g2.self_of_nhds
  obtain ⟨g3, g4⟩ := g2
  have g7 := mul_ne_zero g3 g4
  have g8 := mul_ne_zero g4 g3
  obtain ⟨g5, g6⟩ := g1
  have z0 : -1 + (env "c" * x) ≠ 0 := fun h => pow_ne_zero 2 g3 ((ic.root_sq _ g5).trans h)
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.arccosh hc l0 z0 rfl
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (field_simp <;> ring1)

theorem rubi07_02_05UnreleasedRule027ThreeLinearPowersTimesLinearInArccoshByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_05UnreleasedRule027ThreeLinearPowersTimesLinearInArccoshByParts.heads rubi07_02_05UnreleasedRule027ThreeLinearPowersTimesLinearInArccoshByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_05UnreleasedRule027ThreeLinearPowersTimesLinearInArccoshByParts.heads], fun E _ => rubi07_02_05UnreleasedRule027ThreeLinearPowersTimesLinearInArccoshByParts_holds_of_laws (.realWithHeads E)
      (InverseFunctionDerivativeLaws.real_with_heads E) (ArccoshDerivativeLaws.real_with_heads E)⟩

theorem rubi07_02_05UnreleasedRule027ThreeLinearPowersTimesLinearInArccoshByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_05UnreleasedRule027ThreeLinearPowersTimesLinearInArccoshByParts.heads rubi07_02_05UnreleasedRule027ThreeLinearPowersTimesLinearInArccoshByParts .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_05UnreleasedRule027ThreeLinearPowersTimesLinearInArccoshByParts.heads], fun E _ => rubi07_02_05UnreleasedRule027ThreeLinearPowersTimesLinearInArccoshByParts_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E) (ArccoshDerivativeLaws.complex_with_heads E)⟩

theorem rubi07_02_05UnreleasedRule028TwoLinearPowersTimesLinearInArccoshByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (hc : ArccoshDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_02_05UnreleasedRule028TwoLinearPowersTimesLinearInArccoshByParts.conditions rubi07_02_05UnreleasedRule028TwoLinearPowersTimesLinearInArccoshByParts.body rubi07_02_05UnreleasedRule028TwoLinearPowersTimesLinearInArccoshByParts.result
        rubi07_02_05UnreleasedRule028TwoLinearPowersTimesLinearInArccoshByParts.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh
      (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {rubi07_02_05UnreleasedRule028TwoLinearPowersTimesLinearInArccoshByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var
          "c") (.var "x")))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2")))
    (T' := derivative% {rubi07_02_05UnreleasedRule028TwoLinearPowersTimesLinearInArccoshByParts with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi07_02_05UnreleasedRule028TwoLinearPowersTimesLinearInArccoshByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, one_mul, IsDifferentiableTerm, Expr.varList, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.fnDefined .arccosh (env "c" * x) := by tauto
  obtain ⟨g1, g2⟩ := hc.eventually_sqrt_factors_defined_ne_zero ic (c := env "c") (hN.mono fun v hv => by tauto)
  replace g1 := g1.self_of_nhds
  replace g2 := g2.self_of_nhds
  obtain ⟨g3, g4⟩ := g2
  have g7 := mul_ne_zero g3 g4
  have g8 := mul_ne_zero g4 g3
  obtain ⟨g5, g6⟩ := g1
  have z0 : -1 + (env "c" * x) ≠ 0 := fun h => pow_ne_zero 2 g3 ((ic.root_sq _ g5).trans h)
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.arccosh hc l0 z0 rfl
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (field_simp <;> ring1)

theorem rubi07_02_05UnreleasedRule028TwoLinearPowersTimesLinearInArccoshByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_05UnreleasedRule028TwoLinearPowersTimesLinearInArccoshByParts.heads rubi07_02_05UnreleasedRule028TwoLinearPowersTimesLinearInArccoshByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_05UnreleasedRule028TwoLinearPowersTimesLinearInArccoshByParts.heads], fun E _ => rubi07_02_05UnreleasedRule028TwoLinearPowersTimesLinearInArccoshByParts_holds_of_laws (.realWithHeads E)
      (InverseFunctionDerivativeLaws.real_with_heads E) (ArccoshDerivativeLaws.real_with_heads E)⟩

theorem rubi07_02_05UnreleasedRule028TwoLinearPowersTimesLinearInArccoshByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_05UnreleasedRule028TwoLinearPowersTimesLinearInArccoshByParts.heads rubi07_02_05UnreleasedRule028TwoLinearPowersTimesLinearInArccoshByParts .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_05UnreleasedRule028TwoLinearPowersTimesLinearInArccoshByParts.heads], fun E _ => rubi07_02_05UnreleasedRule028TwoLinearPowersTimesLinearInArccoshByParts_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E) (ArccoshDerivativeLaws.complex_with_heads E)⟩

end

end OSR.Rubi
