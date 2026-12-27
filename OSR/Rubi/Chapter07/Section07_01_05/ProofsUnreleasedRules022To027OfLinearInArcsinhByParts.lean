module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_01_05.StatedRules005To027AndUnreleasedRules021To027
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.SharedIntegrals

@[expose] public section
noncomputable section

/-! # Rubi section 7.1.5: proofs by parts (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi07_01_05UnreleasedRule022PolynomialTimesLinearPowerTimesLinearInArcsinhByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_01_05UnreleasedRule022PolynomialTimesLinearPowerTimesLinearInArcsinhByParts.conditions rubi07_01_05UnreleasedRule022PolynomialTimesLinearPowerTimesLinearInArcsinhByParts.body rubi07_01_05UnreleasedRule022PolynomialTimesLinearPowerTimesLinearInArcsinhByParts.result
        rubi07_01_05UnreleasedRule022PolynomialTimesLinearPowerTimesLinearInArcsinhByParts.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh
      (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {rubi07_01_05UnreleasedRule022PolynomialTimesLinearPowerTimesLinearInArcsinhByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var
          "c") (.var "x")))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2")))
    (T' := derivative% {rubi07_01_05UnreleasedRule022PolynomialTimesLinearPowerTimesLinearInArcsinhByParts with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi07_01_05UnreleasedRule022PolynomialTimesLinearPowerTimesLinearInArcsinhByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, IsEmpty.forall_iff, IsDifferentiableTerm, evalWithPowers, evalArgumentsWithPowers,
    DefinedWithPowers, DefinedArgumentsWithPowers, Expr.varList, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false, or_true] at hF hN hz ⊢
  have l0 : I.fnDefined .arcsinh (env "c" * x) := by tauto
  obtain ⟨g1, g2⟩ := ic.eventually_sqrt_radicand_defined_ne_zero (u := fun w => env "c" * w) (r := fun w => (1 + (env "c" ^ 2
      * w ^ 2)))
    (hN.mono fun v hv => by tauto) (fun w => by ring)
  replace g1 := g1.self_of_nhds
  replace g2 := g2.self_of_nhds
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.arcsinh ic l0 rfl
  have e0 : 1 + (env "c" * x) ^ 2 = (1 + (env "c" ^ 2 * x ^ 2)) := by ring
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [e0]; field_simp <;> ring1)

theorem rubi07_01_05UnreleasedRule022PolynomialTimesLinearPowerTimesLinearInArcsinhByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_05UnreleasedRule022PolynomialTimesLinearPowerTimesLinearInArcsinhByParts.heads rubi07_01_05UnreleasedRule022PolynomialTimesLinearPowerTimesLinearInArcsinhByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_05UnreleasedRule022PolynomialTimesLinearPowerTimesLinearInArcsinhByParts.heads, Heads.isPolynomial], fun E _ => rubi07_01_05UnreleasedRule022PolynomialTimesLinearPowerTimesLinearInArcsinhByParts_holds_of_laws (.realWithHeads
      E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi07_01_05UnreleasedRule022PolynomialTimesLinearPowerTimesLinearInArcsinhByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_05UnreleasedRule022PolynomialTimesLinearPowerTimesLinearInArcsinhByParts.heads rubi07_01_05UnreleasedRule022PolynomialTimesLinearPowerTimesLinearInArcsinhByParts .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_05UnreleasedRule022PolynomialTimesLinearPowerTimesLinearInArcsinhByParts.heads, Heads.isPolynomial], fun E _ => rubi07_01_05UnreleasedRule022PolynomialTimesLinearPowerTimesLinearInArcsinhByParts_holds_of_laws
      (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

theorem rubi07_01_05UnreleasedRule023TwoLinearPowersTimesPowerOfLinearInArcsinhByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_01_05UnreleasedRule023TwoLinearPowersTimesPowerOfLinearInArcsinhByParts.conditions rubi07_01_05UnreleasedRule023TwoLinearPowersTimesPowerOfLinearInArcsinhByParts.body rubi07_01_05UnreleasedRule023TwoLinearPowersTimesPowerOfLinearInArcsinhByParts.result
        rubi07_01_05UnreleasedRule023TwoLinearPowersTimesPowerOfLinearInArcsinhByParts.integrals := by
  refine L.shared_integral_reduction_holds (V := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1
      .arcsinh (.app2 .mul (.var "c") (.var "x"))))) (.var "n")))
    (V' := derivative% {rubi07_01_05UnreleasedRule023TwoLinearPowersTimesPowerOfLinearInArcsinhByParts with
      result := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul
          (.var "c") (.var "x"))))) (.var "n"))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c"))
        (.var "n")) (.var "I2")))
    (T' := derivative% {rubi07_01_05UnreleasedRule023TwoLinearPowersTimesPowerOfLinearInArcsinhByParts with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var
          "c")) (.var "n")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi07_01_05UnreleasedRule023TwoLinearPowersTimesPowerOfLinearInArcsinhByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, mul_one, IsEmpty.forall_iff,
    IsDifferentiableTerm, Expr.varList, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    or_true] at hF hN hz ⊢
  have d0 : P.powDefined (env "a" + (env "b" * I.fn .arcsinh (env "c" * x))) (env "n") := by tauto
  have n0 := L.pow.ne_zero _ _ d0
  have m0 := L.alg.ne_zero _ _ d0
  have t0 := L.pow.shift_defined _ _ (-1) d0
  have r0 : P.pow (env "a" + (env "b" * I.fn .arcsinh (env "c" * x))) (env "n" + -1) = P.pow (env
      "a" + (env "b" * I.fn .arcsinh (env "c" * x))) (env "n") * (env "a" + (env "b" * I.fn
      .arcsinh (env "c" * x)))⁻¹ := by
    have := L.pow.pow_eq_pow_mul_zpow (-1) n0 (rfl : (env "n" + ((-1 : ℤ) : 𝕜)) = env "n" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t0
  have l6 : I.fnDefined .arcsinh (env "c" * x) := by tauto
  obtain ⟨g1, g2⟩ := ic.eventually_sqrt_radicand_defined_ne_zero (u := fun w => env "c" * w) (r := fun w => (1 + (env "c" ^ 2
      * w ^ 2)))
    (hN.mono fun v hv => by tauto) (fun w => by ring)
  replace g1 := g1.self_of_nhds
  replace g2 := g2.self_of_nhds
  obtain ⟨s6, o6⟩ := FunctionHasDerivativeAt.arcsinh ic l6 rfl
  have e6 : 1 + (env "c" * x) ^ 2 = (1 + (env "c" ^ 2 * x ^ 2)) := by ring
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [r0, e6]; field_simp <;> ring1)

theorem rubi07_01_05UnreleasedRule023TwoLinearPowersTimesPowerOfLinearInArcsinhByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_05UnreleasedRule023TwoLinearPowersTimesPowerOfLinearInArcsinhByParts.heads rubi07_01_05UnreleasedRule023TwoLinearPowersTimesPowerOfLinearInArcsinhByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_05UnreleasedRule023TwoLinearPowersTimesPowerOfLinearInArcsinhByParts.heads], fun E _ => rubi07_01_05UnreleasedRule023TwoLinearPowersTimesPowerOfLinearInArcsinhByParts_holds_of_laws (.realWithHeads E)
      (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi07_01_05UnreleasedRule023TwoLinearPowersTimesPowerOfLinearInArcsinhByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_05UnreleasedRule023TwoLinearPowersTimesPowerOfLinearInArcsinhByParts.heads rubi07_01_05UnreleasedRule023TwoLinearPowersTimesPowerOfLinearInArcsinhByParts .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_05UnreleasedRule023TwoLinearPowersTimesPowerOfLinearInArcsinhByParts.heads], fun E _ => rubi07_01_05UnreleasedRule023TwoLinearPowersTimesPowerOfLinearInArcsinhByParts_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

theorem rubi07_01_05UnreleasedRule024QuadraticPowerTimesPowerOfLinearInArcsinhOverLinearSquaredByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_01_05UnreleasedRule024QuadraticPowerTimesPowerOfLinearInArcsinhOverLinearSquaredByParts.conditions rubi07_01_05UnreleasedRule024QuadraticPowerTimesPowerOfLinearInArcsinhOverLinearSquaredByParts.body rubi07_01_05UnreleasedRule024QuadraticPowerTimesPowerOfLinearInArcsinhOverLinearSquaredByParts.result
        rubi07_01_05UnreleasedRule024QuadraticPowerTimesPowerOfLinearInArcsinhOverLinearSquaredByParts.integrals := by
  refine L.shared_integral_reduction_holds (V := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1
      .arcsinh (.app2 .mul (.var "c") (.var "x"))))) (.var "n")))
    (V' := derivative% {rubi07_01_05UnreleasedRule024QuadraticPowerTimesPowerOfLinearInArcsinhOverLinearSquaredByParts with
      result := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul
          (.var "c") (.var "x"))))) (.var "n"))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c"))
        (.var "n")) (.var "I2")))
    (T' := derivative% {rubi07_01_05UnreleasedRule024QuadraticPowerTimesPowerOfLinearInArcsinhOverLinearSquaredByParts with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var
          "c")) (.var "n")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi07_01_05UnreleasedRule024QuadraticPowerTimesPowerOfLinearInArcsinhOverLinearSquaredByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, mul_one, IsEmpty.forall_iff,
    IsDifferentiableTerm, Expr.varList, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    or_true] at hF hN hz ⊢
  have d0 : P.powDefined (env "a" + (env "b" * I.fn .arcsinh (env "c" * x))) (env "n") := by tauto
  have n0 := L.pow.ne_zero _ _ d0
  have m0 := L.alg.ne_zero _ _ d0
  have t0 := L.pow.shift_defined _ _ (-1) d0
  have r0 : P.pow (env "a" + (env "b" * I.fn .arcsinh (env "c" * x))) (env "n" + -1) = P.pow (env
      "a" + (env "b" * I.fn .arcsinh (env "c" * x))) (env "n") * (env "a" + (env "b" * I.fn
      .arcsinh (env "c" * x)))⁻¹ := by
    have := L.pow.pow_eq_pow_mul_zpow (-1) n0 (rfl : (env "n" + ((-1 : ℤ) : 𝕜)) = env "n" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t0
  have l6 : I.fnDefined .arcsinh (env "c" * x) := by tauto
  obtain ⟨g1, g2⟩ := ic.eventually_sqrt_radicand_defined_ne_zero (u := fun w => env "c" * w) (r := fun w => (1 + (env "c" ^ 2
      * w ^ 2)))
    (hN.mono fun v hv => by tauto) (fun w => by ring)
  replace g1 := g1.self_of_nhds
  replace g2 := g2.self_of_nhds
  obtain ⟨s6, o6⟩ := FunctionHasDerivativeAt.arcsinh ic l6 rfl
  have e6 : 1 + (env "c" * x) ^ 2 = (1 + (env "c" ^ 2 * x ^ 2)) := by ring
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [r0, e6]; field_simp <;> ring1)

theorem rubi07_01_05UnreleasedRule024QuadraticPowerTimesPowerOfLinearInArcsinhOverLinearSquaredByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_05UnreleasedRule024QuadraticPowerTimesPowerOfLinearInArcsinhOverLinearSquaredByParts.heads rubi07_01_05UnreleasedRule024QuadraticPowerTimesPowerOfLinearInArcsinhOverLinearSquaredByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_05UnreleasedRule024QuadraticPowerTimesPowerOfLinearInArcsinhOverLinearSquaredByParts.heads], fun E _ => rubi07_01_05UnreleasedRule024QuadraticPowerTimesPowerOfLinearInArcsinhOverLinearSquaredByParts_holds_of_laws (.realWithHeads E)
      (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi07_01_05UnreleasedRule024QuadraticPowerTimesPowerOfLinearInArcsinhOverLinearSquaredByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_05UnreleasedRule024QuadraticPowerTimesPowerOfLinearInArcsinhOverLinearSquaredByParts.heads rubi07_01_05UnreleasedRule024QuadraticPowerTimesPowerOfLinearInArcsinhOverLinearSquaredByParts .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_05UnreleasedRule024QuadraticPowerTimesPowerOfLinearInArcsinhOverLinearSquaredByParts.heads], fun E _ => rubi07_01_05UnreleasedRule024QuadraticPowerTimesPowerOfLinearInArcsinhOverLinearSquaredByParts_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

theorem rubi07_01_05UnreleasedRule025LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_01_05UnreleasedRule025LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByParts.conditions rubi07_01_05UnreleasedRule025LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByParts.body rubi07_01_05UnreleasedRule025LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByParts.result
        rubi07_01_05UnreleasedRule025LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByParts.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh
      (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {rubi07_01_05UnreleasedRule025LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var
          "c") (.var "x")))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2")))
    (T' := derivative% {rubi07_01_05UnreleasedRule025LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByParts with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi07_01_05UnreleasedRule025LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, one_mul, IsEmpty.forall_iff, IsDifferentiableTerm, Expr.varList,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.fnDefined .arcsinh (env "c" * x) := by tauto
  obtain ⟨g1, g2⟩ := ic.eventually_sqrt_radicand_defined_ne_zero (u := fun w => env "c" * w) (r := fun w => (1 + (env "c" ^ 2
      * w ^ 2)))
    (hN.mono fun v hv => by tauto) (fun w => by ring)
  replace g1 := g1.self_of_nhds
  replace g2 := g2.self_of_nhds
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.arcsinh ic l0 rfl
  have e0 : 1 + (env "c" * x) ^ 2 = (1 + (env "c" ^ 2 * x ^ 2)) := by ring
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [e0]; field_simp <;> ring1)

theorem rubi07_01_05UnreleasedRule025LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_05UnreleasedRule025LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByParts.heads rubi07_01_05UnreleasedRule025LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_05UnreleasedRule025LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByParts.heads], fun E _ => rubi07_01_05UnreleasedRule025LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByParts_holds_of_laws (.realWithHeads E)
      (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi07_01_05UnreleasedRule025LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_05UnreleasedRule025LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByParts.heads rubi07_01_05UnreleasedRule025LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByParts .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_05UnreleasedRule025LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByParts.heads], fun E _ => rubi07_01_05UnreleasedRule025LinearPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByParts_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

theorem rubi07_01_05UnreleasedRule026TwoLinearPowersTimesLinearInArcsinhByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_01_05UnreleasedRule026TwoLinearPowersTimesLinearInArcsinhByParts.conditions rubi07_01_05UnreleasedRule026TwoLinearPowersTimesLinearInArcsinhByParts.body rubi07_01_05UnreleasedRule026TwoLinearPowersTimesLinearInArcsinhByParts.result
        rubi07_01_05UnreleasedRule026TwoLinearPowersTimesLinearInArcsinhByParts.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh
      (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {rubi07_01_05UnreleasedRule026TwoLinearPowersTimesLinearInArcsinhByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var
          "c") (.var "x")))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2")))
    (T' := derivative% {rubi07_01_05UnreleasedRule026TwoLinearPowersTimesLinearInArcsinhByParts with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi07_01_05UnreleasedRule026TwoLinearPowersTimesLinearInArcsinhByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, one_mul, IsEmpty.forall_iff, IsDifferentiableTerm, Expr.varList,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.fnDefined .arcsinh (env "c" * x) := by tauto
  obtain ⟨g1, g2⟩ := ic.eventually_sqrt_radicand_defined_ne_zero (u := fun w => env "c" * w) (r := fun w => (1 + (env "c" ^ 2
      * w ^ 2)))
    (hN.mono fun v hv => by tauto) (fun w => by ring)
  replace g1 := g1.self_of_nhds
  replace g2 := g2.self_of_nhds
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.arcsinh ic l0 rfl
  have e0 : 1 + (env "c" * x) ^ 2 = (1 + (env "c" ^ 2 * x ^ 2)) := by ring
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [e0]; field_simp <;> ring1)

theorem rubi07_01_05UnreleasedRule026TwoLinearPowersTimesLinearInArcsinhByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_05UnreleasedRule026TwoLinearPowersTimesLinearInArcsinhByParts.heads rubi07_01_05UnreleasedRule026TwoLinearPowersTimesLinearInArcsinhByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_05UnreleasedRule026TwoLinearPowersTimesLinearInArcsinhByParts.heads], fun E _ => rubi07_01_05UnreleasedRule026TwoLinearPowersTimesLinearInArcsinhByParts_holds_of_laws (.realWithHeads E)
      (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi07_01_05UnreleasedRule026TwoLinearPowersTimesLinearInArcsinhByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_05UnreleasedRule026TwoLinearPowersTimesLinearInArcsinhByParts.heads rubi07_01_05UnreleasedRule026TwoLinearPowersTimesLinearInArcsinhByParts .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_05UnreleasedRule026TwoLinearPowersTimesLinearInArcsinhByParts.heads], fun E _ => rubi07_01_05UnreleasedRule026TwoLinearPowersTimesLinearInArcsinhByParts_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

theorem rubi07_01_05UnreleasedRule027FunctionTimesLinearInArcsinhByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_01_05UnreleasedRule027FunctionTimesLinearInArcsinhByParts.conditions rubi07_01_05UnreleasedRule027FunctionTimesLinearInArcsinhByParts.body rubi07_01_05UnreleasedRule027FunctionTimesLinearInArcsinhByParts.result
        rubi07_01_05UnreleasedRule027FunctionTimesLinearInArcsinhByParts.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh
      (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {rubi07_01_05UnreleasedRule027FunctionTimesLinearInArcsinhByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var
          "c") (.var "x")))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2")))
    (T' := derivative% {rubi07_01_05UnreleasedRule027FunctionTimesLinearInArcsinhByParts with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi07_01_05UnreleasedRule027FunctionTimesLinearInArcsinhByParts, TermIsDefined, exprValue, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, true_and, and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, IsEmpty.forall_iff, IsDifferentiableTerm,
    evalWithPowers, evalArgumentsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.fnDefined .arcsinh (env "c" * x) := by tauto
  obtain ⟨g1, g2⟩ := ic.eventually_sqrt_radicand_defined_ne_zero (u := fun w => env "c" * w) (r := fun w => (1 + (env "c" ^ 2
      * w ^ 2)))
    (hN.mono fun v hv => by tauto) (fun w => by ring)
  replace g1 := g1.self_of_nhds
  replace g2 := g2.self_of_nhds
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.arcsinh ic l0 rfl
  have e0 : 1 + (env "c" * x) ^ 2 = (1 + (env "c" ^ 2 * x ^ 2)) := by ring
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [e0]; field_simp <;> ring1)

theorem rubi07_01_05UnreleasedRule027FunctionTimesLinearInArcsinhByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_05UnreleasedRule027FunctionTimesLinearInArcsinhByParts.heads rubi07_01_05UnreleasedRule027FunctionTimesLinearInArcsinhByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_05UnreleasedRule027FunctionTimesLinearInArcsinhByParts.heads], fun E _ => rubi07_01_05UnreleasedRule027FunctionTimesLinearInArcsinhByParts_holds_of_laws (.realWithHeads E)
      (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi07_01_05UnreleasedRule027FunctionTimesLinearInArcsinhByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_05UnreleasedRule027FunctionTimesLinearInArcsinhByParts.heads rubi07_01_05UnreleasedRule027FunctionTimesLinearInArcsinhByParts .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_05UnreleasedRule027FunctionTimesLinearInArcsinhByParts.heads], fun E _ => rubi07_01_05UnreleasedRule027FunctionTimesLinearInArcsinhByParts_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

end

end OSR.Rubi
