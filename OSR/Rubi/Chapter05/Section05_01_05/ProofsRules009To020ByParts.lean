module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_01_05.StatedRules009To054AndUnreleasedRules041To054
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.SharedIntegrals

@[expose] public section
noncomputable section

/-! # Rubi section 5.1.5: proofs by parts (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi05_01_05Rule009PolynomialTimesLinearInArcsinByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi05_01_05Rule009PolynomialTimesLinearInArcsinByParts.conditions rubi05_01_05Rule009PolynomialTimesLinearInArcsinByParts.body rubi05_01_05Rule009PolynomialTimesLinearInArcsinByParts.result rubi05_01_05Rule009PolynomialTimesLinearInArcsinByParts.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin
      (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {rubi05_01_05Rule009PolynomialTimesLinearInArcsinByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var
          "c") (.var "x")))))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2"))))
    (T' := derivative% {rubi05_01_05Rule009PolynomialTimesLinearInArcsinByParts with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi05_01_05Rule009PolynomialTimesLinearInArcsinByParts, TermIsDefined, exprValue, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, true_and, and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, IsEmpty.forall_iff, IsDifferentiableTerm,
    evalWithPowers, evalArgumentsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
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
  all_goals first | assumption | tauto | ring1 | (simp only [e0]; field_simp <;> ring1)

theorem rubi05_01_05Rule009PolynomialTimesLinearInArcsinByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_05Rule009PolynomialTimesLinearInArcsinByParts.heads rubi05_01_05Rule009PolynomialTimesLinearInArcsinByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_05Rule009PolynomialTimesLinearInArcsinByParts.heads, Heads.isPolynomial], fun E _ => rubi05_01_05Rule009PolynomialTimesLinearInArcsinByParts_holds_of_laws (.realWithHeads E)
      (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi05_01_05Rule009PolynomialTimesLinearInArcsinByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_05Rule009PolynomialTimesLinearInArcsinByParts.heads rubi05_01_05Rule009PolynomialTimesLinearInArcsinByParts .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_05Rule009PolynomialTimesLinearInArcsinByParts.heads, Heads.isPolynomial], fun E _ => rubi05_01_05Rule009PolynomialTimesLinearInArcsinByParts_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

theorem rubi05_01_05Rule010PolynomialTimesLinearInArccosByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi05_01_05Rule010PolynomialTimesLinearInArccosByParts.conditions rubi05_01_05Rule010PolynomialTimesLinearInArccosByParts.body rubi05_01_05Rule010PolynomialTimesLinearInArccosByParts.result rubi05_01_05Rule010PolynomialTimesLinearInArccosByParts.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos
      (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {rubi05_01_05Rule010PolynomialTimesLinearInArccosByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var
          "c") (.var "x")))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2")))
    (T' := derivative% {rubi05_01_05Rule010PolynomialTimesLinearInArccosByParts with
      result := (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi05_01_05Rule010PolynomialTimesLinearInArccosByParts, TermIsDefined, exprValue, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, true_and, and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, IsEmpty.forall_iff, IsDifferentiableTerm,
    evalWithPowers, evalArgumentsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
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
  all_goals first | assumption | tauto | ring1 | (simp only [e0]; field_simp <;> ring1)

theorem rubi05_01_05Rule010PolynomialTimesLinearInArccosByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_05Rule010PolynomialTimesLinearInArccosByParts.heads rubi05_01_05Rule010PolynomialTimesLinearInArccosByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_05Rule010PolynomialTimesLinearInArccosByParts.heads, Heads.isPolynomial], fun E _ => rubi05_01_05Rule010PolynomialTimesLinearInArccosByParts_holds_of_laws (.realWithHeads E)
      (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi05_01_05Rule010PolynomialTimesLinearInArccosByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_05Rule010PolynomialTimesLinearInArccosByParts.heads rubi05_01_05Rule010PolynomialTimesLinearInArccosByParts .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_05Rule010PolynomialTimesLinearInArccosByParts.heads, Heads.isPolynomial], fun E _ => rubi05_01_05Rule010PolynomialTimesLinearInArccosByParts_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

theorem rubi05_01_05Rule015PolynomialTimesLinearPowerTimesLinearInArcsinByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi05_01_05Rule015PolynomialTimesLinearPowerTimesLinearInArcsinByParts.conditions rubi05_01_05Rule015PolynomialTimesLinearPowerTimesLinearInArcsinByParts.body rubi05_01_05Rule015PolynomialTimesLinearPowerTimesLinearInArcsinByParts.result rubi05_01_05Rule015PolynomialTimesLinearPowerTimesLinearInArcsinByParts.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin
      (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {rubi05_01_05Rule015PolynomialTimesLinearPowerTimesLinearInArcsinByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var
          "c") (.var "x")))))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2"))))
    (T' := derivative% {rubi05_01_05Rule015PolynomialTimesLinearPowerTimesLinearInArcsinByParts with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi05_01_05Rule015PolynomialTimesLinearPowerTimesLinearInArcsinByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, IsEmpty.forall_iff, IsDifferentiableTerm, evalWithPowers, evalArgumentsWithPowers,
    DefinedWithPowers, DefinedArgumentsWithPowers, Expr.varList, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false, or_true] at hF hN hz ⊢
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
  all_goals first | assumption | tauto | ring1 | (simp only [e0]; field_simp <;> ring1)

theorem rubi05_01_05Rule015PolynomialTimesLinearPowerTimesLinearInArcsinByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_05Rule015PolynomialTimesLinearPowerTimesLinearInArcsinByParts.heads rubi05_01_05Rule015PolynomialTimesLinearPowerTimesLinearInArcsinByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_05Rule015PolynomialTimesLinearPowerTimesLinearInArcsinByParts.heads, Heads.isPolynomial], fun E _ => rubi05_01_05Rule015PolynomialTimesLinearPowerTimesLinearInArcsinByParts_holds_of_laws (.realWithHeads E)
      (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi05_01_05Rule015PolynomialTimesLinearPowerTimesLinearInArcsinByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_05Rule015PolynomialTimesLinearPowerTimesLinearInArcsinByParts.heads rubi05_01_05Rule015PolynomialTimesLinearPowerTimesLinearInArcsinByParts .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_05Rule015PolynomialTimesLinearPowerTimesLinearInArcsinByParts.heads, Heads.isPolynomial], fun E _ => rubi05_01_05Rule015PolynomialTimesLinearPowerTimesLinearInArcsinByParts_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

theorem rubi05_01_05Rule016PolynomialTimesLinearPowerTimesLinearInArccosByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi05_01_05Rule016PolynomialTimesLinearPowerTimesLinearInArccosByParts.conditions rubi05_01_05Rule016PolynomialTimesLinearPowerTimesLinearInArccosByParts.body rubi05_01_05Rule016PolynomialTimesLinearPowerTimesLinearInArccosByParts.result rubi05_01_05Rule016PolynomialTimesLinearPowerTimesLinearInArccosByParts.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos
      (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {rubi05_01_05Rule016PolynomialTimesLinearPowerTimesLinearInArccosByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var
          "c") (.var "x")))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2")))
    (T' := derivative% {rubi05_01_05Rule016PolynomialTimesLinearPowerTimesLinearInArccosByParts with
      result := (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi05_01_05Rule016PolynomialTimesLinearPowerTimesLinearInArccosByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, IsEmpty.forall_iff, IsDifferentiableTerm, evalWithPowers, evalArgumentsWithPowers,
    DefinedWithPowers, DefinedArgumentsWithPowers, Expr.varList, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false, or_true] at hF hN hz ⊢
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
  all_goals first | assumption | tauto | ring1 | (simp only [e0]; field_simp <;> ring1)

theorem rubi05_01_05Rule016PolynomialTimesLinearPowerTimesLinearInArccosByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_05Rule016PolynomialTimesLinearPowerTimesLinearInArccosByParts.heads rubi05_01_05Rule016PolynomialTimesLinearPowerTimesLinearInArccosByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_05Rule016PolynomialTimesLinearPowerTimesLinearInArccosByParts.heads, Heads.isPolynomial], fun E _ => rubi05_01_05Rule016PolynomialTimesLinearPowerTimesLinearInArccosByParts_holds_of_laws (.realWithHeads E)
      (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi05_01_05Rule016PolynomialTimesLinearPowerTimesLinearInArccosByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_05Rule016PolynomialTimesLinearPowerTimesLinearInArccosByParts.heads rubi05_01_05Rule016PolynomialTimesLinearPowerTimesLinearInArccosByParts .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_05Rule016PolynomialTimesLinearPowerTimesLinearInArccosByParts.heads, Heads.isPolynomial], fun E _ => rubi05_01_05Rule016PolynomialTimesLinearPowerTimesLinearInArccosByParts_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

theorem rubi05_01_05Rule017TwoLinearPowersTimesPowerOfLinearInArcsinByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi05_01_05Rule017TwoLinearPowersTimesPowerOfLinearInArcsinByParts.conditions rubi05_01_05Rule017TwoLinearPowersTimesPowerOfLinearInArcsinByParts.body rubi05_01_05Rule017TwoLinearPowersTimesPowerOfLinearInArcsinByParts.result rubi05_01_05Rule017TwoLinearPowersTimesPowerOfLinearInArcsinByParts.integrals := by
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
  simp only [rubi05_01_05Rule017TwoLinearPowersTimesPowerOfLinearInArcsinByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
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
  all_goals first | assumption | tauto | ring1 | (simp only [r0, e6]; field_simp <;> ring1)

theorem rubi05_01_05Rule017TwoLinearPowersTimesPowerOfLinearInArcsinByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_05Rule017TwoLinearPowersTimesPowerOfLinearInArcsinByParts.heads rubi05_01_05Rule017TwoLinearPowersTimesPowerOfLinearInArcsinByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_05Rule017TwoLinearPowersTimesPowerOfLinearInArcsinByParts.heads], fun E _ => rubi05_01_05Rule017TwoLinearPowersTimesPowerOfLinearInArcsinByParts_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi05_01_05Rule017TwoLinearPowersTimesPowerOfLinearInArcsinByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_05Rule017TwoLinearPowersTimesPowerOfLinearInArcsinByParts.heads rubi05_01_05Rule017TwoLinearPowersTimesPowerOfLinearInArcsinByParts .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_05Rule017TwoLinearPowersTimesPowerOfLinearInArcsinByParts.heads], fun E _ => rubi05_01_05Rule017TwoLinearPowersTimesPowerOfLinearInArcsinByParts_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

theorem rubi05_01_05Rule018TwoLinearPowersTimesPowerOfLinearInArccosByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi05_01_05Rule018TwoLinearPowersTimesPowerOfLinearInArccosByParts.conditions rubi05_01_05Rule018TwoLinearPowersTimesPowerOfLinearInArccosByParts.body rubi05_01_05Rule018TwoLinearPowersTimesPowerOfLinearInArccosByParts.result rubi05_01_05Rule018TwoLinearPowersTimesPowerOfLinearInArccosByParts.integrals := by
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
  simp only [rubi05_01_05Rule018TwoLinearPowersTimesPowerOfLinearInArccosByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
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
  all_goals first | assumption | tauto | ring1 | (simp only [r0, e6]; field_simp <;> ring1)

theorem rubi05_01_05Rule018TwoLinearPowersTimesPowerOfLinearInArccosByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_05Rule018TwoLinearPowersTimesPowerOfLinearInArccosByParts.heads rubi05_01_05Rule018TwoLinearPowersTimesPowerOfLinearInArccosByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_05Rule018TwoLinearPowersTimesPowerOfLinearInArccosByParts.heads], fun E _ => rubi05_01_05Rule018TwoLinearPowersTimesPowerOfLinearInArccosByParts_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi05_01_05Rule018TwoLinearPowersTimesPowerOfLinearInArccosByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_05Rule018TwoLinearPowersTimesPowerOfLinearInArccosByParts.heads rubi05_01_05Rule018TwoLinearPowersTimesPowerOfLinearInArccosByParts .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_05Rule018TwoLinearPowersTimesPowerOfLinearInArccosByParts.heads], fun E _ => rubi05_01_05Rule018TwoLinearPowersTimesPowerOfLinearInArccosByParts_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

theorem rubi05_01_05Rule019QuadraticPowerTimesPowerOfLinearInArcsinOverLinearSquaredByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi05_01_05Rule019QuadraticPowerTimesPowerOfLinearInArcsinOverLinearSquaredByParts.conditions rubi05_01_05Rule019QuadraticPowerTimesPowerOfLinearInArcsinOverLinearSquaredByParts.body rubi05_01_05Rule019QuadraticPowerTimesPowerOfLinearInArcsinOverLinearSquaredByParts.result rubi05_01_05Rule019QuadraticPowerTimesPowerOfLinearInArcsinOverLinearSquaredByParts.integrals := by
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
  simp only [rubi05_01_05Rule019QuadraticPowerTimesPowerOfLinearInArcsinOverLinearSquaredByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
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
  all_goals first | assumption | tauto | ring1 | (simp only [r0, e6]; field_simp <;> ring1)

theorem rubi05_01_05Rule019QuadraticPowerTimesPowerOfLinearInArcsinOverLinearSquaredByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_05Rule019QuadraticPowerTimesPowerOfLinearInArcsinOverLinearSquaredByParts.heads rubi05_01_05Rule019QuadraticPowerTimesPowerOfLinearInArcsinOverLinearSquaredByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_05Rule019QuadraticPowerTimesPowerOfLinearInArcsinOverLinearSquaredByParts.heads], fun E _ => rubi05_01_05Rule019QuadraticPowerTimesPowerOfLinearInArcsinOverLinearSquaredByParts_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi05_01_05Rule019QuadraticPowerTimesPowerOfLinearInArcsinOverLinearSquaredByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_05Rule019QuadraticPowerTimesPowerOfLinearInArcsinOverLinearSquaredByParts.heads rubi05_01_05Rule019QuadraticPowerTimesPowerOfLinearInArcsinOverLinearSquaredByParts .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_05Rule019QuadraticPowerTimesPowerOfLinearInArcsinOverLinearSquaredByParts.heads], fun E _ => rubi05_01_05Rule019QuadraticPowerTimesPowerOfLinearInArcsinOverLinearSquaredByParts_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

theorem rubi05_01_05Rule020QuadraticPowerTimesPowerOfLinearInArccosOverLinearSquaredByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi05_01_05Rule020QuadraticPowerTimesPowerOfLinearInArccosOverLinearSquaredByParts.conditions rubi05_01_05Rule020QuadraticPowerTimesPowerOfLinearInArccosOverLinearSquaredByParts.body rubi05_01_05Rule020QuadraticPowerTimesPowerOfLinearInArccosOverLinearSquaredByParts.result rubi05_01_05Rule020QuadraticPowerTimesPowerOfLinearInArccosOverLinearSquaredByParts.integrals := by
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
  simp only [rubi05_01_05Rule020QuadraticPowerTimesPowerOfLinearInArccosOverLinearSquaredByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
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
  all_goals first | assumption | tauto | ring1 | (simp only [r0, e6]; field_simp <;> ring1)

theorem rubi05_01_05Rule020QuadraticPowerTimesPowerOfLinearInArccosOverLinearSquaredByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_05Rule020QuadraticPowerTimesPowerOfLinearInArccosOverLinearSquaredByParts.heads rubi05_01_05Rule020QuadraticPowerTimesPowerOfLinearInArccosOverLinearSquaredByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_05Rule020QuadraticPowerTimesPowerOfLinearInArccosOverLinearSquaredByParts.heads], fun E _ => rubi05_01_05Rule020QuadraticPowerTimesPowerOfLinearInArccosOverLinearSquaredByParts_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi05_01_05Rule020QuadraticPowerTimesPowerOfLinearInArccosOverLinearSquaredByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_05Rule020QuadraticPowerTimesPowerOfLinearInArccosOverLinearSquaredByParts.heads rubi05_01_05Rule020QuadraticPowerTimesPowerOfLinearInArccosOverLinearSquaredByParts .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_05Rule020QuadraticPowerTimesPowerOfLinearInArccosOverLinearSquaredByParts.heads], fun E _ => rubi05_01_05Rule020QuadraticPowerTimesPowerOfLinearInArccosOverLinearSquaredByParts_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

end

end OSR.Rubi
