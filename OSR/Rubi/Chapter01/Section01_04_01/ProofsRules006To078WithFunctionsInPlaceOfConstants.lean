module

public import OSR.FractionalPower.LiteralPowers
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_04_01.StatedRules006To078WithFunctionsInPlaceOfConstants
public import OSR.Toolkit.ArbitraryFunctions
public import OSR.Toolkit.FactorOfArbitraryFunction
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.LinearCombinationPolynomials
public import OSR.Toolkit.ReadsDerivative
public import OSR.Toolkit.RewrittenFunctions
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-!
# Rubi section 1.4.1: functions of `x` in place of constants

Most of these rules follow from the theorem for constants (`OSR.Toolkit.ArbitraryFunctions`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The rule for constants, without the conditions that only the constants need. -/
theorem rubi01_04_01Rule012FunctionTimesTwoPowersOfLinearInFunctionRewritingFunctionVariables_constants [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_04_01Rule012FunctionTimesTwoPowersOfLinearInFunctionRewritingFunctionVariables.conditions
      (.app2 .mul (.app2 .mul (.var "u") (.pow (.app2 .add (.var "a")
          (.app2 .mul (.var "b") (.var "v"))) (.var "m")))
          (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "v"))) (.var "n")))
      rubi01_04_01Rule012FunctionTimesTwoPowersOfLinearInFunctionRewritingFunctionVariables.result
      [("I1", .app2 .mul (.var "u") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "v")))
          (.app2 .add (.var "m") (.var "n"))))] := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_04_01Rule012FunctionTimesTwoPowersOfLinearInFunctionRewritingFunctionVariables, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers,
      evalArgumentsWithPowers,
    DefinedWithPowers, DefinedArgumentsWithPowers, Expr.closed, Bool.false_and, Bool.and_true, Bool.true_and,
        Bool.and_false, Bool.false_eq_true,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "u" =
      u, env "v" = v at *
  obtain ⟨hq, ⟨k, rfl⟩, hd⟩ := hc
  obtain ⟨h1, h2⟩ := hF
  have h0 := L.pow.ne_zero _ _ h1
  have h3 : a + b * v = b * d⁻¹ * (c + d * v) := by
    field_simp
    linear_combination -hq
  rw [h3] at h0
  have p1 := L.pow_eq_of_zpow_eq (e := (k : 𝕜)) k h0 rfl (mul_zpow _ _ k)
  have p2 := L.pow_eq_of_zpow_eq (e := (k : 𝕜)) k (left_ne_zero_of_mul h0) rfl rfl
  have p3 := L.shift (v := c + d * v) (e := (k : 𝕜) + n)
    (r := P.pow (c + d * v) n * (c + d * v) ^ k) 1 k h2 rfl (by push_cast; ring)
    (by simp only [zpow_ofNat, pow_one])
  rw [h3, p1.2, p2.2, p3.2]
  exact ⟨p3.1, ⟨hd, p2.1⟩, by ring⟩

theorem rubi01_04_01Rule012FunctionTimesTwoPowersOfLinearInFunctionRewritingFunctionVariables_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_01Rule012FunctionTimesTwoPowersOfLinearInFunctionRewritingFunctionVariables.heads
    rubi01_04_01Rule012FunctionTimesTwoPowersOfLinearInFunctionRewritingFunctionVariables .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_constants (us := ["u", "v"]) (F := .app2 .mul
      (.app2 .mul (.var "u") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "v")))
      (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "v"))) (.var "n")))
    (ints := [("I1", .app2 .mul (.var "u") (.pow (.app2 .add (.var "c")
        (.app2 .mul (.var "d") (.var "v"))) (.app2 .add (.var "m") (.var "n"))))])
    (by decide) (by decide) {} fun E => rubi01_04_01Rule012FunctionTimesTwoPowersOfLinearInFunctionRewritingFunctionVariables_constants (.realWithHeads E)

theorem rubi01_04_01Rule012FunctionTimesTwoPowersOfLinearInFunctionRewritingFunctionVariables_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_01Rule012FunctionTimesTwoPowersOfLinearInFunctionRewritingFunctionVariables.heads
    rubi01_04_01Rule012FunctionTimesTwoPowersOfLinearInFunctionRewritingFunctionVariables .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_constants (us := ["u", "v"]) (F := .app2 .mul
      (.app2 .mul (.var "u") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "v")))
      (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "v"))) (.var "n")))
    (ints := [("I1", .app2 .mul (.var "u") (.pow (.app2 .add (.var "c")
        (.app2 .mul (.var "d") (.var "v"))) (.app2 .add (.var "m") (.var "n"))))])
    (by decide) (by decide) {} fun E => rubi01_04_01Rule012FunctionTimesTwoPowersOfLinearInFunctionRewritingFunctionVariables_constants (.complexWithHeads E)

/-- The rule for constants, without the conditions that only the constants need. -/
theorem rubi01_04_01Rule013FunctionTimesTwoPowersOfLinearInFunctionRewritingFunctionVariables_constants [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_04_01Rule013FunctionTimesTwoPowersOfLinearInFunctionRewritingFunctionVariables.conditions
      (.app2 .mul (.app2 .mul (.var "u") (.pow (.app2 .add (.var "a")
          (.app2 .mul (.var "b") (.var "v"))) (.var "m")))
          (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "v"))) (.var "n")))
      rubi01_04_01Rule013FunctionTimesTwoPowersOfLinearInFunctionRewritingFunctionVariables.result
      [("I1", .app2 .mul (.var "u") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "v")))
          (.app2 .add (.var "m") (.var "n"))))] := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_04_01Rule013FunctionTimesTwoPowersOfLinearInFunctionRewritingFunctionVariables, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers,
      evalArgumentsWithPowers,
    DefinedWithPowers, DefinedArgumentsWithPowers, Expr.closed, Bool.false_and, Bool.and_true, Bool.true_and,
        Bool.and_false, Bool.false_eq_true,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "u" =
      u, env "v" = v at *
  obtain ⟨hq, hd, hb⟩ := hc
  obtain ⟨h1, h2⟩ := hF
  have h3 : a + b * v = b * d⁻¹ * (c + d * v) := by
    field_simp
    linear_combination -hq
  rw [h3] at h1 ⊢
  obtain ⟨h4, h5, h6⟩ := L.scale _ _ m (.inr hb) h1
  have p1 := L.pow_eq_of_two_exponent_integer_shift (e := m + n) 1 1 0 h5 h2 rfl (by push_cast; ring) rfl
  rw [h6, p1.2, zpow_one, zpow_one, zpow_zero]
  exact ⟨p1.1, ⟨hd, h4⟩, by ring⟩

theorem rubi01_04_01Rule013FunctionTimesTwoPowersOfLinearInFunctionRewritingFunctionVariables_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_01Rule013FunctionTimesTwoPowersOfLinearInFunctionRewritingFunctionVariables.heads
    rubi01_04_01Rule013FunctionTimesTwoPowersOfLinearInFunctionRewritingFunctionVariables .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_constants (us := ["u", "v"]) (F := .app2 .mul
      (.app2 .mul (.var "u") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "v")))
      (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "v"))) (.var "n")))
    (ints := [("I1", .app2 .mul (.var "u") (.pow (.app2 .add (.var "c")
        (.app2 .mul (.var "d") (.var "v"))) (.app2 .add (.var "m") (.var "n"))))])
    (by decide) (by decide) {} fun E => rubi01_04_01Rule013FunctionTimesTwoPowersOfLinearInFunctionRewritingFunctionVariables_constants (.realWithHeads E)

theorem rubi01_04_01Rule013FunctionTimesTwoPowersOfLinearInFunctionRewritingFunctionVariables_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_01Rule013FunctionTimesTwoPowersOfLinearInFunctionRewritingFunctionVariables.heads
    rubi01_04_01Rule013FunctionTimesTwoPowersOfLinearInFunctionRewritingFunctionVariables .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_constants (us := ["u", "v"]) (F := .app2 .mul
      (.app2 .mul (.var "u") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "v")))
      (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "v"))) (.var "n")))
    (ints := [("I1", .app2 .mul (.var "u") (.pow (.app2 .add (.var "c")
        (.app2 .mul (.var "d") (.var "v"))) (.app2 .add (.var "m") (.var "n"))))])
    (by decide) (by decide) {} fun E => rubi01_04_01Rule013FunctionTimesTwoPowersOfLinearInFunctionRewritingFunctionVariables_constants (.complexWithHeads E)

theorem rubi01_04_01Rule014FunctionTimesTwoPowersOfLinearInFunctionRewritingFunctionVariables_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_01Rule014FunctionTimesTwoPowersOfLinearInFunctionRewritingFunctionVariables.heads
    rubi01_04_01Rule014FunctionTimesTwoPowersOfLinearInFunctionRewritingFunctionVariables .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_04_01Rule014FunctionTimesTwoPowersOfLinearInFunctionRewritingFunctionVariables.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.realWithHeads E
  refine L.reductionHoldsForAllExponents_of_factor_hasDerivAt_zero (x := "x") (cs := rubi01_04_01Rule014FunctionTimesTwoPowersOfLinearInFunctionRewritingFunctionVariables.conditions)
    (F := rubi01_04_01Rule014FunctionTimesTwoPowersOfLinearInFunctionRewritingFunctionVariables.body) (by decide) (by decide) fun env hc t hF => ?_
  simp only [rubi01_04_01Rule014FunctionTimesTwoPowersOfLinearInFunctionRewritingFunctionVariables, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers,
      evalArgumentsWithPowers,
    DefinedWithPowers, DefinedArgumentsWithPowers, Expr.closed, Bool.false_and, Bool.and_true, Bool.true_and,
        Bool.and_false, Bool.false_eq_true,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨hq, hn⟩ := hc
  have hF' : ∀ᶠ w in 𝓝 t, E.fnDefined "u" [w] ∧ E.fnDefined "v" [w] ∧
      (0 < a + b * E.fn "v" [w] ∨ (a + b * E.fn "v" [w] ≠ 0 ∧ ∃ k : ℤ, m = k)) ∧
      0 < c + d * E.fn "v" [w] :=
    hF.mono fun w h => ⟨h.1.1, h.1.2.1, h.1.2.2, pos_of_rpow_defined h.2.2 hn⟩
  obtain ⟨hu, hv, h1, h2⟩ := hF'.self_of_nhds
  refine ⟨?_, ⟨hu, hv, .inl h2⟩, ⟨⟨hv, h1⟩, ⟨hv, .inl h2⟩, (Real.rpow_pos_of_pos h2 m).ne'⟩, ?_⟩
  · have h := hasDerivAt_rpow_mul_inv_rpow (X := fun w => a + b * E.fn "v" [w])
      (W := fun w => c + d * E.fn "v" [w]) (m := m) 1
          (hF'.mono fun w h => ⟨h.2.2.1, .inl h.2.2.2, by
        linear_combination (E.fn "v" [w] - E.fn "v" [t]) * hq⟩)
    simp only [one_mul] at h
    exact h
  · change (a + b * E.fn "v" [t]) ^ m * ((c + d * E.fn "v" [t]) ^ m)⁻¹ *
      (E.fn "u" [t] * (c + d * E.fn "v" [t]) ^ (m + n)) =
        E.fn "u" [t] * (a + b * E.fn "v" [t]) ^ m * (c + d * E.fn "v" [t]) ^ n
    have h := (Real.rpow_pos_of_pos h2 m).ne'
    rw [Real.rpow_add h2]
    linear_combination (a + b * E.fn "v" [t]) ^ m * E.fn "u" [t] *
      (c + d * E.fn "v" [t]) ^ n * mul_inv_cancel₀ h

/-- The rule for constants, without the conditions that only the constants need. -/
theorem rubi01_04_01Rule016FunctionTimesPowerOfLinearInFunctionTimesQuadraticInFunctionRewritingFunctionVariables_constants [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_04_01Rule016FunctionTimesPowerOfLinearInFunctionTimesQuadraticInFunctionRewritingFunctionVariables.conditions
      (.app2 .mul (.app2 .mul (.var "u") (.pow (.app2 .add (.var "a")
          (.app2 .mul (.var "b") (.var "v"))) (.var "m")))
          (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") (.var "v")))
          (.app2 .mul (.var "C") (.pow (.var "v") (.int 2)))))
      rubi01_04_01Rule016FunctionTimesPowerOfLinearInFunctionTimesQuadraticInFunctionRewritingFunctionVariables.result
      [("I1", .app2 .mul (.app2 .mul (.var "u") (.pow
          (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "v")))
          (.app2 .add (.var "m") (.int 1)))) (.app2 .add
          (.app2 .add (.app2 .mul (.var "b") (.var "B"))
          (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "C")))
          (.app2 .mul (.app2 .mul (.var "b") (.var "C")) (.var "v"))))] := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_04_01Rule016FunctionTimesPowerOfLinearInFunctionTimesQuadraticInFunctionRewritingFunctionVariables, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers,
      evalArgumentsWithPowers,
    DefinedWithPowers, DefinedArgumentsWithPowers, Expr.closed, Bool.false_and, Bool.and_true, Bool.true_and,
        Bool.and_false, Bool.false_eq_true,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "A" = A, env "B" = B, env "C" = C, env "u" =
      u, env "v" = v at *
  obtain ⟨hq, hb⟩ := hc
  have h0 := L.pow.ne_zero _ _ hF
  have p1 := L.shift (v := a + b * v) (e := m + 1) (r := P.pow (a + b * v) m * (a + b * v)) 1 1 hF
    rfl (by push_cast; ring) (by simp only [zpow_one])
  rw [p1.2]
  refine ⟨p1.1, pow_ne_zero 2 hb, ?_⟩
  field_simp
  linear_combination (-u * P.pow (a + b * v) m) * hq

theorem rubi01_04_01Rule016FunctionTimesPowerOfLinearInFunctionTimesQuadraticInFunctionRewritingFunctionVariables_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_01Rule016FunctionTimesPowerOfLinearInFunctionTimesQuadraticInFunctionRewritingFunctionVariables.heads
    rubi01_04_01Rule016FunctionTimesPowerOfLinearInFunctionTimesQuadraticInFunctionRewritingFunctionVariables .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_constants (us := ["u", "v"]) (F := .app2 .mul
      (.app2 .mul (.var "u") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "v")))
      (.var "m"))) (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") (.var "v")))
      (.app2 .mul (.var "C") (.pow (.var "v") (.int 2)))))
    (ints := [("I1", .app2 .mul (.app2 .mul (.var "u")
        (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "v")))
        (.app2 .add (.var "m") (.int 1)))) (.app2 .add
        (.app2 .add (.app2 .mul (.var "b") (.var "B"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "C")))
        (.app2 .mul (.app2 .mul (.var "b") (.var "C")) (.var "v"))))])
    (by decide) (by decide) {} fun E => rubi01_04_01Rule016FunctionTimesPowerOfLinearInFunctionTimesQuadraticInFunctionRewritingFunctionVariables_constants (.realWithHeads E)

theorem rubi01_04_01Rule016FunctionTimesPowerOfLinearInFunctionTimesQuadraticInFunctionRewritingFunctionVariables_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_01Rule016FunctionTimesPowerOfLinearInFunctionTimesQuadraticInFunctionRewritingFunctionVariables.heads
    rubi01_04_01Rule016FunctionTimesPowerOfLinearInFunctionTimesQuadraticInFunctionRewritingFunctionVariables .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_constants (us := ["u", "v"]) (F := .app2 .mul
      (.app2 .mul (.var "u") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "v")))
      (.var "m"))) (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") (.var "v")))
      (.app2 .mul (.var "C") (.pow (.var "v") (.int 2)))))
    (ints := [("I1", .app2 .mul (.app2 .mul (.var "u")
        (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "v")))
        (.app2 .add (.var "m") (.int 1)))) (.app2 .add
        (.app2 .add (.app2 .mul (.var "b") (.var "B"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "C")))
        (.app2 .mul (.app2 .mul (.var "b") (.var "C")) (.var "v"))))])
    (by decide) (by decide) {} fun E => rubi01_04_01Rule016FunctionTimesPowerOfLinearInFunctionTimesQuadraticInFunctionRewritingFunctionVariables_constants (.complexWithHeads E)

/-- The rule for constants, without the conditions that only the constants need. -/
theorem rubi01_04_01Rule034TwoFunctionPowersRewritingFunctionVariables_constants [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_04_01Rule034TwoFunctionPowersRewritingFunctionVariables.conditions
      (.app2 .mul (.app2 .mul (.pow (.var "v") (.var "m"))
          (.pow (.app2 .mul (.var "b") (.var "v")) (.var "n"))) (.var "Fx"))
      rubi01_04_01Rule034TwoFunctionPowersRewritingFunctionVariables.result
      [("I1", .app2 .mul (.pow (.app2 .mul (.var "b") (.var "v"))
          (.app2 .add (.var "m") (.var "n"))) (.var "Fx"))] := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_04_01Rule034TwoFunctionPowersRewritingFunctionVariables, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers,
      evalArgumentsWithPowers,
    DefinedWithPowers, DefinedArgumentsWithPowers, Expr.closed, Bool.false_and, Bool.and_true, Bool.true_and,
        Bool.and_false, Bool.false_eq_true,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "m" = m, env "b" = b, env "n" = n, env "v" = v, env "Fx" = Fx at *
  obtain ⟨k, rfl⟩ := hc
  obtain ⟨h1, h2⟩ := hF
  have h0 := L.pow.ne_zero _ _ h2
  have hb := left_ne_zero_of_mul h0
  have p1 := L.pow_eq_of_zpow_eq (e := (k : 𝕜)) k (L.pow.ne_zero _ _ h1) rfl rfl
  have p2 := L.pow_eq_of_zpow_eq (e := (k : 𝕜)) k hb rfl rfl
  have p3 := L.shift (v := b * v) (e := (k : 𝕜) + n) (r := P.pow (b * v) n * (b * v) ^ k) 1 k h2
    rfl (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  rw [p1.2, p2.2, p3.2, mul_zpow]
  have hk := zpow_ne_zero k hb
  refine ⟨p3.1, ⟨p2.1, hk⟩, ?_⟩
  field_simp

theorem rubi01_04_01Rule034TwoFunctionPowersRewritingFunctionVariables_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_01Rule034TwoFunctionPowersRewritingFunctionVariables.heads
    rubi01_04_01Rule034TwoFunctionPowersRewritingFunctionVariables .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_constants (us := ["v", "Fx"]) (F := .app2 .mul
      (.app2 .mul (.pow (.var "v") (.var "m")) (.pow (.app2 .mul (.var "b") (.var "v")) (.var "n")))
      (.var "Fx"))
    (ints := [("I1", .app2 .mul (.pow (.app2 .mul (.var "b") (.var "v"))
        (.app2 .add (.var "m") (.var "n"))) (.var "Fx"))])
    (by decide) (by decide) {} fun E => rubi01_04_01Rule034TwoFunctionPowersRewritingFunctionVariables_constants (.realWithHeads E)

theorem rubi01_04_01Rule034TwoFunctionPowersRewritingFunctionVariables_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_01Rule034TwoFunctionPowersRewritingFunctionVariables.heads
    rubi01_04_01Rule034TwoFunctionPowersRewritingFunctionVariables .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_constants (us := ["v", "Fx"]) (F := .app2 .mul
      (.app2 .mul (.pow (.var "v") (.var "m")) (.pow (.app2 .mul (.var "b") (.var "v")) (.var "n")))
      (.var "Fx"))
    (ints := [("I1", .app2 .mul (.pow (.app2 .mul (.var "b") (.var "v"))
        (.app2 .add (.var "m") (.var "n"))) (.var "Fx"))])
    (by decide) (by decide) {} fun E => rubi01_04_01Rule034TwoFunctionPowersRewritingFunctionVariables_constants (.complexWithHeads E)

/-- The powers of `a v` and `b v`, written with square roots. -/
theorem rubi01_04_01Rule035FunctionTimesTwoFunctionPowersRewriting_factor_mul_power [CharZero 𝕜] (L : InterpretationLaws I P) {a b v m n : 𝕜} {k l : ℤ}
    (h₁ : P.powDefined (a * v) m) (h₂ : P.powDefined (b * v) n) (hk : n + 1 * 2⁻¹ = k)
    (hl : m + n = l) :
    (P.powDefined v (m + n) ∧ P.powDefined a (m + 1 * 2⁻¹) ∧ P.powDefined b (n + -1 * 1 * 2⁻¹)) ∧
      (I.rootDefined (a * v) 2 ∧ I.root (a * v) 2 ≠ 0) ∧
      (I.rootDefined (b * v) 2 ∧ I.root (b * v) 2 ≠ 0) ∧
      P.pow a (m + 1 * 2⁻¹) * P.pow b (n + -1 * 1 * 2⁻¹) * I.root (b * v) 2 * (I.root (a * v) 2)⁻¹ *
        P.pow v (m + n) = P.pow (a * v) m * P.pow (b * v) n := by
  have ha := L.pow.ne_zero _ _ h₁
  have hb := L.pow.ne_zero _ _ h₂
  have hv := right_ne_zero_of_mul ha
  have rb := L.root_of_half (b * v) n (k) h₂ (by push_cast; linear_combination hk)
  have ra := L.root_of_half (a * v) m (l - k + 1) h₁ (by push_cast; linear_combination hl - hk)
  have qa := L.shift (v := a * v) (e := m) (r := (I.root (a * v) 2)⁻¹ * (a * v) ^ (l - k + 1)) (-1)
      (l - k + 1) (L.root_pow _ 2⁻¹ ra ha) rfl
    (by push_cast; linear_combination hl - hk) (by rw [L.pow_half _ ha]; simp only [zpow_neg,
        zpow_one])
  have qb := L.shift (v := b * v) (e := n) (r := I.root (b * v) 2 * (b * v) ^ (k - 1)) (1) (k - 1)
      (L.root_pow _ 2⁻¹ rb hb) rfl
    (by push_cast; linear_combination hk) (by rw [L.pow_half _ hb]; simp only [zpow_neg, zpow_one])
  have p1 := L.pow_eq_of_zpow_eq (v := v) (e := m + n) l hv hl rfl
  have p2 := L.pow_eq_of_zpow_eq (v := a) (e := m + 1 * 2⁻¹) (l - k + 1) (left_ne_zero_of_mul ha)
    (by push_cast; linear_combination hl - hk) rfl
  have p3 := L.pow_eq_of_zpow_eq (v := b) (e := n + -1 * 1 * 2⁻¹) (k - 1) (left_ne_zero_of_mul hb)
    (by push_cast; linear_combination hk) rfl
  refine ⟨⟨p1.1, p2.1, p3.1⟩, ⟨ra, L.root_ne_zero ra ha⟩, ⟨rb, L.root_ne_zero rb hb⟩, ?_⟩
  rw [qa.2, qb.2, p1.2, p2.2, p3.2, mul_zpow, mul_zpow, show l = (l - k + 1) + (k - 1) by ring,
    zpow_add₀ hv]
  ring

theorem rubi01_04_01Rule035FunctionTimesTwoFunctionPowersRewritingFunctionVariables_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_01Rule035FunctionTimesTwoFunctionPowersRewritingFunctionVariables.heads
    rubi01_04_01Rule035FunctionTimesTwoFunctionPowersRewritingFunctionVariables .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_04_01Rule035FunctionTimesTwoFunctionPowersRewritingFunctionVariables.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.realWithHeads E
  refine L.reductionHoldsForAllExponents_of_factor_hasDerivAt_zero (x := "x") (cs := rubi01_04_01Rule035FunctionTimesTwoFunctionPowersRewritingFunctionVariables.conditions)
    (F := rubi01_04_01Rule035FunctionTimesTwoFunctionPowersRewritingFunctionVariables.body) (by decide) (by decide) fun env hc t hF => ?_
  simp only [rubi01_04_01Rule035FunctionTimesTwoFunctionPowersRewritingFunctionVariables, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers,
      evalArgumentsWithPowers,
    DefinedWithPowers, DefinedArgumentsWithPowers, Expr.closed, Bool.false_and, Bool.and_true, Bool.true_and,
        Bool.and_false, Bool.false_eq_true,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "m" = m, env "b" = b, env "n" = n at *
  obtain ⟨⟨k, hk⟩, l, hl⟩ := hc
  have at_point := fun w ha hb => rubi01_04_01Rule035FunctionTimesTwoFunctionPowersRewriting_factor_mul_power L (a := a) (b := b)
      (v := E.fn "v" [w])
    ha hb hk hl
  obtain ⟨⟨d1, d2, d3⟩, ⟨d4, d5⟩, ⟨d6, d7⟩, e⟩ := at_point t hF.self_of_nhds.1.2.2 hF.self_of_nhds.2.2
  obtain ⟨⟨hu, hv, -⟩, -⟩ := hF.self_of_nhds
  have not_int : ∀ {p : ℝ} {j : ℤ}, p + 2⁻¹ = j → ¬ ∃ i : ℤ, p = i := by
    rintro p j hj ⟨i, rfl⟩
    have h : (2 * i + 1 : ℝ) = 2 * j := by linarith
    have h' : 2 * i + 1 = 2 * j := by exact_mod_cast h
    omega
  have hn := not_int (p := n) (j := k) (by push_cast; linear_combination hk)
  have hm := not_int (p := m) (j := l - k + 1) (by push_cast; linear_combination hl - hk)
  refine ⟨hasDerivAt_sqrt_mul_inv_sqrt (X := fun w => b * E.fn "v" [w])
    (W := fun w => a * E.fn "v" [w]) (a ^ (m + 1 * 2⁻¹ : ℝ) * b ^ (n + -1 * 1 * 2⁻¹ : ℝ))
        (hF.mono fun w h => ?_), ⟨hu, hv, d1⟩, ⟨⟨⟨d2, d3⟩, hv, d6⟩, ⟨hv, d4⟩, d5⟩,
    by
      simp only [FieldInterpretation.withHeadInterpretation, mul_one, one_mul] at e ⊢
      linear_combination E.fn "u" [t] * e⟩
  have ha := pos_of_rpow_defined h.1.2.2 hm
  have hb := pos_of_rpow_defined h.2.2 hn
  exact ⟨hb, ha, by ring⟩

theorem rubi01_04_01Rule035FunctionTimesTwoFunctionPowersRewritingDifferentiableQuotientFunctionVariables_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads
    rubi01_04_01Rule035FunctionTimesTwoFunctionPowersRewritingDifferentiableQuotientFunctionVariables.heads
    rubi01_04_01Rule035FunctionTimesTwoFunctionPowersRewritingDifferentiableQuotientFunctionVariables .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_04_01Rule035FunctionTimesTwoFunctionPowersRewritingDifferentiableQuotientFunctionVariables.heads,
      OSR.Heads.differentiable], fun E hE => ?_⟩
  have dd := differentiableHeadHasItsMeaning_complex (E := E) (l :=
      rubi01_04_01Rule035FunctionTimesTwoFunctionPowersRewritingDifferentiableQuotientFunctionVariables.heads)
      (by simp [rubi01_04_01Rule035FunctionTimesTwoFunctionPowersRewritingDifferentiableQuotientFunctionVariables.heads]) hE
  have L := InterpretationLaws.complexWithHeads E
  refine L.reductionHoldsForAllExponents_of_factor_hasDerivAt_zero (x := "x")
      (cs := rubi01_04_01Rule035FunctionTimesTwoFunctionPowersRewritingDifferentiableQuotientFunctionVariables.conditions)
    (F := rubi01_04_01Rule035FunctionTimesTwoFunctionPowersRewritingDifferentiableQuotientFunctionVariables.body) (by decide) (by decide) fun env hc t
        hF => ?_
  simp only [rubi01_04_01Rule035FunctionTimesTwoFunctionPowersRewritingDifferentiableQuotientFunctionVariables, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue,
      assignmentWithIntegrals, evalWithPowers, evalArgumentsWithPowers,
    DefinedWithPowers, DefinedArgumentsWithPowers, Expr.closed, Bool.false_and, Bool.and_true, Bool.true_and,
        Bool.and_false, Bool.false_eq_true,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    evalBodies, evalBodiesAsFunctions, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, conditionHoldsWithPowers_pred,
    evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents L.pow, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents L.pow, hasOnlyIntegerLiteralExponents] at hc hF ⊢
  generalize env "a" = a, env "m" = m, env "b" = b, env "n" = n at *
  obtain ⟨⟨k, hk⟩, ⟨l, hl⟩, hd⟩ := hc
  have at_point := fun w ha hb => rubi01_04_01Rule035FunctionTimesTwoFunctionPowersRewriting_factor_mul_power L (a := a) (b := b)
      (v := E.fn "v" [w])
    ha hb hk hl
  obtain ⟨⟨d1, d2, d3⟩, ⟨d4, d5⟩, ⟨d6, d7⟩, e⟩ := at_point t hF.self_of_nhds.1.2.2 hF.self_of_nhds.2.2
  obtain ⟨⟨hu, hv, -⟩, -⟩ := hF.self_of_nhds
  have hd' : ∀ᶠ w in 𝓝 t, DifferentiableAt ℂ (fun w => (b * E.fn "v" [w]) ^ (2⁻¹ : ℂ) *
      ((a * E.fn "v" [w]) ^ (2⁻¹ : ℂ))⁻¹) w :=
    hF.eventually_nhds.mono fun w h => by
      have h' := (dd _).1 hd.2 w (h.mono fun z hz => by
        obtain ⟨-, ⟨ha, ha'⟩, ⟨hb, hb'⟩, -⟩ := at_point z hz.1.2.2 hz.2.2
        exact ⟨⟨hz.2.1, hb⟩, ⟨hz.2.1, ha⟩, -1, FractionalPower.toInt?_neg_one _, fun _ => ha'⟩)
      simpa only [FractionalPower.toInt?_neg_one, zpow_neg_one, FieldInterpretation.withHeadInterpretation,
        FieldInterpretation.complex, ComplexFunctions.sqrt] using h'
  refine ⟨hasDerivAt_cpow_mul_inv_cpow (X := fun w => b * E.fn "v" [w])
    (W := fun w => a * E.fn "v" [w]) (a ^ (m + 1 * 2⁻¹ : ℂ) * b ^ (n + -1 * 1 * 2⁻¹ : ℂ))
        (hF.mono fun w h => ?_)
    (hd'.mono fun w h => by simpa only [mul_assoc] using h.const_mul (a ^ (m + 1 * 2⁻¹ : ℂ) * b ^
        (n + -1 * 1 * 2⁻¹ : ℂ))),
    ⟨hu, hv, d1⟩, ⟨⟨⟨d2, d3⟩, hv, d6⟩, ⟨hv, d4⟩, d5⟩,
    by
      simp only [FieldInterpretation.withHeadInterpretation, mul_one, one_mul] at e ⊢
      linear_combination E.fn "u" [t] * e⟩
  have ha := L.pow.ne_zero _ _ h.1.2.2
  have hb := L.pow.ne_zero _ _ h.2.2
  exact ⟨hb, ha, by ring⟩

/-- The powers of `a v` and `b v`, written with square roots. -/
theorem rubi01_04_01Rule037FunctionTimesTwoFunctionPowersRewriting_factor_mul_power [CharZero 𝕜] (L : InterpretationLaws I P) {a b v m n : 𝕜} {k l : ℤ}
    (h₁ : P.powDefined (a * v) m) (h₂ : P.powDefined (b * v) n) (hk : n + -1 * 1 * 2⁻¹ = k)
    (hl : m + n = l) :
    (P.powDefined v (m + n) ∧ P.powDefined a (m + -1 * 1 * 2⁻¹) ∧ P.powDefined b (n + 1 * 2⁻¹)) ∧
      (I.rootDefined (a * v) 2 ∧ I.root (a * v) 2 ≠ 0) ∧
      (I.rootDefined (b * v) 2 ∧ I.root (b * v) 2 ≠ 0) ∧
      P.pow a (m + -1 * 1 * 2⁻¹) * P.pow b (n + 1 * 2⁻¹) * I.root (a * v) 2 * (I.root (b * v) 2)⁻¹ *
        P.pow v (m + n) = P.pow (a * v) m * P.pow (b * v) n := by
  have ha := L.pow.ne_zero _ _ h₁
  have hb := L.pow.ne_zero _ _ h₂
  have hv := right_ne_zero_of_mul ha
  have rb := L.root_of_half (b * v) n (k + 1) h₂ (by push_cast; linear_combination hk)
  have ra := L.root_of_half (a * v) m (l - k) h₁ (by push_cast; linear_combination hl - hk)
  have qa := L.shift (v := a * v) (e := m) (r := I.root (a * v) 2 * (a * v) ^ (l - k - 1)) (1)
      (l - k - 1) (L.root_pow _ 2⁻¹ ra ha) rfl
    (by push_cast; linear_combination hl - hk) (by rw [L.pow_half _ ha]; simp only [zpow_neg,
        zpow_one])
  have qb := L.shift (v := b * v) (e := n) (r := (I.root (b * v) 2)⁻¹ * (b * v) ^ (k + 1)) (-1)
      (k + 1) (L.root_pow _ 2⁻¹ rb hb) rfl
    (by push_cast; linear_combination hk) (by rw [L.pow_half _ hb]; simp only [zpow_neg, zpow_one])
  have p1 := L.pow_eq_of_zpow_eq (v := v) (e := m + n) l hv hl rfl
  have p2 := L.pow_eq_of_zpow_eq (v := a) (e := m + -1 * 1 * 2⁻¹) (l - k - 1) (left_ne_zero_of_mul ha)
    (by push_cast; linear_combination hl - hk) rfl
  have p3 := L.pow_eq_of_zpow_eq (v := b) (e := n + 1 * 2⁻¹) (k + 1) (left_ne_zero_of_mul hb)
    (by push_cast; linear_combination hk) rfl
  refine ⟨⟨p1.1, p2.1, p3.1⟩, ⟨ra, L.root_ne_zero ra ha⟩, ⟨rb, L.root_ne_zero rb hb⟩, ?_⟩
  rw [qa.2, qb.2, p1.2, p2.2, p3.2, mul_zpow, mul_zpow, show l = (l - k - 1) + (k + 1) by ring,
    zpow_add₀ hv]
  ring

theorem rubi01_04_01Rule037FunctionTimesTwoFunctionPowersRewritingFunctionVariables_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_01Rule037FunctionTimesTwoFunctionPowersRewritingFunctionVariables.heads
    rubi01_04_01Rule037FunctionTimesTwoFunctionPowersRewritingFunctionVariables .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_04_01Rule037FunctionTimesTwoFunctionPowersRewritingFunctionVariables.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.realWithHeads E
  refine L.reductionHoldsForAllExponents_of_factor_hasDerivAt_zero (x := "x") (cs := rubi01_04_01Rule037FunctionTimesTwoFunctionPowersRewritingFunctionVariables.conditions)
    (F := rubi01_04_01Rule037FunctionTimesTwoFunctionPowersRewritingFunctionVariables.body) (by decide) (by decide) fun env hc t hF => ?_
  simp only [rubi01_04_01Rule037FunctionTimesTwoFunctionPowersRewritingFunctionVariables, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers,
      evalArgumentsWithPowers,
    DefinedWithPowers, DefinedArgumentsWithPowers, Expr.closed, Bool.false_and, Bool.and_true, Bool.true_and,
        Bool.and_false, Bool.false_eq_true,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "m" = m, env "b" = b, env "n" = n at *
  obtain ⟨⟨k, hk⟩, l, hl⟩ := hc
  have at_point := fun w ha hb => rubi01_04_01Rule037FunctionTimesTwoFunctionPowersRewriting_factor_mul_power L (a := a) (b := b)
      (v := E.fn "v" [w])
    ha hb hk hl
  obtain ⟨⟨d1, d2, d3⟩, ⟨d4, d5⟩, ⟨d6, d7⟩, e⟩ := at_point t hF.self_of_nhds.1.2.2 hF.self_of_nhds.2.2
  obtain ⟨⟨hu, hv, -⟩, -⟩ := hF.self_of_nhds
  have not_int : ∀ {p : ℝ} {j : ℤ}, p + 2⁻¹ = j → ¬ ∃ i : ℤ, p = i := by
    rintro p j hj ⟨i, rfl⟩
    have h : (2 * i + 1 : ℝ) = 2 * j := by linarith
    have h' : 2 * i + 1 = 2 * j := by exact_mod_cast h
    omega
  have hn := not_int (p := n) (j := k + 1) (by push_cast; linear_combination hk)
  have hm := not_int (p := m) (j := l - k) (by push_cast; linear_combination hl - hk)
  refine ⟨hasDerivAt_sqrt_mul_inv_sqrt (X := fun w => a * E.fn "v" [w])
    (W := fun w => b * E.fn "v" [w]) (a ^ (m + -1 * 1 * 2⁻¹ : ℝ) * b ^ (n + 1 * 2⁻¹ : ℝ))
        (hF.mono fun w h => ?_), ⟨hu, hv, d1⟩, ⟨⟨⟨d2, d3⟩, hv, d4⟩, ⟨hv, d6⟩, d7⟩,
    by
      simp only [FieldInterpretation.withHeadInterpretation, mul_one, one_mul] at e ⊢
      linear_combination E.fn "u" [t] * e⟩
  have ha := pos_of_rpow_defined h.1.2.2 hm
  have hb := pos_of_rpow_defined h.2.2 hn
  exact ⟨ha, hb, by ring⟩

theorem rubi01_04_01Rule037FunctionTimesTwoFunctionPowersRewritingDifferentiableQuotientFunctionVariables_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads
    rubi01_04_01Rule037FunctionTimesTwoFunctionPowersRewritingDifferentiableQuotientFunctionVariables.heads
    rubi01_04_01Rule037FunctionTimesTwoFunctionPowersRewritingDifferentiableQuotientFunctionVariables .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_04_01Rule037FunctionTimesTwoFunctionPowersRewritingDifferentiableQuotientFunctionVariables.heads,
      OSR.Heads.differentiable], fun E hE => ?_⟩
  have dd := differentiableHeadHasItsMeaning_complex (E := E) (l :=
      rubi01_04_01Rule037FunctionTimesTwoFunctionPowersRewritingDifferentiableQuotientFunctionVariables.heads)
      (by simp [rubi01_04_01Rule037FunctionTimesTwoFunctionPowersRewritingDifferentiableQuotientFunctionVariables.heads]) hE
  have L := InterpretationLaws.complexWithHeads E
  refine L.reductionHoldsForAllExponents_of_factor_hasDerivAt_zero (x := "x")
      (cs := rubi01_04_01Rule037FunctionTimesTwoFunctionPowersRewritingDifferentiableQuotientFunctionVariables.conditions)
    (F := rubi01_04_01Rule037FunctionTimesTwoFunctionPowersRewritingDifferentiableQuotientFunctionVariables.body) (by decide) (by decide) fun env hc t
        hF => ?_
  simp only [rubi01_04_01Rule037FunctionTimesTwoFunctionPowersRewritingDifferentiableQuotientFunctionVariables, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue,
      assignmentWithIntegrals, evalWithPowers, evalArgumentsWithPowers,
    DefinedWithPowers, DefinedArgumentsWithPowers, Expr.closed, Bool.false_and, Bool.and_true, Bool.true_and,
        Bool.and_false, Bool.false_eq_true,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    evalBodies, evalBodiesAsFunctions, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, conditionHoldsWithPowers_pred,
    evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents L.pow, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents L.pow, hasOnlyIntegerLiteralExponents] at hc hF ⊢
  generalize env "a" = a, env "m" = m, env "b" = b, env "n" = n at *
  obtain ⟨⟨k, hk⟩, ⟨l, hl⟩, hd⟩ := hc
  have at_point := fun w ha hb => rubi01_04_01Rule037FunctionTimesTwoFunctionPowersRewriting_factor_mul_power L (a := a) (b := b)
      (v := E.fn "v" [w])
    ha hb hk hl
  obtain ⟨⟨d1, d2, d3⟩, ⟨d4, d5⟩, ⟨d6, d7⟩, e⟩ := at_point t hF.self_of_nhds.1.2.2 hF.self_of_nhds.2.2
  obtain ⟨⟨hu, hv, -⟩, -⟩ := hF.self_of_nhds
  have hd' : ∀ᶠ w in 𝓝 t, DifferentiableAt ℂ (fun w => (a * E.fn "v" [w]) ^ (2⁻¹ : ℂ) *
      ((b * E.fn "v" [w]) ^ (2⁻¹ : ℂ))⁻¹) w :=
    hF.eventually_nhds.mono fun w h => by
      have h' := (dd _).1 hd.2 w (h.mono fun z hz => by
        obtain ⟨-, ⟨ha, ha'⟩, ⟨hb, hb'⟩, -⟩ := at_point z hz.1.2.2 hz.2.2
        exact ⟨⟨hz.2.1, ha⟩, ⟨hz.2.1, hb⟩, -1, FractionalPower.toInt?_neg_one _, fun _ => hb'⟩)
      simpa only [FractionalPower.toInt?_neg_one, zpow_neg_one, FieldInterpretation.withHeadInterpretation,
        FieldInterpretation.complex, ComplexFunctions.sqrt] using h'
  refine ⟨hasDerivAt_cpow_mul_inv_cpow (X := fun w => a * E.fn "v" [w])
    (W := fun w => b * E.fn "v" [w]) (a ^ (m + -1 * 1 * 2⁻¹ : ℂ) * b ^ (n + 1 * 2⁻¹ : ℂ))
        (hF.mono fun w h => ?_)
    (hd'.mono fun w h => by simpa only [mul_assoc] using h.const_mul (a ^ (m + -1 * 1 * 2⁻¹ : ℂ) * b
        ^ (n + 1 * 2⁻¹ : ℂ))),
    ⟨hu, hv, d1⟩, ⟨⟨⟨d2, d3⟩, hv, d4⟩, ⟨hv, d6⟩, d7⟩,
    by
      simp only [FieldInterpretation.withHeadInterpretation, mul_one, one_mul] at e ⊢
      linear_combination E.fn "u" [t] * e⟩
  have ha := L.pow.ne_zero _ _ h.1.2.2
  have hb := L.pow.ne_zero _ _ h.2.2
  exact ⟨ha, hb, by ring⟩

/-- `a^(m+n) (b v)^n / (a v)^n v^(m+n) = (a v)^m (b v)^n`. -/
theorem rubi01_04_01Rule039FunctionTimesTwoFunctionPowersRewriting_factor_mul_power [CharZero 𝕜] (L : InterpretationLaws I P) {a b v m n : 𝕜} {l : ℤ}
    (h₁ : P.powDefined (a * v) m) (h₂ : P.powDefined (b * v) n) (hl : m + n = l) :
    (P.powDefined v (m + n) ∧ P.powDefined a (m + n) ∧ P.powDefined (a * v) n) ∧
      P.pow a (m + n) * P.pow (b * v) n * (P.pow (a * v) n)⁻¹ * P.pow v (m + n) =
        P.pow (a * v) m * P.pow (b * v) n := by
  have ha := L.pow.ne_zero _ _ h₁
  have p1 := L.pow_eq_of_zpow_eq (v := v) (e := m + n) l (right_ne_zero_of_mul ha) hl rfl
  have p2 := L.pow_eq_of_zpow_eq (v := a) (e := m + n) l (left_ne_zero_of_mul ha) hl rfl
  have p3 := L.shift (v := a * v) (e := n) (r := (P.pow (a * v) m)⁻¹ * (a * v) ^ l) (-1) l h₁ rfl
    (by push_cast; linear_combination hl) (by simp only [zpow_neg, zpow_one])
  refine ⟨⟨p1.1, p2.1, p3.1⟩, ?_⟩
  have h3 := L.pow_ne h₁
  have h4 := zpow_ne_zero l (left_ne_zero_of_mul ha)
  have h5 := zpow_ne_zero l (right_ne_zero_of_mul ha)
  rw [p1.2, p2.2, p3.2, mul_zpow]
  field_simp

theorem rubi01_04_01Rule039FunctionTimesTwoFunctionPowersRewritingFunctionVariables_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_01Rule039FunctionTimesTwoFunctionPowersRewritingFunctionVariables.heads
    rubi01_04_01Rule039FunctionTimesTwoFunctionPowersRewritingFunctionVariables .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_04_01Rule039FunctionTimesTwoFunctionPowersRewritingFunctionVariables.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.realWithHeads E
  refine L.reductionHoldsForAllExponents_of_factor_hasDerivAt_zero (x := "x") (cs := rubi01_04_01Rule039FunctionTimesTwoFunctionPowersRewritingFunctionVariables.conditions)
    (F := rubi01_04_01Rule039FunctionTimesTwoFunctionPowersRewritingFunctionVariables.body) (by decide) (by decide) fun env hc t hF => ?_
  simp only [rubi01_04_01Rule039FunctionTimesTwoFunctionPowersRewritingFunctionVariables, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers,
      evalArgumentsWithPowers,
    DefinedWithPowers, DefinedArgumentsWithPowers, Expr.closed, Bool.false_and, Bool.and_true, Bool.true_and,
        Bool.and_false, Bool.false_eq_true,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "m" = m, env "b" = b, env "n" = n at *
  obtain ⟨l, hl⟩ := hc
  have at_point := fun w ha hb => rubi01_04_01Rule039FunctionTimesTwoFunctionPowersRewriting_factor_mul_power L (a := a) (b := b)
    (v := E.fn "v" [w]) ha hb hl
  obtain ⟨⟨d1, d2, d3⟩, e⟩ := at_point t hF.self_of_nhds.1.2.2 hF.self_of_nhds.2.2
  obtain ⟨⟨hu, hv, -⟩, -, h2⟩ := hF.self_of_nhds
  refine ⟨hasDerivAt_rpow_mul_inv_rpow (X := fun w => b * E.fn "v" [w])
    (W := fun w => a * E.fn "v" [w]) (a ^ (m + n)) (hF.mono fun w h => ?_), ⟨hu, hv, d1⟩,
    ⟨⟨d2, hv, h2⟩, ⟨hv, d3⟩, L.pow_ne d3⟩, by
      simp only [FieldInterpretation.withHeadInterpretation, mul_one, one_mul] at e ⊢
      linear_combination E.fn "u" [t] * e⟩
  exact ⟨h.2.2, (at_point w h.1.2.2 h.2.2).1.2.2, by ring⟩

theorem rubi01_04_01Rule006FunctionTimesLinearPowerUnevaluatedFunctionVariables_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_01Rule006FunctionTimesLinearPowerUnevaluatedFunctionVariables.heads
    rubi01_04_01Rule006FunctionTimesLinearPowerUnevaluatedFunctionVariables .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_function_rewriting {}

theorem rubi01_04_01Rule006FunctionTimesLinearPowerUnevaluatedFunctionVariables_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_01Rule006FunctionTimesLinearPowerUnevaluatedFunctionVariables.heads
    rubi01_04_01Rule006FunctionTimesLinearPowerUnevaluatedFunctionVariables .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_function_rewriting {}

theorem rubi01_04_01Rule078FunctionTimesQuadraticBinomialPowerUnevaluatedFunctionVariables_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_01Rule078FunctionTimesQuadraticBinomialPowerUnevaluatedFunctionVariables.heads
    rubi01_04_01Rule078FunctionTimesQuadraticBinomialPowerUnevaluatedFunctionVariables .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_of_function_rewriting {}

theorem rubi01_04_01Rule078FunctionTimesQuadraticBinomialPowerUnevaluatedFunctionVariables_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_01Rule078FunctionTimesQuadraticBinomialPowerUnevaluatedFunctionVariables.heads
    rubi01_04_01Rule078FunctionTimesQuadraticBinomialPowerUnevaluatedFunctionVariables .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_function_rewriting {}

end OSR.Rubi
