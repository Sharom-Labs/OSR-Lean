module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_04.StatedRules001To012WithPowersOfLinearInArccotOrArctan
public import OSR.Rubi.Chapter05.Section05_03_04.StatedRules007To163AndUnreleasedRules148To161
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter05.Section05_03_04.ProofsRules113To114AndUnreleasedRules154To155OfXPowerAndQuadraticBinomialPowerByParts
import OSR.Toolkit.CutResultLaws
import OSR.Toolkit.Nonconstant
import OSR.Toolkit.SharedIntegrals
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # Rubi section 5.3.4: powers of `a + b arctan(c x)` by parts, over ℝ and, off the branch cuts, over ℂ

The other factor is `(f x)^m (d + e x)^q` with any antiderivative, or `1/(x (d + e x))` with a logarithm. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi05_03_04Rule009XPowerTimesLinearPowerTimesPowerOfLinearInArctanByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ac : ArctanDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi05_03_04Rule009XPowerTimesLinearPowerTimesPowerOfLinearInArctanByParts.conditions rubi05_03_04Rule009XPowerTimesLinearPowerTimesPowerOfLinearInArctanByParts.body rubi05_03_04Rule009XPowerTimesLinearPowerTimesPowerOfLinearInArctanByParts.result rubi05_03_04Rule009XPowerTimesLinearPowerTimesPowerOfLinearInArctanByParts.integrals := by
  refine L.shared_integral_reduction_holds (V := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p")))
    (V' := derivative% {rubi05_03_04Rule009XPowerTimesLinearPowerTimesPowerOfLinearInArctanByParts with
      result := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "p")) (.var "I2"))))
    (T' := derivative% {rubi05_03_04Rule009XPowerTimesLinearPowerTimesPowerOfLinearInArctanByParts with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "p")) (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi05_03_04Rule009XPowerTimesLinearPowerTimesPowerOfLinearInArctanByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, mul_one, IsEmpty.forall_iff, IsDifferentiableTerm,
    Expr.varList, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have d0 : P.powDefined (env "a" + (env "b" * I.arctan (env "c" * x))) (env "p") := by tauto
  have n0 := L.pow.ne_zero _ _ d0
  have m0 := L.alg.ne_zero _ _ d0
  have t0 := L.pow.shift_defined _ _ (-1) d0
  have r0 : P.pow (env "a" + (env "b" * I.arctan (env "c" * x))) (env "p" + -1) = P.pow (env "a" + (env "b" * I.arctan (env "c" * x))) (env "p") * (env "a" + (env "b" * I.arctan (env "c" * x)))⁻¹ := by
    have := L.pow.pow_eq_pow_mul_zpow (-1) n0 (rfl : (env "p" + ((-1 : ℤ) : 𝕜)) = env "p" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t0
  have l0 : I.arctanDefined (env "c" * x) := by tauto
  have z0 : 1 + (env "c" * x) ^ 2 ≠ 0 := ac.ne _ l0
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.arctan ac l0 rfl
  have e0 : 1 + (env "c" * x) ^ 2 = 1 + env "c" ^ 2 * x ^ 2 := by ring
  have g0 : 1 + env "c" ^ 2 * x ^ 2 ≠ 0 := fun h => z0 (e0.trans h)
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1

theorem rubi05_03_04Rule009XPowerTimesLinearPowerTimesPowerOfLinearInArctanByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule009XPowerTimesLinearPowerTimesPowerOfLinearInArctanByParts.heads rubi05_03_04Rule009XPowerTimesLinearPowerTimesPowerOfLinearInArctanByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule009XPowerTimesLinearPowerTimesPowerOfLinearInArctanByParts.heads], fun E _ => rubi05_03_04Rule009XPowerTimesLinearPowerTimesPowerOfLinearInArctanByParts_holds_of_laws (.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cut of the arctangent. -/
theorem rubi05_03_04Rule009XPowerTimesLinearPowerTimesPowerOfLinearInArctanByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule009XPowerTimesLinearPowerTimesPowerOfLinearInArctanByParts.heads rubi05_03_04Rule009XPowerTimesLinearPowerTimesPowerOfLinearInArctanByParts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule009XPowerTimesLinearPowerTimesPowerOfLinearInArctanByParts.heads]) (fun _ _ => Section05_03_04.branchCutsAreThin_arctan _)
    fun E _ => rubi05_03_04Rule009XPowerTimesLinearPowerTimesPowerOfLinearInArctanByParts_holds_of_laws (.complex_away_from_log_cut E) (ArctanDerivativeLaws.complex_away_from_log_cut E)

theorem rubi05_03_04UnreleasedRule150XPowerTimesLinearPowerTimesPowerOfLinearInArctanByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ac : ArctanDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi05_03_04UnreleasedRule150XPowerTimesLinearPowerTimesPowerOfLinearInArctanByParts.conditions rubi05_03_04UnreleasedRule150XPowerTimesLinearPowerTimesPowerOfLinearInArctanByParts.body rubi05_03_04UnreleasedRule150XPowerTimesLinearPowerTimesPowerOfLinearInArctanByParts.result rubi05_03_04UnreleasedRule150XPowerTimesLinearPowerTimesPowerOfLinearInArctanByParts.integrals := by
  refine L.shared_integral_reduction_holds (V := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p")))
    (V' := derivative% {rubi05_03_04UnreleasedRule150XPowerTimesLinearPowerTimesPowerOfLinearInArctanByParts with
      result := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "p")) (.var "I2")))
    (T' := derivative% {rubi05_03_04UnreleasedRule150XPowerTimesLinearPowerTimesPowerOfLinearInArctanByParts with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "p")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi05_03_04UnreleasedRule150XPowerTimesLinearPowerTimesPowerOfLinearInArctanByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, mul_one, IsEmpty.forall_iff, IsDifferentiableTerm,
    Expr.varList, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have d0 : P.powDefined (env "a" + (env "b" * I.arctan (env "c" * x))) (env "p") := by tauto
  have n0 := L.pow.ne_zero _ _ d0
  have m0 := L.alg.ne_zero _ _ d0
  have t0 := L.pow.shift_defined _ _ (-1) d0
  have r0 : P.pow (env "a" + (env "b" * I.arctan (env "c" * x))) (env "p" + -1) = P.pow (env "a" + (env "b" * I.arctan (env "c" * x))) (env "p") * (env "a" + (env "b" * I.arctan (env "c" * x)))⁻¹ := by
    have := L.pow.pow_eq_pow_mul_zpow (-1) n0 (rfl : (env "p" + ((-1 : ℤ) : 𝕜)) = env "p" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t0
  have l0 : I.arctanDefined (env "c" * x) := by tauto
  have z0 : 1 + (env "c" * x) ^ 2 ≠ 0 := ac.ne _ l0
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.arctan ac l0 rfl
  have e0 : 1 + (env "c" * x) ^ 2 = 1 + env "c" ^ 2 * x ^ 2 := by ring
  have g0 : 1 + env "c" ^ 2 * x ^ 2 ≠ 0 := fun h => z0 (e0.trans h)
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1

theorem rubi05_03_04UnreleasedRule150XPowerTimesLinearPowerTimesPowerOfLinearInArctanByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04UnreleasedRule150XPowerTimesLinearPowerTimesPowerOfLinearInArctanByParts.heads rubi05_03_04UnreleasedRule150XPowerTimesLinearPowerTimesPowerOfLinearInArctanByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04UnreleasedRule150XPowerTimesLinearPowerTimesPowerOfLinearInArctanByParts.heads], fun E _ => rubi05_03_04UnreleasedRule150XPowerTimesLinearPowerTimesPowerOfLinearInArctanByParts_holds_of_laws (.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cut of the arctangent. -/
theorem rubi05_03_04UnreleasedRule150XPowerTimesLinearPowerTimesPowerOfLinearInArctanByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04UnreleasedRule150XPowerTimesLinearPowerTimesPowerOfLinearInArctanByParts.heads rubi05_03_04UnreleasedRule150XPowerTimesLinearPowerTimesPowerOfLinearInArctanByParts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04UnreleasedRule150XPowerTimesLinearPowerTimesPowerOfLinearInArctanByParts.heads]) (fun _ _ => Section05_03_04.branchCutsAreThin_arctan _)
    fun E _ => rubi05_03_04UnreleasedRule150XPowerTimesLinearPowerTimesPowerOfLinearInArctanByParts_holds_of_laws (.complex_away_from_log_cut E) (ArctanDerivativeLaws.complex_away_from_log_cut E)

theorem rubi05_03_04Rule010XPowerTimesLinearPowerTimesPowerOfLinearInArccotByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ac : ArctanDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi05_03_04Rule010XPowerTimesLinearPowerTimesPowerOfLinearInArccotByParts.conditions rubi05_03_04Rule010XPowerTimesLinearPowerTimesPowerOfLinearInArccotByParts.body rubi05_03_04Rule010XPowerTimesLinearPowerTimesPowerOfLinearInArccotByParts.result rubi05_03_04Rule010XPowerTimesLinearPowerTimesPowerOfLinearInArccotByParts.integrals := by
  refine L.shared_integral_reduction_holds (V := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")))
    (V' := derivative% {rubi05_03_04Rule010XPowerTimesLinearPowerTimesPowerOfLinearInArccotByParts with
      result := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "p")) (.var "I2")))
    (T' := derivative% {rubi05_03_04Rule010XPowerTimesLinearPowerTimesPowerOfLinearInArccotByParts with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "p")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi05_03_04Rule010XPowerTimesLinearPowerTimesPowerOfLinearInArccotByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, mul_one, IsEmpty.forall_iff, IsDifferentiableTerm,
    Expr.varList, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have d0 : P.powDefined (env "a" + (env "b" * I.arctan ((env "c" * x)⁻¹))) (env "p") := by tauto
  have n0 := L.pow.ne_zero _ _ d0
  have m0 := L.alg.ne_zero _ _ d0
  have t0 := L.pow.shift_defined _ _ (-1) d0
  have r0 : P.pow (env "a" + (env "b" * I.arctan ((env "c" * x)⁻¹))) (env "p" + -1) = P.pow (env "a" + (env "b" * I.arctan ((env "c" * x)⁻¹))) (env "p") * (env "a" + (env "b" * I.arctan ((env "c" * x)⁻¹)))⁻¹ := by
    have := L.pow.pow_eq_pow_mul_zpow (-1) n0 (rfl : (env "p" + ((-1 : ℤ) : 𝕜)) = env "p" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t0
  have l0 : I.arctanDefined ((env "c" * x)⁻¹) := by tauto
  have z0 : 1 + ((env "c" * x)⁻¹) ^ 2 ≠ 0 := ac.ne _ l0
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
  all_goals first | assumption | tauto | ring1 | (simp only [r0, e0]; field_simp; ring1)

theorem rubi05_03_04Rule010XPowerTimesLinearPowerTimesPowerOfLinearInArccotByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule010XPowerTimesLinearPowerTimesPowerOfLinearInArccotByParts.heads rubi05_03_04Rule010XPowerTimesLinearPowerTimesPowerOfLinearInArccotByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule010XPowerTimesLinearPowerTimesPowerOfLinearInArccotByParts.heads], fun E _ => rubi05_03_04Rule010XPowerTimesLinearPowerTimesPowerOfLinearInArccotByParts_holds_of_laws (.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cut of the arctangent. -/
theorem rubi05_03_04Rule010XPowerTimesLinearPowerTimesPowerOfLinearInArccotByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule010XPowerTimesLinearPowerTimesPowerOfLinearInArccotByParts.heads rubi05_03_04Rule010XPowerTimesLinearPowerTimesPowerOfLinearInArccotByParts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule010XPowerTimesLinearPowerTimesPowerOfLinearInArccotByParts.heads]) (fun _ _ => Section05_03_04.branchCutsAreThin_arccot (by decide))
    fun E _ => rubi05_03_04Rule010XPowerTimesLinearPowerTimesPowerOfLinearInArccotByParts_holds_of_laws (.complex_away_from_log_cut E) (ArctanDerivativeLaws.complex_away_from_log_cut E)

theorem rubi05_03_04UnreleasedRule151XPowerTimesLinearPowerTimesPowerOfLinearInArccotByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ac : ArctanDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi05_03_04UnreleasedRule151XPowerTimesLinearPowerTimesPowerOfLinearInArccotByParts.conditions rubi05_03_04UnreleasedRule151XPowerTimesLinearPowerTimesPowerOfLinearInArccotByParts.body rubi05_03_04UnreleasedRule151XPowerTimesLinearPowerTimesPowerOfLinearInArccotByParts.result rubi05_03_04UnreleasedRule151XPowerTimesLinearPowerTimesPowerOfLinearInArccotByParts.integrals := by
  refine L.shared_integral_reduction_holds (V := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")))
    (V' := derivative% {rubi05_03_04UnreleasedRule151XPowerTimesLinearPowerTimesPowerOfLinearInArccotByParts with
      result := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "p")) (.var "I2")))
    (T' := derivative% {rubi05_03_04UnreleasedRule151XPowerTimesLinearPowerTimesPowerOfLinearInArccotByParts with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "p")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi05_03_04UnreleasedRule151XPowerTimesLinearPowerTimesPowerOfLinearInArccotByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, mul_one, IsEmpty.forall_iff, IsDifferentiableTerm,
    Expr.varList, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have d0 : P.powDefined (env "a" + (env "b" * I.arctan ((env "c" * x)⁻¹))) (env "p") := by tauto
  have n0 := L.pow.ne_zero _ _ d0
  have m0 := L.alg.ne_zero _ _ d0
  have t0 := L.pow.shift_defined _ _ (-1) d0
  have r0 : P.pow (env "a" + (env "b" * I.arctan ((env "c" * x)⁻¹))) (env "p" + -1) = P.pow (env "a" + (env "b" * I.arctan ((env "c" * x)⁻¹))) (env "p") * (env "a" + (env "b" * I.arctan ((env "c" * x)⁻¹)))⁻¹ := by
    have := L.pow.pow_eq_pow_mul_zpow (-1) n0 (rfl : (env "p" + ((-1 : ℤ) : 𝕜)) = env "p" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t0
  have l0 : I.arctanDefined ((env "c" * x)⁻¹) := by tauto
  have z0 : 1 + ((env "c" * x)⁻¹) ^ 2 ≠ 0 := ac.ne _ l0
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
  all_goals first | assumption | tauto | ring1 | (simp only [r0, e0]; field_simp; ring1)

theorem rubi05_03_04UnreleasedRule151XPowerTimesLinearPowerTimesPowerOfLinearInArccotByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04UnreleasedRule151XPowerTimesLinearPowerTimesPowerOfLinearInArccotByParts.heads rubi05_03_04UnreleasedRule151XPowerTimesLinearPowerTimesPowerOfLinearInArccotByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04UnreleasedRule151XPowerTimesLinearPowerTimesPowerOfLinearInArccotByParts.heads], fun E _ => rubi05_03_04UnreleasedRule151XPowerTimesLinearPowerTimesPowerOfLinearInArccotByParts_holds_of_laws (.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cut of the arctangent. -/
theorem rubi05_03_04UnreleasedRule151XPowerTimesLinearPowerTimesPowerOfLinearInArccotByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04UnreleasedRule151XPowerTimesLinearPowerTimesPowerOfLinearInArccotByParts.heads rubi05_03_04UnreleasedRule151XPowerTimesLinearPowerTimesPowerOfLinearInArccotByParts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04UnreleasedRule151XPowerTimesLinearPowerTimesPowerOfLinearInArccotByParts.heads]) (fun _ _ => Section05_03_04.branchCutsAreThin_arccot (by decide))
    fun E _ => rubi05_03_04UnreleasedRule151XPowerTimesLinearPowerTimesPowerOfLinearInArccotByParts_holds_of_laws (.complex_away_from_log_cut E) (ArctanDerivativeLaws.complex_away_from_log_cut E)

theorem Section05_03_04.hasDerivAt_const_mul_id (c t : 𝕜) : HasDerivAt (fun v => c * v) c t := by
  simpa using (hasDerivAt_id' t).const_mul c

/-- The derivative of `(a + b arctan w)^p`. -/
theorem Section05_03_04.hasDerivAt_add_mul_arctan_pow (L : InterpretationLaws I P) (A : ArctanDerivativeLaws I) {w : 𝕜 → 𝕜} {w' a b p t : 𝕜} (hw : HasDerivAt w w' t)
    (hA : I.arctanDefined (w t)) (hP : P.powDefined (a + b * I.arctan (w t)) p) :
    P.powDefined (a + b * I.arctan (w t)) (p + -1) ∧ 1 + w t ^ 2 ≠ 0 ∧
      HasDerivAt (fun v => P.pow (a + b * I.arctan (w v)) p)
        (p * P.pow (a + b * I.arctan (w t)) (p + -1) * (b * ((1 + w t ^ 2)⁻¹ * w'))) t := by
  refine ⟨by simpa using L.pow.shift_defined _ _ (-1) hP, A.ne _ hA, L.hasDerivAt_pow_comp ?_ (.inr hP)⟩
  exact (((A.arctan _ hA).comp t hw).const_mul b).const_add a

/-- The logarithmic derivative of `2 - 2/(1 + e x/d) = 2 e x/(d + e x)`. -/
theorem Section05_03_04.hasDerivAt_two_sub_two_div_one_add [CharZero 𝕜] {d e t : 𝕜} (d0 : d ≠ 0) (h : d + e * t ≠ 0) (t0 : t ≠ 0) (e0 : e ≠ 0) :
    1 + e * t * d⁻¹ ≠ 0 ∧ 2 * e * d * ((d + e * t) ^ 2)⁻¹ ≠ 0 ∧
      HasDerivAt (fun v => 2 + -2 * (1 + e * v * d⁻¹)⁻¹) (2 * e * d * ((d + e * t) ^ 2)⁻¹) t ∧
        (2 + -2 * (1 + e * t * d⁻¹)⁻¹)⁻¹ * (2 * e * d * ((d + e * t) ^ 2)⁻¹) = d * (t * (d + e * t))⁻¹ := by
  have h1 : 1 + e * t * d⁻¹ = (d + e * t) * d⁻¹ := by field_simp
  have h2 : 1 + e * t * d⁻¹ ≠ 0 := h1 ▸ mul_ne_zero h (inv_ne_zero d0)
  have h3 : 2 + -2 * (1 + e * t * d⁻¹)⁻¹ = 2 * (e * t) * (d + e * t)⁻¹ := by
    rw [h1]
    field_simp
    ring
  have hd : HasDerivAt (fun v => 1 + e * v * d⁻¹) (e * 1 * d⁻¹) t :=
    ((((hasDerivAt_id' t).const_mul e).mul_const d⁻¹).const_add 1)
  refine ⟨h2, by simp [e0, d0, h], (((hd.fun_inv h2).const_mul (-2)).const_add 2).congr_deriv ?_, ?_⟩
  · rw [h1]
    field_simp
  · rw [h3]
    field_simp

theorem rubi05_03_04Rule003PowerOfLinearInArctanOverProductOfXAndLinearReduction_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x" rubi05_03_04Rule003PowerOfLinearInArctanOverProductOfXAndLinearReduction.conditions
    rubi05_03_04Rule003PowerOfLinearInArctanOverProductOfXAndLinearReduction.body rubi05_03_04Rule003PowerOfLinearInArctanOverProductOfXAndLinearReduction.offCutComplex :=
  branchCutsAreThin_cons_of_deriv (fun env _ => Section05_03_04.branchCutsAreThin_arctan _ env (by simp)) fun env hc t hF => by
    simp only [rubi05_03_04Rule003PowerOfLinearInArctanOverProductOfXAndLinearReduction] at hc hF ⊢
    read_rule at hc hF ⊢
    obtain ⟨d0, e0⟩ := hc
    have key : ∀ᶠ v in 𝓝 t, v ≠ 0 ∧ env "d" + env "e" * v ≠ 0 := hF.mono fun v hv => by
      have h1 : ¬v * (env "d" + env "e" * v) = 0 := by tauto
      exact ⟨left_ne_zero_of_mul h1, right_ne_zero_of_mul h1⟩
    refine ⟨fun v => 2 * env "e" * env "d" * ((env "d" + env "e" * v) ^ 2)⁻¹, key.mono fun v hv => ?_⟩
    obtain ⟨h1, h2, h3, -⟩ := Section05_03_04.hasDerivAt_two_sub_two_div_one_add d0 hv.2 hv.1 e0
    exact ⟨⟨d0, h1⟩, h3, h2⟩

/-- Off the branch cuts of the arctangent and of the logarithm in the result. -/
theorem rubi05_03_04Rule003PowerOfLinearInArctanOverProductOfXAndLinearReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule003PowerOfLinearInArctanOverProductOfXAndLinearReduction.heads rubi05_03_04Rule003PowerOfLinearInArctanOverProductOfXAndLinearReduction .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_one_integral_near_point (n := "I1") (by decide) rfl (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule003PowerOfLinearInArctanOverProductOfXAndLinearReduction.heads])
    (fun E _ => rubi05_03_04Rule003PowerOfLinearInArctanOverProductOfXAndLinearReduction_branch_cuts_thin_complex E) fun E _ env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi05_03_04Rule003PowerOfLinearInArctanOverProductOfXAndLinearReduction, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht ⊢
  read_rule at hc ht ⊢
  have L := InterpretationLaws.complex_away_from_log_cut E
  have A := ArctanDerivativeLaws.complex_away_from_log_cut E
  obtain ⟨d0, e0⟩ := hc
  obtain ⟨⟨⟨hA, hP⟩, h1⟩, hS, -⟩ := ht
  have t0 := left_ne_zero_of_mul h1
  have u0 := right_ne_zero_of_mul h1
  have hw := Section05_03_04.hasDerivAt_const_mul_id (env "c") t
  obtain ⟨g1, g2, g3⟩ := Section05_03_04.hasDerivAt_add_mul_arctan_pow L A hw hA (a := env "a") (b := env "b") (p := env "p") hP
  obtain ⟨k1, -, k3, k4⟩ := Section05_03_04.hasDerivAt_two_sub_two_div_one_add d0 u0 t0 e0
  have hl := (IsLogarithmOn.complex_away_from_log_cut E).comp k3 hS
  rw [k4] at hl
  have sW : (complexAwayFromLogCut E).lnDefined (2 + -2 * (1 + env "e" * t * (env "d")⁻¹)⁻¹) := hS
  have e1 : 1 + (env "c" * t) ^ 2 = 1 + env "c" ^ 2 * t ^ 2 := by ring
  have g4 : 1 + env "c" ^ 2 * t ^ 2 ≠ 0 := e1 ▸ g2
  have m2 : (-1 : ℂ) * 2 = -2 := by norm_num
  simp only [mul_one, m2]
  refine ⟨_, fun _ => -1 * env "b" * env "c" * env "p" * (env "d")⁻¹, _, fun v z => rfl, (g3.fun_mul hl).mul_const (env "d")⁻¹,
    hasDerivAt_const _ _, by tauto, by tauto, ?_⟩
  beta_reduce
  rw [e1]
  field_simp
  ring

theorem rubi05_03_04Rule004PowerOfLinearInArccotOverProductOfXAndLinearReduction_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x" rubi05_03_04Rule004PowerOfLinearInArccotOverProductOfXAndLinearReduction.conditions
    rubi05_03_04Rule004PowerOfLinearInArccotOverProductOfXAndLinearReduction.body rubi05_03_04Rule004PowerOfLinearInArccotOverProductOfXAndLinearReduction.offCutComplex :=
  branchCutsAreThin_cons_of_deriv (fun env _ => Section05_03_04.branchCutsAreThin_arccot (by decide) env (by simp)) fun env hc t hF => by
    simp only [rubi05_03_04Rule004PowerOfLinearInArccotOverProductOfXAndLinearReduction] at hc hF ⊢
    read_rule at hc hF ⊢
    obtain ⟨d0, e0⟩ := hc
    have key : ∀ᶠ v in 𝓝 t, v ≠ 0 ∧ env "d" + env "e" * v ≠ 0 := hF.mono fun v hv => by
      have h1 : ¬v * (env "d" + env "e" * v) = 0 := by tauto
      exact ⟨left_ne_zero_of_mul h1, right_ne_zero_of_mul h1⟩
    refine ⟨fun v => 2 * env "e" * env "d" * ((env "d" + env "e" * v) ^ 2)⁻¹, key.mono fun v hv => ?_⟩
    obtain ⟨h1, h2, h3, -⟩ := Section05_03_04.hasDerivAt_two_sub_two_div_one_add d0 hv.2 hv.1 e0
    exact ⟨⟨d0, h1⟩, h3, h2⟩

/-- Off the branch cuts of the arctangent and of the logarithm in the result. -/
theorem rubi05_03_04Rule004PowerOfLinearInArccotOverProductOfXAndLinearReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule004PowerOfLinearInArccotOverProductOfXAndLinearReduction.heads rubi05_03_04Rule004PowerOfLinearInArccotOverProductOfXAndLinearReduction .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_one_integral_near_point (n := "I1") (by decide) rfl (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule004PowerOfLinearInArccotOverProductOfXAndLinearReduction.heads])
    (fun E _ => rubi05_03_04Rule004PowerOfLinearInArccotOverProductOfXAndLinearReduction_branch_cuts_thin_complex E) fun E _ env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi05_03_04Rule004PowerOfLinearInArccotOverProductOfXAndLinearReduction, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht ⊢
  read_rule at hc ht ⊢
  have L := InterpretationLaws.complex_away_from_log_cut E
  have A := ArctanDerivativeLaws.complex_away_from_log_cut E
  obtain ⟨d0, e0⟩ := hc
  obtain ⟨⟨⟨hA, hP⟩, h1⟩, hS, -⟩ := ht
  have t0 := left_ne_zero_of_mul h1
  have u0 := right_ne_zero_of_mul h1
  have q0 : env "c" * t ≠ 0 := hA.1
  have q1 : env "c" ≠ 0 := left_ne_zero_of_mul q0
  have hw := (Section05_03_04.hasDerivAt_const_mul_id (env "c") t).fun_inv q0
  obtain ⟨g1, g2, g3⟩ := Section05_03_04.hasDerivAt_add_mul_arctan_pow L A hw hA.2 (a := env "a") (b := env "b") (p := env "p") hP
  obtain ⟨k1, -, k3, k4⟩ := Section05_03_04.hasDerivAt_two_sub_two_div_one_add d0 u0 t0 e0
  have hl := (IsLogarithmOn.complex_away_from_log_cut E).comp k3 hS
  rw [k4] at hl
  have sW : (complexAwayFromLogCut E).lnDefined (2 + -2 * (1 + env "e" * t * (env "d")⁻¹)⁻¹) := hS
  have e1 : 1 + (env "c" * t)⁻¹ ^ 2 = (1 + env "c" ^ 2 * t ^ 2) * ((env "c" * t) ^ 2)⁻¹ := by
    field_simp
    ring
  have g4 : 1 + env "c" ^ 2 * t ^ 2 ≠ 0 := fun h => g2 (by rw [e1, h, zero_mul])
  have m2 : (-1 : ℂ) * 2 = -2 := by norm_num
  simp only [mul_one, m2]
  refine ⟨_, fun _ => env "b" * env "c" * env "p" * (env "d")⁻¹, _, fun v z => rfl, (g3.fun_mul hl).mul_const (env "d")⁻¹,
    hasDerivAt_const _ _, by tauto, by tauto, ?_⟩
  beta_reduce
  rw [e1]
  field_simp
  ring

end OSR.Rubi
