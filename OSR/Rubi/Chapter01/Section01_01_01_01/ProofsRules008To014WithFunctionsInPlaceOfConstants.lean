module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_01.StatedRules008To014WithFunctionsInPlaceOfConstants
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ProportionalFactors

@[expose] public section

/-!
# Rubi section 1.1.1.1: functions of `x` in place of constants

Most of these rules follow from the theorem for constants (`OSR.Toolkit.ArbitraryFunctions`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `v(x)` and `x` are in the base of the same power, so the integrands are compared at each point.
-/
theorem rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingFunctionVariables_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingFunctionVariables.conditions rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingFunctionVariables.body
        rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingFunctionVariables.result rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingFunctionVariables.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingFunctionVariables, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers,
      evalArgumentsWithPowers,
    DefinedWithPowers, DefinedArgumentsWithPowers, Expr.closed, Bool.false_and, Bool.and_true, Bool.true_and,
        Bool.and_false, Bool.false_eq_true,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "mm" = mm,
    env "n" = n, env "n2" = n2, env "p" = p, I.ext.fn "u" [x] = u, I.ext.fn "v" [x] = v at *
  obtain ⟨rfl, hq, ⟨k, rfl⟩, hmm, ha⟩ := hc
  obtain rfl : mm = ((-k : ℤ) : 𝕜) := by push_cast; linear_combination hmm
  obtain ⟨hu, ⟨⟨hv, hN, hA⟩, -, hC⟩, hE⟩ := hF
  have hX := L.shift (v := x) (e := 2 * n) (r := P.pow x n ^ 2) 2 0 hN rfl (by push_cast; ring)
    (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hA0 := L.pow.ne_zero _ _ hA
  have hC0 := L.pow.ne_zero _ _ hC
  rw [hX.2] at hC0 hE ⊢
  obtain ⟨hc, hB, e⟩ := zpow_neg_mul_quadratic_zpow_of_conjugate k ha hq hA0 hC0
  have p1 := L.pow_eq_of_zpow_eq (e := ((-k : ℤ) : 𝕜)) (-k) hA0 rfl rfl
  have p2 := L.pow_eq_of_zpow_eq (e := (k : 𝕜)) k hC0 rfl rfl
  have p3 := L.pow_eq_of_zpow_eq (e := (k : 𝕜)) k hc rfl rfl
  have p4 := L.pow_eq_of_zpow_eq (e := 2 * (k : 𝕜)) (2 * k) ha (by push_cast; ring) rfl
  have p5 := L.pow_eq_of_zpow_eq (e := (k : 𝕜)) k hB rfl rfl
  have key : v * P.pow c k * (P.pow a (2 * k))⁻¹ * P.pow (a + -1 * b * P.pow x n) k =
      v * P.pow (a + b * P.pow x n) ((-k : ℤ) : 𝕜) * P.pow (c + d * P.pow x n ^ 2) k := by
    rw [show a + -1 * b * P.pow x n = a + -(b * P.pow x n) by ring, p1.2, p2.2, p3.2, p4.2, p5.2]
    linear_combination (-v) * e
  rw [key]
  refine ⟨⟨hu, ⟨⟨⟨hv, p3.1⟩, p4.1, L.pow_ne p4.1⟩, hN, ?_⟩, hE⟩, rfl⟩
  rw [show a + -1 * b * P.pow x n = a + -(b * P.pow x n) by ring]
  exact p5.1

theorem rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingFunctionVariables_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingFunctionVariables.heads
    rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingFunctionVariables .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingFunctionVariables.heads],
    fun E _ => rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingFunctionVariables_holds_of_laws (.realWithHeads E)⟩

theorem rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingFunctionVariables_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingFunctionVariables.heads
    rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingFunctionVariables .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingFunctionVariables.heads],
    fun E _ => rubi01_01_01_01Rule014FunctionTimesPowerOfProductOfFunctionAndTwoBinomialPowersRewritingFunctionVariables_holds_of_laws (.complexWithHeads E)⟩

/-- `∫ u(x) Px(x)^p dx = ∫ u(x) Px(x)^q dx` for `p = q`. -/
theorem rubi01_01_01_01Rule008FunctionTimesPolynomialPowerUnevaluatedFunctionVariables_of_eq :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_01Rule008FunctionTimesPolynomialPowerUnevaluatedFunctionVariables.conditions rubi01_01_01_01Rule008FunctionTimesPolynomialPowerUnevaluatedFunctionVariables.body
      rubi01_01_01_01Rule008FunctionTimesPolynomialPowerUnevaluatedFunctionVariables.result rubi01_01_01_01Rule008FunctionTimesPolynomialPowerUnevaluatedFunctionVariables.integrals := by
  intro env hc t hF
  have h : env "p" = env "q" := (hc _ List.mem_cons_self).2.2
  have e : ∀ v, evalWithPowers I P (Function.update env "x" v) (.var "p") =
      evalWithPowers I P (Function.update env "x" v) (.var "q") := fun v => by
    simp only [evalWithPowers, Function.update_of_ne, ne_eq, String.reduceEq, not_false_eq_true, h]
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨.of_forall fun _ => trivial, ?_⟩⟩
  · obtain rfl := List.mem_singleton.1 hi
    refine hF.mono fun v hv => ?_
    simp only [rubi01_01_01_01Rule008FunctionTimesPolynomialPowerUnevaluatedFunctionVariables, DefinedWithPowers, Expr.closed, e v] at hv ⊢
    exact hv
  · have h₁ := hΦ _ List.mem_cons_self
    simp only [rubi01_01_01_01Rule008FunctionTimesPolynomialPowerUnevaluatedFunctionVariables, evalWithPowers, evalArgumentsWithPowers,
      Function.update_of_ne, ne_eq, String.reduceEq, not_false_eq_true, h] at h₁ ⊢
    refine h₁.congr_of_eventuallyEq (.of_forall fun v => ?_)
    simp [assignmentWithIntegralValues, evalWithPowers]

theorem rubi01_01_01_01Rule008FunctionTimesPolynomialPowerUnevaluatedFunctionVariables_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_01Rule008FunctionTimesPolynomialPowerUnevaluatedFunctionVariables.heads rubi01_01_01_01Rule008FunctionTimesPolynomialPowerUnevaluatedFunctionVariables .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_01Rule008FunctionTimesPolynomialPowerUnevaluatedFunctionVariables.heads], fun _ _ => rubi01_01_01_01Rule008FunctionTimesPolynomialPowerUnevaluatedFunctionVariables_of_eq⟩

theorem rubi01_01_01_01Rule008FunctionTimesPolynomialPowerUnevaluatedFunctionVariables_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_01Rule008FunctionTimesPolynomialPowerUnevaluatedFunctionVariables.heads rubi01_01_01_01Rule008FunctionTimesPolynomialPowerUnevaluatedFunctionVariables .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_01Rule008FunctionTimesPolynomialPowerUnevaluatedFunctionVariables.heads], fun _ _ => rubi01_01_01_01Rule008FunctionTimesPolynomialPowerUnevaluatedFunctionVariables_of_eq⟩

end OSR.Rubi
