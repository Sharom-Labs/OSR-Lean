module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_01.StatedRules002To037AndVersion4_16Rules001To005
public import OSR.Rubi.Chapter01.Section01_01_01_01.StatedRules007To022AndVersion4_16Rule003
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.RealPowerValues

@[expose] public noncomputable section

/-! # Monomial absorption and extraction on defined powers -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Positivity of the scale allows noninteger monomial orders. -/
def rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewritingAtDefinedScale : CalculusRule := { rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewriting with
  id := "integration.rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewritingAtDefinedScale"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m:9"
  conditions := [.or (.gt (.var "a") (.int 0)) (.int (.var "m"))] }

theorem rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewritingAtDefinedScale_holds_real : rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewritingAtDefinedScale.HoldsForAllExponents .real := by
  refine InterpretationLaws.real.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewritingAtDefinedScale, rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined,
    exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.cast_neg,
    Int.cast_one, Int.cast_zero, real_pow_eq, real_pow_defined_iff] at hc hF ⊢
  generalize env "u" = u, env "a" = a, env "m" = m, env "p" = p at *
  change 0 < a ∨ ∃ j : ℤ, m = j at hc
  have hdef : 0 < a ∨ a ≠ 0 ∧ ∃ j : ℤ, m = j := by
    rcases hc with ha | ha
    · exact .inl ha
    · exact .inr ⟨left_ne_zero_of_mul (ne_zero_of_rpow_defined hF.2),
        ha⟩
  have ha := ne_zero_of_rpow_defined hdef
  have hM : 0 < a * x ∨ a * x ≠ 0 ∧ ∃ j : ℤ, m = j := by
    rcases hdef with h | ⟨_, j, hj⟩
    · exact hF.1.elim (fun hx => .inl (mul_pos h hx)) fun ⟨hx, hj⟩ => .inr ⟨mul_ne_zero ha hx, hj⟩
    · exact .inr ⟨mul_ne_zero ha (ne_zero_of_rpow_defined hF.1), j, hj⟩
  have hP := hF.2
  have hm : (a * x) ^ m = a ^ m * x ^ m := by
    rcases hdef with h | ⟨_, j, rfl⟩
    · rcases hF.1 with hx | ⟨_, j, rfl⟩
      · exact Real.mul_rpow h.le hx.le
      · simp only [Real.rpow_intCast, mul_zpow]
    · simp only [Real.rpow_intCast, mul_zpow]
  have hz := rpow_ne_zero_of_defined hdef
  have hA : a * x ≠ 0 := hM.elim (fun h => h.ne') And.left
  have hs : (0 < a * x ∨ a * x ≠ 0 ∧ ∃ j : ℤ, m + p = j) ∧
      (a * x) ^ (m + p) = (a * x) ^ m * (a * x) ^ p := by
    by_cases hx : 0 < a * x
    · exact ⟨.inl hx, Real.rpow_add hx _ _⟩
    · obtain ⟨i, hi⟩ := (hM.resolve_left hx).2
      obtain ⟨j, hj⟩ := (hP.resolve_left hx).2
      refine ⟨.inr ⟨hA, i + j, by push_cast; rw [hi, hj]⟩, ?_⟩
      rw [hi, hj, ← Int.cast_add, Real.rpow_intCast, Real.rpow_intCast, Real.rpow_intCast, zpow_add₀ hA]
  refine ⟨hs.1, ⟨hdef, fun _ => hz⟩, ?_⟩
  rw [hs.2, hm, zpow_neg_one]
  field_simp

theorem rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewritingAtDefinedScale_instance_real :
    let env : String → ℝ := fun k => if k = "m" then 1/2 else 1
    (∀ c ∈ rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewritingAtDefinedScale.conditions, ConditionHoldsWithPowers .real .real env c) ∧
      DefinedWithPowers .real .real (Function.update env "x" 1) rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewritingAtDefinedScale.body := by
  norm_num [rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewritingAtDefinedScale, rubi01_01_01_01Rule009FunctionTimesTwoXPowersRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, PowerExtension.real, Function.update, intValue?_eq_some_iff]

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def rubi01_01_01_01Rule010FunctionTimesXPowerTimesPowerOfProductOfXPowerAndPolynomialRewritingAtEveryIntegralOrder : CalculusRule := { rubi01_01_01_01Rule010FunctionTimesXPowerTimesPowerOfProductOfXPowerAndPolynomialRewriting with
  id := "integration.rubi01_01_01_01Rule010FunctionTimesXPowerTimesPowerOfProductOfXPowerAndPolynomialRewritingAtEveryIntegralOrder"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m:10"
  conditions := [.int (.var "r"), .int (.var "p")] }

noncomputable def rubi01_01_01_01Rule010FunctionTimesXPowerTimesPowerOfProductOfXPowerAndPolynomialRewritingAtEveryIntegralOrder.heads : List HeadSemantics := rubi01_01_01_01Rule010FunctionTimesXPowerTimesPowerOfProductOfXPowerAndPolynomialRewriting.heads

theorem rubi01_01_01_01Rule010FunctionTimesXPowerTimesPowerOfProductOfXPowerAndPolynomialRewritingAtEveryIntegralOrder_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_01Rule010FunctionTimesXPowerTimesPowerOfProductOfXPowerAndPolynomialRewritingAtEveryIntegralOrder.conditions rubi01_01_01_01Rule010FunctionTimesXPowerTimesPowerOfProductOfXPowerAndPolynomialRewritingAtEveryIntegralOrder.body rubi01_01_01_01Rule010FunctionTimesXPowerTimesPowerOfProductOfXPowerAndPolynomialRewritingAtEveryIntegralOrder.result rubi01_01_01_01Rule010FunctionTimesXPowerTimesPowerOfProductOfXPowerAndPolynomialRewritingAtEveryIntegralOrder.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_01Rule010FunctionTimesXPowerTimesPowerOfProductOfXPowerAndPolynomialRewritingAtEveryIntegralOrder, rubi01_01_01_01Rule010FunctionTimesXPowerTimesPowerOfProductOfXPowerAndPolynomialRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_one, Int.cast_zero] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "r" = r, env "p" = p at *
  obtain ⟨⟨k2, rfl⟩, ⟨k1, rfl⟩⟩ := hc
  obtain ⟨⟨H4, H5⟩, ⟨H6, H7⟩, H8⟩ := hF
  have H1 := left_ne_zero_of_mul (L.pow.ne_zero _ _ H5)
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k2 : 𝕜)) (r := x ^ k2) k2 (L.pow.ne_zero _ _ H6)
      (by ring) (rfl)
  have hp2 := L.pow_eq_of_zpow_eq (v := e) (e := (k1 : 𝕜) * (k2 : 𝕜)) (r := e ^ (k1 * k2)) (k1 * k2) (H1)
      (by push_cast; ring) (rfl)
  have hb1 : (e * x) ^ (k1 * k2) = e ^ (k1 * k2) * x ^ (k1 * k2) := by
    rw [show e * x = e * x by ring, mul_zpow]
  have hp3 := L.shift (v := e * x) (e := m + (k1 : 𝕜) * (k2 : 𝕜)) (r := P.pow (e * x) m
      * (e ^ (k1 * k2) * x ^ (k1 * k2))) 1 (k1 * k2) H5 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2] at H8 ⊢
  have hz1 : (x ^ k2) ^ k1 = x ^ (k1 * k2) := by
    rw [← zpow_mul, show k2 * k1 = k1 * k2 by ring]
  have hn1 : I.ext.fn "Px" [x] ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by linear_combination x ^ k2 * h)
  have hp4 := L.pow_eq_of_zpow_eq (v := x ^ k2 * I.ext.fn "Px" [x]) (e := (k1 : 𝕜)) (r := x ^ (k1 * k2)
      * I.ext.fn "Px" [x] ^ k1) k1 (L.pow.ne_zero _ _ H8)
      (by ring) (by
      rw [show x ^ k2 * I.ext.fn "Px" [x] = x ^ k2 * I.ext.fn "Px" [x] by ring, mul_zpow, hz1])
  have hp5 := L.pow_eq_of_zpow_eq (v := I.ext.fn "Px" [x]) (e := (k1 : 𝕜)) (r := I.ext.fn "Px" [x] ^ k1) k1 (hn1)
      (by ring) (rfl)
  simp only [hp4.2, hp5.2]
  refine ⟨⟨⟨H4, hp3.1⟩, H7, hp5.1⟩, ⟨hp2.1, (zpow_ne_zero (k1 * k2) H1)⟩, ?_⟩
  have hx1 : e ^ (k1 * k2) ≠ 0 := (zpow_ne_zero (k1 * k2) H1)
  generalize I.ext.fn "Px" [x] = X1 at *
  generalize P.pow (e * x) m = X2 at *
  generalize x ^ k2 = X3 at *
  generalize e ^ (k1 * k2) = X4 at *
  generalize x ^ (k1 * k2) = X5 at *
  generalize X1 ^ k1 = X6 at *
  generalize I.ext.fn "u" [x] = X7 at *
  field_simp

theorem rubi01_01_01_01Rule010FunctionTimesXPowerTimesPowerOfProductOfXPowerAndPolynomialRewritingAtEveryIntegralOrder_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_01Rule010FunctionTimesXPowerTimesPowerOfProductOfXPowerAndPolynomialRewritingAtEveryIntegralOrder.heads rubi01_01_01_01Rule010FunctionTimesXPowerTimesPowerOfProductOfXPowerAndPolynomialRewritingAtEveryIntegralOrder .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_01Rule010FunctionTimesXPowerTimesPowerOfProductOfXPowerAndPolynomialRewritingAtEveryIntegralOrder.heads, rubi01_01_01_01Rule010FunctionTimesXPowerTimesPowerOfProductOfXPowerAndPolynomialRewriting.heads, Heads.isPolynomial], fun E _ => rubi01_01_01_01Rule010FunctionTimesXPowerTimesPowerOfProductOfXPowerAndPolynomialRewritingAtEveryIntegralOrder_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_01_01_01Rule010FunctionTimesXPowerTimesPowerOfProductOfXPowerAndPolynomialRewritingAtEveryIntegralOrder_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_01Rule010FunctionTimesXPowerTimesPowerOfProductOfXPowerAndPolynomialRewritingAtEveryIntegralOrder.heads rubi01_01_01_01Rule010FunctionTimesXPowerTimesPowerOfProductOfXPowerAndPolynomialRewritingAtEveryIntegralOrder .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_01Rule010FunctionTimesXPowerTimesPowerOfProductOfXPowerAndPolynomialRewritingAtEveryIntegralOrder.heads, rubi01_01_01_01Rule010FunctionTimesXPowerTimesPowerOfProductOfXPowerAndPolynomialRewriting.heads, Heads.isPolynomial], fun E _ => rubi01_01_01_01Rule010FunctionTimesXPowerTimesPowerOfProductOfXPowerAndPolynomialRewritingAtEveryIntegralOrder_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi01_01_01_01Rule010FunctionTimesXPowerTimesPowerOfProductOfXPowerAndPolynomialRewritingAtEveryIntegralOrder_instance_real :
    let E : HeadInterpretation ℝ := { HeadInterpretation.none with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun k => if k = "e" then 1 else 0
    (∀ c ∈ rubi01_01_01_01Rule010FunctionTimesXPowerTimesPowerOfProductOfXPowerAndPolynomialRewritingAtEveryIntegralOrder.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 1) rubi01_01_01_01Rule010FunctionTimesXPowerTimesPowerOfProductOfXPowerAndPolynomialRewritingAtEveryIntegralOrder.body := by
  norm_num [rubi01_01_01_01Rule010FunctionTimesXPowerTimesPowerOfProductOfXPowerAndPolynomialRewritingAtEveryIntegralOrder, rubi01_01_01_01Rule010FunctionTimesXPowerTimesPowerOfProductOfXPowerAndPolynomialRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, DefinedArgumentsWithPowers, evalArgumentsWithPowers, FieldInterpretation.real, PowerExtension.real, Function.update, intValue?_eq_some_iff, Complex.cpow_neg_one]

theorem rubi01_01_01_01Rule010FunctionTimesXPowerTimesPowerOfProductOfXPowerAndPolynomialRewritingAtEveryIntegralOrder_instance_complex :
    let E : HeadInterpretation ℂ := { HeadInterpretation.none with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let env : String → ℂ := fun k => if k = "e" then 1 else 0
    (∀ c ∈ rubi01_01_01_01Rule010FunctionTimesXPowerTimesPowerOfProductOfXPowerAndPolynomialRewritingAtEveryIntegralOrder.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 1) rubi01_01_01_01Rule010FunctionTimesXPowerTimesPowerOfProductOfXPowerAndPolynomialRewritingAtEveryIntegralOrder.body := by
  norm_num [rubi01_01_01_01Rule010FunctionTimesXPowerTimesPowerOfProductOfXPowerAndPolynomialRewritingAtEveryIntegralOrder, rubi01_01_01_01Rule010FunctionTimesXPowerTimesPowerOfProductOfXPowerAndPolynomialRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, DefinedArgumentsWithPowers, evalArgumentsWithPowers, FieldInterpretation.complex, PowerExtension.complex, Function.update, intValue?_eq_some_iff, Complex.cpow_neg_one]

end OSR.Rubi
