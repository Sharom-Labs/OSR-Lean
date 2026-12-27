module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_02_01.StatedRules022To042WithTwoPowersOfLinearInTan
public import OSR.Rubi.Chapter04.Section04_03_03_01.StatedRules001To031
public import OSR.Rubi.Chapter04.Section04_03_04_02.StatedRules001To023
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter04.Section04_03.Lemmas
import OSR.Rubi.Chapter04.Section04_03_02_01.Lemmas
import OSR.Rubi.Chapter04.Section04_03_02_01.StatedRules001To021WithProductsOfPowerAndLinearInTan
import OSR.Rubi.Chapter04.Section04_03_02_01.StatedRules043To058WithExpansionsInTanOrCot
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.Tangent
import OSR.Toolkit.Trigonometric

@[expose] public section
noncomputable section

/-! # Rubi section 4.3.2.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_complex_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false

theorem rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReduction_holds_only_if_d_ne_zero (extra : List Condition)
    (valid : ReductionHolds .real "x" (rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReduction.conditions ++ extra) rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReduction.body rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReduction.result rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReduction.integrals)
    (env : String → ℝ) (gs : ∀ c ∈ rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReduction.conditions ++ extra,c.Holds .real env) (t:ℝ)
    (hs : ∀ᶠ v in 𝓝 t, Defined .real (Function.update env "x" v) rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReduction.body) : env "d" ≠ 0 := by
  obtain ⟨Φ,H⟩ := Toolkit.exists_result_defined_of_one_integral_reduction_real rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReduction.body rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReduction.result rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReduction.integrals[0]!.2 _ valid env gs t hs
  norm_num [rubi04_03_03_01Rule018SquareOfLinearInTanTimesPowerOfLinearInTanTimesLinearInTanReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues] at H
  tauto

theorem rubi04_03_04_02Rule005LinearInTanTimesPowerOfLinearInTanTimesQuadraticBinomialInTanReduction_holds_only_if_d_ne_zero (extra : List Condition)
    (valid : ReductionHolds .real "x" (rubi04_03_04_02Rule005LinearInTanTimesPowerOfLinearInTanTimesQuadraticBinomialInTanReduction.conditions ++ extra) rubi04_03_04_02Rule005LinearInTanTimesPowerOfLinearInTanTimesQuadraticBinomialInTanReduction.body rubi04_03_04_02Rule005LinearInTanTimesPowerOfLinearInTanTimesQuadraticBinomialInTanReduction.result rubi04_03_04_02Rule005LinearInTanTimesPowerOfLinearInTanTimesQuadraticBinomialInTanReduction.integrals)
    (env : String → ℝ) (gs : ∀ c ∈ rubi04_03_04_02Rule005LinearInTanTimesPowerOfLinearInTanTimesQuadraticBinomialInTanReduction.conditions ++ extra,c.Holds .real env) (t:ℝ)
    (hs : ∀ᶠ v in 𝓝 t, Defined .real (Function.update env "x" v) rubi04_03_04_02Rule005LinearInTanTimesPowerOfLinearInTanTimesQuadraticBinomialInTanReduction.body) : env "d" ≠ 0 := by
  obtain ⟨Φ,H⟩ := Toolkit.exists_result_defined_of_one_integral_reduction_real rubi04_03_04_02Rule005LinearInTanTimesPowerOfLinearInTanTimesQuadraticBinomialInTanReduction.body rubi04_03_04_02Rule005LinearInTanTimesPowerOfLinearInTanTimesQuadraticBinomialInTanReduction.result rubi04_03_04_02Rule005LinearInTanTimesPowerOfLinearInTanTimesQuadraticBinomialInTanReduction.integrals[0]!.2 _ valid env gs t hs
  norm_num [rubi04_03_04_02Rule005LinearInTanTimesPowerOfLinearInTanTimesQuadraticBinomialInTanReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues] at H
  tauto

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp]
  _root_.OSR.Rubi.rubi04_03_02_01Rule008PowerOfLinearInTanTimesLinearInTanReduction
  _root_.OSR.Rubi.rubi04_03_02_01Rule023PowerOfLinearInTanTimesSquareOfLinearInTanReduction
  _root_.OSR.Rubi.rubi04_03_02_01Rule007PowerOfLinearInTanTimesLinearInTanReduction
  _root_.OSR.Rubi.rubi04_03_02_01Rule024PowerOfLinearInTanTimesSquareOfLinearInTanReduction
  _root_.OSR.Toolkit.conditionBCPlusADNonzero
  _root_.OSR.Rubi.rubi04_03_02_01Rule046TwoPowersOfLinearInTanReduction
  _root_.OSR.Rubi.rubi04_03_02_01Rule049TwoPowersOfLinearInTanReduction
  _root_.OSR.Rubi.rubi04_03_02_01Rule051TwoPowersOfLinearInTanReduction
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.3.2.1 #28 fails over `ℂ`: at `a = c = 1`, `b = i`, `d = e = f = 0`, the integrand is constant
  and the result divides by `f`. -/
theorem rubi04_03_02_01Rule028TwoPowersOfLinearInTanReduction_not_holds_complex :
    ¬rubi04_03_02_01Rule028TwoPowersOfLinearInTanReduction.HoldsForAllExponents .complex := OSR.Calculus.CalculusRule.HoldsForAllExponents.not_of_off_all_cuts (by decide) <| by
  intro h
  let env : String → ℂ := fun s => if s = "a" then 1 else if s = "b" then Complex.I else if s = "c"
    then 1 else if s = "m" then -2 else if s = "n" then 1 else 0
  have hcs : ∀ c ∈ rubi04_03_02_01Rule028TwoPowersOfLinearInTanReduction.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c := by
    simp [rubi04_03_02_01Rule028TwoPowersOfLinearInTanReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.complex, FieldInterpretation.complex, env,
      Section04_03.exists_intValue_two, Section04_03_02_01.two_is_nonneg_integer]
    norm_num [Complex.cpow_neg_one]
  have hF : ∀ᶠ v in 𝓝 (0 : ℂ), DefinedWithPowers FieldInterpretation.complex PowerExtension.complex
      (Function.update env "x" v) rubi04_03_02_01Rule028TwoPowersOfLinearInTanReduction.body := by
    simp [rubi04_03_02_01Rule028TwoPowersOfLinearInTanReduction, DefinedWithPowers, evalWithPowers, PowerExtension.complex, FieldInterpretation.complex, env, Function.update]
  have hG := ((h env hcs 0 hF).2 (fun s v => evalWithPowers FieldInterpretation.complex PowerExtension.complex
      (Function.update env "x" 0) ((rubi04_03_02_01Rule028TwoPowersOfLinearInTanReduction.integrals.lookup s).getD rubi04_03_02_01Rule028TwoPowersOfLinearInTanReduction.body)
        * v)
    (fun i hi => by
      have hJ : ((rubi04_03_02_01Rule028TwoPowersOfLinearInTanReduction.integrals.lookup i.1).getD rubi04_03_02_01Rule028TwoPowersOfLinearInTanReduction.body) = i.2 := by
        simp [rubi04_03_02_01Rule028TwoPowersOfLinearInTanReduction] at hi
        rcases hi with rfl <;> rfl
      rw [hJ]
      exact ((hasDerivAt_id' (0 : ℂ)).const_mul _).congr_deriv (mul_one _))).1.self_of_nhds
  simp [rubi04_03_02_01Rule028TwoPowersOfLinearInTanReduction, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, PowerExtension.complex, FieldInterpretation.complex, env,
    Function.update,
    Section04_03_02_01.exists_intValue_neg_two, Section04_03.neg_one_not_nonneg_integer] at hG

/-- 4.3.2.1 #29 fails over `ℂ`: at `a = c = 1`, `b = i`, `d = e = f = 0`, the integrand is constant
  and the result divides by `f`. -/
theorem rubi04_03_02_01Rule029TwoPowersOfLinearInTanReduction_not_holds_complex :
    ¬rubi04_03_02_01Rule029TwoPowersOfLinearInTanReduction.HoldsForAllExponents .complex := OSR.Calculus.CalculusRule.HoldsForAllExponents.not_of_off_all_cuts (by decide) <| by
  intro h
  let env : String → ℂ := fun s => if s = "a" then 1 else if s = "b" then Complex.I else if s = "c"
    then 1 else if s = "m" then 1 else if s = "n" then -2 else 0
  have hcs : ∀ c ∈ rubi04_03_02_01Rule029TwoPowersOfLinearInTanReduction.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c := by
    simp [rubi04_03_02_01Rule029TwoPowersOfLinearInTanReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.complex, FieldInterpretation.complex, env,
      Section04_03.exists_intValue_two, Section04_03_02_01.two_is_nonneg_integer]
    norm_num [Complex.cpow_neg_one]
  have hF : ∀ᶠ v in 𝓝 (0 : ℂ), DefinedWithPowers FieldInterpretation.complex PowerExtension.complex
      (Function.update env "x" v) rubi04_03_02_01Rule029TwoPowersOfLinearInTanReduction.body := by
    simp [rubi04_03_02_01Rule029TwoPowersOfLinearInTanReduction, DefinedWithPowers, evalWithPowers, PowerExtension.complex, FieldInterpretation.complex, env, Function.update]
  have hG := ((h env hcs 0 hF).2 (fun s v => evalWithPowers FieldInterpretation.complex PowerExtension.complex
      (Function.update env "x" 0) ((rubi04_03_02_01Rule029TwoPowersOfLinearInTanReduction.integrals.lookup s).getD rubi04_03_02_01Rule029TwoPowersOfLinearInTanReduction.body)
        * v)
    (fun i hi => by
      have hJ : ((rubi04_03_02_01Rule029TwoPowersOfLinearInTanReduction.integrals.lookup i.1).getD rubi04_03_02_01Rule029TwoPowersOfLinearInTanReduction.body) = i.2 := by
        simp [rubi04_03_02_01Rule029TwoPowersOfLinearInTanReduction] at hi
        rcases hi with rfl <;> rfl
      rw [hJ]
      exact ((hasDerivAt_id' (0 : ℂ)).const_mul _).congr_deriv (mul_one _))).1.self_of_nhds
  simp [rubi04_03_02_01Rule029TwoPowersOfLinearInTanReduction, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, PowerExtension.complex, FieldInterpretation.complex, env,
    Function.update,
    Section04_03.exists_intValue_two, Section04_03_02_01.two_is_nonneg_integer, Section04_03.neg_one_not_nonneg_integer] at hG

end

/-! Integrands that are monomials in two functions of the argument. -/

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `rubi04_03_02_01Rule028TwoPowersOfLinearInTanReduction` where the denominators of the result are not zero. -/
def rubi04_03_02_01Rule028TwoPowersOfLinearInTanReductionNondegenerate : CalculusRule := {rubi04_03_02_01Rule028TwoPowersOfLinearInTanReduction with
  id := rubi04_03_02_01Rule028TwoPowersOfLinearInTanReduction.id ++ "Nondegenerate"
  conditions := rubi04_03_02_01Rule028TwoPowersOfLinearInTanReduction.conditions ++ [.ne (.var "f") (.int 0)]}

theorem rubi04_03_02_01Rule028TwoPowersOfLinearInTanReductionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_02_01Rule028TwoPowersOfLinearInTanReductionNondegenerate.conditions rubi04_03_02_01Rule028TwoPowersOfLinearInTanReductionNondegenerate.body
        rubi04_03_02_01Rule028TwoPowersOfLinearInTanReductionNondegenerate.result rubi04_03_02_01Rule028TwoPowersOfLinearInTanReductionNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_02_01Rule028TwoPowersOfLinearInTanReductionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_02_01Rule028TwoPowersOfLinearInTanReductionNondegenerate, rubi04_03_02_01Rule028TwoPowersOfLinearInTanReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
      TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c,
      env "d" = d, env "n" = n at *
  obtain ⟨H1, hq1, H2, hq2, Ho1, H3⟩ := hc
  obtain rfl : m = -n - 1 := by linear_combination hq2
  have hv1 : a ≠ 0 := fun h => H1 (by
      rw [h, (pow_eq_zero_iff two_ne_zero).1 (show b ^ 2 = 0 by
        linear_combination 1 * (hq1 - a * h))]; ring)
  obtain ⟨⟨H4, H5⟩, H6, H7⟩ := hF
  have hp1 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + 1) (r := P.pow (c + d * I.tan
      (e + f * x)) n * (c + d * I.tan (e + f * x))) 1 1 H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.tan (e + f * x)) (e := (-n - 1) + -1) (r := P.pow
      (a + b * I.tan (e + f * x)) (-n - 1) * (a + b * I.tan (e + f * x))⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + 1 + -1) (r := P.pow (c + d * I.tan
      (e + f * x)) n) 1 0 H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := a + b * I.tan (e + f * x)) (e := (-n - 1) + 1) (r := P.pow
      (a + b * I.tan (e + f * x)) (-n - 1) * (a + b * I.tan (e + f * x))) 1 1 H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn1 : n + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 1 (by decide) Ho1 Ho1
      (by push_cast; linear_combination h)
  have hn2 : a * d - b * c ≠ 0 := fun h => H1 (by linear_combination -1 * h)
  have hn3 : 2 * f * (-n - 1) * (b * c + -1 * a * d) ≠ 0 := by
    rw [show 2 * f * (-n - 1) * (b * c + -1 * a * d) = 2 * (n + 1) * f * (a * d - b * c) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (H3)) (hn2)
  refine ⟨⟨⟨H6, hp4.1⟩, H6, H7⟩, ⟨⟨⟨⟨⟨H6, H5⟩, H6, hp1.1⟩, hn3⟩, mul_ne_zero (by norm_num) (hv1)⟩,
      fun _ => FunctionHasDerivativeAt.tan L.fn H6 rfl, fun _ => FunctionHasDerivativeAt.tan L.fn H6 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.tan (e + f * x)) (-n - 1) * P.pow (c + d * I.tan
      (e + f * x)) n * I.tan (e + f * x) ^ 2) / (2 * a * (a + b * I.tan (e + f * x)))) hq1 ?_
  have hx1 : a + b * I.tan (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hn4 : -n - 1 ≠ 0 := fun h => hn1 (by linear_combination -h)
  generalize I.tan (e + f * x) = X1 at *
  generalize P.pow (c + d * X1) n = X2 at *
  generalize P.pow (a + b * X1) (-n - 1) = X3 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : -n - 1 = D2 at *
  generalize eD3 : b * c + -1 * a * d = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi04_03_02_01Rule028TwoPowersOfLinearInTanReductionNondegenerate_holds_complex : rubi04_03_02_01Rule028TwoPowersOfLinearInTanReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi04_03_02_01Rule028TwoPowersOfLinearInTanReductionNondegenerate_holds_of_laws InterpretationLaws.complex .complex

/-- `rubi04_03_02_01Rule029TwoPowersOfLinearInTanReduction` where the denominators of the result are not zero. -/
def rubi04_03_02_01Rule029TwoPowersOfLinearInTanReductionNondegenerate : CalculusRule := {rubi04_03_02_01Rule029TwoPowersOfLinearInTanReduction with
  id := rubi04_03_02_01Rule029TwoPowersOfLinearInTanReduction.id ++ "Nondegenerate"
  conditions := rubi04_03_02_01Rule029TwoPowersOfLinearInTanReduction.conditions ++ [.ne (.app2 .add (.var "n") (.int 1)) (.int 0), .ne (.var "f")
      (.int 0)]}

theorem rubi04_03_02_01Rule029TwoPowersOfLinearInTanReductionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_02_01Rule029TwoPowersOfLinearInTanReductionNondegenerate.conditions rubi04_03_02_01Rule029TwoPowersOfLinearInTanReductionNondegenerate.body
        rubi04_03_02_01Rule029TwoPowersOfLinearInTanReductionNondegenerate.result rubi04_03_02_01Rule029TwoPowersOfLinearInTanReductionNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_02_01Rule029TwoPowersOfLinearInTanReductionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_02_01Rule029TwoPowersOfLinearInTanReductionNondegenerate, rubi04_03_02_01Rule029TwoPowersOfLinearInTanReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
      TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c,
      env "d" = d, env "n" = n at *
  obtain ⟨H1, hq1, H2, hq2, -, H3, H4⟩ := hc
  obtain rfl : m = -n - 1 := by linear_combination hq2
  have hv1 : b ≠ 0 := fun h => H1 (by
      rw [h, (pow_eq_zero_iff two_ne_zero).1 (show a ^ 2 = 0 by
        linear_combination hq1 - 1 * b * h)]; ring)
  have hv2 : a * c - b * d ≠ 0 := fun h => (mul_ne_zero H2 (pow_ne_zero 2 hv1))
      (by linear_combination (-1) * ((a * c + b * d) * h + (-c ^ 2) * hq1))
  obtain ⟨⟨H5, H6⟩, H7, H8⟩ := hF
  have hp1 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + 1) (r := P.pow (c + d * I.tan
      (e + f * x)) n * (c + d * I.tan (e + f * x))) 1 1 H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.tan (e + f * x)) (e := (-n - 1) + -1) (r := P.pow
      (a + b * I.tan (e + f * x)) (-n - 1) * (a + b * I.tan (e + f * x))⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + 1 + -1) (r := P.pow (c + d * I.tan
      (e + f * x)) n) 1 0 H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  have hn1 : f * (-n - 1) * (c ^ 2 + d ^ 2) ≠ 0 := by
    rw [show f * (-n - 1) * (c ^ 2 + d ^ 2) = (-1) * (n + 1) * f * (c ^ 2 + d ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (H4)) (H2)
  have hn2 : a * c + -1 * b * d ≠ 0 := fun h => hv2 (by linear_combination h)
  refine ⟨⟨⟨H7, H6⟩, H7, hp1.1⟩, ⟨⟨⟨⟨⟨H7, H6⟩, H7, hp1.1⟩, hn1⟩, hn2⟩,
      fun _ => FunctionHasDerivativeAt.tan L.fn H7 rfl, fun _ => FunctionHasDerivativeAt.tan L.fn H7 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.tan (e + f * x)) (-n - 1) * P.pow (c + d * I.tan
      (e + f * x)) n * d * (c + d * I.tan (e + f * x)) * (c * I.tan (e + f * x) + d)) /
      ((a + b * I.tan (e + f * x)) * (a * c - b * d) * (c ^ 2 + d ^ 2))) hq1 ?_
  have hx1 : a + b * I.tan (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hn3 : -n - 1 ≠ 0 := fun h => H3 (by linear_combination -h)
  rw [show a * c - b * d = a * c + -1 * b * d by ring]
  generalize I.tan (e + f * x) = X1 at *
  generalize P.pow (c + d * X1) n = X2 at *
  generalize P.pow (a + b * X1) (-n - 1) = X3 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : -n - 1 = D2 at *
  generalize eD3 : c ^ 2 + d ^ 2 = D3 at *
  generalize eD4 : a * c + -1 * b * d = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  ring

theorem rubi04_03_02_01Rule029TwoPowersOfLinearInTanReductionNondegenerate_holds_complex : rubi04_03_02_01Rule029TwoPowersOfLinearInTanReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi04_03_02_01Rule029TwoPowersOfLinearInTanReductionNondegenerate_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
