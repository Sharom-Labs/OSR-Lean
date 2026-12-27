module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_02_01.StatedRules001To021WithProductsOfPowerAndLinearInTan
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter04.Section04_03.Lemmas
import OSR.Rubi.Chapter04.Section04_03_02_01.StatedRules022To042WithTwoPowersOfLinearInTan
import OSR.Rubi.Chapter04.Section04_03_02_01.StatedRules043To058WithExpansionsInTanOrCot
import OSR.Toolkit.Tangent

@[expose] public section
noncomputable section

/-! # Rubi section 4.3.2.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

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

/-- 4.3.2.1 #5 fails over `ℂ`: at `a = c = 1`, `b = i`, `d = e = f = 0`, the integrand is constant
  and the result divides by `f`. -/
theorem rubi04_03_02_01Rule005PowerOfLinearInTanTimesLinearInTanReduction_not_holds_complex :
    ¬rubi04_03_02_01Rule005PowerOfLinearInTanTimesLinearInTanReduction.HoldsForAllExponents .complex := OSR.Calculus.CalculusRule.HoldsForAllExponents.not_of_off_all_cuts (by decide) <| by
  intro h
  let env : String → ℂ := fun s => if s = "a" then 1 else if s = "b" then Complex.I else if s = "c"
    then 1 else if s = "m" then -1 else 0
  have hcs : ∀ c ∈ rubi04_03_02_01Rule005PowerOfLinearInTanTimesLinearInTanReduction.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c := by
    simp [rubi04_03_02_01Rule005PowerOfLinearInTanTimesLinearInTanReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.complex, FieldInterpretation.complex, env,
      Section04_03.exists_intValue_two]
    try norm_num [Complex.cpow_neg_one]
  have hF : ∀ᶠ v in 𝓝 (0 : ℂ), DefinedWithPowers FieldInterpretation.complex PowerExtension.complex
      (Function.update env "x" v) rubi04_03_02_01Rule005PowerOfLinearInTanTimesLinearInTanReduction.body := by
    simp [rubi04_03_02_01Rule005PowerOfLinearInTanTimesLinearInTanReduction, DefinedWithPowers, evalWithPowers, PowerExtension.complex, FieldInterpretation.complex, env, Function.update]
  have hG := ((h env hcs 0 hF).2 (fun s v => evalWithPowers FieldInterpretation.complex PowerExtension.complex
      (Function.update env "x" 0) ((rubi04_03_02_01Rule005PowerOfLinearInTanTimesLinearInTanReduction.integrals.lookup s).getD rubi04_03_02_01Rule005PowerOfLinearInTanTimesLinearInTanReduction.body) *
        v)
    (fun i hi => by
      have hJ : ((rubi04_03_02_01Rule005PowerOfLinearInTanTimesLinearInTanReduction.integrals.lookup i.1).getD rubi04_03_02_01Rule005PowerOfLinearInTanTimesLinearInTanReduction.body) = i.2 := by
        simp [rubi04_03_02_01Rule005PowerOfLinearInTanTimesLinearInTanReduction] at hi
        rcases hi with rfl <;> rfl
      rw [hJ]
      exact ((hasDerivAt_id' (0 : ℂ)).const_mul _).congr_deriv (mul_one _))).1.self_of_nhds
  simp [rubi04_03_02_01Rule005PowerOfLinearInTanTimesLinearInTanReduction, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, PowerExtension.complex, FieldInterpretation.complex, env,
    Function.update,
    Section04_03.neg_one_not_nonneg_integer] at hG

/-- 4.3.2.1 #6 fails over `ℂ`: at `a = c = 1`, `b = i`, `d = e = f = 0`, the integrand is constant
  and the result divides by `f`. -/
theorem rubi04_03_02_01Rule006PowerOfLinearInTanTimesLinearInTanReduction_not_holds_complex :
    ¬rubi04_03_02_01Rule006PowerOfLinearInTanTimesLinearInTanReduction.HoldsForAllExponents .complex := OSR.Calculus.CalculusRule.HoldsForAllExponents.not_of_off_all_cuts (by decide) <| by
  intro h
  let env : String → ℂ := fun s => if s = "a" then 1 else if s = "b" then Complex.I else if s = "c"
    then 1 else if s = "m" then 1 else 0
  have hcs : ∀ c ∈ rubi04_03_02_01Rule006PowerOfLinearInTanTimesLinearInTanReduction.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c := by
    simp [rubi04_03_02_01Rule006PowerOfLinearInTanTimesLinearInTanReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.complex, FieldInterpretation.complex, env,
      Section04_03.exists_intValue_two]
    try norm_num [Complex.cpow_neg_one]
  have hF : ∀ᶠ v in 𝓝 (0 : ℂ), DefinedWithPowers FieldInterpretation.complex PowerExtension.complex
      (Function.update env "x" v) rubi04_03_02_01Rule006PowerOfLinearInTanTimesLinearInTanReduction.body := by
    simp [rubi04_03_02_01Rule006PowerOfLinearInTanTimesLinearInTanReduction, DefinedWithPowers, evalWithPowers, PowerExtension.complex, FieldInterpretation.complex, env, Function.update]
  have hG := ((h env hcs 0 hF).2 (fun s v => evalWithPowers FieldInterpretation.complex PowerExtension.complex
      (Function.update env "x" 0) ((rubi04_03_02_01Rule006PowerOfLinearInTanTimesLinearInTanReduction.integrals.lookup s).getD rubi04_03_02_01Rule006PowerOfLinearInTanTimesLinearInTanReduction.body) *
        v)
    (fun i hi => by
      have hJ : ((rubi04_03_02_01Rule006PowerOfLinearInTanTimesLinearInTanReduction.integrals.lookup i.1).getD rubi04_03_02_01Rule006PowerOfLinearInTanTimesLinearInTanReduction.body) = i.2 := by
        simp [rubi04_03_02_01Rule006PowerOfLinearInTanTimesLinearInTanReduction] at hi
        rcases hi with rfl <;> rfl
      rw [hJ]
      exact ((hasDerivAt_id' (0 : ℂ)).const_mul _).congr_deriv (mul_one _))).1.self_of_nhds
  simp [rubi04_03_02_01Rule006PowerOfLinearInTanTimesLinearInTanReduction, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, PowerExtension.complex, FieldInterpretation.complex, env,
    Function.update,
    Section04_03.neg_one_not_nonneg_integer] at hG

end

/-! Integrands that are monomials in two functions of the argument. -/

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `rubi04_03_02_01Rule005PowerOfLinearInTanTimesLinearInTanReduction` where the denominators of the result are not zero. -/
def rubi04_03_02_01Rule005PowerOfLinearInTanTimesLinearInTanReductionNondegenerate : CalculusRule := {rubi04_03_02_01Rule005PowerOfLinearInTanTimesLinearInTanReduction with
  id := rubi04_03_02_01Rule005PowerOfLinearInTanTimesLinearInTanReduction.id ++ "Nondegenerate"
  conditions := rubi04_03_02_01Rule005PowerOfLinearInTanTimesLinearInTanReduction.conditions ++ [.ne (.var "f") (.int 0)]}

theorem rubi04_03_02_01Rule005PowerOfLinearInTanTimesLinearInTanReductionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_02_01Rule005PowerOfLinearInTanTimesLinearInTanReductionNondegenerate.conditions rubi04_03_02_01Rule005PowerOfLinearInTanTimesLinearInTanReductionNondegenerate.body
        rubi04_03_02_01Rule005PowerOfLinearInTanTimesLinearInTanReductionNondegenerate.result rubi04_03_02_01Rule005PowerOfLinearInTanTimesLinearInTanReductionNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_02_01Rule005PowerOfLinearInTanTimesLinearInTanReductionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_02_01Rule005PowerOfLinearInTanTimesLinearInTanReductionNondegenerate, rubi04_03_02_01Rule005PowerOfLinearInTanTimesLinearInTanReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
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
      env "d" = d at *
  obtain ⟨H1, hq1, Ho1, H2⟩ := hc
  have hv1 : a ≠ 0 := fun h => H1 (by
      rw [h, (pow_eq_zero_iff two_ne_zero).1 (show b ^ 2 = 0 by
        linear_combination 1 * (hq1 - a * h))]; ring)
  have hv2 : b ≠ 0 := fun h => H1 (by
      rw [h, (pow_eq_zero_iff two_ne_zero).1 (show a ^ 2 = 0 by
        linear_combination hq1 - 1 * b * h)]; ring)
  obtain ⟨⟨H3, H4⟩, H5⟩ := hF
  have hp1 := L.shift (v := a + b * I.tan (e + f * x)) (e := m + -1) (r := P.pow (a + b * I.tan
      (e + f * x)) m * (a + b * I.tan (e + f * x))⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.tan (e + f * x)) (e := m + 1) (r := P.pow (a + b * I.tan
      (e + f * x)) m * (a + b * I.tan (e + f * x))) 1 1 H4 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn1 : m ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : 2 * a * f * m ≠ 0 := by
    rw [show 2 * a * f * m = 2 * a * f * m by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hv1)) (H2)) (hn1)
  refine ⟨⟨H5, hp2.1⟩, ⟨⟨⟨⟨H5, H4⟩, hn2⟩, mul_ne_zero (mul_ne_zero (by norm_num) (hv1)) (hv2)⟩,
      fun _ => FunctionHasDerivativeAt.tan L.fn H5 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.tan (e + f * x)) m * (a * d - b * c)) / (2 * a * b *
      (a + b * I.tan (e + f * x)))) hq1 ?_
  have hx1 : a + b * I.tan (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H4)
  generalize I.tan (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize eD1 : a + b * X1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_03_02_01Rule005PowerOfLinearInTanTimesLinearInTanReductionNondegenerate_holds_complex : rubi04_03_02_01Rule005PowerOfLinearInTanTimesLinearInTanReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi04_03_02_01Rule005PowerOfLinearInTanTimesLinearInTanReductionNondegenerate_holds_of_laws InterpretationLaws.complex .complex

/-- `rubi04_03_02_01Rule006PowerOfLinearInTanTimesLinearInTanReduction` where the denominators of the result are not zero. -/
def rubi04_03_02_01Rule006PowerOfLinearInTanTimesLinearInTanReductionNondegenerate : CalculusRule := {rubi04_03_02_01Rule006PowerOfLinearInTanTimesLinearInTanReduction with
  id := rubi04_03_02_01Rule006PowerOfLinearInTanTimesLinearInTanReduction.id ++ "Nondegenerate"
  conditions := rubi04_03_02_01Rule006PowerOfLinearInTanTimesLinearInTanReduction.conditions ++ [.ne (.var "f") (.int 0), .ne (.var "m") (.int 0)]}

theorem rubi04_03_02_01Rule006PowerOfLinearInTanTimesLinearInTanReductionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_02_01Rule006PowerOfLinearInTanTimesLinearInTanReductionNondegenerate.conditions rubi04_03_02_01Rule006PowerOfLinearInTanTimesLinearInTanReductionNondegenerate.body
        rubi04_03_02_01Rule006PowerOfLinearInTanTimesLinearInTanReductionNondegenerate.result rubi04_03_02_01Rule006PowerOfLinearInTanTimesLinearInTanReductionNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_02_01Rule006PowerOfLinearInTanTimesLinearInTanReductionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_02_01Rule006PowerOfLinearInTanTimesLinearInTanReductionNondegenerate, rubi04_03_02_01Rule006PowerOfLinearInTanTimesLinearInTanReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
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
      env "d" = d at *
  obtain ⟨H1, hq1, -, H2, H3⟩ := hc
  have hv1 : b ≠ 0 := fun h => H1 (by
      rw [h, (pow_eq_zero_iff two_ne_zero).1 (show a ^ 2 = 0 by
        linear_combination hq1 - 1 * b * h)]; ring)
  obtain ⟨⟨H4, H5⟩, H6⟩ := hF
  have hp1 := L.shift (v := a + b * I.tan (e + f * x)) (e := m + -1) (r := P.pow (a + b * I.tan
      (e + f * x)) m * (a + b * I.tan (e + f * x))⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, and_true]
  refine ⟨⟨H6, H5⟩, ⟨⟨⟨⟨H6, H5⟩, mul_ne_zero (H2) (H3)⟩, hv1⟩, fun _ => FunctionHasDerivativeAt.tan L.fn H6 rfl⟩,
      ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.tan (e + f * x)) m * d) / (b * (a + b * I.tan
      (e + f * x)))) hq1 ?_
  have hx1 : a + b * I.tan (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H5)
  generalize I.tan (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize eD1 : a + b * X1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_03_02_01Rule006PowerOfLinearInTanTimesLinearInTanReductionNondegenerate_holds_complex : rubi04_03_02_01Rule006PowerOfLinearInTanTimesLinearInTanReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi04_03_02_01Rule006PowerOfLinearInTanTimesLinearInTanReductionNondegenerate_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
