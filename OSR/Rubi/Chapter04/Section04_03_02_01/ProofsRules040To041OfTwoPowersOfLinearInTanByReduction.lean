module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_02_01.StatedRules022To042WithTwoPowersOfLinearInTan
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter04.Section04_03.Lemmas
import OSR.Rubi.Chapter04.Section04_03_02_01.Lemmas
import OSR.Rubi.Chapter04.Section04_03_02_01.Lemmas.IntegerProducts
import OSR.Rubi.Chapter04.Section04_03_02_01.StatedRules001To021WithProductsOfPowerAndLinearInTan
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

/-- 4.3.2.1 #40 fails over `ℂ`: at `a = c = 1`, `b = i`, `d = e = f = 0`, the integrand is constant
  and the result divides by `f`. -/
theorem rubi04_03_02_01Rule040TwoPowersOfLinearInTanReduction_not_holds_complex :
    ¬rubi04_03_02_01Rule040TwoPowersOfLinearInTanReduction.HoldsForAllExponents .complex := OSR.Calculus.CalculusRule.HoldsForAllExponents.not_of_off_all_cuts (by decide) <| by
  intro h
  let env : String → ℂ := fun s => if s = "a" then 1 else if s = "b" then Complex.I else if s = "c"
    then 1 else if s = "m" then -1 else if s = "n" then 1 else 0
  have hcs : ∀ c ∈ rubi04_03_02_01Rule040TwoPowersOfLinearInTanReduction.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c := by
    simp [rubi04_03_02_01Rule040TwoPowersOfLinearInTanReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.complex, FieldInterpretation.complex, env,
      Section04_03.exists_intValue_two, Section04_03_02_01.exists_intValue_neg_two, Section04_03_02_01.two_is_nonneg_integer]
    try norm_num [Complex.cpow_neg_one]
  have hF : ∀ᶠ v in 𝓝 (0 : ℂ), DefinedWithPowers FieldInterpretation.complex PowerExtension.complex
      (Function.update env "x" v) rubi04_03_02_01Rule040TwoPowersOfLinearInTanReduction.body := by
    simp [rubi04_03_02_01Rule040TwoPowersOfLinearInTanReduction, DefinedWithPowers, evalWithPowers, PowerExtension.complex, FieldInterpretation.complex, env, Function.update]
  have hG := ((h env hcs 0 hF).2 (fun s v => evalWithPowers FieldInterpretation.complex PowerExtension.complex
      (Function.update env "x" 0) ((rubi04_03_02_01Rule040TwoPowersOfLinearInTanReduction.integrals.lookup s).getD rubi04_03_02_01Rule040TwoPowersOfLinearInTanReduction.body)
        * v)
    (fun i hi => by
      have hJ : ((rubi04_03_02_01Rule040TwoPowersOfLinearInTanReduction.integrals.lookup i.1).getD rubi04_03_02_01Rule040TwoPowersOfLinearInTanReduction.body) = i.2 := by
        simp [rubi04_03_02_01Rule040TwoPowersOfLinearInTanReduction] at hi
        rcases hi with rfl <;> rfl
      rw [hJ]
      exact ((hasDerivAt_id' (0 : ℂ)).const_mul _).congr_deriv (mul_one _))).1.self_of_nhds
  simp [rubi04_03_02_01Rule040TwoPowersOfLinearInTanReduction, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, PowerExtension.complex, FieldInterpretation.complex, env,
    Function.update,
    Section04_03.neg_one_not_nonneg_integer] at hG

/-- 4.3.2.1 #41 fails over `ℂ`: at `a = c = 1`, `b = i`, `d = e = f = 0`, the integrand is constant
  and the result divides by `f`. -/
theorem rubi04_03_02_01Rule041TwoPowersOfLinearInTanReduction_not_holds_complex :
    ¬rubi04_03_02_01Rule041TwoPowersOfLinearInTanReduction.HoldsForAllExponents .complex := OSR.Calculus.CalculusRule.HoldsForAllExponents.not_of_off_all_cuts (by decide) <| by
  intro h
  let env : String → ℂ := fun s => if s = "a" then 1 else if s = "b" then Complex.I else if s = "c"
    then 1 else if s = "m" then 1 else if s = "n" then 2 else 0
  have hcs : ∀ c ∈ rubi04_03_02_01Rule041TwoPowersOfLinearInTanReduction.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c := by
    simp [rubi04_03_02_01Rule041TwoPowersOfLinearInTanReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.complex, FieldInterpretation.complex, env,
      Section04_03.exists_intValue_two, Section04_03_02_01.exists_intValue_two_mul_two, Section04_03_02_01.two_is_nonneg_integer]
    try norm_num [Complex.cpow_neg_one]
  have hF : ∀ᶠ v in 𝓝 (0 : ℂ), DefinedWithPowers FieldInterpretation.complex PowerExtension.complex
      (Function.update env "x" v) rubi04_03_02_01Rule041TwoPowersOfLinearInTanReduction.body := by
    simp [rubi04_03_02_01Rule041TwoPowersOfLinearInTanReduction, DefinedWithPowers, evalWithPowers, PowerExtension.complex, FieldInterpretation.complex, env, Function.update]
  have hG := ((h env hcs 0 hF).2 (fun s v => evalWithPowers FieldInterpretation.complex PowerExtension.complex
      (Function.update env "x" 0) ((rubi04_03_02_01Rule041TwoPowersOfLinearInTanReduction.integrals.lookup s).getD rubi04_03_02_01Rule041TwoPowersOfLinearInTanReduction.body)
        * v)
    (fun i hi => by
      have hJ : ((rubi04_03_02_01Rule041TwoPowersOfLinearInTanReduction.integrals.lookup i.1).getD rubi04_03_02_01Rule041TwoPowersOfLinearInTanReduction.body) = i.2 := by
        simp [rubi04_03_02_01Rule041TwoPowersOfLinearInTanReduction] at hi
        rcases hi with rfl <;> rfl
      rw [hJ]
      exact ((hasDerivAt_id' (0 : ℂ)).const_mul _).congr_deriv (mul_one _))).1.self_of_nhds
  simp [rubi04_03_02_01Rule041TwoPowersOfLinearInTanReduction, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, PowerExtension.complex, FieldInterpretation.complex, env,
    Function.update,
    Section04_03.neg_one_not_nonneg_integer] at hG

end

/-! Integrands that are monomials in two functions of the argument. -/

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `rubi04_03_02_01Rule040TwoPowersOfLinearInTanReduction` where the denominators of the result are not zero. -/
def rubi04_03_02_01Rule040TwoPowersOfLinearInTanReductionNondegenerate : CalculusRule := {rubi04_03_02_01Rule040TwoPowersOfLinearInTanReduction with
  id := rubi04_03_02_01Rule040TwoPowersOfLinearInTanReduction.id ++ "Nondegenerate"
  conditions := rubi04_03_02_01Rule040TwoPowersOfLinearInTanReduction.conditions ++ [.ne (.var "f") (.int 0)]}

theorem rubi04_03_02_01Rule040TwoPowersOfLinearInTanReductionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_02_01Rule040TwoPowersOfLinearInTanReductionNondegenerate.conditions rubi04_03_02_01Rule040TwoPowersOfLinearInTanReductionNondegenerate.body
        rubi04_03_02_01Rule040TwoPowersOfLinearInTanReductionNondegenerate.result rubi04_03_02_01Rule040TwoPowersOfLinearInTanReductionNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_02_01Rule040TwoPowersOfLinearInTanReductionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_02_01Rule040TwoPowersOfLinearInTanReductionNondegenerate, rubi04_03_02_01Rule040TwoPowersOfLinearInTanReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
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
  obtain ⟨H1, hq1, H2, Ho1, -, -, H3⟩ := hc
  have hv1 : a ≠ 0 := fun h => H1 (by
      rw [h, (pow_eq_zero_iff two_ne_zero).1 (show b ^ 2 = 0 by
        linear_combination 1 * (hq1 - a * h))]; ring)
  obtain ⟨⟨H4, H5⟩, H6, H7⟩ := hF
  have hp1 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + 1) (r := P.pow (c + d * I.tan
      (e + f * x)) n * (c + d * I.tan (e + f * x))) 1 1 H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.tan (e + f * x)) (e := m + -1) (r := P.pow (a + b * I.tan
      (e + f * x)) m * (a + b * I.tan (e + f * x))⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + 1 + -1) (r := P.pow (c + d * I.tan
      (e + f * x)) n) 1 0 H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := a + b * I.tan (e + f * x)) (e := m + 1) (r := P.pow (a + b * I.tan
      (e + f * x)) m * (a + b * I.tan (e + f * x))) 1 1 H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn1 : m ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : a * d - b * c ≠ 0 := fun h => H1 (by linear_combination -1 * h)
  have hn3 : 2 * f * m * (b * c + -1 * a * d) ≠ 0 := by
    rw [show 2 * f * m * (b * c + -1 * a * d) = (-2) * f * m * (a * d - b * c) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (hn1)) (hn2)
  have hn4 : 2 * a * m * (b * c + -1 * a * d) ≠ 0 := by
    rw [show 2 * a * m * (b * c + -1 * a * d) = (-2) * a * m * (a * d - b * c) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hv1)) (hn1)) (hn2)
  refine ⟨⟨⟨⟨H6, hp4.1⟩, H6, H7⟩, H6⟩, ⟨⟨⟨⟨⟨H6, H5⟩, H6, hp1.1⟩, hn3⟩, hn4⟩,
      fun _ => FunctionHasDerivativeAt.tan L.fn H6 rfl, fun _ => FunctionHasDerivativeAt.tan L.fn H6 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.tan (e + f * x)) m * P.pow (c + d * I.tan
      (e + f * x)) n * I.tan (e + f * x) ^ 2 * (a * d * n + a * d + b * c * m + b * d * m * I.tan
      (e + f * x) + b * d * n * I.tan (e + f * x) + b * d * I.tan (e + f * x)))) / (2 * a * m *
      (a + b * I.tan (e + f * x)) * (a * d - b * c))) hq1 ?_
  have hx1 : a + b * I.tan (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H5)
  rw [show a * d - b * c = -1 * (b * c + -1 * a * d) by ring]
  generalize I.tan (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (c + d * X1) n = X3 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : b * c + -1 * a * d = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi04_03_02_01Rule040TwoPowersOfLinearInTanReductionNondegenerate_holds_complex : rubi04_03_02_01Rule040TwoPowersOfLinearInTanReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi04_03_02_01Rule040TwoPowersOfLinearInTanReductionNondegenerate_holds_of_laws InterpretationLaws.complex .complex

/-- `rubi04_03_02_01Rule041TwoPowersOfLinearInTanReduction` where the denominators of the result are not zero. -/
def rubi04_03_02_01Rule041TwoPowersOfLinearInTanReductionNondegenerate : CalculusRule := {rubi04_03_02_01Rule041TwoPowersOfLinearInTanReduction with
  id := rubi04_03_02_01Rule041TwoPowersOfLinearInTanReduction.id ++ "Nondegenerate"
  conditions := rubi04_03_02_01Rule041TwoPowersOfLinearInTanReduction.conditions ++ [.ne (.var "f") (.int 0)]}

theorem rubi04_03_02_01Rule041TwoPowersOfLinearInTanReductionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_02_01Rule041TwoPowersOfLinearInTanReductionNondegenerate.conditions rubi04_03_02_01Rule041TwoPowersOfLinearInTanReductionNondegenerate.body
        rubi04_03_02_01Rule041TwoPowersOfLinearInTanReductionNondegenerate.result rubi04_03_02_01Rule041TwoPowersOfLinearInTanReductionNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_02_01Rule041TwoPowersOfLinearInTanReductionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_02_01Rule041TwoPowersOfLinearInTanReductionNondegenerate, rubi04_03_02_01Rule041TwoPowersOfLinearInTanReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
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
  obtain ⟨H1, hq1, H2, Ho1, H3, -, -, H4⟩ := hc
  have hv1 : a ≠ 0 := fun h => H1 (by
      rw [h, (pow_eq_zero_iff two_ne_zero).1 (show b ^ 2 = 0 by
        linear_combination 1 * (hq1 - a * h))]; ring)
  obtain ⟨⟨H5, H6⟩, H7, H8⟩ := hF
  have hp1 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + -1 * 1) (r := P.pow (c + d * I.tan
      (e + f * x)) n * (c + d * I.tan (e + f * x))⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.tan (e + f * x)) (e := m + -1) (r := P.pow (a + b * I.tan
      (e + f * x)) m * (a + b * I.tan (e + f * x))⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + -1 * 1 + -1) (r := P.pow
      (c + d * I.tan (e + f * x)) n * ((c + d * I.tan (e + f * x)) ^ 2)⁻¹) 1 (-2) H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + -1 * 2) (r := P.pow (c + d * I.tan
      (e + f * x)) n * ((c + d * I.tan (e + f * x)) ^ 2)⁻¹) 1 (-2) H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  refine ⟨⟨⟨⟨H7, H6⟩, H7, hp4.1⟩, H7⟩, ⟨⟨⟨⟨⟨H7, H6⟩, H7, hp1.1⟩, mul_ne_zero (H4) (H3)⟩,
      mul_ne_zero (hv1) (H3)⟩, fun _ => FunctionHasDerivativeAt.tan L.fn H7 rfl, fun _ => FunctionHasDerivativeAt.tan L.fn H7 rfl⟩,
      ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.tan (e + f * x)) m * P.pow (c + d * I.tan
      (e + f * x)) n * d * m * I.tan (e + f * x))) / (a * (m + n - 1) * (a + b * I.tan
      (e + f * x)) * (c + d * I.tan (e + f * x)))) hq1 ?_
  have hx1 : a + b * I.tan (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hx2 : c + d * I.tan (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H8)
  rw [show m + n - 1 = m + n + -1 * 1 by ring]
  generalize I.tan (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (c + d * X1) n = X3 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : c + d * X1 = D2 at *
  generalize eD3 : m + n + -1 * 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi04_03_02_01Rule041TwoPowersOfLinearInTanReductionNondegenerate_holds_complex : rubi04_03_02_01Rule041TwoPowersOfLinearInTanReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi04_03_02_01Rule041TwoPowersOfLinearInTanReductionNondegenerate_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
