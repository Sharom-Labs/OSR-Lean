module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_02_01.StatedRules022To042WithTwoPowersOfLinearInTan
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter04.Section04_03.Lemmas
import OSR.Rubi.Chapter04.Section04_03_02_01.Lemmas
import OSR.Rubi.Chapter04.Section04_03_02_01.ProofsTangentRootQuotientAtStationaryPhase -- shake: keep (proof discovery)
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

/-- 4.3.2.1 #26 fails over `ℂ`: at `a = c = 1`, `b = i`, `d = e = f = 0`, the integrand is constant
  and the result divides by `f`. -/
theorem rubi04_03_02_01Rule026TwoPowersOfLinearInTanReduction_not_holds_complex :
    ¬rubi04_03_02_01Rule026TwoPowersOfLinearInTanReduction.HoldsForAllExponents .complex := OSR.Calculus.CalculusRule.HoldsForAllExponents.not_of_off_all_cuts (by decide) <| by
  intro h
  let env : String → ℂ := fun s => if s = "a" then 1 else if s = "b" then Complex.I else if s = "c"
    then 1 else if s = "m" then 1 else if s = "n" then -1 else 0
  have hcs : ∀ c ∈ rubi04_03_02_01Rule026TwoPowersOfLinearInTanReduction.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c := by
    simp [rubi04_03_02_01Rule026TwoPowersOfLinearInTanReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.complex, FieldInterpretation.complex, env,
      Section04_03.exists_intValue_two, Section04_03_02_01.two_is_nonneg_integer]
    norm_num [Complex.cpow_neg_one]
  have hF : ∀ᶠ v in 𝓝 (0 : ℂ), DefinedWithPowers FieldInterpretation.complex PowerExtension.complex
      (Function.update env "x" v) rubi04_03_02_01Rule026TwoPowersOfLinearInTanReduction.body := by
    simp [rubi04_03_02_01Rule026TwoPowersOfLinearInTanReduction, DefinedWithPowers, evalWithPowers, PowerExtension.complex, FieldInterpretation.complex, env, Function.update]
  have hG := ((h env hcs 0 hF).2 (fun s v => evalWithPowers FieldInterpretation.complex PowerExtension.complex
      (Function.update env "x" 0) ((rubi04_03_02_01Rule026TwoPowersOfLinearInTanReduction.integrals.lookup s).getD rubi04_03_02_01Rule026TwoPowersOfLinearInTanReduction.body)
        * v)
    (fun i hi => by
      have hJ : ((rubi04_03_02_01Rule026TwoPowersOfLinearInTanReduction.integrals.lookup i.1).getD rubi04_03_02_01Rule026TwoPowersOfLinearInTanReduction.body) = i.2 := by
        simp [rubi04_03_02_01Rule026TwoPowersOfLinearInTanReduction] at hi
        rcases hi with rfl <;> rfl
      rw [hJ]
      exact ((hasDerivAt_id' (0 : ℂ)).const_mul _).congr_deriv (mul_one _))).1.self_of_nhds
  simp [rubi04_03_02_01Rule026TwoPowersOfLinearInTanReduction, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, PowerExtension.complex, FieldInterpretation.complex, env,
    Function.update,
    Section04_03.exists_intValue_two, Section04_03.neg_one_not_nonneg_integer] at hG

/-- 4.3.2.1 #27 fails over `ℂ`: at `a = c = 1`, `b = i`, `d = e = f = 0`, the integrand is constant
  and the result divides by `f`. -/
theorem rubi04_03_02_01Rule027TwoPowersOfLinearInTanReduction_not_holds_complex :
    ¬rubi04_03_02_01Rule027TwoPowersOfLinearInTanReduction.HoldsForAllExponents .complex := OSR.Calculus.CalculusRule.HoldsForAllExponents.not_of_off_all_cuts (by decide) <| by
  intro h
  let env : String → ℂ := fun s => if s = "a" then 1 else if s = "b" then Complex.I else if s = "c"
    then 1 else if s = "m" then -1 else if s = "n" then 1 else 0
  have hcs : ∀ c ∈ rubi04_03_02_01Rule027TwoPowersOfLinearInTanReduction.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c := by
    simp [rubi04_03_02_01Rule027TwoPowersOfLinearInTanReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.complex, FieldInterpretation.complex, env,
      Section04_03.exists_intValue_two, Section04_03_02_01.two_is_nonneg_integer]
    norm_num [Complex.cpow_neg_one]
  have hF : ∀ᶠ v in 𝓝 (0 : ℂ), DefinedWithPowers FieldInterpretation.complex PowerExtension.complex
      (Function.update env "x" v) rubi04_03_02_01Rule027TwoPowersOfLinearInTanReduction.body := by
    simp [rubi04_03_02_01Rule027TwoPowersOfLinearInTanReduction, DefinedWithPowers, evalWithPowers, PowerExtension.complex, FieldInterpretation.complex, env, Function.update]
  have hG := ((h env hcs 0 hF).2 (fun s v => evalWithPowers FieldInterpretation.complex PowerExtension.complex
      (Function.update env "x" 0) ((rubi04_03_02_01Rule027TwoPowersOfLinearInTanReduction.integrals.lookup s).getD rubi04_03_02_01Rule027TwoPowersOfLinearInTanReduction.body)
        * v)
    (fun i hi => by
      have hJ : ((rubi04_03_02_01Rule027TwoPowersOfLinearInTanReduction.integrals.lookup i.1).getD rubi04_03_02_01Rule027TwoPowersOfLinearInTanReduction.body) = i.2 := by
        simp [rubi04_03_02_01Rule027TwoPowersOfLinearInTanReduction] at hi
        rcases hi with rfl <;> rfl
      rw [hJ]
      exact ((hasDerivAt_id' (0 : ℂ)).const_mul _).congr_deriv (mul_one _))).1.self_of_nhds
  simp [rubi04_03_02_01Rule027TwoPowersOfLinearInTanReduction, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, PowerExtension.complex, FieldInterpretation.complex, env,
    Function.update,
    Section04_03.exists_intValue_two, Section04_03.neg_one_not_nonneg_integer] at hG

end

/-! Integrands that are monomials in two functions of the argument. -/

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `rubi04_03_02_01Rule026TwoPowersOfLinearInTanReduction` where the denominators of the result are not zero. -/
def rubi04_03_02_01Rule026TwoPowersOfLinearInTanReductionNondegenerate : CalculusRule := {rubi04_03_02_01Rule026TwoPowersOfLinearInTanReduction with
  id := rubi04_03_02_01Rule026TwoPowersOfLinearInTanReduction.id ++ "Nondegenerate"
  conditions := rubi04_03_02_01Rule026TwoPowersOfLinearInTanReduction.conditions ++ [.ne (.app2 .add (.var "n") (.int 1)) (.int 0), .ne (.var "f")
      (.int 0)]}

theorem rubi04_03_02_01Rule026TwoPowersOfLinearInTanReductionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_02_01Rule026TwoPowersOfLinearInTanReductionNondegenerate.conditions rubi04_03_02_01Rule026TwoPowersOfLinearInTanReductionNondegenerate.body
        rubi04_03_02_01Rule026TwoPowersOfLinearInTanReductionNondegenerate.result rubi04_03_02_01Rule026TwoPowersOfLinearInTanReductionNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_02_01Rule026TwoPowersOfLinearInTanReductionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_02_01Rule026TwoPowersOfLinearInTanReductionNondegenerate, rubi04_03_02_01Rule026TwoPowersOfLinearInTanReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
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
  obtain ⟨H1, hq1, H2, hq2, Ho1, H3, H4⟩ := hc
  obtain rfl : m = -n := by linear_combination hq2
  have hv1 : b ≠ 0 := fun h => H1 (by
      rw [h, (pow_eq_zero_iff two_ne_zero).1 (show a ^ 2 = 0 by
        linear_combination hq1 - 1 * b * h)]; ring)
  have hv2 : a * c - b * d ≠ 0 := fun h => (mul_ne_zero H2 (pow_ne_zero 2 hv1))
      (by linear_combination (-1) * ((a * c + b * d) * h + (-c ^ 2) * hq1))
  obtain ⟨⟨H5, H6⟩, H7, H8⟩ := hF
  have hp1 := L.shift (v := a + b * I.tan (e + f * x)) (e := (-n) + -1 * 1) (r := P.pow
      (a + b * I.tan (e + f * x)) (-n) * (a + b * I.tan (e + f * x))⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + 1) (r := P.pow (c + d * I.tan
      (e + f * x)) n * (c + d * I.tan (e + f * x))) 1 1 H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := a + b * I.tan (e + f * x)) (e := (-n) + -1 * 1 + -1) (r := P.pow
      (a + b * I.tan (e + f * x)) (-n) * ((a + b * I.tan (e + f * x)) ^ 2)⁻¹) 1 (-2) H6 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + 1 + -1) (r := P.pow (c + d * I.tan
      (e + f * x)) n) 1 0 H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn1 : f * ((-n) + -1 * 1) * (a * c + -1 * b * d) ≠ 0 := by
    rw [show f * ((-n) + -1 * 1) * (a * c + -1 * b * d) = (-1) * (n + 1) * f *
        (a * c - b * d) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (H4)) (hv2)
  have hn2 : a * c + -1 * b * d ≠ 0 := fun h => hv2 (by linear_combination h)
  refine ⟨⟨⟨H7, hp1.1⟩, H7, hp2.1⟩, ⟨⟨⟨⟨⟨H7, hp1.1⟩, H7, hp2.1⟩, hn1⟩, hn2⟩,
      fun _ => FunctionHasDerivativeAt.tan L.fn H7 rfl, fun _ => FunctionHasDerivativeAt.tan L.fn H7 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.tan (e + f * x)) (-n) * P.pow (c + d * I.tan
      (e + f * x)) n * (a * c + 2 * a * d * I.tan (e + f * x) + b * d * I.tan (e + f * x) ^ 2)) /
      ((a + b * I.tan (e + f * x)) ^ 2 * (a * c - b * d))) hq1 ?_
  have hx1 : a + b * I.tan (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hn3 : (-n) + -1 * 1 ≠ 0 := fun h => H3 (by linear_combination -h)
  rw [show a * c - b * d = a * c + -1 * b * d by ring]
  generalize I.tan (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) (-n) = X2 at *
  generalize P.pow (c + d * X1) n = X3 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : (-n) + -1 * 1 = D2 at *
  generalize eD3 : a * c + -1 * b * d = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi04_03_02_01Rule026TwoPowersOfLinearInTanReductionNondegenerate_holds_complex : rubi04_03_02_01Rule026TwoPowersOfLinearInTanReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi04_03_02_01Rule026TwoPowersOfLinearInTanReductionNondegenerate_holds_of_laws InterpretationLaws.complex

/-- `rubi04_03_02_01Rule027TwoPowersOfLinearInTanReduction` where the denominators of the result are not zero. -/
def rubi04_03_02_01Rule027TwoPowersOfLinearInTanReductionNondegenerate : CalculusRule := {rubi04_03_02_01Rule027TwoPowersOfLinearInTanReduction with
  id := rubi04_03_02_01Rule027TwoPowersOfLinearInTanReduction.id ++ "Nondegenerate"
  conditions := rubi04_03_02_01Rule027TwoPowersOfLinearInTanReduction.conditions ++ [.ne (.var "f") (.int 0)]}

theorem rubi04_03_02_01Rule027TwoPowersOfLinearInTanReductionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_02_01Rule027TwoPowersOfLinearInTanReductionNondegenerate.conditions rubi04_03_02_01Rule027TwoPowersOfLinearInTanReductionNondegenerate.body
        rubi04_03_02_01Rule027TwoPowersOfLinearInTanReductionNondegenerate.result rubi04_03_02_01Rule027TwoPowersOfLinearInTanReductionNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_02_01Rule027TwoPowersOfLinearInTanReductionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_02_01Rule027TwoPowersOfLinearInTanReductionNondegenerate, rubi04_03_02_01Rule027TwoPowersOfLinearInTanReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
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
  obtain rfl : m = -n := by linear_combination hq2
  have hv1 : b ≠ 0 := fun h => H1 (by
      rw [h, (pow_eq_zero_iff two_ne_zero).1 (show a ^ 2 = 0 by
        linear_combination hq1 - 1 * b * h)]; ring)
  obtain ⟨⟨H4, H5⟩, H6, H7⟩ := hF
  have hp1 := L.shift (v := a + b * I.tan (e + f * x)) (e := (-n) + -1) (r := P.pow (a + b * I.tan
      (e + f * x)) (-n) * (a + b * I.tan (e + f * x))⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + -1) (r := P.pow (c + d * I.tan
      (e + f * x)) n * (c + d * I.tan (e + f * x))⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := a + b * I.tan (e + f * x)) (e := (-n) + 1) (r := P.pow (a + b * I.tan
      (e + f * x)) (-n) * (a + b * I.tan (e + f * x))) 1 1 H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + -1 * 1) (r := P.pow (c + d * I.tan
      (e + f * x)) n * (c + d * I.tan (e + f * x))⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn1 : n ≠ 0 := fun h0 => Ho1.elim (fun Ho1' => O.combination _ _ _ _ 2 0 1
      (by decide) Ho1' Ho1' (by push_cast; linear_combination (2) * h0)) (fun Ho1' =>
      (by norm_num : (1 / 2 : 𝕜) ≠ 0) (by linear_combination h0 - (1) * Ho1'))
  have hn2 : 2 * b * f * (-n) ≠ 0 := by
    rw [show 2 * b * f * (-n) = (-2) * b * f * n by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hv1)) (H3)) (hn1)
  refine ⟨⟨⟨H6, hp3.1⟩, H6, hp4.1⟩, ⟨⟨⟨⟨⟨H6, H5⟩, H6, H7⟩, hn2⟩, mul_ne_zero (by norm_num)
      (pow_ne_zero _ (hv1))⟩, fun _ => FunctionHasDerivativeAt.tan L.fn H6 rfl, fun _ => FunctionHasDerivativeAt.tan L.fn H6 rfl⟩,
      ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.tan (e + f * x)) (-n) * P.pow (c + d * I.tan
      (e + f * x)) n * (a * c + 2 * b * c * I.tan (e + f * x) + b * d * I.tan (e + f * x) ^ 2))) /
      (2 * b ^ 2 * (a + b * I.tan (e + f * x)) * (c + d * I.tan (e + f * x)))) hq1 ?_
  have hx1 : a + b * I.tan (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hx2 : c + d * I.tan (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H7)
  generalize I.tan (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) (-n) = X2 at *
  generalize P.pow (c + d * X1) n = X3 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : c + d * X1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi04_03_02_01Rule027TwoPowersOfLinearInTanReductionNondegenerate_holds_complex : rubi04_03_02_01Rule027TwoPowersOfLinearInTanReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi04_03_02_01Rule027TwoPowersOfLinearInTanReductionNondegenerate_holds_of_laws InterpretationLaws.complex .complex

end

end OSR.Rubi
