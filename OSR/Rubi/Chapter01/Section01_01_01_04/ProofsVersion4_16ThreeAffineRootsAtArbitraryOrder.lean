module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_04.StatedVersion4_16Rules008To024WithPowersOfLinear
public import OSR.Rubi.Chapter01.Section01_01_01_04.StatedVersion4_16Rules025To042WithPowersOfLinear
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter01.Section01_01_01_04.ProofsThreeAffineRootsAtArbitraryOrder

@[expose] public noncomputable section

/-! # Integer shifts in affine square-root recurrences

The leading power may have any order. The only slope tests are for written
scalar divisors; an affine radicand in a new denominator may be stationary
but cannot be identically zero.
-/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The recurrence on its written divisor domain. -/
def rubi01_01_01_04Version4_16Rule020LinearPowerTimesThreeSqrtsOfLinearReductionWithWrittenDivisors : CalculusRule := { rubi01_01_01_04Version4_16Rule020LinearPowerTimesThreeSqrtsOfLinearReduction with
  id := "integration.rubi01_01_01_04Version4_16Rule020LinearPowerTimesThreeSqrtsOfLinearReductionWithWrittenDivisors"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q:20"
  conditions := [.ne (.var "b") (.int 0),
    .ne (.app2 .add (.var "m") (.int 1)) (.int 0),
    .or (.ne (.var "c") (.int 0)) (.ne (.var "d") (.int 0)),
    .or (.ne (.var "e") (.int 0)) (.ne (.var "f") (.int 0)),
    .or (.ne (.var "g") (.int 0)) (.ne (.var "h") (.int 0))] }

private theorem rubi01_01_01_04Version4_16Rule020LinearPowerTimesThreeSqrtsOfLinearReductionWithWrittenDivisors_holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (E : QuadraticRadicandNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_04Version4_16Rule020LinearPowerTimesThreeSqrtsOfLinearReductionWithWrittenDivisors.conditions rubi01_01_01_04Version4_16Rule020LinearPowerTimesThreeSqrtsOfLinearReductionWithWrittenDivisors.body rubi01_01_01_04Version4_16Rule020LinearPowerTimesThreeSqrtsOfLinearReductionWithWrittenDivisors.result
        rubi01_01_01_04Version4_16Rule020LinearPowerTimesThreeSqrtsOfLinearReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi01_01_01_04Version4_16Rule020LinearPowerTimesThreeSqrtsOfLinearReductionWithWrittenDivisors) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi01_01_01_04Version4_16Rule020LinearPowerTimesThreeSqrtsOfLinearReductionWithWrittenDivisors, rubi01_01_01_04Version4_16Rule020LinearPowerTimesThreeSqrtsOfLinearReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF hN ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "e" = e,
      env "f" = f, env "g" = g, env "h" = h₀ at *
  obtain ⟨H1, hn14, hCD, hEF, hGH⟩ := hc
  obtain ⟨⟨⟨H5, H6⟩, H7⟩, H8⟩ := hF
  have hp1 := L.shift (v := a + b * x) (e := m + 1) (r := P.pow (a + b
      * x) m * (a + b * x)) 1 1 H5 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x) (e := m + 1 + -1) (r := P.pow (a + b
      * x) m) 1 0 H5 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2]
  have hn3 := affine_rad_ne_zero E hCD (hN.mono fun _ hv => hv.1.1.2)
  have hn6 := affine_rad_ne_zero E hEF (hN.mono fun _ hv => hv.1.2)
  have hn9 := affine_rad_ne_zero E hGH (hN.mono fun _ hv => hv.2)
  have hn10 := mul_ne_zero (mul_ne_zero (L.root_ne_zero H6 hn3) (L.root_ne_zero H7 hn6)) (L.root_ne_zero H8 hn9)
  have hn12 := mul_ne_zero H1 hn14
  have hn13 : 2 * b * (m + 1) ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) H1) hn14
  refine ⟨⟨hp1.1, ⟨⟨H6, H7⟩, H8⟩, hn10⟩, ⟨⟨⟨⟨⟨⟨hp1.1, H6⟩, H7⟩, H8⟩, hn12⟩, hn13⟩, ⟨fun _ => hn3,
      fun _ => hn6⟩, fun _ => hn9⟩, ?_⟩
  have hx1 : I.root (c + d * x) 2 ≠ 0 := (L.root_ne_zero H6 hn3)
  have hx2 : I.root (e + f * x) 2 ≠ 0 := (L.root_ne_zero H7 hn6)
  have hx3 : I.root (g + h₀ * x) 2 ≠ 0 := (L.root_ne_zero H8 hn9)
  have hs1 := L.root_sq _ H6
  have hs2 := L.root_sq _ H7
  have hs3 := L.root_sq _ H8
  generalize P.pow (a + b * x) m = X1 at *
  generalize I.root (c + d * x) 2 = X2 at *
  generalize I.root (e + f * x) 2 = X3 at *
  generalize I.root (g + h₀ * x) 2 = X4 at *
  obtain rfl : c = -(d * x) + X2 ^ 2 := by linear_combination -hs1
  obtain rfl : e = -(f * x) + X3 ^ 2 := by linear_combination -hs2
  obtain rfl : g = -(h₀ * x) + X4 ^ 2 := by linear_combination -hs3
  generalize eD1 : (-(d * x) + X2 ^ 2) + d * x = D1 at *
  generalize eD2 : (-(f * x) + X3 ^ 2) + f * x = D2 at *
  generalize eD3 : (-(h₀ * x) + X4 ^ 2) + h₀ * x = D3 at *
  generalize eD4 : m + 1 = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  field_simp
  ring

theorem rubi01_01_01_04Version4_16Rule020LinearPowerTimesThreeSqrtsOfLinearReductionWithWrittenDivisors_holds_real :
    rubi01_01_01_04Version4_16Rule020LinearPowerTimesThreeSqrtsOfLinearReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_01_01_04Version4_16Rule020LinearPowerTimesThreeSqrtsOfLinearReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real .real

theorem rubi01_01_01_04Version4_16Rule020LinearPowerTimesThreeSqrtsOfLinearReductionWithWrittenDivisors_instance_real :
    let I := FieldInterpretation.real
    let P := PowerExtension.real
    let env : String → ℝ := fun k => if k = "m" then 1/3 else if k = "d" then 0 else 1
    (∀ c ∈ rubi01_01_01_04Version4_16Rule020LinearPowerTimesThreeSqrtsOfLinearReductionWithWrittenDivisors.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) rubi01_01_01_04Version4_16Rule020LinearPowerTimesThreeSqrtsOfLinearReductionWithWrittenDivisors.body := by
  norm_num [rubi01_01_01_04Version4_16Rule020LinearPowerTimesThreeSqrtsOfLinearReductionWithWrittenDivisors, rubi01_01_01_04Version4_16Rule020LinearPowerTimesThreeSqrtsOfLinearReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, PowerExtension.real, Function.update, intValue?_eq_some_iff, ComplexFunctions.sqrt]

theorem rubi01_01_01_04Version4_16Rule020LinearPowerTimesThreeSqrtsOfLinearReductionWithWrittenDivisors_holds_complex :
    rubi01_01_01_04Version4_16Rule020LinearPowerTimesThreeSqrtsOfLinearReductionWithWrittenDivisors.HoldsForAllExponents .complex :=
  (.of_off_all_cuts (by decide) <| rubi01_01_01_04Version4_16Rule020LinearPowerTimesThreeSqrtsOfLinearReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex .complex)

theorem rubi01_01_01_04Version4_16Rule020LinearPowerTimesThreeSqrtsOfLinearReductionWithWrittenDivisors_instance_complex :
    let I := FieldInterpretation.complex
    let P := PowerExtension.complex
    let env : String → ℂ := fun k => if k = "m" then 1/3 else if k = "d" then 0 else 1
    (∀ c ∈ rubi01_01_01_04Version4_16Rule020LinearPowerTimesThreeSqrtsOfLinearReductionWithWrittenDivisors.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) rubi01_01_01_04Version4_16Rule020LinearPowerTimesThreeSqrtsOfLinearReductionWithWrittenDivisors.body := by
  norm_num [rubi01_01_01_04Version4_16Rule020LinearPowerTimesThreeSqrtsOfLinearReductionWithWrittenDivisors, rubi01_01_01_04Version4_16Rule020LinearPowerTimesThreeSqrtsOfLinearReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.complex, PowerExtension.complex, Function.update, intValue?_eq_some_iff, ComplexFunctions.sqrt, Complex.mem_slitPlane_iff]

/-- The recurrence on its written divisor domain. -/
def rubi01_01_01_04Version4_16Rule022LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReductionWithWrittenDivisors : CalculusRule := { rubi01_01_01_04Version4_16Rule022LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReduction with
  id := "integration.rubi01_01_01_04Version4_16Rule022LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReductionWithWrittenDivisors"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q:22"
  conditions := [.ne (.var "d") (.int 0),
    .ne (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 3)) (.int 0),
    .or (.ne (.var "e") (.int 0)) (.ne (.var "f") (.int 0)),
    .or (.ne (.var "g") (.int 0)) (.ne (.var "h") (.int 0))] }

private theorem rubi01_01_01_04Version4_16Rule022LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReductionWithWrittenDivisors_holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (E : QuadraticRadicandNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_04Version4_16Rule022LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReductionWithWrittenDivisors.conditions rubi01_01_01_04Version4_16Rule022LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReductionWithWrittenDivisors.body rubi01_01_01_04Version4_16Rule022LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReductionWithWrittenDivisors.result
        rubi01_01_01_04Version4_16Rule022LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi01_01_01_04Version4_16Rule022LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReductionWithWrittenDivisors) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi01_01_01_04Version4_16Rule022LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReductionWithWrittenDivisors, rubi01_01_01_04Version4_16Rule022LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF hN ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "e" = e, env "f" = f, env "g" = g,
      env "h" = h₀, env "c" = c, env "d" = d at *
  obtain ⟨H4, hn12, hEF, hGH⟩ := hc
  obtain ⟨⟨⟨H5, H6⟩, H7⟩, H8, H9⟩ := hF
  have hp1 := L.shift (v := a + b * x) (e := m + -1) (r := P.pow (a + b
      * x) m * (a + b * x)⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x) (e := m + -1 * 1) (r := P.pow (a + b
      * x) m * (a + b * x)⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2]
  have hn3 := affine_rad_ne_zero E hEF (hN.mono fun _ hv => hv.1.1.2)
  have hn6 := affine_rad_ne_zero E hGH (hN.mono fun _ hv => hv.1.2)
  have hn7 := mul_ne_zero (mul_ne_zero H9 (L.root_ne_zero H6 hn3)) (L.root_ne_zero H7 hn6)
  have hn9 := mul_ne_zero H4 hn12
  have hn11 := L.ne_zero_of_root_ne_zero H8 H9
  refine ⟨⟨hp2.1, ⟨⟨H8, H6⟩, H7⟩, hn7⟩, ⟨⟨⟨⟨⟨⟨H5, H8⟩, H6⟩, H7⟩, hn9⟩, hn9⟩, ⟨fun _ => hn11,
      fun _ => hn3⟩, fun _ => hn6⟩, ?_⟩
  have hx1 : I.root (e + f * x) 2 ≠ 0 := (L.root_ne_zero H6 hn3)
  have hx2 : I.root (g + h₀ * x) 2 ≠ 0 := (L.root_ne_zero H7 hn6)
  have hx3 : a + b * x ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hs1 := L.root_sq _ H6
  have hs2 := L.root_sq _ H7
  have hs3 := L.root_sq _ H8
  generalize P.pow (a + b * x) m = X1 at *
  generalize I.root (e + f * x) 2 = X2 at *
  generalize I.root (g + h₀ * x) 2 = X3 at *
  generalize I.root (c + d * x) 2 = X4 at *
  obtain rfl : e = -(f * x) + X2 ^ 2 := by linear_combination -hs1
  obtain rfl : g = -(h₀ * x) + X3 ^ 2 := by linear_combination -hs2
  obtain rfl : c = -(d * x) + X4 ^ 2 := by linear_combination -hs3
  generalize eD1 : a + b * x = D1 at *
  generalize eD2 : (-(d * x) + X4 ^ 2) + d * x = D2 at *
  generalize eD3 : (-(f * x) + X2 ^ 2) + f * x = D3 at *
  generalize eD4 : (-(h₀ * x) + X3 ^ 2) + h₀ * x = D4 at *
  generalize eD5 : 2 * m + 3 = D5 at *
  field_simp
  subst eD1 eD2 eD3 eD4 eD5
  field_simp
  ring

theorem rubi01_01_01_04Version4_16Rule022LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReductionWithWrittenDivisors_holds_real :
    rubi01_01_01_04Version4_16Rule022LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_01_01_04Version4_16Rule022LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real .real

theorem rubi01_01_01_04Version4_16Rule022LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReductionWithWrittenDivisors_instance_real :
    let I := FieldInterpretation.real
    let P := PowerExtension.real
    let env : String → ℝ := fun k => if k = "m" then 1/3 else if k = "f" then 0 else 1
    (∀ c ∈ rubi01_01_01_04Version4_16Rule022LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReductionWithWrittenDivisors.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) rubi01_01_01_04Version4_16Rule022LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReductionWithWrittenDivisors.body := by
  norm_num [rubi01_01_01_04Version4_16Rule022LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReductionWithWrittenDivisors, rubi01_01_01_04Version4_16Rule022LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, PowerExtension.real, Function.update, intValue?_eq_some_iff, ComplexFunctions.sqrt]

theorem rubi01_01_01_04Version4_16Rule022LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReductionWithWrittenDivisors_holds_complex :
    rubi01_01_01_04Version4_16Rule022LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReductionWithWrittenDivisors.HoldsForAllExponents .complex :=
  (.of_off_all_cuts (by decide) <| rubi01_01_01_04Version4_16Rule022LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex .complex)

theorem rubi01_01_01_04Version4_16Rule022LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReductionWithWrittenDivisors_instance_complex :
    let I := FieldInterpretation.complex
    let P := PowerExtension.complex
    let env : String → ℂ := fun k => if k = "m" then 1/3 else if k = "f" then 0 else 1
    (∀ c ∈ rubi01_01_01_04Version4_16Rule022LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReductionWithWrittenDivisors.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) rubi01_01_01_04Version4_16Rule022LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReductionWithWrittenDivisors.body := by
  norm_num [rubi01_01_01_04Version4_16Rule022LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReductionWithWrittenDivisors, rubi01_01_01_04Version4_16Rule022LinearPowerTimesTwoSqrtsOfLinearOverSqrtLinearReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.complex, PowerExtension.complex, Function.update, intValue?_eq_some_iff, ComplexFunctions.sqrt, Complex.mem_slitPlane_iff]

/-- The recurrence on its written divisor domain. -/
def rubi01_01_01_04Version4_16Rule034LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReductionWithWrittenDivisors : CalculusRule := { rubi01_01_01_04Version4_16Rule034LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReduction with
  id := "integration.rubi01_01_01_04Version4_16Rule034LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReductionWithWrittenDivisors"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.4 (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q:34"
  conditions := [.ne (.var "f") (.int 0),
    .ne (.var "h") (.int 0),
    .ne (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1)) (.int 0),
    .or (.ne (.var "c") (.int 0)) (.ne (.var "d") (.int 0))] }

private theorem rubi01_01_01_04Version4_16Rule034LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReductionWithWrittenDivisors_holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (E : QuadraticRadicandNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_04Version4_16Rule034LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReductionWithWrittenDivisors.conditions rubi01_01_01_04Version4_16Rule034LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReductionWithWrittenDivisors.body rubi01_01_01_04Version4_16Rule034LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReductionWithWrittenDivisors.result
        rubi01_01_01_04Version4_16Rule034LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi01_01_01_04Version4_16Rule034LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReductionWithWrittenDivisors) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi01_01_01_04Version4_16Rule034LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReductionWithWrittenDivisors, rubi01_01_01_04Version4_16Rule034LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF hN ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "e" = e,
      env "f" = f, env "g" = g, env "h" = h₀ at *
  obtain ⟨H3, H4, hn13, hCD⟩ := hc
  obtain ⟨⟨H5, H6⟩, ⟨H7, H8⟩, H9⟩ := hF
  have hp1 := L.shift (v := a + b * x) (e := m + -1 * 1) (r := P.pow (a + b
      * x) m * (a + b * x)⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x) (e := m + -1 * 1 + -1) (r := P.pow (a + b
      * x) m * ((a + b * x) ^ 2)⁻¹) 1 (-2) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * x) (e := m + -1 * 2) (r := P.pow (a + b
      * x) m * ((a + b * x) ^ 2)⁻¹) 1 (-2) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2]
  have hn3 := affine_rad_ne_zero E hCD (hN.mono fun _ hv => hv.1.2)
  have hn6 := L.ne_zero_of_root_ne_zero H7 (left_ne_zero_of_mul H9)
  have hn9 := L.ne_zero_of_root_ne_zero H8 (right_ne_zero_of_mul H9)
  have hn10 := mul_ne_zero (mul_ne_zero (L.root_ne_zero H6 hn3) (L.root_ne_zero H7 hn6)) (L.root_ne_zero H8 hn9)
  have hn12 := mul_ne_zero (mul_ne_zero H3 H4) hn13
  refine ⟨⟨hp3.1, ⟨⟨H6, H7⟩, H8⟩, hn10⟩, ⟨⟨⟨⟨⟨⟨hp1.1, H6⟩, H7⟩, H8⟩, hn12⟩, hn12⟩, ⟨fun _ => hn3,
      fun _ => hn6⟩, fun _ => hn9⟩, ?_⟩
  have hx1 : I.root (c + d * x) 2 ≠ 0 := (L.root_ne_zero H6 hn3)
  have hx2 : I.root (e + f * x) 2 ≠ 0 := (L.root_ne_zero H7 hn6)
  have hx3 : I.root (g + h₀ * x) 2 ≠ 0 := (L.root_ne_zero H8 hn9)
  have hx4 : a + b * x ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hs1 := L.root_sq _ H6
  have hs2 := L.root_sq _ H7
  have hs3 := L.root_sq _ H8
  generalize P.pow (a + b * x) m = X1 at *
  generalize I.root (c + d * x) 2 = X2 at *
  generalize I.root (e + f * x) 2 = X3 at *
  generalize I.root (g + h₀ * x) 2 = X4 at *
  obtain rfl : c = -(d * x) + X2 ^ 2 := by linear_combination -hs1
  obtain rfl : e = -(f * x) + X3 ^ 2 := by linear_combination -hs2
  obtain rfl : g = -(h₀ * x) + X4 ^ 2 := by linear_combination -hs3
  generalize eD1 : a + b * x = D1 at *
  generalize eD2 : (-(d * x) + X2 ^ 2) + d * x = D2 at *
  generalize eD3 : (-(f * x) + X3 ^ 2) + f * x = D3 at *
  generalize eD4 : (-(h₀ * x) + X4 ^ 2) + h₀ * x = D4 at *
  generalize eD5 : 2 * m + 1 = D5 at *
  field_simp
  subst eD1 eD2 eD3 eD4 eD5
  field_simp
  ring

theorem rubi01_01_01_04Version4_16Rule034LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReductionWithWrittenDivisors_holds_real :
    rubi01_01_01_04Version4_16Rule034LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_01_01_04Version4_16Rule034LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real .real

theorem rubi01_01_01_04Version4_16Rule034LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReductionWithWrittenDivisors_instance_real :
    let I := FieldInterpretation.real
    let P := PowerExtension.real
    let env : String → ℝ := fun k => if k = "m" then 1/3 else if k = "d" then 0 else 1
    (∀ c ∈ rubi01_01_01_04Version4_16Rule034LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReductionWithWrittenDivisors.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) rubi01_01_01_04Version4_16Rule034LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReductionWithWrittenDivisors.body := by
  norm_num [rubi01_01_01_04Version4_16Rule034LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReductionWithWrittenDivisors, rubi01_01_01_04Version4_16Rule034LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, PowerExtension.real, Function.update, intValue?_eq_some_iff, ComplexFunctions.sqrt]

theorem rubi01_01_01_04Version4_16Rule034LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReductionWithWrittenDivisors_holds_complex :
    rubi01_01_01_04Version4_16Rule034LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReductionWithWrittenDivisors.HoldsForAllExponents .complex :=
  (.of_off_all_cuts (by decide) <| rubi01_01_01_04Version4_16Rule034LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex .complex)

theorem rubi01_01_01_04Version4_16Rule034LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReductionWithWrittenDivisors_instance_complex :
    let I := FieldInterpretation.complex
    let P := PowerExtension.complex
    let env : String → ℂ := fun k => if k = "m" then 1/3 else if k = "d" then 0 else 1
    (∀ c ∈ rubi01_01_01_04Version4_16Rule034LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReductionWithWrittenDivisors.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) rubi01_01_01_04Version4_16Rule034LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReductionWithWrittenDivisors.body := by
  norm_num [rubi01_01_01_04Version4_16Rule034LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReductionWithWrittenDivisors, rubi01_01_01_04Version4_16Rule034LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.complex, PowerExtension.complex, Function.update, intValue?_eq_some_iff, ComplexFunctions.sqrt, Complex.mem_slitPlane_iff]

end OSR.Rubi
