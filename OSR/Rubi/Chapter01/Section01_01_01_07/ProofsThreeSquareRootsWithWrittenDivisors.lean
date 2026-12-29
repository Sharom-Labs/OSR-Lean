module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_07.StatedRules001To014AndVersion4_16Rules003To011
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionFormula

@[expose] public noncomputable section

/-! # Three square roots and arbitrary order shifts -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def rubi01_01_01_07Rule009LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReductionWithWrittenDivisors : CalculusRule := { rubi01_01_01_07Rule009LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReduction with
  id := "integration.rubi01_01_01_07Rule009LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReductionWithWrittenDivisors"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.7 P(x) (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q:14"
  conditions := [.ne (.var "d") (.int 0), .ne (.var "f") (.int 0), .ne (.var "h") (.int 0),
    .ne (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 3)) (.int 0)] }

theorem rubi01_01_01_07Rule009LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_07Rule009LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReductionWithWrittenDivisors.conditions rubi01_01_01_07Rule009LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReductionWithWrittenDivisors.body rubi01_01_01_07Rule009LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReductionWithWrittenDivisors.result rubi01_01_01_07Rule009LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_01_07Rule009LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReductionWithWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_07Rule009LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReductionWithWrittenDivisors, rubi01_01_01_07Rule009LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
      not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
      and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
      forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
      Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "A" = A, env "B" = B, env "C" = C,
      env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "h" = h₀ at *
  obtain ⟨hd, hf, hh, hm⟩ := hc
  obtain ⟨H7, ⟨⟨H8, H9⟩, H10⟩, H11⟩ := hF
  have hp1 := L.shift (v := a + b * x) (e := m + -1) (r := P.pow (a + b * x)
      m * (a + b * x)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x) (e := m + -1 * 1) (r := P.pow (a + b * x)
      m * (a + b * x)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2]
  have hn2 := mul_ne_zero (mul_ne_zero (mul_ne_zero hd hf) hh) hm
  have hn3 : I.root (c + d * x) 2 ≠ 0 := fun h => H11 (by
      linear_combination (I.root (e + f * x) 2 * I.root (g + h₀ * x) 2) * h)
  have hn4 := L.ne_zero_of_root_ne_zero H8 hn3
  have hn5 : c + d * x ≠ 0 := fun h => hn4 (by linear_combination h)
  have hn6 : I.root (e + f * x) 2 ≠ 0 := fun h => H11 (by
      linear_combination (I.root (c + d * x) 2 * I.root (g + h₀ * x) 2) * h)
  have hn7 := L.ne_zero_of_root_ne_zero H9 hn6
  have hn8 : e + f * x ≠ 0 := fun h => hn7 (by linear_combination h)
  have hn9 : I.root (g + h₀ * x) 2 ≠ 0 := fun h => H11 (by
      linear_combination (I.root (c + d * x) 2 * I.root (e + f * x) 2) * h)
  have hn10 := L.ne_zero_of_root_ne_zero H10 hn9
  have hn11 : g + h₀ * x ≠ 0 := fun h => hn10 (by linear_combination h)
  refine ⟨⟨hp2.1, ⟨⟨H8, H9⟩, H10⟩, H11⟩, ⟨⟨⟨⟨⟨⟨H7, H8⟩, H9⟩, H10⟩, hn2⟩, hn2⟩, ⟨fun _ => hn5,
      fun _ => hn8⟩, fun _ => hn11⟩, ?_⟩
  have hx1 : a + b * x ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hs1 := L.root_sq _ H8
  have hs2 := L.root_sq _ H9
  have hs3 := L.root_sq _ H10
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
  generalize eD5 : 2 * m + 3 = D5 at *
  field_simp
  subst eD1 eD2 eD3 eD4 eD5
  field_simp
  ring


theorem rubi01_01_01_07Rule009LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReductionWithWrittenDivisors_holds_real : rubi01_01_01_07Rule009LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReductionWithWrittenDivisors.HoldsForAllExponents .real := rubi01_01_01_07Rule009LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real


theorem rubi01_01_01_07Rule009LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReductionWithWrittenDivisors_holds_complex : rubi01_01_01_07Rule009LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_01_07Rule009LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex


theorem rubi01_01_01_07Rule009LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReductionWithWrittenDivisors_instance_real :
    let env : String → ℝ := fun k => if k = "b" ∨ k = "B" ∨ k = "C" ∨ k = "m" then 0 else 1
    (∀ c ∈ rubi01_01_01_07Rule009LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReductionWithWrittenDivisors.conditions, ConditionHoldsWithPowers .real .real env c) ∧
      DefinedWithPowers .real .real (Function.update env "x" 1) rubi01_01_01_07Rule009LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReductionWithWrittenDivisors.body := by
  norm_num [rubi01_01_01_07Rule009LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReductionWithWrittenDivisors, rubi01_01_01_07Rule009LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, PowerExtension.real, Function.update, intValue?_eq_some_iff, Real.sqrt_eq_rpow, ComplexFunctions.sqrt]

theorem rubi01_01_01_07Rule009LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReductionWithWrittenDivisors_instance_complex :
    let env : String → ℂ := fun k => if k = "b" ∨ k = "B" ∨ k = "C" ∨ k = "m" then 0 else 1
    (∀ c ∈ rubi01_01_01_07Rule009LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReductionWithWrittenDivisors.conditions, ConditionHoldsWithPowers .complex .complex env c) ∧
      DefinedWithPowers .complex .complex (Function.update env "x" 1) rubi01_01_01_07Rule009LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReductionWithWrittenDivisors.body := by
  norm_num [rubi01_01_01_07Rule009LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReductionWithWrittenDivisors, rubi01_01_01_07Rule009LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.complex, PowerExtension.complex, Function.update, intValue?_eq_some_iff, Real.sqrt_eq_rpow, ComplexFunctions.sqrt]

def rubi01_01_01_07Rule010LinearPowerTimesQuadraticBinomialOverThreeSqrtsOfLinearReductionWithWrittenDivisors : CalculusRule := { rubi01_01_01_07Rule010LinearPowerTimesQuadraticBinomialOverThreeSqrtsOfLinearReduction with
  id := "integration.rubi01_01_01_07Rule010LinearPowerTimesQuadraticBinomialOverThreeSqrtsOfLinearReductionWithWrittenDivisors"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.7 P(x) (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m:10"
  conditions := [.ne (.var "d") (.int 0), .ne (.var "f") (.int 0), .ne (.var "h") (.int 0),
    .ne (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 3)) (.int 0)] }

theorem rubi01_01_01_07Rule010LinearPowerTimesQuadraticBinomialOverThreeSqrtsOfLinearReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_07Rule010LinearPowerTimesQuadraticBinomialOverThreeSqrtsOfLinearReductionWithWrittenDivisors.conditions rubi01_01_01_07Rule010LinearPowerTimesQuadraticBinomialOverThreeSqrtsOfLinearReductionWithWrittenDivisors.body rubi01_01_01_07Rule010LinearPowerTimesQuadraticBinomialOverThreeSqrtsOfLinearReductionWithWrittenDivisors.result rubi01_01_01_07Rule010LinearPowerTimesQuadraticBinomialOverThreeSqrtsOfLinearReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_01_07Rule010LinearPowerTimesQuadraticBinomialOverThreeSqrtsOfLinearReductionWithWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_07Rule010LinearPowerTimesQuadraticBinomialOverThreeSqrtsOfLinearReductionWithWrittenDivisors, rubi01_01_01_07Rule010LinearPowerTimesQuadraticBinomialOverThreeSqrtsOfLinearReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "A" = A, env "C" = C, env "c" = c,
      env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "h" = h₀ at *
  obtain ⟨hd, hf, hh, hm⟩ := hc
  obtain ⟨H6, ⟨⟨H7, H8⟩, H9⟩, H10⟩ := hF
  have hp1 := L.shift (v := a + b * x) (e := m + -1) (r := P.pow (a + b
      * x) m * (a + b * x)⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x) (e := m + -1 * 1) (r := P.pow (a + b
      * x) m * (a + b * x)⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2]
  have hn2 := mul_ne_zero (mul_ne_zero (mul_ne_zero hd hf) hh) hm
  have hn3 : I.root (c + d
      * x) 2 ≠ 0 := fun h => H10
          (by linear_combination (I.root (e + f * x) 2 * I.root (g + h₀ * x) 2) * h)
  have hn4 := L.ne_zero_of_root_ne_zero H7 hn3
  have hn5 : c + d * x ≠ 0 := fun h => hn4 (by linear_combination h)
  have hn6 : I.root (e + f
      * x) 2 ≠ 0 := fun h => H10
          (by linear_combination (I.root (c + d * x) 2 * I.root (g + h₀ * x) 2) * h)
  have hn7 := L.ne_zero_of_root_ne_zero H8 hn6
  have hn8 : e + f * x ≠ 0 := fun h => hn7 (by linear_combination h)
  have hn9 : I.root (g + h₀
      * x) 2 ≠ 0 := fun h => H10
          (by linear_combination (I.root (c + d * x) 2 * I.root (e + f * x) 2) * h)
  have hn10 := L.ne_zero_of_root_ne_zero H9 hn9
  have hn11 : g + h₀ * x ≠ 0 := fun h => hn10 (by linear_combination h)
  refine ⟨⟨hp2.1, ⟨⟨H7, H8⟩, H9⟩, H10⟩, ⟨⟨⟨⟨⟨⟨H6, H7⟩, H8⟩, H9⟩, hn2⟩, hn2⟩, ⟨fun _ => hn5,
      fun _ => hn8⟩, fun _ => hn11⟩, ?_⟩
  have hx1 : a + b * x ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hs1 := L.root_sq _ H7
  have hs2 := L.root_sq _ H8
  have hs3 := L.root_sq _ H9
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
  generalize eD5 : 2 * m + 3 = D5 at *
  field_simp
  subst eD1 eD2 eD3 eD4 eD5
  field_simp
  ring


theorem rubi01_01_01_07Rule010LinearPowerTimesQuadraticBinomialOverThreeSqrtsOfLinearReductionWithWrittenDivisors_holds_real : rubi01_01_01_07Rule010LinearPowerTimesQuadraticBinomialOverThreeSqrtsOfLinearReductionWithWrittenDivisors.HoldsForAllExponents .real := rubi01_01_01_07Rule010LinearPowerTimesQuadraticBinomialOverThreeSqrtsOfLinearReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real


theorem rubi01_01_01_07Rule010LinearPowerTimesQuadraticBinomialOverThreeSqrtsOfLinearReductionWithWrittenDivisors_holds_complex : rubi01_01_01_07Rule010LinearPowerTimesQuadraticBinomialOverThreeSqrtsOfLinearReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_01_07Rule010LinearPowerTimesQuadraticBinomialOverThreeSqrtsOfLinearReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex


theorem rubi01_01_01_07Rule010LinearPowerTimesQuadraticBinomialOverThreeSqrtsOfLinearReductionWithWrittenDivisors_instance_real :
    let env : String → ℝ := fun k => if k = "b" ∨ k = "B" ∨ k = "C" ∨ k = "m" then 0 else 1
    (∀ c ∈ rubi01_01_01_07Rule010LinearPowerTimesQuadraticBinomialOverThreeSqrtsOfLinearReductionWithWrittenDivisors.conditions, ConditionHoldsWithPowers .real .real env c) ∧
      DefinedWithPowers .real .real (Function.update env "x" 1) rubi01_01_01_07Rule010LinearPowerTimesQuadraticBinomialOverThreeSqrtsOfLinearReductionWithWrittenDivisors.body := by
  norm_num [rubi01_01_01_07Rule010LinearPowerTimesQuadraticBinomialOverThreeSqrtsOfLinearReductionWithWrittenDivisors, rubi01_01_01_07Rule010LinearPowerTimesQuadraticBinomialOverThreeSqrtsOfLinearReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, PowerExtension.real, Function.update, intValue?_eq_some_iff, Real.sqrt_eq_rpow, ComplexFunctions.sqrt]

theorem rubi01_01_01_07Rule010LinearPowerTimesQuadraticBinomialOverThreeSqrtsOfLinearReductionWithWrittenDivisors_instance_complex :
    let env : String → ℂ := fun k => if k = "b" ∨ k = "B" ∨ k = "C" ∨ k = "m" then 0 else 1
    (∀ c ∈ rubi01_01_01_07Rule010LinearPowerTimesQuadraticBinomialOverThreeSqrtsOfLinearReductionWithWrittenDivisors.conditions, ConditionHoldsWithPowers .complex .complex env c) ∧
      DefinedWithPowers .complex .complex (Function.update env "x" 1) rubi01_01_01_07Rule010LinearPowerTimesQuadraticBinomialOverThreeSqrtsOfLinearReductionWithWrittenDivisors.body := by
  norm_num [rubi01_01_01_07Rule010LinearPowerTimesQuadraticBinomialOverThreeSqrtsOfLinearReductionWithWrittenDivisors, rubi01_01_01_07Rule010LinearPowerTimesQuadraticBinomialOverThreeSqrtsOfLinearReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.complex, PowerExtension.complex, Function.update, intValue?_eq_some_iff, Real.sqrt_eq_rpow, ComplexFunctions.sqrt]

def rubi01_01_01_07Version4_16Rule011LinearPowerTimesLinearOverThreeSqrtsOfLinearRewritingWithWrittenDivisors : CalculusRule := { rubi01_01_01_07Version4_16Rule011LinearPowerTimesLinearOverThreeSqrtsOfLinearRewriting with
  id := "integration.rubi01_01_01_07Version4_16Rule011LinearPowerTimesLinearOverThreeSqrtsOfLinearRewritingWithWrittenDivisors"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.7 P(x) (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q:11"
  conditions := [.ne (.var "d") (.int 0), .ne (.var "f") (.int 0), .ne (.var "h") (.int 0),
    .ne (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 3)) (.int 0)] }

theorem rubi01_01_01_07Version4_16Rule011LinearPowerTimesLinearOverThreeSqrtsOfLinearRewritingWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_07Version4_16Rule011LinearPowerTimesLinearOverThreeSqrtsOfLinearRewritingWithWrittenDivisors.conditions
      rubi01_01_01_07Version4_16Rule011LinearPowerTimesLinearOverThreeSqrtsOfLinearRewritingWithWrittenDivisors.body
        rubi01_01_01_07Version4_16Rule011LinearPowerTimesLinearOverThreeSqrtsOfLinearRewritingWithWrittenDivisors.result
      rubi01_01_01_07Version4_16Rule011LinearPowerTimesLinearOverThreeSqrtsOfLinearRewritingWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi01_01_01_07Version4_16Rule011LinearPowerTimesLinearOverThreeSqrtsOfLinearRewritingWithWrittenDivisors, rubi01_01_01_07Version4_16Rule011LinearPowerTimesLinearOverThreeSqrtsOfLinearRewriting, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "g" = g, env "h" = h, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, ⟨⟨hbb, hbc⟩, hbd⟩, hbe⟩ := hF
  obtain ⟨hn1, hn2, hn3, hn4⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb2 := ic.root_sq _ hbb.self_of_nhds
  have hbc2 := ic.root_sq _ hbc.self_of_nhds
  have hbd2 := ic.root_sq _ hbd.self_of_nhds
  obtain ⟨⟨hbea0, hbeb0⟩, hbec0⟩ :=
    hbe.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (h1.const_mul _).congr_deriv ?_
  have hp1 : P.pow (a + b * t) (m + (-1)) = P.pow (a + b * t) m / (a + b * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1]
  clear hba hbb hbc hbd hbe hd1 h1 hp1
  generalize P.pow (a + b * t) (m + (-1)) = W1 at *
  generalize I.root (c + d * t) 2 = z1 at *
  generalize I.root (e + f * t) 2 = z2 at *
  generalize I.root (g + h * t) 2 = z3 at *
  generalize P.pow (a + b * t) m = W2 at *
  generalize hz1 : a + b * t = z1 at *
  generalize hw1 : 2 * m + 3 = w1 at *
  field_simp
  subst hw1 hz1
  grind


theorem rubi01_01_01_07Version4_16Rule011LinearPowerTimesLinearOverThreeSqrtsOfLinearRewritingWithWrittenDivisors_holds_real : rubi01_01_01_07Version4_16Rule011LinearPowerTimesLinearOverThreeSqrtsOfLinearRewritingWithWrittenDivisors.HoldsForAllExponents .real
  :=
  rubi01_01_01_07Version4_16Rule011LinearPowerTimesLinearOverThreeSqrtsOfLinearRewritingWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real


theorem rubi01_01_01_07Version4_16Rule011LinearPowerTimesLinearOverThreeSqrtsOfLinearRewritingWithWrittenDivisors_holds_off_all_cuts : rubi01_01_01_07Version4_16Rule011LinearPowerTimesLinearOverThreeSqrtsOfLinearRewritingWithWrittenDivisors.HoldsOffAllCuts
  .complex :=
  rubi01_01_01_07Version4_16Rule011LinearPowerTimesLinearOverThreeSqrtsOfLinearRewritingWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex



theorem rubi01_01_01_07Version4_16Rule011LinearPowerTimesLinearOverThreeSqrtsOfLinearRewritingWithWrittenDivisors_holds_complex : rubi01_01_01_07Version4_16Rule011LinearPowerTimesLinearOverThreeSqrtsOfLinearRewritingWithWrittenDivisors.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) rubi01_01_01_07Version4_16Rule011LinearPowerTimesLinearOverThreeSqrtsOfLinearRewritingWithWrittenDivisors_holds_off_all_cuts


theorem rubi01_01_01_07Version4_16Rule011LinearPowerTimesLinearOverThreeSqrtsOfLinearRewritingWithWrittenDivisors_instance_real :
    let env : String → ℝ := fun k => if k = "b" ∨ k = "m" then 0 else 1
    (∀ c ∈ rubi01_01_01_07Version4_16Rule011LinearPowerTimesLinearOverThreeSqrtsOfLinearRewritingWithWrittenDivisors.conditions, ConditionHoldsWithPowers .real .real env c) ∧
      DefinedWithPowers .real .real (Function.update env "x" 1) rubi01_01_01_07Version4_16Rule011LinearPowerTimesLinearOverThreeSqrtsOfLinearRewritingWithWrittenDivisors.body := by
  norm_num [rubi01_01_01_07Version4_16Rule011LinearPowerTimesLinearOverThreeSqrtsOfLinearRewritingWithWrittenDivisors, rubi01_01_01_07Version4_16Rule011LinearPowerTimesLinearOverThreeSqrtsOfLinearRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, PowerExtension.real, Function.update, intValue?_eq_some_iff, Real.sqrt_eq_rpow, ComplexFunctions.sqrt]

theorem rubi01_01_01_07Version4_16Rule011LinearPowerTimesLinearOverThreeSqrtsOfLinearRewritingWithWrittenDivisors_instance_complex :
    let env : String → ℂ := fun k => if k = "b" ∨ k = "m" then 0 else 1
    (∀ c ∈ rubi01_01_01_07Version4_16Rule011LinearPowerTimesLinearOverThreeSqrtsOfLinearRewritingWithWrittenDivisors.conditions, ConditionHoldsWithPowers .complex .complex env c) ∧
      DefinedWithPowers .complex .complex (Function.update env "x" 1) rubi01_01_01_07Version4_16Rule011LinearPowerTimesLinearOverThreeSqrtsOfLinearRewritingWithWrittenDivisors.body := by
  norm_num [rubi01_01_01_07Version4_16Rule011LinearPowerTimesLinearOverThreeSqrtsOfLinearRewritingWithWrittenDivisors, rubi01_01_01_07Version4_16Rule011LinearPowerTimesLinearOverThreeSqrtsOfLinearRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.complex, PowerExtension.complex, Function.update, intValue?_eq_some_iff, Real.sqrt_eq_rpow, ComplexFunctions.sqrt]

end OSR.Rubi
