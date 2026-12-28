module

public import OSR.Rubi.Chapter01.Section01_01_03_03.ProofsRule007TwoBinomialPowersReduction
public import OSR.Rubi.Chapter01.Section01_01_03_03.ProofsRules015To018OfBinomialByReduction
public import OSR.Rubi.Chapter01.Section01_01_03_03.ProofsRules021To027ByExpansion
import Mathlib.Data.String.Basic
import OSR.Decide
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.ReductionFormula
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Binomial recurrences and expansion at their written divisors -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
  {I : FieldInterpretation 𝕜} {P : PowerExtension I}
attribute [local simp] quotientOfVariables linearRemainderAfterDivision linearRemainderCombinationOfIntegrals
  exponentPlusOne xPowerN powerOfBinomialInXPowerN

/-- Retain the written divisors and exponent balance, not the Rubi selection tests. -/
def rubi01_01_03_03Rule007TwoBinomialPowersReductionWithWrittenDivisors : CalculusRule :=
  { rubi01_01_03_03Rule007TwoBinomialPowersReductionNondegenerate with
    id := "integration.rubi01_01_03_03Rule007TwoBinomialPowersReductionWithWrittenDivisors"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:5"
    conditions := [.eq (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))) (.int 1)) (.int 0),
      .ne (.var "a") (.int 0),
      .ne (.var "p") (.int (-1))] }

omit [CharZero 𝕜] in
private theorem rubi01_01_03_03Rule007TwoBinomialPowersReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_03Rule007TwoBinomialPowersReductionWithWrittenDivisors.conditions
      rubi01_01_03_03Rule007TwoBinomialPowersReductionWithWrittenDivisors.body
      rubi01_01_03_03Rule007TwoBinomialPowersReductionWithWrittenDivisors.result rubi01_01_03_03Rule007TwoBinomialPowersReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi01_01_03_03Rule007TwoBinomialPowersReductionWithWrittenDivisors, rubi01_01_03_03Rule007TwoBinomialPowersReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p, env
    "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hrel, ha, hp0⟩ := hcs
  have hn0 : n ≠ 0 := by rintro rfl; simpa using hrel
  have hp : p + 1 ≠ 0 := fun h => hp0 (by linear_combination h)
  obtain ⟨⟨hN, hA⟩, -, hC⟩ := hF
  have ht := K.ne_zero _ _ hN.self_of_nhds
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hAi := hA.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hAi
  have hCi := hC.mono fun x hx => K.defined_add_int (-1) hx
  push_cast at hCi
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have h := ((((hasDerivAt_id' t).mul
    (K.hasDerivAt_binomial_pow_div hN.self_of_nhds hAi.self_of_nhds)).mul
    (K.hasDerivAt_binomial_pow_div hN.self_of_nhds hC.self_of_nhds)).const_mul (-(a * n * (p + 1))⁻¹)).add
    (h1.const_mul (-(c * q * (a * (p + 1))⁻¹)))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  simp only [Pi.mul_apply]
  rw [K.pow_add_one p hA0, K.pow_add_neg_one q hC0]
  generalize P.pow (a + b * P.pow t n) p = U
  generalize P.pow (c + d * P.pow t n) q = V
  generalize P.pow t n = y at *
  generalize hzA : a + b * y = Az at hA0 ⊢
  generalize hzC : c + d * y = Cz at hC0 ⊢
  field_simp
  rw [← hzA, ← hzC]
  linear_combination (U * V * (a + b * y) * (c + d * y)) * hrel

theorem rubi01_01_03_03Rule007TwoBinomialPowersReductionWithWrittenDivisors_holds_real : rubi01_01_03_03Rule007TwoBinomialPowersReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_01_03_03Rule007TwoBinomialPowersReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_03_03Rule007TwoBinomialPowersReductionWithWrittenDivisors_holds_complex : rubi01_01_03_03Rule007TwoBinomialPowersReductionWithWrittenDivisors.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi01_01_03_03Rule007TwoBinomialPowersReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex


/-- Retain the written divisors, not the Rubi selection tests. -/
def rubi01_01_03_03Rule015BinomialPowerTimesBinomialReductionWithWrittenDivisors : CalculusRule :=
  { rubi01_01_03_03Rule015BinomialPowerTimesBinomialReductionNondegenerate with
    id := "integration.rubi01_01_03_03Rule015BinomialPowerTimesBinomialReductionWithWrittenDivisors"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q.m:15"
    conditions := [.ne (.var "a") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "n") (.int 0),
      .ne (.app2 .add (.var "p") (.int 1)) (.int 0)] }

private theorem rubi01_01_03_03Rule015BinomialPowerTimesBinomialReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_03Rule015BinomialPowerTimesBinomialReductionWithWrittenDivisors.conditions rubi01_01_03_03Rule015BinomialPowerTimesBinomialReductionWithWrittenDivisors.body
        rubi01_01_03_03Rule015BinomialPowerTimesBinomialReductionWithWrittenDivisors.result rubi01_01_03_03Rule015BinomialPowerTimesBinomialReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_03_03Rule015BinomialPowerTimesBinomialReductionWithWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_03Rule015BinomialPowerTimesBinomialReductionWithWrittenDivisors, rubi01_01_03_03Rule015BinomialPowerTimesBinomialReductionNondegenerate, rubi01_01_03_03Rule015BinomialPowerTimesBinomialReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
    TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "p" = p, env "c" = c, env "d" = d at *
  obtain ⟨H2, H3, H4, H8⟩ := hc
  obtain ⟨⟨H9, H10⟩, H11⟩ := hF
  have hp1 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2]
  have hp2 := L.shift (v := a + b * P.pow x n) (e := p + 1) (r := P.pow (a + b * P.pow x n) p
      * (a + b * P.pow x n)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * P.pow x n) (e := p + 1 + -1) (r := P.pow (a + b
      * P.pow x n) p) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp2.2, hp3.2]
  refine ⟨⟨H9, hp2.1⟩, ⟨⟨⟨H9, hp2.1⟩, mul_ne_zero (mul_ne_zero (mul_ne_zero (H2) (H3)) (H4)) (H8)⟩,
      mul_ne_zero (mul_ne_zero (mul_ne_zero (H2) (H3)) (H4)) (H8)⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H9)
  generalize P.pow x n = X1 at *
  generalize P.pow (a + b * X1) p = X2 at *
  generalize eD1 : p + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_01_03_03Rule015BinomialPowerTimesBinomialReductionWithWrittenDivisors_holds_real : rubi01_01_03_03Rule015BinomialPowerTimesBinomialReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_01_03_03Rule015BinomialPowerTimesBinomialReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi01_01_03_03Rule015BinomialPowerTimesBinomialReductionWithWrittenDivisors_holds_complex : rubi01_01_03_03Rule015BinomialPowerTimesBinomialReductionWithWrittenDivisors.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi01_01_03_03Rule015BinomialPowerTimesBinomialReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex


/-- Retain the written divisors and exponent balance, not the Rubi selection tests. -/
def rubi01_01_03_03Rule016TwoBinomialPowersTimesBinomialReductionWithWrittenDivisors : CalculusRule :=
  { rubi01_01_03_03Rule016TwoBinomialPowersTimesBinomialReductionNondegenerate with
    id := "integration.rubi01_01_03_03Rule016TwoBinomialPowersTimesBinomialReductionWithWrittenDivisors"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q.m:16"
    conditions := [.eq (.var "non2") (.app2 .mul (.var "n") (.pow (.int (2)) (.int (-1)))),
      .eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int (0)),
      .ne (.var "a1") (.int 0),
      .ne (.var "a2") (.int 0),
      .ne (.var "b1") (.int 0),
      .ne (.var "b2") (.int 0),
      .ne (.var "n") (.int 0),
      .ne (.app2 .add (.var "p") (.int 1)) (.int 0)] }

private theorem rubi01_01_03_03Rule016TwoBinomialPowersTimesBinomialReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_03Rule016TwoBinomialPowersTimesBinomialReductionWithWrittenDivisors.conditions rubi01_01_03_03Rule016TwoBinomialPowersTimesBinomialReductionWithWrittenDivisors.body
        rubi01_01_03_03Rule016TwoBinomialPowersTimesBinomialReductionWithWrittenDivisors.result rubi01_01_03_03Rule016TwoBinomialPowersTimesBinomialReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_03_03Rule016TwoBinomialPowersTimesBinomialReductionWithWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_03Rule016TwoBinomialPowersTimesBinomialReductionWithWrittenDivisors, rubi01_01_03_03Rule016TwoBinomialPowersTimesBinomialReductionNondegenerate, rubi01_01_03_03Rule016TwoBinomialPowersTimesBinomialReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
    TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a1" = a1, env "b1" = b1, env "non2" = non2, env "p" = p, env "a2" = a2,
      env "b2" = b2, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨rfl, hq1, H1, H5, H2, H6, H9, H10⟩ := hc
  obtain rfl : a1 = -(a2 * b1) / b2 := (eq_div_iff (H6)).2 (by linear_combination hq1)
  obtain ⟨⟨⟨H11, H12⟩, H13, H14⟩, H15⟩ := hF
  have hp1 := L.shift (v := x) (e := n) (r := P.pow x (n * 2⁻¹) ^ 2) 2 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp2 := L.shift (v := x) (e := n * 2⁻¹ + -1) (r := P.pow x (n * 2⁻¹) * x⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2]
  have hp3 := L.shift (v := -(a2 * b1) / b2 + b1 * P.pow x (n
      * 2⁻¹)) (e := p + 1) (r := P.pow (-(a2 * b1) / b2 + b1 * P.pow x (n * 2⁻¹)) p * (-(a2
      * b1) / b2 + b1 * P.pow x (n * 2⁻¹))) 1 1 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.shift (v := a2 + b2 * P.pow x (n * 2⁻¹)) (e := p + 1) (r := P.pow (a2 + b2
      * P.pow x (n * 2⁻¹)) p * (a2 + b2 * P.pow x (n * 2⁻¹))) 1 1 H14 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp5 := L.shift (v := -(a2 * b1) / b2 + b1 * P.pow x (n
      * 2⁻¹)) (e := p + 1 + -1) (r := P.pow (-(a2 * b1) / b2 + b1 * P.pow x (n
      * 2⁻¹)) p) 1 0 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.shift (v := a2 + b2 * P.pow x (n * 2⁻¹)) (e := p + 1 + -1) (r := P.pow (a2 + b2
      * P.pow x (n * 2⁻¹)) p) 1 0 H14 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp3.2, hp4.2, hp5.2, hp6.2]
  refine ⟨⟨⟨H11, hp3.1⟩, H11, hp4.1⟩, ⟨⟨⟨⟨H11, hp3.1⟩, H11, hp4.1⟩,
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (H1) (H5)) (H2)) (H6)) (H9))
          (H10)⟩, mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (H1) (H5)) (H2))
          (H6)) (H9)) (H10)⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H11)
  generalize P.pow x (n * 2⁻¹) = X1 at *
  generalize P.pow (-(a2 * b1) / b2 + b1 * X1) p = X2 at *
  generalize P.pow (a2 + b2 * X1) p = X3 at *
  generalize eD1 : p + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_01_03_03Rule016TwoBinomialPowersTimesBinomialReductionWithWrittenDivisors_holds_real : rubi01_01_03_03Rule016TwoBinomialPowersTimesBinomialReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_01_03_03Rule016TwoBinomialPowersTimesBinomialReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi01_01_03_03Rule016TwoBinomialPowersTimesBinomialReductionWithWrittenDivisors_holds_complex : rubi01_01_03_03Rule016TwoBinomialPowersTimesBinomialReductionWithWrittenDivisors.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi01_01_03_03Rule016TwoBinomialPowersTimesBinomialReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex


/-- Retain the written divisors, not the Rubi selection tests. -/
def rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopyWithWrittenDivisors : CalculusRule :=
  { rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopyNondegenerate with
    id := "integration.rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopyWithWrittenDivisors"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:18"
    conditions := [.ne (.var "d") (.int 0)] }

omit [CharZero 𝕜] in
private theorem rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopyWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopyWithWrittenDivisors.conditions
      rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopyWithWrittenDivisors.body
      rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopyWithWrittenDivisors.result rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopyWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopyWithWrittenDivisors, rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  have hd : d ≠ 0 := hcs
  obtain ⟨⟨hN, hA⟩, -, hC⟩ := hF
  have hC0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hC.self_of_nhds
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hAi := hA.mono fun x hx => K.defined_add_int (-1) hx
  push_cast at hAi
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  convert (h1.const_mul (b * d⁻¹)).add (h2.const_mul (-((b * c + -(a * d)) * d⁻¹))) using 1
  · funext v; simp only [Pi.add_apply]; ring
  rw [K.pow_add_neg_one p hA0]
  generalize P.pow (a + b * P.pow t n) p = U
  generalize P.pow t n = y at *
  generalize hzA : a + b * y = Az at hA0 ⊢
  generalize hzC : c + d * y = Cz at hC0 ⊢
  field_simp
  rw [← hzA, ← hzC]
  ring

theorem rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopyWithWrittenDivisors_holds_real : rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopyWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopyWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopyWithWrittenDivisors_holds_complex : rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopyWithWrittenDivisors.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi01_01_03_03Rule021BinomialPowerOverBinomialExpansionListCopyWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end OSR.Rubi
