module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_03.StatedRules001To072AndVersion4_16Rule015
public import OSR.Toolkit.BinomialRuleCopies
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter01.Section01_01_03_03.ProofsAtExponentMinusOne -- shake: keep (export discovers the refutations here)
import OSR.Toolkit.ReductionFormula
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus

/-- `r1133c18` with the condition `b ≠ 0`. -/
def rubi01_01_03_03Rule018BinomialPowerTimesBinomialReductionNondegenerate : CalculusRule :=
  { rubi01_01_03_03Rule018BinomialPowerTimesBinomialReductionCopy with
    id := "integration.rubi01_01_03_03Rule018BinomialPowerTimesBinomialReductionNondegenerate"
    conditions := rubi01_01_03_03Rule018BinomialPowerTimesBinomialReductionCopy.conditions ++ [.ne (.var "b") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.3.3 #18: rewriting as another integral. -/
theorem rubi01_01_03_03Rule018BinomialPowerTimesBinomialReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_03Rule018BinomialPowerTimesBinomialReductionNondegenerate.conditions
      rubi01_01_03_03Rule018BinomialPowerTimesBinomialReductionNondegenerate.body
        rubi01_01_03_03Rule018BinomialPowerTimesBinomialReductionNondegenerate.result
      rubi01_01_03_03Rule018BinomialPowerTimesBinomialReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_03_03Rule018BinomialPowerTimesBinomialReductionNondegenerate, rubi01_01_03_03Rule018BinomialPowerTimesBinomialReductionCopy, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hn1, hn2, hn3⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * P.pow x n) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((hasDerivAt_id' t).const_mul _).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => a + b * P.pow v n) hd1.self_of_nhds (((K.hasDerivAt_comp_div (f := fun v => v)
    hba.self_of_nhds (hasDerivAt_id' t)).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * P.pow t n) (p + 1) = P.pow (a + b * P.pow t n) p * (a + b * P.pow t n)
    ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hd1 h1 hp1
  generalize P.pow (a + b * P.pow t n) (p + 1) = W1 at *
  generalize P.pow (a + b * P.pow t n) p = W2 at *
  generalize P.pow t n = W3 at *
  generalize hz2 : a + b * W3 = z2 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : n * (p + 1) + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  grind

theorem rubi01_01_03_03Rule018BinomialPowerTimesBinomialReductionNondegenerate_holds_real : rubi01_01_03_03Rule018BinomialPowerTimesBinomialReductionNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_03_03Rule018BinomialPowerTimesBinomialReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_03_03Rule018BinomialPowerTimesBinomialReductionNondegenerate_holds_off_all_cuts : rubi01_01_03_03Rule018BinomialPowerTimesBinomialReductionNondegenerate.HoldsOffAllCuts .complex
  :=
  rubi01_01_03_03Rule018BinomialPowerTimesBinomialReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

theorem rubi01_01_03_03Rule018BinomialPowerTimesBinomialReductionNondegenerate_holds_complex : rubi01_01_03_03Rule018BinomialPowerTimesBinomialReductionNondegenerate.HoldsForAllExponents .complex
  := .of_off_all_cuts (by decide) rubi01_01_03_03Rule018BinomialPowerTimesBinomialReductionNondegenerate_holds_off_all_cuts

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `rubi01_01_03_03Rule015BinomialPowerTimesBinomialReduction` where the denominators of the result are not zero. -/
def rubi01_01_03_03Rule015BinomialPowerTimesBinomialReductionNondegenerate : CalculusRule := {rubi01_01_03_03Rule015BinomialPowerTimesBinomialReduction with
  id := rubi01_01_03_03Rule015BinomialPowerTimesBinomialReduction.id ++ "Nondegenerate"
  conditions := rubi01_01_03_03Rule015BinomialPowerTimesBinomialReduction.conditions ++ [.ne (.app2 .add (.var "p") (.int 1)) (.int 0)]}

theorem rubi01_01_03_03Rule015BinomialPowerTimesBinomialReductionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_03Rule015BinomialPowerTimesBinomialReductionNondegenerate.conditions rubi01_01_03_03Rule015BinomialPowerTimesBinomialReductionNondegenerate.body
        rubi01_01_03_03Rule015BinomialPowerTimesBinomialReductionNondegenerate.result rubi01_01_03_03Rule015BinomialPowerTimesBinomialReductionNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_03_03Rule015BinomialPowerTimesBinomialReductionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_03Rule015BinomialPowerTimesBinomialReductionNondegenerate, rubi01_01_03_03Rule015BinomialPowerTimesBinomialReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
    TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "p" = p, env "c" = c, env "d" = d at *
  obtain ⟨H1, -, -, H2, H3, H4, H5, H6, H7, H8⟩ := hc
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

theorem rubi01_01_03_03Rule015BinomialPowerTimesBinomialReductionNondegenerate_holds_real : rubi01_01_03_03Rule015BinomialPowerTimesBinomialReductionNondegenerate.HoldsForAllExponents .real :=
    rubi01_01_03_03Rule015BinomialPowerTimesBinomialReductionNondegenerate_holds_of_laws InterpretationLaws.real

theorem rubi01_01_03_03Rule015BinomialPowerTimesBinomialReductionNondegenerate_holds_complex : rubi01_01_03_03Rule015BinomialPowerTimesBinomialReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi01_01_03_03Rule015BinomialPowerTimesBinomialReductionNondegenerate_holds_of_laws InterpretationLaws.complex

/-- `rubi01_01_03_03Rule016TwoBinomialPowersTimesBinomialReduction` where the denominators of the result are not zero. -/
def rubi01_01_03_03Rule016TwoBinomialPowersTimesBinomialReductionNondegenerate : CalculusRule := {rubi01_01_03_03Rule016TwoBinomialPowersTimesBinomialReduction with
  id := rubi01_01_03_03Rule016TwoBinomialPowersTimesBinomialReduction.id ++ "Nondegenerate"
  conditions := rubi01_01_03_03Rule016TwoBinomialPowersTimesBinomialReduction.conditions ++ [.ne (.app2 .add (.var "p") (.int 1)) (.int 0)]}

theorem rubi01_01_03_03Rule016TwoBinomialPowersTimesBinomialReductionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_03Rule016TwoBinomialPowersTimesBinomialReductionNondegenerate.conditions rubi01_01_03_03Rule016TwoBinomialPowersTimesBinomialReductionNondegenerate.body
        rubi01_01_03_03Rule016TwoBinomialPowersTimesBinomialReductionNondegenerate.result rubi01_01_03_03Rule016TwoBinomialPowersTimesBinomialReductionNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_03_03Rule016TwoBinomialPowersTimesBinomialReductionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_03Rule016TwoBinomialPowersTimesBinomialReductionNondegenerate, rubi01_01_03_03Rule016TwoBinomialPowersTimesBinomialReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
    TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a1" = a1, env "b1" = b1, env "non2" = non2, env "p" = p, env "a2" = a2,
      env "b2" = b2, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨rfl, hq1, -, -, H1, H2, H3, H4, H5, H6, H7, H8, H9, H10⟩ := hc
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

theorem rubi01_01_03_03Rule016TwoBinomialPowersTimesBinomialReductionNondegenerate_holds_real : rubi01_01_03_03Rule016TwoBinomialPowersTimesBinomialReductionNondegenerate.HoldsForAllExponents .real :=
    rubi01_01_03_03Rule016TwoBinomialPowersTimesBinomialReductionNondegenerate_holds_of_laws InterpretationLaws.real

theorem rubi01_01_03_03Rule016TwoBinomialPowersTimesBinomialReductionNondegenerate_holds_complex : rubi01_01_03_03Rule016TwoBinomialPowersTimesBinomialReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi01_01_03_03Rule016TwoBinomialPowersTimesBinomialReductionNondegenerate_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_01_03_03Rule018BinomialPowerTimesBinomialReduction_holds_complex : rubi01_01_03_03Rule018BinomialPowerTimesBinomialReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_01_03_03Rule018BinomialPowerTimesBinomialReductionNondegenerate) rfl []
    (by simp [rubi01_01_03_03Rule018BinomialPowerTimesBinomialReduction, rubi01_01_03_03Rule018BinomialPowerTimesBinomialReductionNondegenerate, rubi01_01_03_03Rule018BinomialPowerTimesBinomialReductionCopy]) (by simp)
    rubi01_01_03_03Rule018BinomialPowerTimesBinomialReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_01_03_03Rule018BinomialPowerTimesBinomialReduction_holds_real : rubi01_01_03_03Rule018BinomialPowerTimesBinomialReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_01_03_03Rule018BinomialPowerTimesBinomialReductionNondegenerate) rfl []
    (by simp [rubi01_01_03_03Rule018BinomialPowerTimesBinomialReduction, rubi01_01_03_03Rule018BinomialPowerTimesBinomialReductionNondegenerate, rubi01_01_03_03Rule018BinomialPowerTimesBinomialReductionCopy]) (by simp)
    rubi01_01_03_03Rule018BinomialPowerTimesBinomialReductionNondegenerate_holds_real.off_all_cuts_real
