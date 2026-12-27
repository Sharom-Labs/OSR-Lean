module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_08.StatedRules062To085WithPowersOfLinearAndXAndQuadraticBinomial
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.NonzeroLinears

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.8: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.2.8 #143: raising `p` by 1. -/
theorem rubi01_01_02_08Rule081XTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule081XTimesLinearPowerTimesQuadraticBinomialPowerReduction.conditions
      rubi01_01_02_08Rule081XTimesLinearPowerTimesQuadraticBinomialPowerReduction.body rubi01_01_02_08Rule081XTimesLinearPowerTimesQuadraticBinomialPowerReduction.result
      rubi01_01_02_08Rule081XTimesLinearPowerTimesQuadraticBinomialPowerReduction.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_08Rule081XTimesLinearPowerTimesQuadraticBinomialPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hl1, hn1⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (n + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => c + d * v) hd2.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    ((((hasDerivAt_id' t).const_mul _).fun_neg).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * v ^ 2) hd1.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2) (p + 1) = P.pow (a + b * t ^ 2) p * (a + b * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (c + d * t) (n + 1) = P.pow (c + d * t) n * (c + d * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (c + d * t) (n + 1) = W2 at *
  generalize P.pow (a + b * t ^ 2) p = W3 at *
  generalize P.pow (c + d * t) n = W4 at *
  generalize hz1 : c + d * t = z1 at *
  generalize hz2 : a + b * t ^ 2 = z2 at *
  generalize hw1 : b * c ^ 2 + a * d ^ 2 = w1 at *
  generalize hw2 : p + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz2
  grind

theorem rubi01_01_02_08Rule081XTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_real : rubi01_01_02_08Rule081XTimesLinearPowerTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .real :=
  rubi01_01_02_08Rule081XTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi01_01_02_08Rule081XTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_complex : rubi01_01_02_08Rule081XTimesLinearPowerTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_08Rule081XTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

omit [CharZero 𝕜] in
/-- 1.1.2.8 #144: raising `n` by 1. -/
theorem rubi01_01_02_08Rule082XTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule082XTimesLinearPowerTimesQuadraticBinomialPowerReduction.conditions
      rubi01_01_02_08Rule082XTimesLinearPowerTimesQuadraticBinomialPowerReduction.body rubi01_01_02_08Rule082XTimesLinearPowerTimesQuadraticBinomialPowerReduction.result
      rubi01_01_02_08Rule082XTimesLinearPowerTimesQuadraticBinomialPowerReduction.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_08Rule082XTimesLinearPowerTimesQuadraticBinomialPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hl1, hn1⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (n + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬n + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => c + d * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_neg).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2) (p + 1) = P.pow (a + b * t ^ 2) p * (a + b * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (c + d * t) (n + 1) = P.pow (c + d * t) n * (c + d * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (c + d * t) (n + 1) = W2 at *
  generalize P.pow (a + b * t ^ 2) p = W3 at *
  generalize P.pow (c + d * t) n = W4 at *
  generalize hz1 : c + d * t = z1 at *
  generalize hz2 : a + b * t ^ 2 = z2 at *
  generalize hw1 : b * c ^ 2 + a * d ^ 2 = w1 at *
  generalize hw2 : n + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz2
  grind

theorem rubi01_01_02_08Rule082XTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_real : rubi01_01_02_08Rule082XTimesLinearPowerTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .real :=
  rubi01_01_02_08Rule082XTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi01_01_02_08Rule082XTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_complex : rubi01_01_02_08Rule082XTimesLinearPowerTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_08Rule082XTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.2.8 #141: lowering `p` by 1. -/
theorem rubi01_01_02_08Rule079XTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule079XTimesLinearPowerTimesQuadraticBinomialPowerReduction.conditions
      rubi01_01_02_08Rule079XTimesLinearPowerTimesQuadraticBinomialPowerReduction.body
        rubi01_01_02_08Rule079XTimesLinearPowerTimesQuadraticBinomialPowerReduction.result
      rubi01_01_02_08Rule079XTimesLinearPowerTimesQuadraticBinomialPowerReduction.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_08Rule079XTimesLinearPowerTimesQuadraticBinomialPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hn2, hn3⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (p + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (n + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬d ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => c + d * v) hd2.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * v ^ 2) hbb.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    ((((hasDerivAt_id' t).const_mul _).fun_neg).const_add _)).mul_const _).fun_neg).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2) (p + (-1)) = P.pow (a + b * t ^ 2) p / (a + b * t ^ 2) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (c + d * t) (n + 1) = P.pow (c + d * t) n * (c + d * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t ^ 2) (p + (-1)) = W1 at *
  generalize P.pow (c + d * t) (n + 1) = W2 at *
  generalize P.pow (a + b * t ^ 2) p = W3 at *
  generalize P.pow (c + d * t) n = W4 at *
  generalize hz1 : c + d * t = z1 at *
  generalize hz2 : a + b * t ^ 2 = z2 at *
  generalize hw1 : n + 2 * p + 1 = w1 at *
  generalize hw2 : n + 2 * p + 2 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz2
  grind

theorem rubi01_01_02_08Rule079XTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_real : rubi01_01_02_08Rule079XTimesLinearPowerTimesQuadraticBinomialPowerReduction.HoldsForAllExponents
  .real :=
  rubi01_01_02_08Rule079XTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_08Rule079XTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_complex : rubi01_01_02_08Rule079XTimesLinearPowerTimesQuadraticBinomialPowerReduction.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_08Rule079XTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_02_08Rule080XTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule080XTimesLinearPowerTimesQuadraticBinomialPowerReduction.conditions rubi01_01_02_08Rule080XTimesLinearPowerTimesQuadraticBinomialPowerReduction.body rubi01_01_02_08Rule080XTimesLinearPowerTimesQuadraticBinomialPowerReduction.result rubi01_01_02_08Rule080XTimesLinearPowerTimesQuadraticBinomialPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_08Rule080XTimesLinearPowerTimesQuadraticBinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_08Rule080XTimesLinearPowerTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨Ho1, Hg1, -, -, H1, H2, H3, H4⟩ := hc
  obtain ⟨H5, H6⟩ := hF
  have hp1 := L.shift (v := a + b * x ^ 2) (e := p + 1) (r := P.pow (a + b * x ^ 2) p * (a + b
      * x ^ 2)) 1 1 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := c + d * x) (e := n + -1) (r := P.pow (c + d * x) n * (c + d
      * x)⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b
      * x ^ 2) p) 1 0 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := c + d * x) (e := n + -1 * 1) (r := P.pow (c + d * x) n * (c + d
      * x)⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn1 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : 2 * b * (p + 1) ≠ 0 := by
    rw [show 2 * b * (p + 1) = 2 * b * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (hn1)
  refine ⟨⟨hp4.1, hp1.1⟩, ⟨⟨⟨H5, hp1.1⟩, hn2⟩, hn2⟩, ?_⟩
  have hx1 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hn3 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (c + d * x) n = X1 at *
  generalize P.pow (a + b * x ^ 2) p = X2 at *
  generalize eD1 : c + d * x = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_02_08Rule080XTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_real : rubi01_01_02_08Rule080XTimesLinearPowerTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .real := rubi01_01_02_08Rule080XTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi01_01_02_08Rule080XTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_complex : rubi01_01_02_08Rule080XTimesLinearPowerTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_08Rule080XTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_of_laws InterpretationLaws.complex .complex

theorem rubi01_01_02_08Rule083XTimesLinearPowerOverQuadraticBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule083XTimesLinearPowerOverQuadraticBinomialReduction.conditions rubi01_01_02_08Rule083XTimesLinearPowerOverQuadraticBinomialReduction.body rubi01_01_02_08Rule083XTimesLinearPowerOverQuadraticBinomialReduction.result rubi01_01_02_08Rule083XTimesLinearPowerOverQuadraticBinomialReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_08Rule083XTimesLinearPowerOverQuadraticBinomialReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_08Rule083XTimesLinearPowerOverQuadraticBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b at *
  obtain ⟨Hg1, H1, H2, H3, H4⟩ := hc
  obtain ⟨H5, H6⟩ := hF
  have hp1 := L.shift (v := c + d * x) (e := n + -1) (r := P.pow (c + d * x) n * (c + d
      * x)⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := c + d * x) (e := n + -1 * 1) (r := P.pow (c + d * x) n * (c + d
      * x)⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2]
  refine ⟨⟨hp2.1, H6⟩, ⟨⟨H5, mul_ne_zero (H4) ((L.root_of_pos _ Hg1).2)⟩, H4⟩, ?_⟩
  have hx1 : n ≠ 0 := (L.root_of_pos _ Hg1).2
  have hx2 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H5)
  generalize P.pow (c + d * x) n = X1 at *
  generalize eD1 : c + d * x = D1 at *
  generalize eD2 : a + b * x ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_02_08Rule083XTimesLinearPowerOverQuadraticBinomialReduction_holds_real : rubi01_01_02_08Rule083XTimesLinearPowerOverQuadraticBinomialReduction.HoldsForAllExponents .real := rubi01_01_02_08Rule083XTimesLinearPowerOverQuadraticBinomialReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_08Rule083XTimesLinearPowerOverQuadraticBinomialReduction_holds_complex : rubi01_01_02_08Rule083XTimesLinearPowerOverQuadraticBinomialReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_08Rule083XTimesLinearPowerOverQuadraticBinomialReduction_holds_of_laws InterpretationLaws.complex

theorem rubi01_01_02_08Rule084XTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule084XTimesLinearPowerTimesQuadraticBinomialPowerReduction.conditions rubi01_01_02_08Rule084XTimesLinearPowerTimesQuadraticBinomialPowerReduction.body rubi01_01_02_08Rule084XTimesLinearPowerTimesQuadraticBinomialPowerReduction.result rubi01_01_02_08Rule084XTimesLinearPowerTimesQuadraticBinomialPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_08Rule084XTimesLinearPowerTimesQuadraticBinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_08Rule084XTimesLinearPowerTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨Hg1, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨H7, H8⟩ := hF
  have hp1 := L.shift (v := a + b * x ^ 2) (e := p + 1) (r := P.pow (a + b * x ^ 2) p * (a + b
      * x ^ 2)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := c + d * x) (e := n + -1) (r := P.pow (c + d * x) n * (c + d
      * x)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b
      * x ^ 2) p) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := c + d * x) (e := n + -1 * 1) (r := P.pow (c + d * x) n * (c + d
      * x)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  refine ⟨⟨hp4.1, H8⟩, ⟨⟨⟨H7, hp1.1⟩, mul_ne_zero (H5) (H1)⟩, mul_ne_zero (H5) (H1)⟩, ?_⟩
  have hx1 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H7)
  generalize P.pow (c + d * x) n = X1 at *
  generalize P.pow (a + b * x ^ 2) p = X2 at *
  generalize eD1 : c + d * x = D1 at *
  generalize eD2 : n + 2 * p + 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_02_08Rule084XTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_real : rubi01_01_02_08Rule084XTimesLinearPowerTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .real := rubi01_01_02_08Rule084XTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_08Rule084XTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_complex : rubi01_01_02_08Rule084XTimesLinearPowerTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_08Rule084XTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
