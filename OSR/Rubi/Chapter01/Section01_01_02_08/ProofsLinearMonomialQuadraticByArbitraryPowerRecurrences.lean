module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_08.ProofsRules031To035OfXPowerAndLinearAndQuadraticBinomialPowerByReduction
public import OSR.Rubi.Chapter01.Section01_01_02_08.ProofsRules036To038OfXPowerAndLinearAndQuadraticBinomialPowerByReduction
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Parameter ranges for linear and quadratic power identities -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

private theorem scaled_coordinate_nonzero (L : InterpretationLaws I P) {e x m : 𝕜}
    (h : P.powDefined (e * x) m) : e ≠ 0 ∧ x ≠ 0 :=
  mul_ne_zero_iff.mp (L.pow.ne_zero _ _ h)

def rubi01_01_02_08Rule034XPowerTimesLinearTimesQuadraticBinomialPowerReductionDenominatorConditions : CalculusRule := { rubi01_01_02_08Rule034XPowerTimesLinearTimesQuadraticBinomialPowerReduction with
  id := "integration.rubi01_01_02_08Rule034XPowerTimesLinearTimesQuadraticBinomialPowerReductionDenominatorConditions"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p.m:34"
  conditions := [.ne (.var "b") (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0)] }

theorem rubi01_01_02_08Rule034XPowerTimesLinearTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule034XPowerTimesLinearTimesQuadraticBinomialPowerReductionDenominatorConditions.conditions rubi01_01_02_08Rule034XPowerTimesLinearTimesQuadraticBinomialPowerReductionDenominatorConditions.body rubi01_01_02_08Rule034XPowerTimesLinearTimesQuadraticBinomialPowerReductionDenominatorConditions.result rubi01_01_02_08Rule034XPowerTimesLinearTimesQuadraticBinomialPowerReductionDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_08Rule034XPowerTimesLinearTimesQuadraticBinomialPowerReductionDenominatorConditions) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_08Rule034XPowerTimesLinearTimesQuadraticBinomialPowerReductionDenominatorConditions, rubi01_01_02_08Rule034XPowerTimesLinearTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "c" = c, env "d" = d, env "a" = a, env "b" = b,
      env "p" = p at *
  obtain ⟨H5, hn1⟩ := hc
  obtain ⟨H6, H7⟩ := hF
  have hp1 := L.shift (v := e * x) (e := m + -1 * 1) (r := P.pow (e * x) m * (e
      * x)⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x ^ 2) (e := p + 1) (r := P.pow (a + b * x ^ 2) p * (a + b
      * x ^ 2)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := e * x) (e := m + -1 * 1 + -1) (r := P.pow (e * x) m * ((e
      * x) ^ 2)⁻¹) 1 (-2) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := a + b * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b
      * x ^ 2) p) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.shift (v := e * x) (e := m + -1 * 2) (r := P.pow (e * x) m * ((e
      * x) ^ 2)⁻¹) 1 (-2) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  have hn2 : 2 * b * (p + 1) ≠ 0 := by
    rw [show 2 * b * (p + 1) = 2 * b * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H5)) (hn1)
  refine ⟨⟨hp5.1, hp2.1⟩, ⟨⟨⟨hp1.1, hp2.1⟩, hn2⟩, hn2⟩, ?_⟩
  obtain ⟨he, hx⟩ := scaled_coordinate_nonzero L H6
  have hn4 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (e * x) m = X1 at *
  generalize P.pow (a + b * x ^ 2) p = X2 at *
  generalize eD1 : p + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_01_02_08Rule034XPowerTimesLinearTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_real : rubi01_01_02_08Rule034XPowerTimesLinearTimesQuadraticBinomialPowerReductionDenominatorConditions.HoldsForAllExponents .real :=
  rubi01_01_02_08Rule034XPowerTimesLinearTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_08Rule034XPowerTimesLinearTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_complex : rubi01_01_02_08Rule034XPowerTimesLinearTimesQuadraticBinomialPowerReductionDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_08Rule034XPowerTimesLinearTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_of_laws InterpretationLaws.complex

def rubi01_01_02_08Rule035XPowerTimesLinearTimesQuadraticBinomialPowerReductionDenominatorConditions : CalculusRule := { rubi01_01_02_08Rule035XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate with
  id := "integration.rubi01_01_02_08Rule035XPowerTimesLinearTimesQuadraticBinomialPowerReductionDenominatorConditions"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p:103"
  conditions := [.ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0)] }

theorem rubi01_01_02_08Rule035XPowerTimesLinearTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_of_laws [CharZero 𝕜] (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule035XPowerTimesLinearTimesQuadraticBinomialPowerReductionDenominatorConditions.conditions
      rubi01_01_02_08Rule035XPowerTimesLinearTimesQuadraticBinomialPowerReductionDenominatorConditions.body
        rubi01_01_02_08Rule035XPowerTimesLinearTimesQuadraticBinomialPowerReductionDenominatorConditions.result
      rubi01_01_02_08Rule035XPowerTimesLinearTimesQuadraticBinomialPowerReductionDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_08Rule035XPowerTimesLinearTimesQuadraticBinomialPowerReductionDenominatorConditions, rubi01_01_02_08Rule035XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate, rubi01_01_02_08Rule035XPowerTimesLinearTimesQuadraticBinomialPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hn2, hg1⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => e * v) hba.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul ((((hasDerivAt_id' t).const_mul _).fun_neg).const_add
    _)).fun_mul (K.hasDerivAt_comp_div (f := fun v => a + b * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2) (p + 1) = P.pow (a + b * t ^ 2) p * (a + b * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (e * t) (m + (-1)) = P.pow (e * t) m / (e * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (e * t) (m + (-1)) = W2 at *
  generalize P.pow (a + b * t ^ 2) p = W3 at *
  generalize P.pow (e * t) m = W4 at *
  have hba_e : e ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + b * t ^ 2 = z2 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi01_01_02_08Rule035XPowerTimesLinearTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_real : rubi01_01_02_08Rule035XPowerTimesLinearTimesQuadraticBinomialPowerReductionDenominatorConditions.HoldsForAllExponents .real :=
  rubi01_01_02_08Rule035XPowerTimesLinearTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_08Rule035XPowerTimesLinearTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_complex : rubi01_01_02_08Rule035XPowerTimesLinearTimesQuadraticBinomialPowerReductionDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_08Rule035XPowerTimesLinearTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

def rubi01_01_02_08Rule036XPowerTimesLinearTimesQuadraticBinomialPowerReductionDenominatorConditions : CalculusRule := { rubi01_01_02_08Rule036XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate with
  id := "integration.rubi01_01_02_08Rule036XPowerTimesLinearTimesQuadraticBinomialPowerReductionDenominatorConditions"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p:104"
  conditions := [.ne (.var "a") (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0)] }

theorem rubi01_01_02_08Rule036XPowerTimesLinearTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_of_laws [CharZero 𝕜] (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule036XPowerTimesLinearTimesQuadraticBinomialPowerReductionDenominatorConditions.conditions
      rubi01_01_02_08Rule036XPowerTimesLinearTimesQuadraticBinomialPowerReductionDenominatorConditions.body
        rubi01_01_02_08Rule036XPowerTimesLinearTimesQuadraticBinomialPowerReductionDenominatorConditions.result
      rubi01_01_02_08Rule036XPowerTimesLinearTimesQuadraticBinomialPowerReductionDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_08Rule036XPowerTimesLinearTimesQuadraticBinomialPowerReductionDenominatorConditions, rubi01_01_02_08Rule036XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate, rubi01_01_02_08Rule036XPowerTimesLinearTimesQuadraticBinomialPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hg2⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : e ≠ 0 := fun h => hba0 (by simp [h])
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => e * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (((hasDerivAt_id' t).const_mul _).const_add
    _)).fun_mul (K.hasDerivAt_comp_div (f := fun v => a + b * v ^ 2) hd1.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_neg).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2) (p + 1) = P.pow (a + b * t ^ 2) p * (a + b * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (e * t) (m + 1) = P.pow (e * t) m * (e * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (a + b * t ^ 2) p = W2 at *
  generalize P.pow (e * t) (m + 1) = W3 at *
  generalize P.pow (e * t) m = W4 at *
  have hba_e : e ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + b * t ^ 2 = z2 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi01_01_02_08Rule036XPowerTimesLinearTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_real : rubi01_01_02_08Rule036XPowerTimesLinearTimesQuadraticBinomialPowerReductionDenominatorConditions.HoldsForAllExponents .real :=
  rubi01_01_02_08Rule036XPowerTimesLinearTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_08Rule036XPowerTimesLinearTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_complex : rubi01_01_02_08Rule036XPowerTimesLinearTimesQuadraticBinomialPowerReductionDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_08Rule036XPowerTimesLinearTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

def rubi01_01_02_08Rule037XPowerTimesLinearTimesQuadraticBinomialPowerReductionDenominatorConditions : CalculusRule := { rubi01_01_02_08Rule037XPowerTimesLinearTimesQuadraticBinomialPowerReduction with
  id := "integration.rubi01_01_02_08Rule037XPowerTimesLinearTimesQuadraticBinomialPowerReductionDenominatorConditions"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p.m:37"
  conditions := [.ne (.var "b") (.int 0),
    .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2)) (.int 0)] }

theorem rubi01_01_02_08Rule037XPowerTimesLinearTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule037XPowerTimesLinearTimesQuadraticBinomialPowerReductionDenominatorConditions.conditions rubi01_01_02_08Rule037XPowerTimesLinearTimesQuadraticBinomialPowerReductionDenominatorConditions.body rubi01_01_02_08Rule037XPowerTimesLinearTimesQuadraticBinomialPowerReductionDenominatorConditions.result rubi01_01_02_08Rule037XPowerTimesLinearTimesQuadraticBinomialPowerReductionDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_08Rule037XPowerTimesLinearTimesQuadraticBinomialPowerReductionDenominatorConditions) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_08Rule037XPowerTimesLinearTimesQuadraticBinomialPowerReductionDenominatorConditions, rubi01_01_02_08Rule037XPowerTimesLinearTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "c" = c, env "d" = d, env "a" = a, env "b" = b,
      env "p" = p at *
  obtain ⟨H6, H1⟩ := hc
  obtain ⟨H8, H9⟩ := hF
  have hp1 := L.shift (v := a + b * x ^ 2) (e := p + 1) (r := P.pow (a + b * x ^ 2) p * (a + b
      * x ^ 2)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := e * x) (e := m + -1) (r := P.pow (e * x) m * (e * x)⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b
      * x ^ 2) p) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := e * x) (e := m + -1 * 1) (r := P.pow (e * x) m * (e
      * x)⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  refine ⟨⟨hp4.1, H9⟩, ⟨⟨⟨H8, hp1.1⟩, mul_ne_zero (H6) (H1)⟩, mul_ne_zero (H6) (H1)⟩, ?_⟩
  obtain ⟨he, hx⟩ := scaled_coordinate_nonzero L H8
  generalize P.pow (e * x) m = X1 at *
  generalize P.pow (a + b * x ^ 2) p = X2 at *
  generalize eD1 : m + 2 * p + 2 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_01_02_08Rule037XPowerTimesLinearTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_real : rubi01_01_02_08Rule037XPowerTimesLinearTimesQuadraticBinomialPowerReductionDenominatorConditions.HoldsForAllExponents .real :=
  rubi01_01_02_08Rule037XPowerTimesLinearTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_08Rule037XPowerTimesLinearTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_complex : rubi01_01_02_08Rule037XPowerTimesLinearTimesQuadraticBinomialPowerReductionDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_08Rule037XPowerTimesLinearTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_of_laws InterpretationLaws.complex

def rubi01_01_02_08Rule038XPowerTimesLinearTimesQuadraticBinomialPowerReductionDenominatorConditions : CalculusRule := { rubi01_01_02_08Rule038XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate with
  id := "integration.rubi01_01_02_08Rule038XPowerTimesLinearTimesQuadraticBinomialPowerReductionDenominatorConditions"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p:106"
  conditions := [.ne (.var "a") (.int 0),
    .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

theorem rubi01_01_02_08Rule038XPowerTimesLinearTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_of_laws [CharZero 𝕜] (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule038XPowerTimesLinearTimesQuadraticBinomialPowerReductionDenominatorConditions.conditions
      rubi01_01_02_08Rule038XPowerTimesLinearTimesQuadraticBinomialPowerReductionDenominatorConditions.body
        rubi01_01_02_08Rule038XPowerTimesLinearTimesQuadraticBinomialPowerReductionDenominatorConditions.result
      rubi01_01_02_08Rule038XPowerTimesLinearTimesQuadraticBinomialPowerReductionDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_08Rule038XPowerTimesLinearTimesQuadraticBinomialPowerReductionDenominatorConditions, rubi01_01_02_08Rule038XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate, rubi01_01_02_08Rule038XPowerTimesLinearTimesQuadraticBinomialPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hg2⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : e ≠ 0 := fun h => hba0 (by simp [h])
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => e * v) hd1.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2) (p + 1) = P.pow (a + b * t ^ 2) p * (a + b * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (e * t) (m + 1) = P.pow (e * t) m * (e * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (a + b * t ^ 2) p = W2 at *
  generalize P.pow (e * t) (m + 1) = W3 at *
  generalize P.pow (e * t) m = W4 at *
  have hba_e : e ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + b * t ^ 2 = z2 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi01_01_02_08Rule038XPowerTimesLinearTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_real : rubi01_01_02_08Rule038XPowerTimesLinearTimesQuadraticBinomialPowerReductionDenominatorConditions.HoldsForAllExponents .real :=
  rubi01_01_02_08Rule038XPowerTimesLinearTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_08Rule038XPowerTimesLinearTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_complex : rubi01_01_02_08Rule038XPowerTimesLinearTimesQuadraticBinomialPowerReductionDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_08Rule038XPowerTimesLinearTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end OSR.Rubi
