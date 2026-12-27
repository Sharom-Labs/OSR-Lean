module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_08.ProofsRules018To020OfLinearAndQuadraticBinomialPowerByReduction
public import OSR.Rubi.Chapter01.Section01_01_02_08.ProofsRules026To030OfXPowerAndQuadraticBinomialPower
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Integral shifts of powers with arbitrary exponents -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def rubi01_01_02_08Rule018XPowerTimesLinearTimesQuadraticBinomialPowerReductionDenominatorConditions : CalculusRule := { rubi01_01_02_08Rule018XPowerTimesLinearTimesQuadraticBinomialPowerReduction with
  id := "integration.rubi01_01_02_08Rule018XPowerTimesLinearTimesQuadraticBinomialPowerReductionDenominatorConditions"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p.m:18"
  conditions := [.ne (.var "b") (.int 0),
    .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2)) (.int 0)] }

theorem rubi01_01_02_08Rule018XPowerTimesLinearTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule018XPowerTimesLinearTimesQuadraticBinomialPowerReductionDenominatorConditions.conditions rubi01_01_02_08Rule018XPowerTimesLinearTimesQuadraticBinomialPowerReductionDenominatorConditions.body rubi01_01_02_08Rule018XPowerTimesLinearTimesQuadraticBinomialPowerReductionDenominatorConditions.result rubi01_01_02_08Rule018XPowerTimesLinearTimesQuadraticBinomialPowerReductionDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_08Rule018XPowerTimesLinearTimesQuadraticBinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_08Rule018XPowerTimesLinearTimesQuadraticBinomialPowerReductionDenominatorConditions, rubi01_01_02_08Rule018XPowerTimesLinearTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "m" = m, env "c" = c, env "d" = d, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨H4, hn3⟩ := hc
  obtain ⟨H6, H7⟩ := hF
  have hp2 := L.shift (v := a + b * x ^ 2) (e := p + 1) (r := P.pow (a + b
      * x ^ 2) (p) * (a + b * x ^ 2)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := x) (e := m + -1) (r := P.pow x m * x⁻¹) 1 (-1) H6 rfl
    (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := a + b * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b
      * x ^ 2) (p)) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.shift (v := x) (e := m + -1 * 1) (r := P.pow x m * x⁻¹) 1 (-1) H6 rfl
    (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp2.2, hp3.2, hp4.2, hp5.2]
  have hn2 := mul_ne_zero H4 hn3
  refine ⟨⟨hp5.1, H7⟩, ⟨⟨⟨H6, hp2.1⟩, hn2⟩, hn2⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H6)
  generalize P.pow (a + b * x ^ 2) (p) = X1 at *
  generalize P.pow x m = X2 at *
  generalize eD1 : m + 2 * (p) + 2 = D1 at *
  field_simp
  subst eD1
  field_simp
  ring

theorem rubi01_01_02_08Rule018XPowerTimesLinearTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_real : rubi01_01_02_08Rule018XPowerTimesLinearTimesQuadraticBinomialPowerReductionDenominatorConditions.HoldsForAllExponents .real :=
  rubi01_01_02_08Rule018XPowerTimesLinearTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_08Rule018XPowerTimesLinearTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_complex : rubi01_01_02_08Rule018XPowerTimesLinearTimesQuadraticBinomialPowerReductionDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_08Rule018XPowerTimesLinearTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_of_laws InterpretationLaws.complex

def rubi01_01_02_08Rule019XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerateResonanceAndDenominatorConditions : CalculusRule := { rubi01_01_02_08Rule019XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate with
  id := "integration.rubi01_01_02_08Rule019XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerateResonanceAndDenominatorConditions"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p:90"
  conditions := [.ne (.var "a") (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0),
    .eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0)] }

theorem rubi01_01_02_08Rule019XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerateResonanceAndDenominatorConditions_holds_of_laws [CharZero 𝕜] (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule019XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerateResonanceAndDenominatorConditions.conditions
      rubi01_01_02_08Rule019XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerateResonanceAndDenominatorConditions.body
        rubi01_01_02_08Rule019XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerateResonanceAndDenominatorConditions.result
      rubi01_01_02_08Rule019XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerateResonanceAndDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_08Rule019XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerateResonanceAndDenominatorConditions, rubi01_01_02_08Rule019XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate, rubi01_01_02_08Rule019XPowerTimesLinearTimesQuadraticBinomialPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hg1, he1⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have htwo : (2 : 𝕜) ≠ 0 := two_ne_zero
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => v) hd1.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).fun_mul (K.hasDerivAt_comp_div (f := fun v => a + b * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_neg).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2) (p + 1) = P.pow (a + b * t ^ 2) p * (a + b * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow t (m + 1) = P.pow t m * t ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (a + b * t ^ 2) p = W2 at *
  generalize P.pow t (m + 1) = W3 at *
  generalize P.pow t m = W4 at *
  generalize hz2 : a + b * t ^ 2 = z2 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi01_01_02_08Rule019XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerateResonanceAndDenominatorConditions_holds_real : rubi01_01_02_08Rule019XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerateResonanceAndDenominatorConditions.HoldsForAllExponents .real :=
  rubi01_01_02_08Rule019XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerateResonanceAndDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_08Rule019XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerateResonanceAndDenominatorConditions_holds_complex : rubi01_01_02_08Rule019XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerateResonanceAndDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_08Rule019XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerateResonanceAndDenominatorConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

def rubi01_01_02_08Rule020LinearTimesQuadraticBinomialPowerOverXReductionDenominatorConditions : CalculusRule := { rubi01_01_02_08Rule020LinearTimesQuadraticBinomialPowerOverXReduction with
  id := "integration.rubi01_01_02_08Rule020LinearTimesQuadraticBinomialPowerOverXReductionDenominatorConditions"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p:91"
  conditions := [.ne (.var "p") (.int 0),
    .ne (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)) (.int 0)] }

theorem rubi01_01_02_08Rule020LinearTimesQuadraticBinomialPowerOverXReductionDenominatorConditions_holds_of_laws [CharZero 𝕜] (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule020LinearTimesQuadraticBinomialPowerOverXReductionDenominatorConditions.conditions
      rubi01_01_02_08Rule020LinearTimesQuadraticBinomialPowerOverXReductionDenominatorConditions.body rubi01_01_02_08Rule020LinearTimesQuadraticBinomialPowerOverXReductionDenominatorConditions.result
      rubi01_01_02_08Rule020LinearTimesQuadraticBinomialPowerOverXReductionDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_08Rule020LinearTimesQuadraticBinomialPowerOverXReductionDenominatorConditions, rubi01_01_02_08Rule020LinearTimesQuadraticBinomialPowerOverXReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hg1, hg2⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (p + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have htwo : (2 : 𝕜) ≠ 0 := two_ne_zero
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((hasDerivAt_id' t).const_mul _).const_add _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * v ^ 2) hba.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2) (p + (-1)) = P.pow (a + b * t ^ 2) p / (a + b * t ^ 2) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1]
  clear hba hbb hd1 h1 hp1
  generalize P.pow (a + b * t ^ 2) (p + (-1)) = W1 at *
  generalize P.pow (a + b * t ^ 2) p = W2 at *
  generalize hz1 : a + b * t ^ 2 = z1 at *
  generalize hw1 : 2 * p + 1 = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rubi01_01_02_08Rule020LinearTimesQuadraticBinomialPowerOverXReductionDenominatorConditions_holds_real : rubi01_01_02_08Rule020LinearTimesQuadraticBinomialPowerOverXReductionDenominatorConditions.HoldsForAllExponents .real :=
  rubi01_01_02_08Rule020LinearTimesQuadraticBinomialPowerOverXReductionDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_08Rule020LinearTimesQuadraticBinomialPowerOverXReductionDenominatorConditions_holds_complex : rubi01_01_02_08Rule020LinearTimesQuadraticBinomialPowerOverXReductionDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_08Rule020LinearTimesQuadraticBinomialPowerOverXReductionDenominatorConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

def rubi01_01_02_08Rule021LinearTimesQuadraticBinomialPowerOverXSquaredReductionDenominatorConditions : CalculusRule := { rubi01_01_02_08Rule021LinearTimesQuadraticBinomialPowerOverXSquaredReduction with
  id := "integration.rubi01_01_02_08Rule021LinearTimesQuadraticBinomialPowerOverXSquaredReductionDenominatorConditions"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p.m:21"
  conditions := [.ne (.var "p") (.int 0)] }

theorem rubi01_01_02_08Rule021LinearTimesQuadraticBinomialPowerOverXSquaredReductionDenominatorConditions_holds_of_laws [CharZero 𝕜] (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule021LinearTimesQuadraticBinomialPowerOverXSquaredReductionDenominatorConditions.conditions rubi01_01_02_08Rule021LinearTimesQuadraticBinomialPowerOverXSquaredReductionDenominatorConditions.body
      rubi01_01_02_08Rule021LinearTimesQuadraticBinomialPowerOverXSquaredReductionDenominatorConditions.result rubi01_01_02_08Rule021LinearTimesQuadraticBinomialPowerOverXSquaredReductionDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_08Rule021LinearTimesQuadraticBinomialPowerOverXSquaredReductionDenominatorConditions, rubi01_01_02_08Rule021LinearTimesQuadraticBinomialPowerOverXSquaredReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hp0 := hcs
  obtain ⟨hA, hX⟩ := hF
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hz : ∀ᶠ x in 𝓝 t, x ≠ 0 := hX.mono fun x h h0 => K.ne_zero_of_ne_zero_or_powDefined_neg_one h (by simp [h0])
  have ht := hz.self_of_nhds
  have hAi := hA.mono fun x hx => K.defined_add_neg_one hx
  refine ⟨⟨hAi, hz.mono fun x h => Or.inl h⟩,
    fun Φ h1 => ⟨⟨hA, hz.mono fun x h => Or.inl ⟨hp0, h⟩⟩, ?_⟩⟩
  have dA : HasDerivAt (fun v => a + b * v ^ 2) (b * (2 * t)) t := by
    simpa using ((hasDerivAt_pow 2 t).const_mul b).const_add a
  have dL : HasDerivAt (fun v => d * v + -(2 * c * p)) d t := by
    simpa using ((hasDerivAt_id' t).const_mul d).add_const (-(2 * c * p))
  have h := (((dL.mul (K.hasDerivAt_comp_div (f := fun v => a + b * v ^ 2) hA.self_of_nhds dA)).mul
    (hasDerivAt_inv ht)).const_mul (2 * p)⁻¹).add h1
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply, mul_inv]; ring
  simp only [Pi.mul_apply]
  rw [K.pow_add_neg_one p hA0]
  generalize P.pow (a + b * t ^ 2) p = U
  generalize hzA : a + b * t ^ 2 = Az at hA0 ⊢
  field_simp
  rw [← hzA]
  ring

theorem rubi01_01_02_08Rule021LinearTimesQuadraticBinomialPowerOverXSquaredReductionDenominatorConditions_holds_real : rubi01_01_02_08Rule021LinearTimesQuadraticBinomialPowerOverXSquaredReductionDenominatorConditions.HoldsForAllExponents .real :=
  rubi01_01_02_08Rule021LinearTimesQuadraticBinomialPowerOverXSquaredReductionDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_08Rule021LinearTimesQuadraticBinomialPowerOverXSquaredReductionDenominatorConditions_holds_complex : rubi01_01_02_08Rule021LinearTimesQuadraticBinomialPowerOverXSquaredReductionDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_08Rule021LinearTimesQuadraticBinomialPowerOverXSquaredReductionDenominatorConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

def rubi01_01_02_08Rule029XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerateResonanceAndDenominatorConditions : CalculusRule := { rubi01_01_02_08Rule029XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate with
  id := "integration.rubi01_01_02_08Rule029XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerateResonanceAndDenominatorConditions"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p:29"
  conditions := [.ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0),
    .eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0)] }

theorem rubi01_01_02_08Rule029XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerateResonanceAndDenominatorConditions_holds_of_laws [CharZero 𝕜] (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule029XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerateResonanceAndDenominatorConditions.conditions
      rubi01_01_02_08Rule029XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerateResonanceAndDenominatorConditions.body
        rubi01_01_02_08Rule029XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerateResonanceAndDenominatorConditions.result
      rubi01_01_02_08Rule029XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerateResonanceAndDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_08Rule029XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerateResonanceAndDenominatorConditions, rubi01_01_02_08Rule029XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate, rubi01_01_02_08Rule029XPowerTimesLinearTimesQuadraticBinomialPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hn2, hg1, he1⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have htwo : (2 : 𝕜) ≠ 0 := two_ne_zero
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

theorem rubi01_01_02_08Rule029XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerateResonanceAndDenominatorConditions_holds_real : rubi01_01_02_08Rule029XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerateResonanceAndDenominatorConditions.HoldsForAllExponents .real :=
  rubi01_01_02_08Rule029XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerateResonanceAndDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_08Rule029XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerateResonanceAndDenominatorConditions_holds_complex : rubi01_01_02_08Rule029XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerateResonanceAndDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_08Rule029XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerateResonanceAndDenominatorConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end OSR.Rubi
