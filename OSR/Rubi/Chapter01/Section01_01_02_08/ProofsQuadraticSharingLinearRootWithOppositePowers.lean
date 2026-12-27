module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_08.ProofsRules063To066OfXPowerAndLinearPowerAndQuadraticBinomialPowerByReduction
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Recurrences where a linear factor divides the quadratic -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

private theorem shared_root_quadratic_constant {a b c d : 𝕜}
    (h : b * c ^ 2 + a * d ^ 2 = 0) (hd : d ≠ 0) : a = -(b * c ^ 2) / d ^ 2 :=
  (eq_div_iff (pow_ne_zero 2 hd)).2 (by linear_combination h)

def rubi01_01_02_08Rule062XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionCancellationAndDenominatorConditions : CalculusRule := { rubi01_01_02_08Rule062XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction with
  id := "integration.rubi01_01_02_08Rule062XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionCancellationAndDenominatorConditions"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p:127"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "d") (.int 2)))) (.int 0),
    .eq (.app2 .add (.var "n") (.var "p")) (.int 0),
    .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)) (.int 0),
    .ne (.var "d") (.int 0)] }

theorem rubi01_01_02_08Rule062XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionCancellationAndDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule062XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionCancellationAndDenominatorConditions.conditions rubi01_01_02_08Rule062XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionCancellationAndDenominatorConditions.body rubi01_01_02_08Rule062XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionCancellationAndDenominatorConditions.result rubi01_01_02_08Rule062XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionCancellationAndDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_08Rule062XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionCancellationAndDenominatorConditions) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_08Rule062XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionCancellationAndDenominatorConditions, rubi01_01_02_08Rule062XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "a" = a,
      env "b" = b, env "p" = p at *
  obtain ⟨hq1, hq2, H1, H5⟩ := hc
  obtain rfl := shared_root_quadratic_constant hq1 H5
  obtain rfl : n = -p := by linear_combination hq2
  obtain ⟨⟨H9, H10⟩, H11⟩ := hF
  have H2 : e ≠ 0 := fun he => L.pow.ne_zero _ _ H9 (by simp [he])
  have hp1 := L.shift (v := e * x) (e := m + 1) (r := P.pow (e * x) m * (e * x)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := e * x) (e := m + 1 + -1) (r := P.pow (e * x) m) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := c + d * x) (e := (-p) + -1) (r := P.pow (c + d * x) (-p) * (c + d
      * x)⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := -(b * c ^ 2) / d ^ 2 + b * x ^ 2) (e := p + -1) (r := P.pow (-(b
      * c ^ 2) / d ^ 2 + b * x ^ 2) p * (-(b * c ^ 2) / d ^ 2 + b * x ^ 2)⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := c + d * x) (e := (-p) + 1) (r := P.pow (c + d * x) (-p) * (c + d
      * x)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp6 := L.shift (v := -(b * c ^ 2) / d ^ 2 + b * x ^ 2) (e := p + -1 * 1) (r := P.pow (-(b
      * c ^ 2) / d ^ 2 + b * x ^ 2) p * (-(b * c ^ 2) / d ^ 2 + b * x ^ 2)⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hn2 : m + p + 1 ≠ 0 := fun h => H1 (by linear_combination h)
  have hn3 : e * ((-p) + -1 * m + -1 * 1) ≠ 0 := by
    rw [show e * ((-p) + -1 * m + -1 * 1) = (-1) * e * (m + p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H2)) (hn2)
  have hn4 : d ^ 2 * ((-p) + -1 * m + -1 * 1) ≠ 0 := by
    rw [show d ^ 2 * ((-p) + -1 * m + -1 * 1) = (-1) * d ^ 2 * (m + p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ H5)) (hn2)
  refine ⟨⟨⟨H9, hp5.1⟩, hp6.1⟩, ⟨⟨⟨⟨hp1.1, H10⟩, H11⟩, hn3⟩, hn4⟩, ?_⟩
  have hx1 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hx2 : -(b * c ^ 2) / d ^ 2 + b * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H11)
  have hn5 : (-p) + -1 * m + -1 * 1 ≠ 0 := fun h => hn2 (by linear_combination -h)
  generalize P.pow (e * x) m = X1 at *
  generalize P.pow (c + d * x) (-p) = X2 at *
  generalize P.pow (-(b * c ^ 2) / d ^ 2 + b * x ^ 2) p = X3 at *
  generalize eD1 : c + d * x = D1 at *
  generalize eD2 : -(b * c ^ 2) / d ^ 2 + b * x ^ 2 = D2 at *
  generalize eD3 : (-p) + -1 * m + -1 * 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi01_01_02_08Rule062XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionCancellationAndDenominatorConditions_holds_real : rubi01_01_02_08Rule062XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionCancellationAndDenominatorConditions.HoldsForAllExponents .real :=
  rubi01_01_02_08Rule062XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionCancellationAndDenominatorConditions_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_08Rule062XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionCancellationAndDenominatorConditions_holds_complex : rubi01_01_02_08Rule062XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionCancellationAndDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_08Rule062XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionCancellationAndDenominatorConditions_holds_of_laws InterpretationLaws.complex

def rubi01_01_02_08Rule063XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionCancellationAndDenominatorConditions : CalculusRule := { rubi01_01_02_08Rule063XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction with
  id := "integration.rubi01_01_02_08Rule063XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionCancellationAndDenominatorConditions"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p.m:63"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "d") (.int 2)))) (.int 0),
    .eq (.app2 .add (.var "n") (.var "p")) (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0)] }

theorem rubi01_01_02_08Rule063XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionCancellationAndDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule063XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionCancellationAndDenominatorConditions.conditions rubi01_01_02_08Rule063XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionCancellationAndDenominatorConditions.body rubi01_01_02_08Rule063XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionCancellationAndDenominatorConditions.result rubi01_01_02_08Rule063XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionCancellationAndDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_08Rule063XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionCancellationAndDenominatorConditions) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_08Rule063XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionCancellationAndDenominatorConditions, rubi01_01_02_08Rule063XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "a" = a,
      env "b" = b, env "p" = p at *
  obtain ⟨hq1, hq2, H6, hn2⟩ := hc
  obtain ⟨⟨H7, H8⟩, H9⟩ := hF
  have H3 : d ≠ 0 := by
    intro hd
    have hc0 : c = 0 := by simpa [hd, H6] using hq1
    exact L.pow.ne_zero _ _ H8 (by simp [hd, hc0])
  have H1 : e ≠ 0 := fun he => L.pow.ne_zero _ _ H7 (by simp [he])
  obtain rfl := shared_root_quadratic_constant hq1 H3
  obtain rfl : n = -p := by linear_combination hq2
  have hp1 := L.shift (v := c + d * x) (e := (-p) + -1 * 1) (r := P.pow (c + d * x) (-p) * (c + d
      * x)⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := -(b * c ^ 2) / d ^ 2 + b * x ^ 2) (e := p + 1) (r := P.pow (-(b
      * c ^ 2) / d ^ 2 + b * x ^ 2) p * (-(b * c ^ 2) / d ^ 2 + b * x ^ 2)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := e * x) (e := m + -1) (r := P.pow (e * x) m * (e * x)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := c + d * x) (e := (-p) + -1 * 1 + -1) (r := P.pow (c + d * x) (-p)
      * ((c + d * x) ^ 2)⁻¹) 1 (-2) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := -(b * c ^ 2) / d ^ 2 + b * x ^ 2) (e := p + 1 + -1) (r := P.pow (-(b
      * c ^ 2) / d ^ 2 + b * x ^ 2) p) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.shift (v := e * x) (e := m + -1 * 1) (r := P.pow (e * x) m * (e
      * x)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hn3 : b * (p + 1) ≠ 0 := by
    rw [show b * (p + 1) = b * (p + 1) by ring]
    exact mul_ne_zero (H6) (hn2)
  refine ⟨⟨⟨hp6.1, hp1.1⟩, hp2.1⟩, ⟨⟨⟨⟨H7, hp1.1⟩, hp2.1⟩, hn3⟩, hn3⟩, ?_⟩
  have hn4 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H7) (by linear_combination e * h)
  have hx1 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hn5 : p + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize P.pow (e * x) m = X1 at *
  generalize P.pow (c + d * x) (-p) = X2 at *
  generalize P.pow (-(b * c ^ 2) / d ^ 2 + b * x ^ 2) p = X3 at *
  generalize eD1 : c + d * x = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_02_08Rule063XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionCancellationAndDenominatorConditions_holds_real : rubi01_01_02_08Rule063XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionCancellationAndDenominatorConditions.HoldsForAllExponents .real :=
  rubi01_01_02_08Rule063XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionCancellationAndDenominatorConditions_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_08Rule063XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionCancellationAndDenominatorConditions_holds_complex : rubi01_01_02_08Rule063XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionCancellationAndDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_08Rule063XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionCancellationAndDenominatorConditions_holds_of_laws InterpretationLaws.complex

def rubi01_01_02_08Rule064XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionCancellationAndDenominatorConditions : CalculusRule := { rubi01_01_02_08Rule064XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionNondegenerate with
  id := "integration.rubi01_01_02_08Rule064XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionCancellationAndDenominatorConditions"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p:129"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "d") (.int 2)))) (.int 0),
    .eq (.app2 .add (.var "n") (.var "p")) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0)] }

theorem rubi01_01_02_08Rule064XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionCancellationAndDenominatorConditions_holds_of_laws [CharZero 𝕜] (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule064XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionCancellationAndDenominatorConditions.conditions
      rubi01_01_02_08Rule064XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionCancellationAndDenominatorConditions.body
        rubi01_01_02_08Rule064XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionCancellationAndDenominatorConditions.result
      rubi01_01_02_08Rule064XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionCancellationAndDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_08Rule064XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionCancellationAndDenominatorConditions, rubi01_01_02_08Rule064XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionNondegenerate, rubi01_01_02_08Rule064XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨he1, he2, hn1, hp0⟩ := hcs
  have hv2 : p = -n := by linear_combination he2
  subst hv2
  clear he2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (n + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (-n + 1) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg2 : ¬(-n) + 1 = 0 := hp0
  have hg1 : ¬e = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((K.hasDerivAt_comp_div (f := fun v => e * v) hd3.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => c + d * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_neg).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2) (-n + 1) = P.pow (a + b * t ^ 2) (-n) * (a + b * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbc0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (c + d * t) (n + (-1)) = P.pow (c + d * t) n / (c + d * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp3 : P.pow (e * t) (m + 1) = P.pow (e * t) m * (e * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + b * t ^ 2) (-n + 1) = W1 at *
  generalize P.pow (c + d * t) (n + (-1)) = W2 at *
  generalize P.pow (a + b * t ^ 2) (-n) = W3 at *
  generalize P.pow (e * t) (m + 1) = W4 at *
  generalize P.pow (c + d * t) n = W5 at *
  generalize P.pow (e * t) m = W6 at *
  have hba_e : e ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : c + d * t = z2 at *
  generalize hz3 : a + b * t ^ 2 = z3 at *
  generalize hw1 : (-n) + 1 = w1 at *
  field_simp
  subst hw1 hz2 hz3
  grind

theorem rubi01_01_02_08Rule064XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionCancellationAndDenominatorConditions_holds_real : rubi01_01_02_08Rule064XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionCancellationAndDenominatorConditions.HoldsForAllExponents .real :=
  rubi01_01_02_08Rule064XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionCancellationAndDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_08Rule064XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionCancellationAndDenominatorConditions_holds_complex : rubi01_01_02_08Rule064XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionCancellationAndDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_08Rule064XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionCancellationAndDenominatorConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

def rubi01_01_02_08Rule066LinearPowerTimesXPowerTimesQuadraticBinomialPowerReductionCancellationAndDenominatorConditions : CalculusRule := { rubi01_01_02_08Rule066LinearPowerTimesXPowerTimesQuadraticBinomialPowerReductionNondegenerate with
  id := "integration.rubi01_01_02_08Rule066LinearPowerTimesXPowerTimesQuadraticBinomialPowerReductionCancellationAndDenominatorConditions"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p:130"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "d") (.int 2)))) (.int 0),
    .eq (.app2 .add (.var "n") (.var "p")) (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

theorem rubi01_01_02_08Rule066LinearPowerTimesXPowerTimesQuadraticBinomialPowerReductionCancellationAndDenominatorConditions_holds_of_laws [CharZero 𝕜] (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule066LinearPowerTimesXPowerTimesQuadraticBinomialPowerReductionCancellationAndDenominatorConditions.conditions
      rubi01_01_02_08Rule066LinearPowerTimesXPowerTimesQuadraticBinomialPowerReductionCancellationAndDenominatorConditions.body
        rubi01_01_02_08Rule066LinearPowerTimesXPowerTimesQuadraticBinomialPowerReductionCancellationAndDenominatorConditions.result
      rubi01_01_02_08Rule066LinearPowerTimesXPowerTimesQuadraticBinomialPowerReductionCancellationAndDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_08Rule066LinearPowerTimesXPowerTimesQuadraticBinomialPowerReductionCancellationAndDenominatorConditions, rubi01_01_02_08Rule066LinearPowerTimesXPowerTimesQuadraticBinomialPowerReductionNondegenerate, rubi01_01_02_08Rule066LinearPowerTimesXPowerTimesQuadraticBinomialPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨he1, he2, hn2, hn1, hg2⟩ := hcs
  have hv2 : p = -n := by linear_combination he2
  subst hv2
  clear he2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (n + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (-n + 1) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬e = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((K.hasDerivAt_comp_div (f := fun v => e * v) hd1.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => c + d * v) hd2.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * v ^ 2) hd3.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_neg).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2) (-n + 1) = P.pow (a + b * t ^ 2) (-n) * (a + b * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbc0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (c + d * t) (n + (-1)) = P.pow (c + d * t) n / (c + d * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp3 : P.pow (e * t) (m + 1) = P.pow (e * t) m * (e * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + b * t ^ 2) (-n + 1) = W1 at *
  generalize P.pow (c + d * t) (n + (-1)) = W2 at *
  generalize P.pow (a + b * t ^ 2) (-n) = W3 at *
  generalize P.pow (e * t) (m + 1) = W4 at *
  generalize P.pow (c + d * t) n = W5 at *
  generalize P.pow (e * t) m = W6 at *
  generalize hz1 : c + d * t = z1 at *
  have hbb_e : e ≠ 0 := by
    rintro rfl
    simp at hbb0
  have hbb_t : t ≠ 0 := by
    rintro rfl
    simp at hbb0
  generalize hz3 : a + b * t ^ 2 = z3 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz1 hz3
  grind

theorem rubi01_01_02_08Rule066LinearPowerTimesXPowerTimesQuadraticBinomialPowerReductionCancellationAndDenominatorConditions_holds_real : rubi01_01_02_08Rule066LinearPowerTimesXPowerTimesQuadraticBinomialPowerReductionCancellationAndDenominatorConditions.HoldsForAllExponents .real :=
  rubi01_01_02_08Rule066LinearPowerTimesXPowerTimesQuadraticBinomialPowerReductionCancellationAndDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_08Rule066LinearPowerTimesXPowerTimesQuadraticBinomialPowerReductionCancellationAndDenominatorConditions_holds_complex : rubi01_01_02_08Rule066LinearPowerTimesXPowerTimesQuadraticBinomialPowerReductionCancellationAndDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_08Rule066LinearPowerTimesXPowerTimesQuadraticBinomialPowerReductionCancellationAndDenominatorConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end OSR.Rubi
