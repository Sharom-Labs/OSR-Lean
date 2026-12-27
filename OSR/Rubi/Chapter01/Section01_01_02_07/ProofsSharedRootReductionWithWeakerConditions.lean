module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_07.StatedRules001To016WithPowersOfLinearAndQuadraticBinomial
public import OSR.Rubi.Chapter01.Section01_01_02_07.StatedRules017To037WithPowersOfLinearAndQuadraticBinomial
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Linear and quadratic powers with a shared root -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- If `u + v x` vanishes at a root of `a + b x²`, the coefficient
relation and definedness of the linear base force a nonzero slope when `b ≠ 0`.
The coefficient relation is meaningful even before solving for the common root. -/
private theorem slope_ne_zero {a b u v x : 𝕜} (hreln : a * v ^ 2 + b * u ^ 2 = 0)
    (hb : b ≠ 0) (hbase : u + v * x ≠ 0) : v ≠ 0 := by
  intro hv
  have hu : u ≠ 0 := by simpa [hv] using hbase
  exact (mul_ne_zero hb (pow_ne_zero 2 hu)) (by simpa [hv] using hreln)

private theorem constant_of_shared_root {a b u v : 𝕜} (hreln : a * v ^ 2 + b * u ^ 2 = 0)
    (hv : v ≠ 0) : a = -(b * u ^ 2) / v ^ 2 :=
  (eq_div_iff (pow_ne_zero 2 hv)).2 (by linear_combination hreln)

def rubi01_01_02_07Rule015LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions : CalculusRule := { rubi01_01_02_07Rule015LinearPowerTimesQuadraticBinomialPowerReduction with
  id := "integration.rubi01_01_02_07Rule015LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:36"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))) (.app2 .mul (.var "c") (.pow (.var "d") (.int 2)))) (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1)) (.int 0)] }

theorem rubi01_01_02_07Rule015LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_07Rule015LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.conditions rubi01_01_02_07Rule015LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.body rubi01_01_02_07Rule015LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.result rubi01_01_02_07Rule015LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_07Rule015LinearPowerTimesQuadraticBinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_07Rule015LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions, rubi01_01_02_07Rule015LinearPowerTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
      not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
      and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
      forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
      Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨hq1, H3, H1⟩ := hc
  obtain ⟨H7, H8⟩ := hF
  obtain rfl := constant_of_shared_root hq1 H3
  have hp1 := L.shift (v := d + e * x) (e := m + 1) (r := P.pow (d + e * x) m *
      (d + e * x)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d + e * x) (e := m + 1 + -1) (r := P.pow (d + e * x) m) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := -(c * d ^ 2) / e ^ 2 + c * x ^ 2) (e := p + -1) (r := P.pow
      (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) (p) * (-(c * d ^ 2) / e ^ 2 + c * x ^ 2)⁻¹) 1
      (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := d + e * x) (e := m + 2) (r := P.pow (d + e * x) m *
      (d + e * x) ^ 2) 1 2 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp5 := L.shift (v := -(c * d ^ 2) / e ^ 2 + c * x ^ 2) (e := p + -1 * 1) (r :=
      P.pow (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) (p) *
      (-(c * d ^ 2) / e ^ 2 + c * x ^ 2)⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  refine ⟨⟨hp4.1, hp5.1⟩, ⟨⟨⟨hp1.1, H8⟩, mul_ne_zero (H3) (H1)⟩, mul_ne_zero (pow_ne_zero _ (H3))
      (H1)⟩, ?_⟩
  have hx1 : -(c * d ^ 2) / e ^ 2 + c * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H8)
  generalize P.pow (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) (p) = X1 at *
  generalize P.pow (d + e * x) m = X2 at *
  generalize eD1 : -(c * d ^ 2) / e ^ 2 + c * x ^ 2 = D1 at *
  generalize eD2 : m + p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi01_01_02_07Rule015LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_real : rubi01_01_02_07Rule015LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.HoldsForAllExponents .real :=
  rubi01_01_02_07Rule015LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_07Rule015LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_complex : rubi01_01_02_07Rule015LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_07Rule015LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_of_laws InterpretationLaws.complex

def rubi01_01_02_07Rule018LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions : CalculusRule := { rubi01_01_02_07Rule018LinearPowerTimesQuadraticBinomialPowerReduction with
  id := "integration.rubi01_01_02_07Rule018LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:42"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))) (.app2 .mul (.var "c") (.pow (.var "d") (.int 2)))) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0)] }

theorem rubi01_01_02_07Rule018LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_07Rule018LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.conditions rubi01_01_02_07Rule018LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.body rubi01_01_02_07Rule018LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.result rubi01_01_02_07Rule018LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_07Rule018LinearPowerTimesQuadraticBinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_07Rule018LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions, rubi01_01_02_07Rule018LinearPowerTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
      not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
      and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
      forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
      Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨hq1, H4, hn4⟩ := hc
  obtain ⟨H5, H6⟩ := hF
  have H2 : e ≠ 0 := slope_ne_zero hq1 H4 (L.pow.ne_zero _ _ H5)
  obtain rfl := constant_of_shared_root hq1 H2
  have hp1 := L.shift (v := d + e * x) (e := m + -1 * 1) (r := P.pow (d + e * x) m *
      (d + e * x)⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := -(c * d ^ 2) / e ^ 2 + c * x ^ 2) (e := p + 1) (r := P.pow
      (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) (p) * (-(c * d ^ 2) / e ^ 2 + c * x ^ 2)) 1 1
      H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := d + e * x) (e := m + -1 * 1 + -1) (r := P.pow (d + e * x) m *
      ((d + e * x) ^ 2)⁻¹) 1 (-2) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := -(c * d ^ 2) / e ^ 2 + c * x ^ 2) (e := p + 1 + -1) (r :=
      P.pow (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) (p)) 1 0 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.shift (v := d + e * x) (e := m + -1 * 2) (r := P.pow (d + e * x) m *
      ((d + e * x) ^ 2)⁻¹) 1 (-2) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  have hn3 := mul_ne_zero H4 hn4
  refine ⟨⟨hp5.1, hp2.1⟩, ⟨⟨⟨hp1.1, hp2.1⟩, hn3⟩, hn3⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H5)
  generalize P.pow (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) (p) = X1 at *
  generalize P.pow (d + e * x) m = X2 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi01_01_02_07Rule018LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_real : rubi01_01_02_07Rule018LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.HoldsForAllExponents .real :=
  rubi01_01_02_07Rule018LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_07Rule018LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_complex : rubi01_01_02_07Rule018LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_07Rule018LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_of_laws InterpretationLaws.complex

def rubi01_01_02_07Rule020LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions : CalculusRule := { rubi01_01_02_07Rule020LinearPowerTimesQuadraticBinomialPowerReduction with
  id := "integration.rubi01_01_02_07Rule020LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p.m:20"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "a") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "b") (.pow (.var "c") (.int 2)))) (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 1)) (.int 0)] }

theorem rubi01_01_02_07Rule020LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_07Rule020LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.conditions rubi01_01_02_07Rule020LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.body rubi01_01_02_07Rule020LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.result rubi01_01_02_07Rule020LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_07Rule020LinearPowerTimesQuadraticBinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_07Rule020LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions, rubi01_01_02_07Rule020LinearPowerTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
      not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
      and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
      forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
      Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨hq1, H5, H2, H1⟩ := hc
  obtain ⟨H7, H8⟩ := hF
  have H3 : d ≠ 0 := slope_ne_zero hq1 H5 (L.pow.ne_zero _ _ H7)
  obtain rfl := constant_of_shared_root hq1 H3
  have hp1 := L.shift (v := -(b * c ^ 2) / d ^ 2 + b * x ^ 2) (e := p + 1) (r := P.pow
      (-(b * c ^ 2) / d ^ 2 + b * x ^ 2) (p) * (-(b * c ^ 2) / d ^ 2 + b * x ^ 2)) 1 1
      H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := c + d * x) (e := n + -1) (r := P.pow (c + d * x) n * (c + d * x)⁻¹) 1
      (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := -(b * c ^ 2) / d ^ 2 + b * x ^ 2) (e := p + 1 + -1) (r :=
      P.pow (-(b * c ^ 2) / d ^ 2 + b * x ^ 2) (p)) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := c + d * x) (e := n + 1) (r := P.pow (c + d * x) n *
      (c + d * x)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  refine ⟨⟨hp4.1, H8⟩, ⟨⟨⟨H7, hp1.1⟩, mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H5))
      (H2)) (H1)⟩, mul_ne_zero (mul_ne_zero (by norm_num) (H2)) (H1)⟩, ?_⟩
  have hx1 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H7)
  generalize P.pow (-(b * c ^ 2) / d ^ 2 + b * x ^ 2) (p) = X1 at *
  generalize P.pow (c + d * x) n = X2 at *
  generalize eD1 : c + d * x = D1 at *
  generalize eD2 : n + p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi01_01_02_07Rule020LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_real : rubi01_01_02_07Rule020LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.HoldsForAllExponents .real :=
  rubi01_01_02_07Rule020LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_07Rule020LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_complex : rubi01_01_02_07Rule020LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_07Rule020LinearPowerTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_of_laws InterpretationLaws.complex

def rubi01_01_02_07Rule020LinearPowerTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02DenominatorConditions : CalculusRule := { rubi01_01_02_07Rule020LinearPowerTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02 with
  id := "integration.rubi01_01_02_07Rule020LinearPowerTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02DenominatorConditions"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:46"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))) (.app2 .mul (.var "c") (.pow (.var "d") (.int 2)))) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1)) (.int 0)] }

theorem rubi01_01_02_07Rule020LinearPowerTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02DenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_07Rule020LinearPowerTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02DenominatorConditions.conditions
        rubi01_01_02_07Rule020LinearPowerTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02DenominatorConditions.body rubi01_01_02_07Rule020LinearPowerTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02DenominatorConditions.result
        rubi01_01_02_07Rule020LinearPowerTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02DenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_07Rule020LinearPowerTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02) rfl
      (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_07Rule020LinearPowerTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02DenominatorConditions, rubi01_01_02_07Rule020LinearPowerTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals,
      Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
      Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
      Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
      zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
      IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨hq1, H5, H2, H1⟩ := hc
  obtain ⟨H7, H8⟩ := hF
  have H3 : e ≠ 0 := slope_ne_zero hq1 H5 (L.pow.ne_zero _ _ H7)
  obtain rfl := constant_of_shared_root hq1 H3
  have hp1 := L.shift (v := -(c * d ^ 2) / e ^ 2 + c * x ^ 2) (e := p + 1) (r := P.pow
      (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) (p) * (-(c * d ^ 2) / e ^ 2 + c * x ^ 2)) 1 1
      H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d + e * x) (e := m + -1) (r := P.pow (d + e * x) m * (d + e * x)⁻¹) 1
      (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := -(c * d ^ 2) / e ^ 2 + c * x ^ 2) (e := p + 1 + -1) (r :=
      P.pow (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) (p)) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := d + e * x) (e := m + 1) (r := P.pow (d + e * x) m *
      (d + e * x)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  refine ⟨⟨hp4.1, H8⟩, ⟨⟨⟨H7, hp1.1⟩, mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H5))
      (H2)) (H1)⟩, mul_ne_zero (mul_ne_zero (by norm_num) (H2)) (H1)⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H7)
  generalize P.pow (-(c * d ^ 2) / e ^ 2 + c * x ^ 2) (p) = X1 at *
  generalize P.pow (d + e * x) m = X2 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : m + p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi01_01_02_07Rule020LinearPowerTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02DenominatorConditions_holds_real : rubi01_01_02_07Rule020LinearPowerTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02DenominatorConditions.HoldsForAllExponents .real :=
  rubi01_01_02_07Rule020LinearPowerTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02DenominatorConditions_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_07Rule020LinearPowerTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02DenominatorConditions_holds_complex : rubi01_01_02_07Rule020LinearPowerTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02DenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_07Rule020LinearPowerTimesQuadraticBinomialPowerReductionCopyFrom01_02_01_02DenominatorConditions_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
