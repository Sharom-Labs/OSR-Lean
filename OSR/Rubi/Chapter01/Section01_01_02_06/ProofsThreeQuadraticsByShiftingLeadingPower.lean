module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_06.ProofsRules009To011OfXPowerAndTwoQuadraticBinomialPowersAndQuadraticBinomialByReduction
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Recurrences that shift the leading power

The shifts are integral identities on defined powers, irrespective of the original
exponents. In particular, a defined power of `g * x` already forces `g ≠ 0`.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}


def rubi01_01_02_06Rule008XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionDenominatorConditions : CalculusRule := { rubi01_01_02_06Rule008XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction with
  id := "integration.rubi01_01_02_06Rule008XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionDenominatorConditions"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.6 (g x)^m (a+b x^2)^p (c+d x^2)^q (e+f x^2)^r:8"
  conditions := [.ne (.var "a") (.int 0),
    .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

theorem rubi01_01_02_06Rule008XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_06Rule008XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionDenominatorConditions.conditions rubi01_01_02_06Rule008XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionDenominatorConditions.body rubi01_01_02_06Rule008XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionDenominatorConditions.result rubi01_01_02_06Rule008XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_06Rule008XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_06Rule008XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionDenominatorConditions, rubi01_01_02_06Rule008XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "g" = g, env "m" = m, env "a" = a, env "b" = b, env "p" = p, env "c" = c,
      env "d" = d, env "q" = q, env "e" = e, env "f" = f at *
  obtain ⟨H2, hn1⟩ := hc
  obtain ⟨⟨H9, H10⟩, H11⟩ := hF
  have H1 : g ≠ 0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ H9)
  have hp1 := L.shift (v := g * x) (e := m + 1) (r := P.pow (g * x) m * (g * x)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x ^ 2) (e := p + 1) (r := P.pow (a + b * x ^ 2) p * (a + b
      * x ^ 2)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := g * x) (e := m + 1 + -1) (r := P.pow (g * x) m) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := a + b * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b
      * x ^ 2) p) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.shift (v := c + d * x ^ 2) (e := q + -1) (r := P.pow (c + d * x ^ 2) q * (c + d
      * x ^ 2)⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.shift (v := g * x) (e := m + 2) (r := P.pow (g * x) m * (g * x) ^ 2) 1 2 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp7 := L.shift (v := c + d * x ^ 2) (e := q + -1 * 1) (r := P.pow (c + d * x ^ 2) q
      * (c + d * x ^ 2)⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2]
  have hn2 : a * g * (m + 1) ≠ 0 := by
    rw [show a * g * (m + 1) = a * g * (m + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H2) (H1)) (hn1)
  have hn3 : a * g ^ 2 * (m + 1) ≠ 0 := by
    rw [show a * g ^ 2 * (m + 1) = a * (m + 1) * g ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (H2) (hn1)) (pow_ne_zero _ H1)
  refine ⟨⟨⟨hp6.1, H10⟩, hp7.1⟩, ⟨⟨⟨⟨hp1.1, hp2.1⟩, H11⟩, hn2⟩, hn3⟩, ?_⟩
  have hx1 : c + d * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H11)
  have hn4 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (g * x) m = X1 at *
  generalize P.pow (a + b * x ^ 2) p = X2 at *
  generalize P.pow (c + d * x ^ 2) q = X3 at *
  generalize eD1 : c + d * x ^ 2 = D1 at *
  generalize eD2 : m + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_02_06Rule008XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionDenominatorConditions_holds_real : rubi01_01_02_06Rule008XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionDenominatorConditions.HoldsForAllExponents .real :=
  rubi01_01_02_06Rule008XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionDenominatorConditions_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_06Rule008XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionDenominatorConditions_holds_complex : rubi01_01_02_06Rule008XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_06Rule008XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionDenominatorConditions_holds_of_laws InterpretationLaws.complex

def rubi01_01_02_06Rule009XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerateDenominatorConditions : CalculusRule := { rubi01_01_02_06Rule009XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate with
  id := "integration.rubi01_01_02_06Rule009XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerateDenominatorConditions"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.6 (g x)^m (a+b x^2)^p (c+d x^2)^q (e+f x^2)^r:9"
  conditions := [.ne (.var "b") (.int 0),
    .ne (.app2 .add (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.app2 .mul (.int 2) (.var "q"))) (.int 3)) (.int 0)] }

theorem rubi01_01_02_06Rule009XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerateDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_06Rule009XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerateDenominatorConditions.conditions rubi01_01_02_06Rule009XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerateDenominatorConditions.body
        rubi01_01_02_06Rule009XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerateDenominatorConditions.result rubi01_01_02_06Rule009XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerateDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_06Rule009XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_06Rule009XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerateDenominatorConditions, rubi01_01_02_06Rule009XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate, rubi01_01_02_06Rule009XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction,  List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
    TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "g" = g, env "m" = m, env "a" = a, env "b" = b, env "p" = p, env "c" = c,
      env "d" = d, env "q" = q, env "e" = e, env "f" = f at *
  obtain ⟨H4, H10⟩ := hc
  obtain ⟨⟨H11, H12⟩, H13⟩ := hF
  have H1 : g ≠ 0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ H11)
  have hp1 := L.shift (v := g * x) (e := m + 1) (r := P.pow (g * x) m * (g * x)) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x ^ 2) (e := p + 1) (r := P.pow (a + b * x ^ 2) p * (a + b
      * x ^ 2)) 1 1 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := g * x) (e := m + 1 + -1) (r := P.pow (g * x) m) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := a + b * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b
      * x ^ 2) p) 1 0 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.shift (v := c + d * x ^ 2) (e := q + -1) (r := P.pow (c + d * x ^ 2) q * (c + d
      * x ^ 2)⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.shift (v := c + d * x ^ 2) (e := q + -1 * 1) (r := P.pow (c + d * x ^ 2) q
      * (c + d * x ^ 2)⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hn1 : b * g * (m + 2 * (p + q + 1) + 1) ≠ 0 := by
    rw [show b * g * (m + 2 * (p + q + 1) + 1) = b * g * (m + 2 * p + 2 * q + 3) by ring]
    exact mul_ne_zero (mul_ne_zero (H4) (H1)) (H10)
  have hn2 : b * (m + 2 * (p + q + 1) + 1) ≠ 0 := by
    rw [show b * (m + 2 * (p + q + 1) + 1) = b * (m + 2 * p + 2 * q + 3) by ring]
    exact mul_ne_zero (H4) (H10)
  refine ⟨⟨⟨H11, H12⟩, hp6.1⟩, ⟨⟨⟨⟨hp1.1, hp2.1⟩, H13⟩, hn1⟩, hn2⟩, ?_⟩
  have hx1 : c + d * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H13)
  have hn3 : m + 2 * (p + q + 1) + 1 ≠ 0 := fun h => H10 (by linear_combination h)
  generalize P.pow (g * x) m = X1 at *
  generalize P.pow (a + b * x ^ 2) p = X2 at *
  generalize P.pow (c + d * x ^ 2) q = X3 at *
  generalize eD1 : c + d * x ^ 2 = D1 at *
  generalize eD2 : m + 2 * (p + q + 1) + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_02_06Rule009XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerateDenominatorConditions_holds_real : rubi01_01_02_06Rule009XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerateDenominatorConditions.HoldsForAllExponents .real :=
  rubi01_01_02_06Rule009XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerateDenominatorConditions_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_06Rule009XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerateDenominatorConditions_holds_complex : rubi01_01_02_06Rule009XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerateDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_06Rule009XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerateDenominatorConditions_holds_of_laws InterpretationLaws.complex

def rubi01_01_02_06Rule010XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerateDenominatorConditions : CalculusRule := { rubi01_01_02_06Rule010XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate with
  id := "integration.rubi01_01_02_06Rule010XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerateDenominatorConditions"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.6 (g x)^m (a+b x^2)^p (c+d x^2)^q (e+f x^2)^r.m:10"
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.app2 .add (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.app2 .mul (.int 2) (.var "q"))) (.int 3)) (.int 0)] }

theorem rubi01_01_02_06Rule010XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerateDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_06Rule010XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerateDenominatorConditions.conditions rubi01_01_02_06Rule010XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerateDenominatorConditions.body
        rubi01_01_02_06Rule010XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerateDenominatorConditions.result rubi01_01_02_06Rule010XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerateDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_06Rule010XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_06Rule010XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerateDenominatorConditions, rubi01_01_02_06Rule010XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate, rubi01_01_02_06Rule010XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction,  List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
    TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "g" = g, env "m" = m, env "a" = a, env "b" = b, env "p" = p, env "c" = c,
      env "d" = d, env "q" = q, env "e" = e, env "f" = f at *
  obtain ⟨H3, H6, H10⟩ := hc
  obtain ⟨⟨H11, H12⟩, H13⟩ := hF
  have hg : g ≠ 0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ H11)
  have hp1 := L.shift (v := g * x) (e := m + -1 * 1) (r := P.pow (g * x) m * (g
      * x)⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x ^ 2) (e := p + 1) (r := P.pow (a + b * x ^ 2) p * (a + b
      * x ^ 2)) 1 1 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := c + d * x ^ 2) (e := q + 1) (r := P.pow (c + d * x ^ 2) q * (c + d
      * x ^ 2)) 1 1 H13 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.shift (v := g * x) (e := m + -1 * 1 + -1) (r := P.pow (g * x) m * ((g
      * x) ^ 2)⁻¹) 1 (-2) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := a + b * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b
      * x ^ 2) p) 1 0 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.shift (v := c + d * x ^ 2) (e := q + 1 + -1) (r := P.pow (c + d
      * x ^ 2) q) 1 0 H13 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp7 := L.shift (v := g * x) (e := m + -1 * 2) (r := P.pow (g * x) m * ((g
      * x) ^ 2)⁻¹) 1 (-2) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2]
  have hn1 : b * d * (m + 2 * (p + q + 1) + 1) ≠ 0 := by
    rw [show b * d * (m + 2 * (p + q + 1) + 1) = b * d * (m + 2 * p + 2 * q + 3) by ring]
    exact mul_ne_zero (mul_ne_zero (H3) (H6)) (H10)
  refine ⟨⟨⟨hp7.1, H12⟩, H13⟩, ⟨⟨⟨⟨hp1.1, hp2.1⟩, hp3.1⟩, hn1⟩, hn1⟩, ?_⟩
  have hn2 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H11) (by linear_combination g * h)
  have hn3 : m + 2 * (p + q + 1) + 1 ≠ 0 := fun h => H10 (by linear_combination h)
  generalize P.pow (g * x) m = X1 at *
  generalize P.pow (a + b * x ^ 2) p = X2 at *
  generalize P.pow (c + d * x ^ 2) q = X3 at *
  generalize eD1 : m + 2 * (p + q + 1) + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_01_02_06Rule010XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerateDenominatorConditions_holds_real : rubi01_01_02_06Rule010XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerateDenominatorConditions.HoldsForAllExponents .real :=
  rubi01_01_02_06Rule010XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerateDenominatorConditions_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_06Rule010XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerateDenominatorConditions_holds_complex : rubi01_01_02_06Rule010XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerateDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_06Rule010XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerateDenominatorConditions_holds_of_laws InterpretationLaws.complex

def rubi01_01_02_06Rule011XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerateDenominatorConditions : CalculusRule := { rubi01_01_02_06Rule011XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate with
  id := "integration.rubi01_01_02_06Rule011XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerateDenominatorConditions"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.6 (g x)^m (a+b x^2)^p (c+d x^2)^q (e+f x^2)^r:11"
  conditions := [.ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

theorem rubi01_01_02_06Rule011XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerateDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) [CharZero 𝕜] :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_06Rule011XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerateDenominatorConditions.conditions
      rubi01_01_02_06Rule011XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerateDenominatorConditions.body
        rubi01_01_02_06Rule011XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerateDenominatorConditions.result
      rubi01_01_02_06Rule011XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerateDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_06Rule011XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerateDenominatorConditions, rubi01_01_02_06Rule011XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerate, rubi01_01_02_06Rule011XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction,  ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hn1, hn2, hg2⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (g * x) (m + 2) :=
    hba.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (g * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd4 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x ^ 2) (q + 1) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬g = 0 := by grind
  have hg3 : ¬g ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => g * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * v ^ 2) hd3.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => c + d * v ^ 2) hd4.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2) (p + 1) = P.pow (a + b * t ^ 2) p * (a + b * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (c + d * t ^ 2) (q + 1) = P.pow (c + d * t ^ 2) q * (c + d * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbc0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (g * t) (m + 1) = P.pow (g * t) m * (g * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  have hp4 : P.pow (g * t) (m + 2) = P.pow (g * t) m * (g * t) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2, hp3, hp4]
  clear hba hbb hbc hd1 hd2 hd3 hd4 h1 hp1 hp2 hp3 hp4
  generalize P.pow (a + b * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (c + d * t ^ 2) (q + 1) = W2 at *
  generalize P.pow (a + b * t ^ 2) p = W3 at *
  generalize P.pow (c + d * t ^ 2) q = W4 at *
  generalize P.pow (g * t) (m + 1) = W5 at *
  generalize P.pow (g * t) (m + 2) = W6 at *
  generalize P.pow (g * t) m = W7 at *
  have hba_g : g ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + b * t ^ 2 = z2 at *
  generalize hz3 : c + d * t ^ 2 = z3 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz2 hz3
  grind

theorem rubi01_01_02_06Rule011XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerateDenominatorConditions_holds_real : rubi01_01_02_06Rule011XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerateDenominatorConditions.HoldsForAllExponents .real :=
  rubi01_01_02_06Rule011XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerateDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_06Rule011XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerateDenominatorConditions_holds_complex : rubi01_01_02_06Rule011XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerateDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_06Rule011XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionNondegenerateDenominatorConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end OSR.Rubi
