module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_04.StatedRules002To081AndVersion4_16Rule071
public import OSR.Toolkit.ReductionScale
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter01.Section01_01_03_04.ProofsWeightedLowerMonomialOrder

@[expose] public section
noncomputable section

/-! # Lowering the monomial order with a total-degree denominator -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def rubi01_01_03_04Rule038XPowerTimesTwoBinomialPowersReductionScaleConditions : CalculusRule := { rubi01_01_03_04Rule038XPowerTimesTwoBinomialPowersReduction with
  id := "integration.rubi01_01_03_04Rule038XPowerTimesTwoBinomialPowersReductionScaleConditions"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:41"
  conditions := [.or (.int (.var "n")) (.gt (.var "e") (.int 0)),
    .ne (.var "b") (.int 0),
    .ne (.app2 .add (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.var "p"))) (.app2 .mul (.var "n") (.var "q"))) (.int 1)) (.int 0)] }

noncomputable def rubi01_01_03_04Rule038XPowerTimesTwoBinomialPowersReductionScaleConditions.heads : List HeadSemantics := []

theorem rubi01_01_03_04Rule038XPowerTimesTwoBinomialPowersReductionScaleConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (S : PositiveScaleLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_04Rule038XPowerTimesTwoBinomialPowersReductionScaleConditions.conditions rubi01_01_03_04Rule038XPowerTimesTwoBinomialPowersReductionScaleConditions.body
        rubi01_01_03_04Rule038XPowerTimesTwoBinomialPowersReductionScaleConditions.result rubi01_01_03_04Rule038XPowerTimesTwoBinomialPowersReductionScaleConditions.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_03_04Rule038XPowerTimesTwoBinomialPowersReductionScaleConditions) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_04Rule038XPowerTimesTwoBinomialPowersReductionScaleConditions, rubi01_01_03_04Rule038XPowerTimesTwoBinomialPowersReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
    TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p,
      env "c" = c, env "d" = d, env "q" = q at *
  obtain ⟨hs, H5, H9⟩ := hc
  obtain ⟨⟨H10, H11, H12⟩, H13, H14⟩ := hF
  have H2 := (mul_ne_zero_iff.mp (L.pow.ne_zero _ _ H10)).1
  have hsc := S.scale e x n hs H2 H11
  obtain ⟨hEr, hsplit⟩ := L.alg.mul_base e x n hs hsc H11
  have hp2 := L.shift (v := e) (e := n + -1 * 1) (r := P.pow e n * e⁻¹) 1 (-1) hEr rfl
    (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := weighted_binomial_lowered_weight L 1 H10 hsc hsplit (w := m + -1 * n + 1) (by push_cast; ring)
  have hp5 := weighted_binomial_lowered_weight L 0 H10 hsc hsplit (w := m + -1 * n + 1 + -1) (by push_cast; ring)
  have hp6 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H11 rfl
    (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp7 := weighted_binomial_lowered_weight L 0 H10 hsc hsplit (w := m + -1 * n) (by push_cast; ring)
  simp only [hp2.2, hp3.2, hp5.2, hp6.2, hp7.2, zpow_one, zpow_zero]
  have hp8 := L.shift (v := a + b * P.pow x n) (e := p + 1) (r := P.pow (a + b * P.pow x n) p * (a + b
      * P.pow x n)) 1 1 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp9 := L.shift (v := a + b * P.pow x n) (e := p + 1 + -1) (r := P.pow (a + b
      * P.pow x n) p) 1 0 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp10 := L.shift (v := c + d * P.pow x n) (e := q + -1) (r := P.pow (c + d * P.pow x n) q
      * (c + d * P.pow x n)⁻¹) 1 (-1) H14 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp11 := L.shift (v := c + d * P.pow x n) (e := q + -1 * 1) (r := P.pow (c + d * P.pow x n) q
      * (c + d * P.pow x n)⁻¹) 1 (-1) H14 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp8.2, hp9.2, hp10.2, hp11.2]
  have hn1 : m + p * n + q * n + 1 ≠ 0 := fun h => H9 (by linear_combination h)
  have hn2 : b * (m + n * (p + q) + 1) ≠ 0 := by
    rw [show b * (m + n * (p + q) + 1) = b * (m + p * n + q * n + 1) by ring]
    exact mul_ne_zero (H5) (hn1)
  refine ⟨⟨⟨⟨hp7.1, H11, H12⟩, H11, hp11.1⟩, H11⟩, ⟨⟨⟨⟨⟨hp2.1, hp3.1⟩, H11, hp8.1⟩, H11,
      H14⟩, hn2⟩, hEr, hn2⟩, ?_⟩
  have hx1 := L.alg.ne_zero _ _ hEr
  have hx2 := L.alg.ne_zero _ _ H11
  have hx3 : x ≠ 0 := (L.pow.ne_zero _ _ H11)
  have hx4 : c + d * P.pow x n ≠ 0 := (L.pow.ne_zero _ _ H14)
  have hn3 : m + n * (p + q) + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (e * x) m = X1 at *
  generalize P.pow x n = X2 at *
  generalize P.pow e n = X3 at *
  generalize P.pow (a + b * X2) p = X4 at *
  generalize P.pow (c + d * X2) q = X5 at *
  generalize eD1 : c + d * X2 = D1 at *
  generalize eD2 : m + n * (p + q) + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_03_04Rule038XPowerTimesTwoBinomialPowersReductionScaleConditions_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule038XPowerTimesTwoBinomialPowersReductionScaleConditions.heads rubi01_01_03_04Rule038XPowerTimesTwoBinomialPowersReductionScaleConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_04Rule038XPowerTimesTwoBinomialPowersReductionScaleConditions.heads, rubi01_01_03_04Rule038XPowerTimesTwoBinomialPowersReduction.heads], fun E _ =>
    rubi01_01_03_04Rule038XPowerTimesTwoBinomialPowersReductionScaleConditions_holds_of_laws (InterpretationLaws.realWithHeads E) (PositiveScaleLaws.realWithHeads E)⟩

theorem rubi01_01_03_04Rule038XPowerTimesTwoBinomialPowersReductionScaleConditions_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule038XPowerTimesTwoBinomialPowersReductionScaleConditions.heads rubi01_01_03_04Rule038XPowerTimesTwoBinomialPowersReductionScaleConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_04Rule038XPowerTimesTwoBinomialPowersReductionScaleConditions.heads, rubi01_01_03_04Rule038XPowerTimesTwoBinomialPowersReduction.heads], fun E _ =>
    rubi01_01_03_04Rule038XPowerTimesTwoBinomialPowersReductionScaleConditions_holds_of_laws (InterpretationLaws.complexWithHeads E) (PositiveScaleLaws.complexWithHeads E)⟩


def rubi01_01_03_04Rule039XPowerTimesTwoBinomialPowersReductionScaleConditions : CalculusRule := { rubi01_01_03_04Rule039XPowerTimesTwoBinomialPowersReduction with
  id := "integration.rubi01_01_03_04Rule039XPowerTimesTwoBinomialPowersReductionScaleConditions"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:42"
  conditions := [.or (.int (.app2 .mul (.int 2) (.var "n"))) (.gt (.var "e") (.int 0)),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.app2 .add (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.var "p"))) (.app2 .mul (.var "n") (.var "q"))) (.int 1)) (.int 0)] }

noncomputable def rubi01_01_03_04Rule039XPowerTimesTwoBinomialPowersReductionScaleConditions.heads : List HeadSemantics := []

theorem rubi01_01_03_04Rule039XPowerTimesTwoBinomialPowersReductionScaleConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (S : PositiveScaleLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_04Rule039XPowerTimesTwoBinomialPowersReductionScaleConditions.conditions rubi01_01_03_04Rule039XPowerTimesTwoBinomialPowersReductionScaleConditions.body
        rubi01_01_03_04Rule039XPowerTimesTwoBinomialPowersReductionScaleConditions.result rubi01_01_03_04Rule039XPowerTimesTwoBinomialPowersReductionScaleConditions.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_03_04Rule039XPowerTimesTwoBinomialPowersReductionScaleConditions) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_04Rule039XPowerTimesTwoBinomialPowersReductionScaleConditions, rubi01_01_03_04Rule039XPowerTimesTwoBinomialPowersReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
    TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p,
      env "c" = c, env "d" = d, env "q" = q at *
  obtain ⟨hs, H5, H8, H10⟩ := hc
  obtain ⟨⟨H11, H12, H13⟩, H14, H15⟩ := hF
  have H2 := (mul_ne_zero_iff.mp (L.pow.ne_zero _ _ H11)).1
  have hxr := L.shift (v := x) (e := (2 * n)) (r := (P.pow x n) ^ 2) 2 0 H12 rfl
    (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hsc := S.scale e x (2 * n) hs H2 hxr.1
  obtain ⟨hEr, hsplit⟩ := L.alg.mul_base e x (2 * n) hs hsc hxr.1
  have hp2 := L.shift (v := e) (e := (2 * n) + -1 * 1) (r := P.pow e (2 * n) * e⁻¹) 1 (-1) hEr rfl
    (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := weighted_binomial_lowered_weight L 1 H11 hsc hsplit (w := m + -1 * 2 * n + 1) (by push_cast; ring)
  have hp5 := weighted_binomial_lowered_weight L 0 H11 hsc hsplit (w := m + -1 * 2 * n + 1 + -1) (by push_cast; ring)
  have hp6 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H12 rfl
    (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp7 := weighted_binomial_lowered_weight L 0 H11 hsc hsplit (w := m + -1 * 2 * n) (by push_cast; ring)
  simp only [hp2.2, hp3.2, hp5.2, hp6.2, hp7.2, zpow_one, zpow_zero, hxr.2]
  have hp8 := L.shift (v := a + b * P.pow x n) (e := p + 1) (r := P.pow (a + b * P.pow x n) p * (a + b
      * P.pow x n)) 1 1 H13 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp9 := L.shift (v := c + d * P.pow x n) (e := q + 1) (r := P.pow (c + d * P.pow x n) q * (c + d
      * P.pow x n)) 1 1 H15 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp10 := L.shift (v := a + b * P.pow x n) (e := p + 1 + -1) (r := P.pow (a + b
      * P.pow x n) p) 1 0 H13 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp11 := L.shift (v := c + d * P.pow x n) (e := q + 1 + -1) (r := P.pow (c + d
      * P.pow x n) q) 1 0 H15 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp8.2, hp9.2, hp10.2, hp11.2]
  have hn1 : m + p * n + q * n + 1 ≠ 0 := fun h => H10 (by linear_combination h)
  have hn2 : b * d * (m + n * (p + q) + 1) ≠ 0 := by
    rw [show b * d * (m + n * (p + q) + 1) = b * d * (m + p * n + q
        * n + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H5) (H8)) (hn1)
  refine ⟨⟨⟨⟨hp7.1, H12, H13⟩, H12, H15⟩, H12⟩, ⟨⟨⟨⟨⟨hp2.1, hp3.1⟩, H12, hp8.1⟩, H12,
      hp9.1⟩, hn2⟩, hEr, hn2⟩, ?_⟩
  have hx1 := L.alg.ne_zero _ _ hEr
  have hx2 := L.alg.ne_zero _ _ H12
  have hx3 : x ≠ 0 := (L.pow.ne_zero _ _ H12)
  have hn3 : m + n * (p + q) + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (e * x) m = X1 at *
  generalize P.pow x n = X2 at *
  generalize P.pow e (2 * n) = X3 at *
  generalize P.pow (a + b * X2) p = X4 at *
  generalize P.pow (c + d * X2) q = X5 at *
  generalize eD1 : m + n * (p + q) + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_01_03_04Rule039XPowerTimesTwoBinomialPowersReductionScaleConditions_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule039XPowerTimesTwoBinomialPowersReductionScaleConditions.heads rubi01_01_03_04Rule039XPowerTimesTwoBinomialPowersReductionScaleConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_04Rule039XPowerTimesTwoBinomialPowersReductionScaleConditions.heads, rubi01_01_03_04Rule039XPowerTimesTwoBinomialPowersReduction.heads], fun E _ =>
    rubi01_01_03_04Rule039XPowerTimesTwoBinomialPowersReductionScaleConditions_holds_of_laws (InterpretationLaws.realWithHeads E) (PositiveScaleLaws.realWithHeads E)⟩

theorem rubi01_01_03_04Rule039XPowerTimesTwoBinomialPowersReductionScaleConditions_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule039XPowerTimesTwoBinomialPowersReductionScaleConditions.heads rubi01_01_03_04Rule039XPowerTimesTwoBinomialPowersReductionScaleConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_04Rule039XPowerTimesTwoBinomialPowersReductionScaleConditions.heads, rubi01_01_03_04Rule039XPowerTimesTwoBinomialPowersReduction.heads], fun E _ =>
    rubi01_01_03_04Rule039XPowerTimesTwoBinomialPowersReductionScaleConditions_holds_of_laws (InterpretationLaws.complexWithHeads E) (PositiveScaleLaws.complexWithHeads E)⟩

end OSR.Rubi
