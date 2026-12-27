module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_04.StatedRules002To081AndVersion4_16Rule071
public import OSR.Toolkit.ReductionScale
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Raising the monomial order in weighted binomial reductions -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Raise the order of the weight by the binomial order, separating only the
increment. The original weight need not split into powers of `e` and `x`. -/
private theorem raised_weight (L : InterpretationLaws I P) (S : PositiveScaleLaws I P)
    {e x m n : 𝕜} (he : (∃ j : ℤ, n = j) ∨ I.lt 0 e)
    (hw : P.powDefined (e * x) m) (hx : P.powDefined x n) :
    P.powDefined e n ∧ P.powDefined (e * x) (m + n) ∧
      P.pow (e * x) (m + n) = P.pow (e * x) m * (P.pow e n * P.pow x n) := by
  have hEn := S.scale e x n he (mul_ne_zero_iff.mp (L.pow.ne_zero _ _ hw)).1 hx
  obtain ⟨hE, hsplit⟩ := L.alg.mul_base e x n he hEn hx
  obtain ⟨hM, hMval⟩ := L.alg.add _ _ _ hw hEn
  exact ⟨hE, hM, hMval.trans (congrArg (P.pow (e * x) m * ·) hsplit)⟩

def rubi01_01_03_04Rule033XPowerTimesTwoBinomialPowersReductionScaleConditions : CalculusRule := { rubi01_01_03_04Rule033XPowerTimesTwoBinomialPowersReduction with
  id := "integration.rubi01_01_03_04Rule033XPowerTimesTwoBinomialPowersReductionScaleConditions"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:36"
  conditions := [.or (.int (.var "n")) (.gt (.var "e") (.int 0)),
    .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

noncomputable def rubi01_01_03_04Rule033XPowerTimesTwoBinomialPowersReductionScaleConditions.heads : List HeadSemantics := []

theorem rubi01_01_03_04Rule033XPowerTimesTwoBinomialPowersReductionScaleConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (S : PositiveScaleLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_04Rule033XPowerTimesTwoBinomialPowersReductionScaleConditions.conditions rubi01_01_03_04Rule033XPowerTimesTwoBinomialPowersReductionScaleConditions.body rubi01_01_03_04Rule033XPowerTimesTwoBinomialPowersReductionScaleConditions.result rubi01_01_03_04Rule033XPowerTimesTwoBinomialPowersReductionScaleConditions.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_03_04Rule033XPowerTimesTwoBinomialPowersReductionScaleConditions) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_04Rule033XPowerTimesTwoBinomialPowersReductionScaleConditions, rubi01_01_03_04Rule033XPowerTimesTwoBinomialPowersReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p,
      env "c" = c, env "d" = d, env "q" = q at *
  obtain ⟨hs, hn1⟩ := hc
  obtain ⟨⟨H7, H8, H9⟩, H10, H11⟩ := hF
  have H2 := (mul_ne_zero_iff.mp (L.pow.ne_zero _ _ H7)).1
  obtain ⟨hp3, hp6⟩ := raised_weight L S hs H7 H8
  have hp2 := L.shift (v := e * x) (e := m + 1) (r := P.pow (e * x) m * (e * x)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.shift (v := e * x) (e := m + 1 + -1) (r := P.pow (e * x) m) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H8 rfl
    (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp2.2, hp4.2, hp5.2, hp6.2]
  have hp7 := L.shift (v := a + b * P.pow x n) (e := p + -1) (r := P.pow (a + b * P.pow x n) p * (a + b
      * P.pow x n)⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp8 := L.shift (v := c + d * P.pow x n) (e := q + -1) (r := P.pow (c + d * P.pow x n) q * (c + d
      * P.pow x n)⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp9 := L.shift (v := a + b * P.pow x n) (e := p + -1 * 1) (r := P.pow (a + b * P.pow x n) p
      * (a + b * P.pow x n)⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp10 := L.shift (v := c + d * P.pow x n) (e := q + -1 * 1) (r := P.pow (c + d * P.pow x n) q
      * (c + d * P.pow x n)⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp7.2, hp8.2, hp9.2, hp10.2]
  have hn2 : e * (m + 1) ≠ 0 := by
    rw [show e * (m + 1) = e * (m + 1) by ring]
    exact mul_ne_zero (H2) (hn1)
  have hn3 : P.pow e n * (m + 1) ≠ 0 := by
    rw [show P.pow e n * (m + 1) = P.pow e n * (m + 1) by ring]
    exact mul_ne_zero ((L.alg.ne_zero _ _ hp3)) (hn1)
  refine ⟨⟨⟨⟨hp6.1, H8, hp9.1⟩, H8, hp10.1⟩, H8⟩, ⟨⟨⟨⟨hp2.1, H8, H9⟩, H8, H11⟩,
      hn2⟩, hp3, hn3⟩, ?_⟩
  have hx1 : P.pow e n ≠ 0 := (L.alg.ne_zero _ _ hp3)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hx3 : a + b * P.pow x n ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hx4 : c + d * P.pow x n ≠ 0 := (L.pow.ne_zero _ _ H11)
  have hn4 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (e * x) m = X1 at *
  generalize P.pow x n = X2 at *
  generalize P.pow e n = X3 at *
  generalize P.pow (a + b * X2) p = X4 at *
  generalize P.pow (c + d * X2) q = X5 at *
  generalize eD1 : a + b * X2 = D1 at *
  generalize eD2 : c + d * X2 = D2 at *
  generalize eD3 : m + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi01_01_03_04Rule033XPowerTimesTwoBinomialPowersReductionScaleConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule033XPowerTimesTwoBinomialPowersReductionScaleConditions.heads rubi01_01_03_04Rule033XPowerTimesTwoBinomialPowersReductionScaleConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_04Rule033XPowerTimesTwoBinomialPowersReductionScaleConditions.heads], fun E _ =>
    rubi01_01_03_04Rule033XPowerTimesTwoBinomialPowersReductionScaleConditions_holds_of_laws (InterpretationLaws.realWithHeads E) (PositiveScaleLaws.realWithHeads E)⟩

theorem rubi01_01_03_04Rule033XPowerTimesTwoBinomialPowersReductionScaleConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule033XPowerTimesTwoBinomialPowersReductionScaleConditions.heads rubi01_01_03_04Rule033XPowerTimesTwoBinomialPowersReductionScaleConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_04Rule033XPowerTimesTwoBinomialPowersReductionScaleConditions.heads], fun E _ =>
    rubi01_01_03_04Rule033XPowerTimesTwoBinomialPowersReductionScaleConditions_holds_of_laws (InterpretationLaws.complexWithHeads E) (PositiveScaleLaws.complexWithHeads E)⟩


def rubi01_01_03_04Rule034XPowerTimesTwoBinomialPowersReductionScaleConditions : CalculusRule := { rubi01_01_03_04Rule034XPowerTimesTwoBinomialPowersReduction with
  id := "integration.rubi01_01_03_04Rule034XPowerTimesTwoBinomialPowersReductionScaleConditions"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:37"
  conditions := [.or (.int (.var "n")) (.gt (.var "e") (.int 0)),
    .ne (.var "a") (.int 0),
    .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

noncomputable def rubi01_01_03_04Rule034XPowerTimesTwoBinomialPowersReductionScaleConditions.heads : List HeadSemantics := []

theorem rubi01_01_03_04Rule034XPowerTimesTwoBinomialPowersReductionScaleConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (S : PositiveScaleLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_04Rule034XPowerTimesTwoBinomialPowersReductionScaleConditions.conditions rubi01_01_03_04Rule034XPowerTimesTwoBinomialPowersReductionScaleConditions.body rubi01_01_03_04Rule034XPowerTimesTwoBinomialPowersReductionScaleConditions.result rubi01_01_03_04Rule034XPowerTimesTwoBinomialPowersReductionScaleConditions.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_03_04Rule034XPowerTimesTwoBinomialPowersReductionScaleConditions) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_04Rule034XPowerTimesTwoBinomialPowersReductionScaleConditions, rubi01_01_03_04Rule034XPowerTimesTwoBinomialPowersReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p,
      env "c" = c, env "d" = d, env "q" = q at *
  obtain ⟨hs, H3, hn1⟩ := hc
  obtain ⟨⟨H8, H9, H10⟩, H11, H12⟩ := hF
  have H2 := (mul_ne_zero_iff.mp (L.pow.ne_zero _ _ H8)).1
  obtain ⟨hp3, hp6⟩ := raised_weight L S hs H8 H9
  have hp2 := L.shift (v := e * x) (e := m + 1) (r := P.pow (e * x) m * (e * x)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.shift (v := e * x) (e := m + 1 + -1) (r := P.pow (e * x) m) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H9 rfl
    (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp2.2, hp4.2, hp5.2, hp6.2]
  have hp7 := L.shift (v := a + b * P.pow x n) (e := p + 1) (r := P.pow (a + b * P.pow x n) p * (a + b
      * P.pow x n)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp8 := L.shift (v := c + d * P.pow x n) (e := q + -1 * 1) (r := P.pow (c + d * P.pow x n) q
      * (c + d * P.pow x n)⁻¹) 1 (-1) H12 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp9 := L.shift (v := a + b * P.pow x n) (e := p + 1 + -1) (r := P.pow (a + b
      * P.pow x n) p) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp10 := L.shift (v := c + d * P.pow x n) (e := q + -1 * 1 + -1) (r := P.pow (c + d
      * P.pow x n) q * ((c + d * P.pow x n) ^ 2)⁻¹) 1 (-2) H12 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp11 := L.shift (v := c + d * P.pow x n) (e := q + -1 * 2) (r := P.pow (c + d * P.pow x n) q
      * ((c + d * P.pow x n) ^ 2)⁻¹) 1 (-2) H12 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp7.2, hp8.2, hp9.2, hp10.2, hp11.2]
  have hn2 : a * e * (m + 1) ≠ 0 := by
    rw [show a * e * (m + 1) = a * e * (m + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H3) (H2)) (hn1)
  have hn3 : a * P.pow e n * (m + 1) ≠ 0 := by
    rw [show a * P.pow e n * (m + 1) = P.pow e n * a * (m + 1) by ring]
    exact mul_ne_zero (mul_ne_zero ((L.alg.ne_zero _ _ hp3)) (H3)) (hn1)
  refine ⟨⟨⟨⟨hp6.1, H9, H10⟩, H9, hp11.1⟩, H9⟩, ⟨⟨⟨⟨hp2.1, H9, hp7.1⟩, H9, hp8.1⟩,
      hn2⟩, hp3, hn3⟩, ?_⟩
  have hx1 : P.pow e n ≠ 0 := (L.alg.ne_zero _ _ hp3)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hx3 : c + d * P.pow x n ≠ 0 := (L.pow.ne_zero _ _ H12)
  have hn4 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (e * x) m = X1 at *
  generalize P.pow x n = X2 at *
  generalize P.pow e n = X3 at *
  generalize P.pow (a + b * X2) p = X4 at *
  generalize P.pow (c + d * X2) q = X5 at *
  generalize eD1 : c + d * X2 = D1 at *
  generalize eD2 : m + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_03_04Rule034XPowerTimesTwoBinomialPowersReductionScaleConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule034XPowerTimesTwoBinomialPowersReductionScaleConditions.heads rubi01_01_03_04Rule034XPowerTimesTwoBinomialPowersReductionScaleConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_04Rule034XPowerTimesTwoBinomialPowersReductionScaleConditions.heads], fun E _ =>
    rubi01_01_03_04Rule034XPowerTimesTwoBinomialPowersReductionScaleConditions_holds_of_laws (InterpretationLaws.realWithHeads E) (PositiveScaleLaws.realWithHeads E)⟩

theorem rubi01_01_03_04Rule034XPowerTimesTwoBinomialPowersReductionScaleConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule034XPowerTimesTwoBinomialPowersReductionScaleConditions.heads rubi01_01_03_04Rule034XPowerTimesTwoBinomialPowersReductionScaleConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_04Rule034XPowerTimesTwoBinomialPowersReductionScaleConditions.heads], fun E _ =>
    rubi01_01_03_04Rule034XPowerTimesTwoBinomialPowersReductionScaleConditions_holds_of_laws (InterpretationLaws.complexWithHeads E) (PositiveScaleLaws.complexWithHeads E)⟩


def rubi01_01_03_04Rule035XPowerTimesTwoBinomialPowersReductionScaleConditions : CalculusRule := { rubi01_01_03_04Rule035XPowerTimesTwoBinomialPowersReduction with
  id := "integration.rubi01_01_03_04Rule035XPowerTimesTwoBinomialPowersReductionScaleConditions"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:38"
  conditions := [.or (.int (.var "n")) (.gt (.var "e") (.int 0)),
    .ne (.var "a") (.int 0),
    .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

noncomputable def rubi01_01_03_04Rule035XPowerTimesTwoBinomialPowersReductionScaleConditions.heads : List HeadSemantics := []

theorem rubi01_01_03_04Rule035XPowerTimesTwoBinomialPowersReductionScaleConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (S : PositiveScaleLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_04Rule035XPowerTimesTwoBinomialPowersReductionScaleConditions.conditions rubi01_01_03_04Rule035XPowerTimesTwoBinomialPowersReductionScaleConditions.body rubi01_01_03_04Rule035XPowerTimesTwoBinomialPowersReductionScaleConditions.result rubi01_01_03_04Rule035XPowerTimesTwoBinomialPowersReductionScaleConditions.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_03_04Rule035XPowerTimesTwoBinomialPowersReductionScaleConditions) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_04Rule035XPowerTimesTwoBinomialPowersReductionScaleConditions, rubi01_01_03_04Rule035XPowerTimesTwoBinomialPowersReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p,
      env "c" = c, env "d" = d, env "q" = q at *
  obtain ⟨hs, H3, hn1⟩ := hc
  obtain ⟨⟨H9, H10, H11⟩, H12, H13⟩ := hF
  have H2 := (mul_ne_zero_iff.mp (L.pow.ne_zero _ _ H9)).1
  obtain ⟨hp3, hp6⟩ := raised_weight L S hs H9 H10
  have hp2 := L.shift (v := e * x) (e := m + 1) (r := P.pow (e * x) m * (e * x)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.shift (v := e * x) (e := m + 1 + -1) (r := P.pow (e * x) m) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H10 rfl
    (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp2.2, hp4.2, hp5.2, hp6.2]
  have hp7 := L.shift (v := a + b * P.pow x n) (e := p + 1) (r := P.pow (a + b * P.pow x n) p * (a + b
      * P.pow x n)) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp8 := L.shift (v := a + b * P.pow x n) (e := p + 1 + -1) (r := P.pow (a + b
      * P.pow x n) p) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp9 := L.shift (v := c + d * P.pow x n) (e := q + -1) (r := P.pow (c + d * P.pow x n) q * (c + d
      * P.pow x n)⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp10 := L.shift (v := c + d * P.pow x n) (e := q + -1 * 1) (r := P.pow (c + d * P.pow x n) q
      * (c + d * P.pow x n)⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp7.2, hp8.2, hp9.2, hp10.2]
  have hn2 : a * e * (m + 1) ≠ 0 := by
    rw [show a * e * (m + 1) = a * e * (m + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H3) (H2)) (hn1)
  have hn3 : a * P.pow e n * (m + 1) ≠ 0 := by
    rw [show a * P.pow e n * (m + 1) = P.pow e n * a * (m + 1) by ring]
    exact mul_ne_zero (mul_ne_zero ((L.alg.ne_zero _ _ hp3)) (H3)) (hn1)
  refine ⟨⟨⟨⟨hp6.1, H10, H11⟩, H10, hp10.1⟩, H10⟩, ⟨⟨⟨⟨hp2.1, H10, hp7.1⟩, H10, H13⟩,
      hn2⟩, hp3, hn3⟩, ?_⟩
  have hx1 : P.pow e n ≠ 0 := (L.alg.ne_zero _ _ hp3)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hx3 : c + d * P.pow x n ≠ 0 := (L.pow.ne_zero _ _ H13)
  have hn4 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (e * x) m = X1 at *
  generalize P.pow x n = X2 at *
  generalize P.pow e n = X3 at *
  generalize P.pow (a + b * X2) p = X4 at *
  generalize P.pow (c + d * X2) q = X5 at *
  generalize eD1 : c + d * X2 = D1 at *
  generalize eD2 : m + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_03_04Rule035XPowerTimesTwoBinomialPowersReductionScaleConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule035XPowerTimesTwoBinomialPowersReductionScaleConditions.heads rubi01_01_03_04Rule035XPowerTimesTwoBinomialPowersReductionScaleConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_04Rule035XPowerTimesTwoBinomialPowersReductionScaleConditions.heads], fun E _ =>
    rubi01_01_03_04Rule035XPowerTimesTwoBinomialPowersReductionScaleConditions_holds_of_laws (InterpretationLaws.realWithHeads E) (PositiveScaleLaws.realWithHeads E)⟩

theorem rubi01_01_03_04Rule035XPowerTimesTwoBinomialPowersReductionScaleConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule035XPowerTimesTwoBinomialPowersReductionScaleConditions.heads rubi01_01_03_04Rule035XPowerTimesTwoBinomialPowersReductionScaleConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_04Rule035XPowerTimesTwoBinomialPowersReductionScaleConditions.heads], fun E _ =>
    rubi01_01_03_04Rule035XPowerTimesTwoBinomialPowersReductionScaleConditions_holds_of_laws (InterpretationLaws.complexWithHeads E) (PositiveScaleLaws.complexWithHeads E)⟩


def rubi01_01_03_04Rule040XPowerTimesTwoBinomialPowersReductionScaleConditions : CalculusRule := { rubi01_01_03_04Rule040XPowerTimesTwoBinomialPowersReduction with
  id := "integration.rubi01_01_03_04Rule040XPowerTimesTwoBinomialPowersReductionScaleConditions"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:43"
  conditions := [.or (.int (.var "n")) (.gt (.var "e") (.int 0)),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

noncomputable def rubi01_01_03_04Rule040XPowerTimesTwoBinomialPowersReductionScaleConditions.heads : List HeadSemantics := []

theorem rubi01_01_03_04Rule040XPowerTimesTwoBinomialPowersReductionScaleConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (S : PositiveScaleLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_04Rule040XPowerTimesTwoBinomialPowersReductionScaleConditions.conditions rubi01_01_03_04Rule040XPowerTimesTwoBinomialPowersReductionScaleConditions.body rubi01_01_03_04Rule040XPowerTimesTwoBinomialPowersReductionScaleConditions.result rubi01_01_03_04Rule040XPowerTimesTwoBinomialPowersReductionScaleConditions.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_03_04Rule040XPowerTimesTwoBinomialPowersReductionScaleConditions) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_04Rule040XPowerTimesTwoBinomialPowersReductionScaleConditions, rubi01_01_03_04Rule040XPowerTimesTwoBinomialPowersReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p,
      env "c" = c, env "d" = d, env "q" = q at *
  obtain ⟨hs, H3, H6, hn1⟩ := hc
  obtain ⟨⟨H9, H10, H11⟩, H12, H13⟩ := hF
  have H2 := (mul_ne_zero_iff.mp (L.pow.ne_zero _ _ H9)).1
  obtain ⟨hp3, hp6⟩ := raised_weight L S hs H9 H10
  have hp2 := L.shift (v := e * x) (e := m + 1) (r := P.pow (e * x) m * (e * x)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.shift (v := e * x) (e := m + 1 + -1) (r := P.pow (e * x) m) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H10 rfl
    (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp2.2, hp4.2, hp5.2, hp6.2]
  have hp7 := L.shift (v := a + b * P.pow x n) (e := p + 1) (r := P.pow (a + b * P.pow x n) p * (a + b
      * P.pow x n)) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp8 := L.shift (v := c + d * P.pow x n) (e := q + 1) (r := P.pow (c + d * P.pow x n) q * (c + d
      * P.pow x n)) 1 1 H13 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp9 := L.shift (v := a + b * P.pow x n) (e := p + 1 + -1) (r := P.pow (a + b
      * P.pow x n) p) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp10 := L.shift (v := c + d * P.pow x n) (e := q + 1 + -1) (r := P.pow (c + d
      * P.pow x n) q) 1 0 H13 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp7.2, hp8.2, hp9.2, hp10.2]
  have hn2 : a * c * e * (m + 1) ≠ 0 := by
    rw [show a * c * e * (m + 1) = a * c * e * (m + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H3) (H6)) (H2)) (hn1)
  have hn3 : a * c * P.pow e n * (m + 1) ≠ 0 := by
    rw [show a * c * P.pow e n * (m + 1) = P.pow e n * a * c * (m + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero ((L.alg.ne_zero _ _ hp3)) (H3)) (H6)) (hn1)
  refine ⟨⟨⟨⟨hp6.1, H10, H11⟩, H10, H13⟩, H10⟩, ⟨⟨⟨⟨hp2.1, H10, hp7.1⟩, H10, hp8.1⟩,
      hn2⟩, hp3, hn3⟩, ?_⟩
  have hx1 : P.pow e n ≠ 0 := (L.alg.ne_zero _ _ hp3)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hn4 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (e * x) m = X1 at *
  generalize P.pow x n = X2 at *
  generalize P.pow e n = X3 at *
  generalize P.pow (a + b * X2) p = X4 at *
  generalize P.pow (c + d * X2) q = X5 at *
  generalize eD1 : m + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_01_03_04Rule040XPowerTimesTwoBinomialPowersReductionScaleConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule040XPowerTimesTwoBinomialPowersReductionScaleConditions.heads rubi01_01_03_04Rule040XPowerTimesTwoBinomialPowersReductionScaleConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_04Rule040XPowerTimesTwoBinomialPowersReductionScaleConditions.heads], fun E _ =>
    rubi01_01_03_04Rule040XPowerTimesTwoBinomialPowersReductionScaleConditions_holds_of_laws (InterpretationLaws.realWithHeads E) (PositiveScaleLaws.realWithHeads E)⟩

theorem rubi01_01_03_04Rule040XPowerTimesTwoBinomialPowersReductionScaleConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule040XPowerTimesTwoBinomialPowersReductionScaleConditions.heads rubi01_01_03_04Rule040XPowerTimesTwoBinomialPowersReductionScaleConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_04Rule040XPowerTimesTwoBinomialPowersReductionScaleConditions.heads], fun E _ =>
    rubi01_01_03_04Rule040XPowerTimesTwoBinomialPowersReductionScaleConditions_holds_of_laws (InterpretationLaws.complexWithHeads E) (PositiveScaleLaws.complexWithHeads E)⟩

end OSR.Rubi
