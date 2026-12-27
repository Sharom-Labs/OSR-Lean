module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_06.ProofsRule013XPowerTimesTwoBinomialPowersTimesBinomialReduction
public import OSR.Rubi.Chapter01.Section01_01_03_06.StatedRules001To039
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Weighted reductions using only integer shifts of the factors -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def rubi01_01_03_06Rule011XPowerTimesTwoBinomialPowersTimesBinomialReductionDenominatorConditions : CalculusRule := { rubi01_01_03_06Rule011XPowerTimesTwoBinomialPowersTimesBinomialReduction with
  id := "integration.rubi01_01_03_06Rule011XPowerTimesTwoBinomialPowersTimesBinomialReductionDenominatorConditions"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.6 (g x)^m (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:9"
  conditions := [.ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0)] }

theorem rubi01_01_03_06Rule011XPowerTimesTwoBinomialPowersTimesBinomialReductionDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_06Rule011XPowerTimesTwoBinomialPowersTimesBinomialReductionDenominatorConditions.conditions rubi01_01_03_06Rule011XPowerTimesTwoBinomialPowersTimesBinomialReductionDenominatorConditions.body rubi01_01_03_06Rule011XPowerTimesTwoBinomialPowersTimesBinomialReductionDenominatorConditions.result rubi01_01_03_06Rule011XPowerTimesTwoBinomialPowersTimesBinomialReductionDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_03_06Rule011XPowerTimesTwoBinomialPowersTimesBinomialReductionDenominatorConditions) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_06Rule011XPowerTimesTwoBinomialPowersTimesBinomialReductionDenominatorConditions, rubi01_01_03_06Rule011XPowerTimesTwoBinomialPowersTimesBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    IsDifferentiableTerm] at hc hF ⊢
  generalize env "g" = g, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p,
      env "c" = c, env "d" = d, env "q" = q, env "e" = e, env "f" = f at *
  obtain ⟨H3, H4, hn, hn1⟩ := hc
  obtain ⟨⟨⟨H9, H10, H11⟩, H12, H13⟩, H14⟩ := hF
  have H1 := (mul_ne_zero_iff.mp (L.pow.ne_zero _ _ H9)).1
  have hp2 := L.shift (v := g * x) (e := m + 1) (r := P.pow (g * x) m * (g * x)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := g * x) (e := m + 1 + -1) (r := P.pow (g * x) m) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H10 rfl
    (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp2.2, hp3.2, hp4.2]
  have hp5 := L.shift (v := a + b * P.pow x n) (e := p + 1) (r := P.pow (a + b * P.pow x n) p * (a + b
      * P.pow x n)) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp6 := L.shift (v := a + b * P.pow x n) (e := p + 1 + -1) (r := P.pow (a + b
      * P.pow x n) p) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp7 := L.shift (v := c + d * P.pow x n) (e := q + -1) (r := P.pow (c + d * P.pow x n) q * (c + d
      * P.pow x n)⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp8 := L.shift (v := c + d * P.pow x n) (e := q + -1 * 1) (r := P.pow (c + d * P.pow x n) q
      * (c + d * P.pow x n)⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp5.2, hp6.2, hp7.2, hp8.2]
  have hn2 : a * b * g * n * (p + 1) ≠ 0 := by
    rw [show a * b * g * n * (p + 1) = a * b * g * n * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (H3) (H4)) (H1))
        hn) (hn1)
  have hn3 : a * b * n * (p + 1) ≠ 0 := by
    rw [show a * b * n * (p + 1) = a * b * n * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H3) (H4)) hn) (hn1)
  refine ⟨⟨⟨⟨H9, H10, hp5.1⟩, H10, hp8.1⟩, H10⟩, ⟨⟨⟨⟨hp2.1, H10, hp5.1⟩, H10, H13⟩, hn2⟩,
      hn3⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hx2 : n ≠ 0 := hn
  have hx3 : c + d * P.pow x n ≠ 0 := (L.pow.ne_zero _ _ H13)
  have hn4 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (g * x) m = X1 at *
  generalize P.pow x n = X2 at *
  generalize P.pow (a + b * X2) p = X3 at *
  generalize P.pow (c + d * X2) q = X4 at *
  generalize eD1 : c + d * X2 = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_03_06Rule011XPowerTimesTwoBinomialPowersTimesBinomialReductionDenominatorConditions_holds_real : rubi01_01_03_06Rule011XPowerTimesTwoBinomialPowersTimesBinomialReductionDenominatorConditions.HoldsForAllExponents .real := rubi01_01_03_06Rule011XPowerTimesTwoBinomialPowersTimesBinomialReductionDenominatorConditions_holds_of_laws InterpretationLaws.real

theorem rubi01_01_03_06Rule011XPowerTimesTwoBinomialPowersTimesBinomialReductionDenominatorConditions_holds_complex : rubi01_01_03_06Rule011XPowerTimesTwoBinomialPowersTimesBinomialReductionDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_03_06Rule011XPowerTimesTwoBinomialPowersTimesBinomialReductionDenominatorConditions_holds_of_laws InterpretationLaws.complex


def rubi01_01_03_06Rule013XPowerTimesTwoBinomialPowersTimesBinomialReductionDenominatorConditions : CalculusRule := { rubi01_01_03_06Rule013XPowerTimesTwoBinomialPowersTimesBinomialReductionNondegenerate with
  id := "integration.rubi01_01_03_06Rule013XPowerTimesTwoBinomialPowersTimesBinomialReductionDenominatorConditions"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.6 (g x)^m (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:11"
  conditions := [.ne (.var "a") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0)] }

theorem rubi01_01_03_06Rule013XPowerTimesTwoBinomialPowersTimesBinomialReductionDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_06Rule013XPowerTimesTwoBinomialPowersTimesBinomialReductionDenominatorConditions.conditions
      rubi01_01_03_06Rule013XPowerTimesTwoBinomialPowersTimesBinomialReductionDenominatorConditions.body
      rubi01_01_03_06Rule013XPowerTimesTwoBinomialPowersTimesBinomialReductionDenominatorConditions.result rubi01_01_03_06Rule013XPowerTimesTwoBinomialPowersTimesBinomialReductionDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi01_01_03_06Rule013XPowerTimesTwoBinomialPowersTimesBinomialReductionDenominatorConditions, rubi01_01_03_06Rule013XPowerTimesTwoBinomialPowersTimesBinomialReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p, env "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨ha, hn, hr, hp⟩ := hcs
  obtain ⟨⟨⟨hX, hN, hA⟩, -, hC⟩, -⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hg := left_ne_zero_of_mul hX0
  have ht := right_ne_zero_of_mul hX0
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hXi := hX.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hXi
  have hAi := hA.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hAi
  have hCi := hC.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hCi
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have h := ((((K.hasDerivAt_const_mul_pow_div hXi.self_of_nhds).mul
    (K.hasDerivAt_binomial_pow_div hN.self_of_nhds hAi.self_of_nhds)).mul
    (K.hasDerivAt_binomial_pow_div hN.self_of_nhds hCi.self_of_nhds)).const_mul
    (-((b * e + -(a * f)) * (a * g * n * (b * c + -(a * d)) * (p + 1))⁻¹))).add
    (h1.const_mul ((a * n * (b * c + -(a * d)) * (p + 1))⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  simp only [Pi.mul_apply]
  rw [K.pow_add_one m hX0, K.pow_add_one p hA0, K.pow_add_one q hC0]
  generalize P.pow (g * t) m = X
  generalize P.pow (a + b * P.pow t n) p = U
  generalize P.pow (c + d * P.pow t n) q = V
  generalize P.pow t n = y at *
  generalize hzA : a + b * y = Az at hA0 ⊢
  generalize hzC : c + d * y = Cz at hC0 ⊢
  generalize hs : b * c + -(a * d) = s at hr ⊢
  field_simp
  rw [← hzA, ← hzC, ← hs]
  ring

theorem rubi01_01_03_06Rule013XPowerTimesTwoBinomialPowersTimesBinomialReductionDenominatorConditions_holds_real : rubi01_01_03_06Rule013XPowerTimesTwoBinomialPowersTimesBinomialReductionDenominatorConditions.HoldsForAllExponents .real :=
  rubi01_01_03_06Rule013XPowerTimesTwoBinomialPowersTimesBinomialReductionDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_03_06Rule013XPowerTimesTwoBinomialPowersTimesBinomialReductionDenominatorConditions_holds_complex : rubi01_01_03_06Rule013XPowerTimesTwoBinomialPowersTimesBinomialReductionDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_03_06Rule013XPowerTimesTwoBinomialPowersTimesBinomialReductionDenominatorConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex


def rubi01_01_03_06Rule015XPowerTimesTwoBinomialPowersTimesBinomialReductionDenominatorConditions : CalculusRule := { rubi01_01_03_06Rule015XPowerTimesTwoBinomialPowersTimesBinomialReduction with
  id := "integration.rubi01_01_03_06Rule015XPowerTimesTwoBinomialPowersTimesBinomialReductionDenominatorConditions"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.6 (g x)^m (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:13"
  conditions := [.ne (.var "b") (.int 0),
    .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1)))) (.int 1)) (.int 0)] }

theorem rubi01_01_03_06Rule015XPowerTimesTwoBinomialPowersTimesBinomialReductionDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_06Rule015XPowerTimesTwoBinomialPowersTimesBinomialReductionDenominatorConditions.conditions rubi01_01_03_06Rule015XPowerTimesTwoBinomialPowersTimesBinomialReductionDenominatorConditions.body
        rubi01_01_03_06Rule015XPowerTimesTwoBinomialPowersTimesBinomialReductionDenominatorConditions.result rubi01_01_03_06Rule015XPowerTimesTwoBinomialPowersTimesBinomialReductionDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_03_06Rule015XPowerTimesTwoBinomialPowersTimesBinomialReductionDenominatorConditions) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_06Rule015XPowerTimesTwoBinomialPowersTimesBinomialReductionDenominatorConditions, rubi01_01_03_06Rule015XPowerTimesTwoBinomialPowersTimesBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
    TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    IsDifferentiableTerm] at hc hF ⊢
  generalize env "g" = g, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p,
      env "c" = c, env "d" = d, env "q" = q, env "e" = e, env "f" = f at *
  obtain ⟨H4, hn1⟩ := hc
  obtain ⟨⟨⟨H11, H12, H13⟩, H14, H15⟩, H16⟩ := hF
  have H1 := (mul_ne_zero_iff.mp (L.pow.ne_zero _ _ H11)).1
  have hp2 := L.shift (v := g * x) (e := m + 1) (r := P.pow (g * x) m * (g * x)) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := g * x) (e := m + 1 + -1) (r := P.pow (g * x) m) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H12 rfl
    (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp2.2, hp3.2, hp4.2]
  have hp5 := L.shift (v := a + b * P.pow x n) (e := p + 1) (r := P.pow (a + b * P.pow x n) p * (a + b
      * P.pow x n)) 1 1 H13 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp6 := L.shift (v := a + b * P.pow x n) (e := p + 1 + -1) (r := P.pow (a + b
      * P.pow x n) p) 1 0 H13 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp7 := L.shift (v := c + d * P.pow x n) (e := q + -1) (r := P.pow (c + d * P.pow x n) q * (c + d
      * P.pow x n)⁻¹) 1 (-1) H15 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp8 := L.shift (v := c + d * P.pow x n) (e := q + -1 * 1) (r := P.pow (c + d * P.pow x n) q
      * (c + d * P.pow x n)⁻¹) 1 (-1) H15 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp5.2, hp6.2, hp7.2, hp8.2]
  have hn2 : b * g * (m + n * (p + q + 1) + 1) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (H4) (H1)) (hn1)
  have hn3 : b * (m + n * (p + q + 1) + 1) ≠ 0 := by
    exact mul_ne_zero (H4) (hn1)
  refine ⟨⟨⟨⟨H11, H12, H13⟩, H12, hp8.1⟩, H12⟩, ⟨⟨⟨⟨hp2.1, H12, hp5.1⟩, H12, H15⟩, hn2⟩,
      hn3⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H12)
  have hx2 : c + d * P.pow x n ≠ 0 := (L.pow.ne_zero _ _ H15)
  have hn4 : m + n * (p + q + 1) + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (g * x) m = X1 at *
  generalize P.pow x n = X2 at *
  generalize P.pow (a + b * X2) p = X3 at *
  generalize P.pow (c + d * X2) q = X4 at *
  generalize eD1 : c + d * X2 = D1 at *
  generalize eD2 : m + n * (p + q + 1) + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_03_06Rule015XPowerTimesTwoBinomialPowersTimesBinomialReductionDenominatorConditions_holds_real : rubi01_01_03_06Rule015XPowerTimesTwoBinomialPowersTimesBinomialReductionDenominatorConditions.HoldsForAllExponents .real :=
    rubi01_01_03_06Rule015XPowerTimesTwoBinomialPowersTimesBinomialReductionDenominatorConditions_holds_of_laws InterpretationLaws.real

theorem rubi01_01_03_06Rule015XPowerTimesTwoBinomialPowersTimesBinomialReductionDenominatorConditions_holds_complex : rubi01_01_03_06Rule015XPowerTimesTwoBinomialPowersTimesBinomialReductionDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi01_01_03_06Rule015XPowerTimesTwoBinomialPowersTimesBinomialReductionDenominatorConditions_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
