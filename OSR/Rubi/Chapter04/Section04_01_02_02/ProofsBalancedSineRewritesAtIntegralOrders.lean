module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Toolkit.ExpressionAbbreviations
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # The balanced sine rewrites at arbitrary integral orders -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def rubi04_01_02_02Rule043CosPowerTimesSinPowerTimesPowerOfLinearInSinRewritingAtIntegralOrders : CalculusRule where
  id := "integration.rubi04_01_02_02Rule043CosPowerTimesSinPowerTimesPowerOfLinearInSinRewritingAtIntegralOrders"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n:43"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")))
  result := (.app2 .mul (.pow (.app2 .mul (.var "a") (.pow (.var "g") (.int (-1)))) (.app2 .mul (.int 2) (.var "m"))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.var "p"))) (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.int (-1)))))]
  independent := ["g", "e", "f", "p", "d", "n", "a", "b", "m"]
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .int (.var "m")]
  priority := 204078
  description := "RUBI 4.1.2.2 #43"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n:43" "4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n.m#43"

def rubi04_01_02_02Rule044CosPowerTimesSinPowerTimesPowerOfLinearInSinRewritingAtIntegralOrders : CalculusRule where
  id := "integration.rubi04_01_02_02Rule044CosPowerTimesSinPowerTimesPowerOfLinearInSinRewritingAtIntegralOrders"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n:44"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")))
  result := (.app2 .mul (.pow (.app2 .mul (.var "a") (.pow (.var "g") (.int (-1)))) (.app2 .mul (.int 2) (.var "m"))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.var "p"))) (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.int (-1)))))]
  independent := ["g", "e", "f", "p", "d", "n", "a", "b", "m"]
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .int (.var "m")]
  priority := 204079
  description := "RUBI 4.1.2.2 #44"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n:44" "4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n.m#44"

theorem rubi04_01_02_02Rule043CosPowerTimesSinPowerTimesPowerOfLinearInSinRewritingAtIntegralOrders_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_02Rule043CosPowerTimesSinPowerTimesPowerOfLinearInSinRewritingAtIntegralOrders.conditions rubi04_01_02_02Rule043CosPowerTimesSinPowerTimesPowerOfLinearInSinRewritingAtIntegralOrders.body rubi04_01_02_02Rule043CosPowerTimesSinPowerTimesPowerOfLinearInSinRewritingAtIntegralOrders.result rubi04_01_02_02Rule043CosPowerTimesSinPowerTimesPowerOfLinearInSinRewritingAtIntegralOrders.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_02_02Rule043CosPowerTimesSinPowerTimesPowerOfLinearInSinRewritingAtIntegralOrders) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_02_02Rule043CosPowerTimesSinPowerTimesPowerOfLinearInSinRewritingAtIntegralOrders, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "g" = g, env "e" = e, env "f" = f, env "p" = p, env "d" = d, env "n" = n,
      env "a" = a, env "b" = b, env "m" = m at *
  have hw0 : a + b * I.sin (e + f * x) ≠ 0 := L.pow.ne_zero _ _ (by
      tauto : P.powDefined (a + b * I.sin (e + f * x)) m)
  have key0 : a + -1 * b * I.sin (e + f * x) = a ^ 2 * I.cos (e + f * x) ^ 2 * (a + b * I.sin
      (e + f * x))⁻¹ := by
    have h₂ : a ^ 2 + -1 * b ^ 2 = 0 := by tauto
    refine Eq.trans ?_ (div_eq_mul_inv _ _)
    rw [eq_div_iff hw0]
    linear_combination I.sin (e + f * x) ^ 2 * h₂ - a ^ 2 * L.fn.sq (e + f * x)
  simp only [key0] at hF ⊢
  obtain ⟨hq1, ⟨k1, rfl⟩⟩ := hc
  obtain ⟨⟨H8, H9⟩, H10⟩ := hF
  have H1 := left_ne_zero_of_mul (L.pow.ne_zero _ _ H8)
  have H6 : a ≠ 0 := by
    intro ha
    have hb : b = 0 := by simpa [ha] using hq1
    exact hw0 (by simp [ha, hb])
  have hp1 := L.pow_eq_of_zpow_eq (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜)) (r := (a + b * I.sin
      (e + f * x)) ^ k1) k1 (L.pow.ne_zero _ _ H10)
      (by push_cast; ring) (rfl)
  have hz1 : a ^ (2 * k1) = (a ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) H6 2 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz2 : g ^ (-(2 * k1)) = ((g ^ k1) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H1 (-2) 0 (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := a * g⁻¹) (e := 2 * (k1 : 𝕜)) (r := (a ^ k1) ^ 2 * ((g ^ k1) ^ 2)⁻¹)
      (2 * k1) (mul_ne_zero (H6) (inv_ne_zero (H1)))
      (by push_cast; ring) (by
      rw [show a * g⁻¹ = a * g ^ (-1 : ℤ) by
          (field_simp <;> ring), mul_zpow, ← zpow_mul g, show (-1 : ℤ) *
            (2 * k1) = -(2 * k1) by ring, hz1, hz2])
  have hn1 : I.cos (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by linear_combination g * h)
  have hz3 : I.cos (e + f * x) ^ (2 * k1) = (I.cos (e + f * x) ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n :=
      k1) hn1 2 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz4 : g ^ (2 * k1) = (g ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) H1 2 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb1 : (g * I.cos (e + f * x)) ^ (2 * k1) = (I.cos (e + f * x) ^ k1) ^ 2 * (g ^ k1) ^ 2 := by
    rw [show g * I.cos (e + f * x) = I.cos (e + f * x) * g by ring, mul_zpow, hz3, hz4]
  have hp3 := L.shift (v := g * I.cos (e + f * x)) (e := 2 * (k1 : 𝕜) + p) (r := P.pow (g * I.cos
      (e + f * x)) p * ((I.cos (e + f * x) ^ k1) ^ 2 * (g ^ k1) ^ 2)) 1 (2 * k1) H8 rfl
      (by push_cast; ring) (by
          rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hx1 : a + b * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hn2 : a ^ 2 * I.cos (e + f * x) ^ 2 * (a + b * I.sin (e + f * x))⁻¹ ≠ 0 := by
    rw [show a ^ 2 * I.cos (e + f * x) ^ 2 * (a + b * I.sin (e + f * x))⁻¹ = (a ^ 2 * I.cos
        (e + f * x) ^ 2) / ((a + b * I.sin (e + f * x))) by
        (generalize I.sin (e + f * x) = X2 at *; generalize I.cos
          (e + f * x) = X1 at *; field_simp <;> ring)]
    exact div_ne_zero (mul_ne_zero (pow_ne_zero _ H6) (pow_ne_zero _ hn1)) ((L.pow.ne_zero _ _ H10))
  have hz5 : (a + b * I.sin (e + f * x)) ^ (-k1) = ((a + b * I.sin (e + f * x)) ^ k1)⁻¹ :=
      zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H10) (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := a ^ 2 * I.cos (e + f * x) ^ 2 * (a + b * I.sin (e + f * x))⁻¹) (e :=
      (k1 : 𝕜)) (r := (a ^ k1) ^ 2 * (I.cos (e + f * x) ^ k1) ^ 2 * ((a + b * I.sin
      (e + f * x)) ^ k1)⁻¹) k1 (hn2)
      (by push_cast; ring) (by
      rw [show a ^ 2 * I.cos (e + f * x) ^ 2 * (a + b * I.sin (e + f * x))⁻¹ = a ^ (2 : ℤ) * I.cos
          (e + f * x) ^ (2 : ℤ) * (a + b * I.sin (e + f * x)) ^ (-1 : ℤ) by
          (generalize I.sin (e + f * x) = X2 at *; generalize I.cos
            (e + f * x) = X1 at *; field_simp <;> ring), mul_zpow, mul_zpow, ← zpow_mul a,
            ← zpow_mul (I.cos (e + f * x)), ← zpow_mul (a + b * I.sin (e + f * x)), show
            (2 : ℤ) * k1 = 2 * k1 by ring, show (-1 : ℤ) * k1 = -k1 by ring, hz1, hz3, hz5])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  refine ⟨⟨⟨hp3.1, H9⟩, hp4.1, mul_ne_zero (mul_ne_zero (pow_ne_zero _ ((zpow_ne_zero k1 H6)))
      (pow_ne_zero _ ((zpow_ne_zero k1 hn1)))) (inv_ne_zero ((zpow_ne_zero k1
      (L.pow.ne_zero _ _ H10))))⟩, ⟨H1, hp2.1⟩, ?_⟩
  have hx2 : (a + b * I.sin (e + f * x)) ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H10))
  have hx3 : a ^ k1 ≠ 0 := (zpow_ne_zero k1 H6)
  have hx4 : I.cos (e + f * x) ^ k1 ≠ 0 := (zpow_ne_zero k1 hn1)
  have hx5 : g ^ k1 ≠ 0 := (zpow_ne_zero k1 H1)
  generalize I.cos (e + f * x) = X1 at *
  generalize I.sin (e + f * x) = X2 at *
  generalize P.pow (g * X1) p = X3 at *
  generalize P.pow (d * X2) n = X4 at *
  generalize (a + b * X2) ^ k1 = X5 at *
  generalize a ^ k1 = X6 at *
  generalize g ^ k1 = X7 at *
  generalize X1 ^ k1 = X8 at *
  field_simp <;> ring

theorem rubi04_01_02_02Rule043CosPowerTimesSinPowerTimesPowerOfLinearInSinRewritingAtIntegralOrders_holds_real : rubi04_01_02_02Rule043CosPowerTimesSinPowerTimesPowerOfLinearInSinRewritingAtIntegralOrders.HoldsForAllExponents .real := rubi04_01_02_02Rule043CosPowerTimesSinPowerTimesPowerOfLinearInSinRewritingAtIntegralOrders_holds_of_laws InterpretationLaws.real

theorem rubi04_01_02_02Rule043CosPowerTimesSinPowerTimesPowerOfLinearInSinRewritingAtIntegralOrders_holds_complex : rubi04_01_02_02Rule043CosPowerTimesSinPowerTimesPowerOfLinearInSinRewritingAtIntegralOrders.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_02_02Rule043CosPowerTimesSinPowerTimesPowerOfLinearInSinRewritingAtIntegralOrders_holds_of_laws InterpretationLaws.complex

theorem rubi04_01_02_02Rule044CosPowerTimesSinPowerTimesPowerOfLinearInSinRewritingAtIntegralOrders_holds_real : rubi04_01_02_02Rule044CosPowerTimesSinPowerTimesPowerOfLinearInSinRewritingAtIntegralOrders.HoldsForAllExponents .real :=
  rubi04_01_02_02Rule043CosPowerTimesSinPowerTimesPowerOfLinearInSinRewritingAtIntegralOrders_holds_real

theorem rubi04_01_02_02Rule044CosPowerTimesSinPowerTimesPowerOfLinearInSinRewritingAtIntegralOrders_holds_complex : rubi04_01_02_02Rule044CosPowerTimesSinPowerTimesPowerOfLinearInSinRewritingAtIntegralOrders.HoldsForAllExponents .complex :=
  rubi04_01_02_02Rule043CosPowerTimesSinPowerTimesPowerOfLinearInSinRewritingAtIntegralOrders_holds_complex

def rubi04_01_02_02Rule085CosPowerTimesTwoPowersOfLinearInSinRewritingAtIntegralOrders : CalculusRule where
  id := "integration.rubi04_01_02_02Rule085CosPowerTimesTwoPowersOfLinearInSinRewritingAtIntegralOrders"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n:82"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n")))
  result := (.app2 .mul (.pow (.app2 .mul (.var "a") (.pow (.var "g") (.int (-1)))) (.app2 .mul (.int 2) (.var "m"))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "n", "m", "p"]
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .int (.var "m")]
  priority := 18625
  description := "RUBI 4.1.2.2 #82"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n:82" "4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n.m#82"

theorem rubi04_01_02_02Rule085CosPowerTimesTwoPowersOfLinearInSinRewritingAtIntegralOrders_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_02Rule085CosPowerTimesTwoPowersOfLinearInSinRewritingAtIntegralOrders.conditions rubi04_01_02_02Rule085CosPowerTimesTwoPowersOfLinearInSinRewritingAtIntegralOrders.body rubi04_01_02_02Rule085CosPowerTimesTwoPowersOfLinearInSinRewritingAtIntegralOrders.result rubi04_01_02_02Rule085CosPowerTimesTwoPowersOfLinearInSinRewritingAtIntegralOrders.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_02_02Rule085CosPowerTimesTwoPowersOfLinearInSinRewritingAtIntegralOrders) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_02_02Rule085CosPowerTimesTwoPowersOfLinearInSinRewritingAtIntegralOrders, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "g" = g, env "e" = e, env "f" = f, env "p" = p, env "a" = a, env "b" = b,
      env "m" = m, env "c" = c, env "d" = d, env "n" = n at *
  have hw0 : a + b * I.sin (e + f * x) ≠ 0 := L.pow.ne_zero _ _ (by
      tauto : P.powDefined (a + b * I.sin (e + f * x)) m)
  have key0 : a + -1 * b * I.sin (e + f * x) = a ^ 2 * I.cos (e + f * x) ^ 2 * (a + b * I.sin
      (e + f * x))⁻¹ := by
    have h₂ : a ^ 2 + -1 * b ^ 2 = 0 := by tauto
    refine Eq.trans ?_ (div_eq_mul_inv _ _)
    rw [eq_div_iff hw0]
    linear_combination I.sin (e + f * x) ^ 2 * h₂ - a ^ 2 * L.fn.sq (e + f * x)
  simp only [key0] at hF ⊢
  obtain ⟨hq1, ⟨k1, rfl⟩⟩ := hc
  obtain ⟨⟨H10, H11⟩, H12⟩ := hF
  have H1 := left_ne_zero_of_mul (L.pow.ne_zero _ _ H10)
  have H4 : a ≠ 0 := by
    intro ha
    have hb : b = 0 := by simpa [ha] using hq1
    exact hw0 (by simp [ha, hb])
  have hp1 := L.pow_eq_of_zpow_eq (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜)) (r := (a + b * I.sin
      (e + f * x)) ^ k1) k1 (L.pow.ne_zero _ _ H11)
      (by push_cast; ring) (rfl)
  have hz1 : a ^ (2 * k1) = (a ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) H4 2 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz2 : g ^ (-(2 * k1)) = ((g ^ k1) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H1 (-2) 0 (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := a * g⁻¹) (e := 2 * (k1 : 𝕜)) (r := (a ^ k1) ^ 2 * ((g ^ k1) ^ 2)⁻¹)
      (2 * k1) (mul_ne_zero (H4) (inv_ne_zero (H1)))
      (by push_cast; ring) (by
      rw [show a * g⁻¹ = a * g ^ (-1 : ℤ) by
          (field_simp <;> ring), mul_zpow, ← zpow_mul g, show (-1 : ℤ) *
            (2 * k1) = -(2 * k1) by ring, hz1, hz2])
  have hn1 : I.cos (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H10) (by linear_combination g * h)
  have hz3 : I.cos (e + f * x) ^ (2 * k1) = (I.cos (e + f * x) ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n :=
      k1) hn1 2 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz4 : g ^ (2 * k1) = (g ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) H1 2 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb1 : (g * I.cos (e + f * x)) ^ (2 * k1) = (I.cos (e + f * x) ^ k1) ^ 2 * (g ^ k1) ^ 2 := by
    rw [show g * I.cos (e + f * x) = I.cos (e + f * x) * g by ring, mul_zpow, hz3, hz4]
  have hp3 := L.shift (v := g * I.cos (e + f * x)) (e := 2 * (k1 : 𝕜) + p) (r := P.pow (g * I.cos
      (e + f * x)) p * ((I.cos (e + f * x) ^ k1) ^ 2 * (g ^ k1) ^ 2)) 1 (2 * k1) H10 rfl
      (by push_cast; ring) (by
          rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hx1 : a + b * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H11)
  have hn2 : a ^ 2 * I.cos (e + f * x) ^ 2 * (a + b * I.sin (e + f * x))⁻¹ ≠ 0 := by
    rw [show a ^ 2 * I.cos (e + f * x) ^ 2 * (a + b * I.sin (e + f * x))⁻¹ = (a ^ 2 * I.cos
        (e + f * x) ^ 2) / ((a + b * I.sin (e + f * x))) by
        (generalize I.sin (e + f * x) = X2 at *; generalize I.cos
          (e + f * x) = X1 at *; field_simp <;> ring)]
    exact div_ne_zero (mul_ne_zero (pow_ne_zero _ H4) (pow_ne_zero _ hn1)) ((L.pow.ne_zero _ _ H11))
  have hz5 : (a + b * I.sin (e + f * x)) ^ (-k1) = ((a + b * I.sin (e + f * x)) ^ k1)⁻¹ :=
      zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H11) (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := a ^ 2 * I.cos (e + f * x) ^ 2 * (a + b * I.sin (e + f * x))⁻¹) (e :=
      (k1 : 𝕜)) (r := (a ^ k1) ^ 2 * (I.cos (e + f * x) ^ k1) ^ 2 * ((a + b * I.sin
      (e + f * x)) ^ k1)⁻¹) k1 (hn2)
      (by push_cast; ring) (by
      rw [show a ^ 2 * I.cos (e + f * x) ^ 2 * (a + b * I.sin (e + f * x))⁻¹ = a ^ (2 : ℤ) * I.cos
          (e + f * x) ^ (2 : ℤ) * (a + b * I.sin (e + f * x)) ^ (-1 : ℤ) by
          (generalize I.sin (e + f * x) = X2 at *; generalize I.cos
            (e + f * x) = X1 at *; field_simp <;> ring), mul_zpow, mul_zpow, ← zpow_mul a,
            ← zpow_mul (I.cos (e + f * x)), ← zpow_mul (a + b * I.sin (e + f * x)), show
            (2 : ℤ) * k1 = 2 * k1 by ring, show (-1 : ℤ) * k1 = -k1 by ring, hz1, hz3, hz5])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  refine ⟨⟨⟨hp3.1, H12⟩, hp4.1, mul_ne_zero (mul_ne_zero (pow_ne_zero _ ((zpow_ne_zero k1 H4)))
      (pow_ne_zero _ ((zpow_ne_zero k1 hn1)))) (inv_ne_zero ((zpow_ne_zero k1
      (L.pow.ne_zero _ _ H11))))⟩, ⟨H1, hp2.1⟩, ?_⟩
  have hx2 : (a + b * I.sin (e + f * x)) ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H11))
  have hx3 : a ^ k1 ≠ 0 := (zpow_ne_zero k1 H4)
  have hx4 : I.cos (e + f * x) ^ k1 ≠ 0 := (zpow_ne_zero k1 hn1)
  have hx5 : g ^ k1 ≠ 0 := (zpow_ne_zero k1 H1)
  generalize I.cos (e + f * x) = X1 at *
  generalize I.sin (e + f * x) = X2 at *
  generalize P.pow (g * X1) p = X3 at *
  generalize P.pow (c + d * X2) n = X4 at *
  generalize (a + b * X2) ^ k1 = X5 at *
  generalize a ^ k1 = X6 at *
  generalize g ^ k1 = X7 at *
  generalize X1 ^ k1 = X8 at *
  field_simp <;> ring

theorem rubi04_01_02_02Rule085CosPowerTimesTwoPowersOfLinearInSinRewritingAtIntegralOrders_holds_real : rubi04_01_02_02Rule085CosPowerTimesTwoPowersOfLinearInSinRewritingAtIntegralOrders.HoldsForAllExponents .real := rubi04_01_02_02Rule085CosPowerTimesTwoPowersOfLinearInSinRewritingAtIntegralOrders_holds_of_laws InterpretationLaws.real

theorem rubi04_01_02_02Rule085CosPowerTimesTwoPowersOfLinearInSinRewritingAtIntegralOrders_holds_complex : rubi04_01_02_02Rule085CosPowerTimesTwoPowersOfLinearInSinRewritingAtIntegralOrders.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_02_02Rule085CosPowerTimesTwoPowersOfLinearInSinRewritingAtIntegralOrders_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
