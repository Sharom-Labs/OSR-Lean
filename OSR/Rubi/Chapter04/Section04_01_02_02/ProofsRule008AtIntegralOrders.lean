module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_02_02.StatedRules001To016WithPowersOfCosAndLinearInSin
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! # The balanced sine rewrite at arbitrary integral order -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def rubi04_01_02_02Rule008CosPowerTimesTwoPowersOfLinearInSinRewritingAtIntegralOrders : CalculusRule where
  id := "integration.rubi04_01_02_02Rule008CosPowerTimesTwoPowersOfLinearInSinRewritingAtIntegralOrders"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n:8"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.var "m")) (.pow (.var "c") (.var "m"))) (.pow (.pow (.var "g") (.app2 .mul (.int 2) (.var "m"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "m"))))))]
  independent := ["g", "e", "f", "p", "a", "b", "m", "c", "d", "n"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0),
    .eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .int (.var "m")]
  priority := 204043
  description := "RUBI 4.1.2.2 #8"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n:8" "4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n.m#8"

theorem rubi04_01_02_02Rule008CosPowerTimesTwoPowersOfLinearInSinRewritingAtIntegralOrders_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_02Rule008CosPowerTimesTwoPowersOfLinearInSinRewritingAtIntegralOrders.conditions rubi04_01_02_02Rule008CosPowerTimesTwoPowersOfLinearInSinRewritingAtIntegralOrders.body rubi04_01_02_02Rule008CosPowerTimesTwoPowersOfLinearInSinRewritingAtIntegralOrders.result rubi04_01_02_02Rule008CosPowerTimesTwoPowersOfLinearInSinRewritingAtIntegralOrders.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_02_02Rule008CosPowerTimesTwoPowersOfLinearInSinRewritingAtIntegralOrders) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_02_02Rule008CosPowerTimesTwoPowersOfLinearInSinRewritingAtIntegralOrders, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "g" = g, env "e" = e, env "f" = f, env "p" = p, env "a" = a, env "c" = c,
      env "d" = d, env "b" = b, env "m" = m, env "n" = n at *
  have hw0 : c + d * I.sin (e + f * x) ≠ 0 := L.pow.ne_zero _ _ (by
      tauto : P.powDefined (c + d * I.sin (e + f * x)) n)
  obtain ⟨hq1, hq2, ⟨k1, rfl⟩⟩ := hc
  have HA : a + b * I.sin (e + f * x) ≠ 0 := L.pow.ne_zero _ _ (by tauto)
  have H4 : a ≠ 0 := by
    intro h
    have hb : b = 0 := by simpa [h] using hq2
    exact HA (by simp [h, hb])
  have H5 : b ≠ 0 := by
    intro h
    exact H4 (by simpa [h] using hq2)
  have H8 : d ≠ 0 := by
    intro h
    have hc : c = 0 := (mul_eq_zero.mp (by simpa [h] using hq1)).resolve_left H5
    exact hw0 (by simp [hc, h])
  have H1 : g ≠ 0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ (by
    tauto : P.powDefined (g * I.cos (e + f * x)) p))
  have key0 : a + b * I.sin (e + f * x) = a * c * I.cos (e + f * x) ^ 2 * (c + d * I.sin
      (e + f * x))⁻¹ := by
    have hb : b ≠ 0 := by tauto
    have h₁ : b * c + a * d = 0 := by tauto
    have h₂ : a ^ 2 + -1 * b ^ 2 = 0 := by tauto
    have h₃ : b * d + a * c = 0 := by
      refine (mul_eq_zero.1 (?_ : b * (b * d + a * c) = 0)).resolve_left hb
      linear_combination a * h₁ - d * h₂
    refine Eq.trans ?_ (div_eq_mul_inv _ _)
    rw [eq_div_iff hw0]
    linear_combination I.sin (e + f * x) * h₁ + I.sin (e + f * x) ^ 2 * h₃ - a * c * L.fn.sq
        (e + f * x)
  simp only [key0] at hF ⊢
  obtain rfl : c = -(a * d) / b := (eq_div_iff (H5)).2 (by linear_combination hq1)
  obtain ⟨⟨H10, H11⟩, H12⟩ := hF
  have hn1 : a - b * I.sin (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H12) (by
    rw [show -(a * d) / b + d * I.sin (e + f * x) = (a - b * I.sin (e + f * x)) * (-d / b) by
          generalize I.sin (e + f * x) = X2 at *
          first
            | (field_simp <;> ring1)
            | (rw [← div_eq_mul_inv, div_eq_iff hw0]; field_simp <;> ring1), h, zero_mul])
  have hz1 : a ^ (2 * k1) = (a ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) H4 2 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hn2 : I.cos (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H10) (by linear_combination g * h)
  have hz2 : I.cos (e + f * x) ^ (2 * k1) = (I.cos (e + f * x) ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n :=
      k1) hn2 2 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz3 : (a - b * I.sin (e + f * x)) ^ (-k1) = ((a - b * I.sin (e + f * x)) ^ k1)⁻¹ :=
      zpow_eq_of_exponent_shift (n := k1) hn1 (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp1 := L.pow_eq_of_zpow_eq (v := a * (-(a * d) / b) * I.cos (e + f * x) ^ 2 *
      (-(a * d) / b + d * I.sin (e + f * x))⁻¹) (e := (k1 : 𝕜)) (r := (a ^ k1) ^ 2 * (I.cos
      (e + f * x) ^ k1) ^ 2 * ((a - b * I.sin (e + f * x)) ^ k1)⁻¹) k1 (L.pow.ne_zero _ _ H11)
      (by push_cast; ring) (by
      rw [show a * (-(a * d) / b) * I.cos (e + f * x) ^ 2 * (-(a * d) / b + d * I.sin
          (e + f * x))⁻¹ = a ^ (2 : ℤ) * I.cos (e + f * x) ^ (2 : ℤ) * (a - b * I.sin
          (e + f * x)) ^ (-1 : ℤ) by
          generalize I.sin (e + f * x) = X2 at *
          generalize I.cos (e + f * x) = X1 at *
          first
            | (field_simp <;> ring1)
            | (rw [← div_eq_mul_inv, div_eq_iff hw0]; field_simp <;> ring1), mul_zpow, mul_zpow,
            ← zpow_mul a, ← zpow_mul (I.cos (e + f * x)), ← zpow_mul
            (a - b * I.sin (e + f * x)), show (2 : ℤ) * k1 = 2 * k1 by
            ring, show (-1 : ℤ) * k1 = -k1 by ring, hz1, hz2, hz3])
  have hp2 := L.pow_eq_of_zpow_eq (v := a) (e := (k1 : 𝕜)) (r := a ^ k1) k1 (H4)
      (by push_cast; ring) (rfl)
  have H7 : -(a * d) / b ≠ 0 := div_ne_zero (neg_ne_zero.mpr (mul_ne_zero H4 H8)) H5
  have hz4 : b ^ (-k1) = (b ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H5 (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := -(a * d) / b) (e := (k1 : 𝕜)) (r := (-1 : 𝕜) ^ k1 * a ^ k1 * d ^ k1 *
      (b ^ k1)⁻¹) k1 (H7)
      (by push_cast; ring) (by
      rw [show -(a * d) / b = (-1 : 𝕜) * a * d * b ^ (-1 : ℤ) by
          first
            | (field_simp <;> ring1)
            | (rw [← div_eq_mul_inv, div_eq_iff hw0]; field_simp <;> ring1),
            mul_zpow, mul_zpow, mul_zpow, ← zpow_mul b,
            show (-1 : ℤ) * k1 = -k1 by ring, hz4])
  have hz5 : g ^ (2 * k1) = (g ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) H1 2 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := g) (e := 2 * (k1 : 𝕜)) (r := (g ^ k1) ^ 2) (2 * k1) (H1)
      (by push_cast; ring) (hz5)
  have hb1 : (g * I.cos (e + f * x)) ^ (2 * k1) = (I.cos (e + f * x) ^ k1) ^ 2 * (g ^ k1) ^ 2 := by
    rw [show g * I.cos (e + f * x) = I.cos (e + f * x) * g by ring, mul_zpow, hz2, hz5]
  have hp5 := L.shift (v := g * I.cos (e + f * x)) (e := 2 * (k1 : 𝕜) + p) (r := P.pow (g * I.cos
      (e + f * x)) p * ((I.cos (e + f * x) ^ k1) ^ 2 * (g ^ k1) ^ 2)) 1 (2 * k1) H10 rfl
      (by push_cast; ring) (by
          rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hz6 : (-1 : 𝕜) ^ (-k1) = ((-1 : 𝕜) ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (by norm_num) (-1) 0
      (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz7 : d ^ (-k1) = (d ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H8 (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb2 : (-(a * d) / b + d * I.sin (e + f * x)) ^ (-k1) = ((-1 : 𝕜) ^ k1)⁻¹ * (d ^ k1)⁻¹ *
      ((a - b * I.sin (e + f * x)) ^ k1)⁻¹ * b ^ k1 := by
    rw [show -(a * d) / b + d * I.sin (e + f * x) = (-1 : 𝕜) * d * (a - b * I.sin
        (e + f * x)) * b ^ (-1 : ℤ) by
          generalize I.sin (e + f * x) = X2 at *
          first
            | (field_simp <;> ring1)
            | (rw [← div_eq_mul_inv, div_eq_iff hw0]; field_simp <;> ring1), mul_zpow, mul_zpow,
            mul_zpow,
          ← zpow_mul b, show (-1 : ℤ) * (-k1) = k1 by ring, hz6, hz7, hz3]
  have hp6 := L.shift (v := -(a * d) / b + d * I.sin (e + f * x)) (e := n + -1 * (k1 : 𝕜)) (r :=
      P.pow (-(a * d) / b + d * I.sin (e + f * x)) n * (((-1 : 𝕜) ^ k1)⁻¹ * (d ^ k1)⁻¹ *
      ((a - b * I.sin (e + f * x)) ^ k1)⁻¹ * b ^ k1)) 1 (-k1) H12 rfl
      (by push_cast; ring) (by
          rw [hb2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, and_true]
  refine ⟨⟨hp5.1, hp6.1⟩, ⟨⟨hp2.1, hp3.1⟩, hp4.1, pow_ne_zero _ ((zpow_ne_zero k1 H1))⟩, ?_⟩
  have hx1 : (-1 : 𝕜) ^ k1 ≠ 0 := (zpow_ne_zero k1 (by norm_num))
  have hx2 : (a - b * I.sin (e + f * x)) ^ k1 ≠ 0 := (zpow_ne_zero k1 hn1)
  have hx3 : b ^ k1 ≠ 0 := (zpow_ne_zero k1 H5)
  have hx4 : d ^ k1 ≠ 0 := (zpow_ne_zero k1 H8)
  have hx5 : g ^ k1 ≠ 0 := (zpow_ne_zero k1 H1)
  generalize I.cos (e + f * x) = X1 at *
  generalize I.sin (e + f * x) = X2 at *
  generalize P.pow (g * X1) p = X3 at *
  generalize P.pow (-(a * d) / b + d * X2) n = X4 at *
  generalize a ^ k1 = X5 at *
  generalize X1 ^ k1 = X6 at *
  generalize (a - b * X2) ^ k1 = X7 at *
  generalize (-1 : 𝕜) ^ k1 = X8 at *
  generalize d ^ k1 = X9 at *
  generalize b ^ k1 = X10 at *
  generalize g ^ k1 = X11 at *
  field_simp <;> ring

theorem rubi04_01_02_02Rule008CosPowerTimesTwoPowersOfLinearInSinRewritingAtIntegralOrders_holds_real : rubi04_01_02_02Rule008CosPowerTimesTwoPowersOfLinearInSinRewritingAtIntegralOrders.HoldsForAllExponents .real := rubi04_01_02_02Rule008CosPowerTimesTwoPowersOfLinearInSinRewritingAtIntegralOrders_holds_of_laws InterpretationLaws.real

theorem rubi04_01_02_02Rule008CosPowerTimesTwoPowersOfLinearInSinRewritingAtIntegralOrders_holds_complex : rubi04_01_02_02Rule008CosPowerTimesTwoPowersOfLinearInSinRewritingAtIntegralOrders.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_02_02Rule008CosPowerTimesTwoPowersOfLinearInSinRewritingAtIntegralOrders_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
