module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_07.StatedRules001To032
public import OSR.Toolkit.MonomialPower
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Stated.Common
import OSR.Toolkit.FactorReduction
import OSR.Toolkit.ReductionScale
import OSR.Toolkit.SubstitutionRule
import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! # Rubi section 4.5.7: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rubi04_05_07Rule030SecPowerTimesPowerOfBinomialInSecUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_07Rule030SecPowerTimesPowerOfBinomialInSecUnevaluated.heads rubi04_05_07Rule030SecPowerTimesPowerOfBinomialInSecUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_05_07Rule030SecPowerTimesPowerOfBinomialInSecUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi04_05_07Rule030SecPowerTimesPowerOfBinomialInSecUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_07Rule030SecPowerTimesPowerOfBinomialInSecUnevaluated.heads rubi04_05_07Rule030SecPowerTimesPowerOfBinomialInSecUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_05_07Rule030SecPowerTimesPowerOfBinomialInSecUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_05_07Rule007FunctionTimesSecPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (Mo : MonomialLaws I P) (hc : ArccoshDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_07Rule007FunctionTimesSecPowerRewriting.conditions rubi04_05_07Rule007FunctionTimesSecPowerRewriting.body rubi04_05_07Rule007FunctionTimesSecPowerRewriting.result rubi04_05_07Rule007FunctionTimesSecPowerRewriting.integrals := by
  refine L.reduction_holds_of_pulled_out_factor (derivative% (InterpretationLaws.constantFactorRule rubi04_05_07Rule007FunctionTimesSecPowerRewriting)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rubi04_05_07Rule007FunctionTimesSecPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "b" = b, env "c" = c, env "e" = e, env "f" = f, env "n" = n, env "p" = p at *
  have hdu : I.ext.fnDefined "u" [x] := hF.1
  have hdk : I.ext.fnDefined "k" [p] := hc.1.1
  simp only [hdu, hdk, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  generalize I.ext.fn "k" [p] = k at *
  obtain ⟨⟨k1, rfl⟩, Ho1, Ho2⟩ := hc
  obtain ⟨⟨H1, H2⟩, H3⟩ := hF
  have hp1 := L.shift (v := c * I.fn .sec (e + f * x)) (e := n + -1) (r := P.pow (c * I.fn .sec
      (e + f * x)) n * (c * I.fn .sec (e + f * x))⁻¹) 1 (-1) H2 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, and_true]
  have hn1 : b ≠ 0 := fun h => (L.pow.ne_zero _ _ H3) (by
      linear_combination P.pow (c * I.fn .sec (e + f * x)) n * h)
  have hp2 := L.pow_eq_of_zpow_eq (v := b) (e := (k1 : 𝕜)) (r := b ^ k1) k1 (hn1)
      (by push_cast; ring) (rfl)
  have hz1 : P.pow (c * I.fn .sec (e + f * x)) n ^ (-k1) = (P.pow (c * I.fn .sec
      (e + f * x)) n ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow_ne H2) (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz2 : b ^ (-k1) = (b ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn1 (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb1 : (b * P.pow (c * I.fn .sec (e + f * x)) n) ^ (-k1) = (P.pow (c * I.fn .sec
      (e + f * x)) n ^ k1)⁻¹ * (b ^ k1)⁻¹ := by
    rw [show b * P.pow (c * I.fn .sec (e + f * x)) n = P.pow (c * I.fn .sec
        (e + f * x)) n * b by ring, mul_zpow, hz1, hz2]
  have hp3 := L.shift (v := b * P.pow (c * I.fn .sec (e + f * x)) n) (e := p + -1 * (k1 : 𝕜)) (r :=
      P.pow (b * P.pow (c * I.fn .sec (e + f * x)) n) p * ((P.pow (c * I.fn .sec
      (e + f * x)) n ^ k1)⁻¹ * (b ^ k1)⁻¹)) 1 (-k1) H3 rfl
      (by push_cast; ring) (by
          rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hd1 : P.powDefined (b * P.pow (c * I.fn .sec (e + f * x)) n) p := (show b * P.pow
      (c * I.fn .sec (e + f * x)) n = b * P.pow (c * I.fn .sec (e + f * x)) n by ring) ▸ H3
  have hl1 : P.powDefined (c * I.fn .sec (e + f * x)) (n * (p + -1 * (k1 : 𝕜))) :=
      Mo.powDefined_of_nested_power H2 hd1 (fun ⟨u, hu⟩ ⟨w, hw⟩ => ⟨1 * u * w + ((-k1)) * w + 0,
      by push_cast; linear_combination (1 * n) * hu + ((1 : 𝕜) * u + (-(k1 : 𝕜))) * hw⟩) Mo.one
      (Ho1.elim (fun ⟨z, hz⟩ => (em (∃ j : ℤ, n = j)).elim (fun ⟨j, hj⟩ => .inl ⟨1 * z +
      ((-k1)) * j + 0, by
      push_cast; linear_combination (1) * hz + (-(k1 : 𝕜)) * hj⟩) fun hj => .inr
        (.inr hj)) fun h => .inr (by simpa only [sub_eq_add_neg] using h)) (Ho2.elim (fun ⟨z,
        hz⟩ => (em (∃ j : ℤ, n = j)).elim (fun ⟨j, hj⟩ => .inl ⟨1 * z + ((-k1)) * j + 0,
        by push_cast; linear_combination (1) * hz + (-(k1 : 𝕜)) * hj⟩) fun hj => .inr
        (.inl hj)) fun h => .inr (by simpa only [sub_eq_add_neg] using h))
  have hz3 : P.pow (c * I.fn .sec (e + f * x)) n ^ (-k1 - 1) = (P.pow (c * I.fn .sec
      (e + f * x)) n ^ k1)⁻¹ * (P.pow (c * I.fn .sec (e + f * x)) n)⁻¹ := zpow_eq_of_exponent_shift (n := k1)
      (L.pow_ne H2) (-1) (-1) (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz4 : b ^ (-k1 - 1) = (b ^ k1)⁻¹ * b⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn1 (-1) (-1) (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb2 : (b * P.pow (c * I.fn .sec (e + f * x)) n) ^ (-k1 - 1) = (P.pow (c * I.fn .sec
      (e + f * x)) n ^ k1)⁻¹ * (P.pow (c * I.fn .sec (e + f * x)) n)⁻¹ * ((b ^ k1)⁻¹ * b⁻¹) := by
    rw [show b * P.pow (c * I.fn .sec (e + f * x)) n = P.pow (c * I.fn .sec
        (e + f * x)) n * b by ring, mul_zpow, hz3, hz4]
  have hp4 := L.shift (v := b * P.pow (c * I.fn .sec (e + f * x)) n) (e := p + -1 * (k1 : 𝕜) + -1)
      (r := P.pow (b * P.pow (c * I.fn .sec (e + f * x)) n) p * ((P.pow (c * I.fn .sec
      (e + f * x)) n ^ k1)⁻¹ * (P.pow (c * I.fn .sec (e + f * x)) n)⁻¹ * ((b ^ k1)⁻¹ * b⁻¹))) 1
      (-k1 - 1) H3 rfl
      (by push_cast; ring) (by
          rw [hb2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.shift (v := c * I.fn .sec (e + f * x)) (e := n * (p + -1 * (k1 : 𝕜)) + -1) (r :=
      P.pow (c * I.fn .sec (e + f * x)) (n * (p + -1 * (k1 : 𝕜))) * (c * I.fn .sec
      (e + f * x))⁻¹) 1 (-1) hl1 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp6 := L.pow_eq_of_two_exponent_integer_shift (v := c * I.fn .sec (e + f * x)) (e := n * p) (r := P.pow (c * I.fn .sec
      (e + f * x)) (n * (p + -1 * (k1 : 𝕜))) * P.pow (c * I.fn .sec
      (e + f * x)) n ^ k1) 1 k1 0 hl1 H2
      rfl (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, and_true]
  refine ⟨⟨H1, hp6.1⟩, ⟨⟨⟨hp2.1, ⟨H1, H2⟩, hp3.1⟩, ⟨H1, hl1⟩, (L.pow_ne hl1)⟩,
      fun _ => FunctionHasDerivativeAt.sec L.fn H1 rfl, fun _ => FunctionHasDerivativeAt.sec L.fn H1 rfl⟩, fun ψ => ?_⟩
  have hx1 : P.pow (c * I.fn .sec (e + f * x)) (n * (p + -1 * (k1 : 𝕜))) ≠ 0 := (L.pow_ne hl1)
  have hx2 : P.pow (c * I.fn .sec (e + f * x)) n ≠ 0 := (L.pow_ne H2)
  have hx3 : P.pow (c * I.fn .sec (e + f * x)) n ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow_ne H2))
  have hx4 : b ^ k1 ≠ 0 := (zpow_ne_zero k1 hn1)
  have hn3 : c ≠ 0 := fun h => (L.pow.ne_zero _ _ H2) (by
      linear_combination I.fn .sec (e + f * x) * h)
  have hx5 : I.fn .sec (e + f * x) ≠ 0 := (L.fn.sec_ne_zero H1)
  generalize I.fn .sec (e + f * x) = X1 at *
  generalize P.pow (c * X1) n = X2 at *
  generalize P.pow (b * X2) p = X3 at *
  generalize b ^ k1 = X4 at *
  generalize X2 ^ k1 = X5 at *
  generalize P.pow (c * X1) (n * (p + -1 * (k1 : 𝕜))) = X6 at *
  generalize I.tan (e + f * x) = X7 at *
  field_simp
  ring

theorem rubi04_05_07Rule007FunctionTimesSecPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_07Rule007FunctionTimesSecPowerRewriting.heads rubi04_05_07Rule007FunctionTimesSecPowerRewriting .real :=
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_05_07Rule007FunctionTimesSecPowerRewriting.heads], fun E _ => rubi04_05_07Rule007FunctionTimesSecPowerRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)
        (MonomialLaws.realWithHeads E) (ArccoshDerivativeLaws.real_with_heads E)⟩

theorem rubi04_05_07Rule018CosPowerTimesPowerOfBinomialInSecRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (Mo : MonomialLaws I P) (hc : ArccoshDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_07Rule018CosPowerTimesPowerOfBinomialInSecRewriting.conditions rubi04_05_07Rule018CosPowerTimesPowerOfBinomialInSecRewriting.body rubi04_05_07Rule018CosPowerTimesPowerOfBinomialInSecRewriting.result rubi04_05_07Rule018CosPowerTimesPowerOfBinomialInSecRewriting.integrals := by
  refine L.reduction_holds_of_pulled_out_factor (derivative% (InterpretationLaws.constantFactorRule rubi04_05_07Rule018CosPowerTimesPowerOfBinomialInSecRewriting)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rubi04_05_07Rule018CosPowerTimesPowerOfBinomialInSecRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at hF ⊢
  generalize env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "a" = a, env "b" = b,
      env "c" = c, env "n" = n, env "p" = p at *
  have hdk : I.ext.fnDefined "k" [m] := hc.1
  simp only [hdk, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "k" [m] = k at *
  obtain ⟨k1, rfl⟩ := hc
  obtain ⟨H1, ⟨H2, H3⟩, H4⟩ := hF
  have hz1 : I.cos (e + f * x) ^ (-k1) = (I.cos (e + f * x) ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1)
      (L.fn.sec_ne _ H2) (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hn1 : d ≠ 0 := fun h => (L.pow.ne_zero _ _ H1) (by linear_combination I.cos (e + f * x) * h)
  have hz2 : d ^ (-k1) = (d ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn1 (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb1 : (d * I.cos (e + f * x)) ^ (-k1) = (I.cos (e + f * x) ^ k1)⁻¹ * (d ^ k1)⁻¹ := by
    rw [show d * I.cos (e + f * x) = I.cos (e + f * x) * d by ring, mul_zpow, hz1, hz2]
  have hp1 := L.shift (v := d * I.cos (e + f * x)) (e := m + -1 * (k1 : 𝕜)) (r := P.pow (d * I.cos
      (e + f * x)) m * ((I.cos (e + f * x) ^ k1)⁻¹ * (d ^ k1)⁻¹)) 1 (-k1) H1 rfl
      (by push_cast; ring) (by
          rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hm1 : PowerHasValue P ((I.cos (e + f * x))⁻¹ * d⁻¹) (m + -1 * (k1 : 𝕜)) ((P.pow (d * I.cos
      (e + f * x)) m * ((I.cos (e + f * x) ^ k1)⁻¹ * (d ^ k1)⁻¹))⁻¹) := (Mo.inv hp1).congr
      (by
      have hz0 : I.cos (e + f * x) ≠ 0 := (L.fn.sec_ne _ H2); have hz1 : d ≠ 0 :=
        hn1; first | ring1 | (field_simp <;> ring))
  have hp2 := L.shift (v := (I.cos (e + f * x))⁻¹ * d⁻¹) (e := m + -1 * (k1 : 𝕜)) (r := (P.pow
      (d * I.cos (e + f * x)) m * ((I.cos (e + f * x) ^ k1)⁻¹ * (d ^ k1)⁻¹))⁻¹) 1 0 hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hz3 : I.cos (e + f * x) ^ (-k1 - 1) = (I.cos (e + f * x) ^ k1)⁻¹ * (I.cos (e + f * x))⁻¹ :=
      zpow_eq_of_exponent_shift (n := k1) (L.fn.sec_ne _ H2) (-1) (-1) (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz4 : d ^ (-k1 - 1) = (d ^ k1)⁻¹ * d⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn1 (-1) (-1) (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb2 : (d * I.cos (e + f * x)) ^ (-k1 - 1) = (I.cos (e + f * x) ^ k1)⁻¹ * (I.cos
      (e + f * x))⁻¹ * ((d ^ k1)⁻¹ * d⁻¹) := by
    rw [show d * I.cos (e + f * x) = I.cos (e + f * x) * d by ring, mul_zpow, hz3, hz4]
  have hp3 := L.shift (v := d * I.cos (e + f * x)) (e := m + -1 * (k1 : 𝕜) + -1) (r := P.pow
      (d * I.cos (e + f * x)) m * ((I.cos (e + f * x) ^ k1)⁻¹ * (I.cos (e + f * x))⁻¹ *
      ((d ^ k1)⁻¹ * d⁻¹))) 1 (-k1 - 1) H1 rfl
      (by push_cast; ring) (by
          rw [hb2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := (I.cos (e + f * x))⁻¹ * d⁻¹) (e := m + -1 * (k1 : 𝕜) + -1) (r := (P.pow
      (d * I.cos (e + f * x)) m * ((I.cos (e + f * x) ^ k1)⁻¹ * (d ^ k1)⁻¹))⁻¹ * ((I.cos
      (e + f * x))⁻¹ * d⁻¹)⁻¹) 1 (-1) hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hx1 : I.cos (e + f * x) ≠ 0 := (L.fn.sec_ne _ H2)
  have hb3 : ((I.cos (e + f * x))⁻¹ * d⁻¹) ^ (-k1) = I.cos (e + f * x) ^ k1 * d ^ k1 := by
    rw [show (I.cos (e + f * x))⁻¹ * d⁻¹ = I.cos (e + f * x) ^ (-1 : ℤ) * d ^ (-1 : ℤ) by
        (generalize I.cos (e + f * x) = X1 at *; field_simp <;> ring), mul_zpow, ← zpow_mul (I.cos
          (e + f * x)), ← zpow_mul d, show (-1 : ℤ) * (-k1) = k1 by ring]
  have hp5 := L.shift (v := (I.cos (e + f * x))⁻¹ * d⁻¹) (e := -1 * m) (r := (P.pow (d * I.cos
      (e + f * x)) m * ((I.cos (e + f * x) ^ k1)⁻¹ * (d ^ k1)⁻¹))⁻¹⁻¹ * (I.cos
      (e + f * x) ^ k1 * d ^ k1)) (-1) (-k1) hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2, hb3] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  refine ⟨⟨⟨⟨H2, hn1⟩, hp5.1⟩, ⟨H2, H3⟩, H4⟩, ⟨⟨hp1.1, ⟨H2, hn1⟩, hp2.1⟩,
      fun _ => FunctionHasDerivativeAt.sec L.fn H2 rfl⟩, fun ψ => ?_⟩
  have hx2 : P.pow (d * I.cos (e + f * x)) m ≠ 0 := (L.pow_ne H1)
  have hx3 : I.cos (e + f * x) ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.fn.sec_ne _ H2))
  have hx4 : d ^ k1 ≠ 0 := (zpow_ne_zero k1 hn1)
  generalize I.cos (e + f * x) = X1 at *
  generalize P.pow (d * X1) m = X2 at *
  generalize P.pow (c * X1⁻¹) n = X3 at *
  generalize X1 ^ k1 = X4 at *
  generalize d ^ k1 = X5 at *
  generalize P.pow (a + b * X3) p = X6 at *
  generalize I.sin (e + f * x) = X7 at *
  field_simp
  ring

theorem rubi04_05_07Rule018CosPowerTimesPowerOfBinomialInSecRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_07Rule018CosPowerTimesPowerOfBinomialInSecRewriting.heads rubi04_05_07Rule018CosPowerTimesPowerOfBinomialInSecRewriting .real :=
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_05_07Rule018CosPowerTimesPowerOfBinomialInSecRewriting.heads], fun E _ => rubi04_05_07Rule018CosPowerTimesPowerOfBinomialInSecRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)
        (MonomialLaws.realWithHeads E) (ArccoshDerivativeLaws.real_with_heads E)⟩

theorem rubi04_05_07Rule026CotPowerTimesPowerOfBinomialInSecRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (Mo : MonomialLaws I P) (hc : ArccoshDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_07Rule026CotPowerTimesPowerOfBinomialInSecRewriting.conditions rubi04_05_07Rule026CotPowerTimesPowerOfBinomialInSecRewriting.body rubi04_05_07Rule026CotPowerTimesPowerOfBinomialInSecRewriting.result rubi04_05_07Rule026CotPowerTimesPowerOfBinomialInSecRewriting.integrals := by
  refine L.reduction_holds_of_pulled_out_factor (derivative% (InterpretationLaws.constantFactorRule rubi04_05_07Rule026CotPowerTimesPowerOfBinomialInSecRewriting)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rubi04_05_07Rule026CotPowerTimesPowerOfBinomialInSecRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at hF ⊢
  generalize env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "a" = a, env "b" = b,
      env "c" = c, env "n" = n, env "p" = p at *
  have hdk : I.ext.fnDefined "k" [m] := hc.1
  simp only [hdk, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "k" [m] = k at *
  obtain ⟨k1, rfl⟩ := hc
  obtain ⟨⟨H1, H2⟩, ⟨H3, H4⟩, H5⟩ := hF
  have hx1 : I.sin (e + f * x) ≠ 0 := (L.fn.cot_ne _ H1)
  have hz1 : I.cos (e + f * x) ^ (-k1) = (I.cos (e + f * x) ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1)
      (L.fn.sec_ne _ H3) (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hn1 : d ≠ 0 := fun h => (L.pow.ne_zero _ _ H2) (by
    rw [show d * (I.cos (e + f * x) * (I.sin (e + f * x))⁻¹) = d * (I.cos (e + f * x) / I.sin
        (e + f * x)) by
        (generalize I.cos (e + f * x) = X2 at *; generalize I.sin
          (e + f * x) = X1 at *; field_simp <;> ring), h, zero_mul])
  have hz2 : d ^ (-k1) = (d ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn1 (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb1 : (d * (I.cos (e + f * x) * (I.sin (e + f * x))⁻¹)) ^ (-k1) = (I.cos
      (e + f * x) ^ k1)⁻¹ * (d ^ k1)⁻¹ * I.sin (e + f * x) ^ k1 := by
    rw [show d * (I.cos (e + f * x) * (I.sin (e + f * x))⁻¹) = I.cos (e + f * x) * d * I.sin
        (e + f * x) ^ (-1 : ℤ) by
        (generalize I.cos (e + f * x) = X2 at *; generalize I.sin
          (e + f * x) = X1 at *; field_simp <;> ring), mul_zpow, mul_zpow, ← zpow_mul (I.sin
          (e + f * x)), show (-1 : ℤ) * (-k1) = k1 by ring, hz1, hz2]
  have hp1 := L.shift (v := d * (I.cos (e + f * x) * (I.sin (e + f * x))⁻¹)) (e := m + -1 *
      (k1 : 𝕜)) (r := P.pow (d * (I.cos (e + f * x) * (I.sin (e + f * x))⁻¹)) m * ((I.cos
      (e + f * x) ^ k1)⁻¹ * (d ^ k1)⁻¹ * I.sin (e + f * x) ^ k1)) 1 (-k1) H2 rfl
      (by push_cast; ring) (by
          rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hm1 : PowerHasValue P (I.sin (e + f * x) * (I.cos (e + f * x))⁻¹ * d⁻¹) (m + -1 * (k1 : 𝕜))
      ((P.pow (d * (I.cos (e + f * x) * (I.sin (e + f * x))⁻¹)) m * ((I.cos (e + f * x) ^ k1)⁻¹ *
      (d ^ k1)⁻¹ * I.sin (e + f * x) ^ k1))⁻¹) := (Mo.inv hp1).congr (by
      have hz0 : I.cos (e + f * x) ≠ 0 := (L.fn.sec_ne _ H3); have hz1 : d ≠ 0 :=
        hn1; have hz2 : I.sin (e + f * x) ≠ 0 := (L.fn.cot_ne _ H1); first | ring1 |
        (field_simp <;> ring))
  have hp2 := L.shift (v := I.sin (e + f * x) * (I.cos (e + f * x))⁻¹ * d⁻¹) (e := m + -1 *
      (k1 : 𝕜)) (r := (P.pow (d * (I.cos (e + f * x) * (I.sin (e + f * x))⁻¹)) m * ((I.cos
      (e + f * x) ^ k1)⁻¹ * (d ^ k1)⁻¹ * I.sin (e + f * x) ^ k1))⁻¹) 1 0 hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hz3 : I.cos (e + f * x) ^ (-k1 - 1) = (I.cos (e + f * x) ^ k1)⁻¹ * (I.cos (e + f * x))⁻¹ :=
      zpow_eq_of_exponent_shift (n := k1) (L.fn.sec_ne _ H3) (-1) (-1) (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz4 : d ^ (-k1 - 1) = (d ^ k1)⁻¹ * d⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn1 (-1) (-1) (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz5 : I.sin (e + f * x) ^ (k1 + 1) = I.sin (e + f * x) ^ k1 * I.sin (e + f * x) :=
      zpow_eq_of_exponent_shift (n := k1) (L.fn.cot_ne _ H1) 1 1 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb2 : (d * (I.cos (e + f * x) * (I.sin (e + f * x))⁻¹)) ^ (-k1 - 1) = (I.cos
      (e + f * x) ^ k1)⁻¹ * (I.cos (e + f * x))⁻¹ * ((d ^ k1)⁻¹ * d⁻¹) * (I.sin
      (e + f * x) ^ k1 * I.sin (e + f * x)) := by
    rw [show d * (I.cos (e + f * x) * (I.sin (e + f * x))⁻¹) = I.cos (e + f * x) * d * I.sin
        (e + f * x) ^ (-1 : ℤ) by
        (generalize I.cos (e + f * x) = X2 at *; generalize I.sin
          (e + f * x) = X1 at *; field_simp <;> ring), mul_zpow, mul_zpow, ← zpow_mul (I.sin
          (e + f * x)), show (-1 : ℤ) * (-k1 - 1) = k1 + 1 by ring, hz3, hz4, hz5]
  have hp3 := L.shift (v := d * (I.cos (e + f * x) * (I.sin (e + f * x))⁻¹)) (e := m + -1 *
      (k1 : 𝕜) + -1) (r := P.pow (d * (I.cos (e + f * x) * (I.sin (e + f * x))⁻¹)) m * ((I.cos
      (e + f * x) ^ k1)⁻¹ * (I.cos (e + f * x))⁻¹ * ((d ^ k1)⁻¹ * d⁻¹) * (I.sin
      (e + f * x) ^ k1 * I.sin (e + f * x)))) 1 (-k1 - 1) H2 rfl
      (by push_cast; ring) (by
          rw [hb2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := I.sin (e + f * x) * (I.cos (e + f * x))⁻¹ * d⁻¹) (e := m + -1 *
      (k1 : 𝕜) + -1) (r := (P.pow (d * (I.cos (e + f * x) * (I.sin (e + f * x))⁻¹)) m * ((I.cos
      (e + f * x) ^ k1)⁻¹ * (d ^ k1)⁻¹ * I.sin (e + f * x) ^ k1))⁻¹ * (I.sin (e + f * x) * (I.cos
      (e + f * x))⁻¹ * d⁻¹)⁻¹) 1 (-1) hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hx2 : I.cos (e + f * x) ≠ 0 := (L.fn.sec_ne _ H3)
  have hz6 : I.sin (e + f * x) ^ (-k1) = (I.sin (e + f * x) ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1)
      (L.fn.cot_ne _ H1) (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb3 : (I.sin (e + f * x) * (I.cos (e + f * x))⁻¹ * d⁻¹) ^ (-k1) = (I.sin
      (e + f * x) ^ k1)⁻¹ * I.cos (e + f * x) ^ k1 * d ^ k1 := by
    rw [show I.sin (e + f * x) * (I.cos (e + f * x))⁻¹ * d⁻¹ = I.sin (e + f * x) * I.cos
        (e + f * x) ^ (-1 : ℤ) * d ^ (-1 : ℤ) by
        (generalize I.cos (e + f * x) = X2 at *; generalize I.sin
          (e + f * x) = X1 at *; field_simp <;> ring), mul_zpow, mul_zpow, ← zpow_mul (I.cos
          (e + f * x)), ← zpow_mul d, show (-1 : ℤ) * (-k1) = k1 by ring, hz6]
  have hp5 := L.shift (v := I.sin (e + f * x) * (I.cos (e + f * x))⁻¹ * d⁻¹) (e := -1 * m) (r :=
      (P.pow (d * (I.cos (e + f * x) * (I.sin (e + f * x))⁻¹)) m * ((I.cos (e + f * x) ^ k1)⁻¹ *
      (d ^ k1)⁻¹ * I.sin (e + f * x) ^ k1))⁻¹⁻¹ * ((I.sin (e + f * x) ^ k1)⁻¹ * I.cos
      (e + f * x) ^ k1 * d ^ k1)) (-1) (-k1) hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2, hb3] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  refine ⟨⟨⟨⟨(L.fn.tan_of _ (L.fn.sec_ne _ H3)), hn1⟩, hp5.1⟩, ⟨H3, H4⟩, H5⟩, ⟨⟨⟨H1, hp1.1⟩,
      ⟨(L.fn.tan_of _ (L.fn.sec_ne _ H3)), hn1⟩, hp2.1⟩, fun _ => FunctionHasDerivativeAt.cot L.fn H1 rfl,
      fun _ => FunctionHasDerivativeAt.tan L.fn (L.fn.tan_of _ (L.fn.sec_ne _ H3)) rfl⟩, fun ψ => ?_⟩
  have hx3 : P.pow (d * (I.cos (e + f * x) * (I.sin (e + f * x))⁻¹)) m ≠ 0 := (L.pow_ne H2)
  have hx4 : I.cos (e + f * x) ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.fn.sec_ne _ H3))
  have hx5 : d ^ k1 ≠ 0 := (zpow_ne_zero k1 hn1)
  have hx6 : I.sin (e + f * x) ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.fn.cot_ne _ H1))
  generalize I.sin (e + f * x) = X1 at *
  generalize I.cos (e + f * x) = X2 at *
  generalize P.pow (d * (X2 * X1⁻¹)) m = X3 at *
  generalize P.pow (c * X2⁻¹) n = X4 at *
  generalize X2 ^ k1 = X5 at *
  generalize d ^ k1 = X6 at *
  generalize X1 ^ k1 = X7 at *
  generalize P.pow (a + b * X4) p = X8 at *
  field_simp
  ring

theorem rubi04_05_07Rule026CotPowerTimesPowerOfBinomialInSecRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_07Rule026CotPowerTimesPowerOfBinomialInSecRewriting.heads rubi04_05_07Rule026CotPowerTimesPowerOfBinomialInSecRewriting .real :=
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_05_07Rule026CotPowerTimesPowerOfBinomialInSecRewriting.heads], fun E _ => rubi04_05_07Rule026CotPowerTimesPowerOfBinomialInSecRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)
        (MonomialLaws.realWithHeads E) (ArccoshDerivativeLaws.real_with_heads E)⟩

theorem rubi04_05_07Rule032CscPowerTimesPowerOfBinomialInSecRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (Mo : MonomialLaws I P) (hc : ArccoshDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_07Rule032CscPowerTimesPowerOfBinomialInSecRewriting.conditions rubi04_05_07Rule032CscPowerTimesPowerOfBinomialInSecRewriting.body rubi04_05_07Rule032CscPowerTimesPowerOfBinomialInSecRewriting.result rubi04_05_07Rule032CscPowerTimesPowerOfBinomialInSecRewriting.integrals := by
  refine L.reduction_holds_of_pulled_out_factor (derivative% (InterpretationLaws.constantFactorRule rubi04_05_07Rule032CscPowerTimesPowerOfBinomialInSecRewriting)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rubi04_05_07Rule032CscPowerTimesPowerOfBinomialInSecRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at hF ⊢
  generalize env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "a" = a, env "b" = b,
      env "c" = c, env "n" = n, env "p" = p at *
  have hdk : I.ext.fnDefined "k" [m] := hc.1
  simp only [hdk, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "k" [m] = k at *
  obtain ⟨k1, rfl⟩ := hc
  obtain ⟨⟨H1, H2⟩, ⟨H3, H4⟩, H5⟩ := hF
  have hx1 : I.sin (e + f * x) ≠ 0 := (L.fn.csc_ne _ H1)
  have hn1 : d ≠ 0 := fun h => (L.pow.ne_zero _ _ H2) (by
    rw [show d * (I.sin (e + f * x))⁻¹ = d * (1 / I.sin (e + f * x)) by
        (generalize I.sin (e + f * x) = X1 at *; field_simp <;> ring), h, zero_mul])
  have hz1 : d ^ (-k1) = (d ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn1 (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb1 : (d * (I.sin (e + f * x))⁻¹) ^ (-k1) = (d ^ k1)⁻¹ * I.sin (e + f * x) ^ k1 := by
    rw [show d * (I.sin (e + f * x))⁻¹ = d * I.sin (e + f * x) ^ (-1 : ℤ) by
        (generalize I.sin (e + f * x) = X1 at *; field_simp <;> ring), mul_zpow, ← zpow_mul (I.sin
          (e + f * x)), show (-1 : ℤ) * (-k1) = k1 by ring, hz1]
  have hp1 := L.shift (v := d * (I.sin (e + f * x))⁻¹) (e := m + -1 * (k1 : 𝕜)) (r := P.pow (d *
      (I.sin (e + f * x))⁻¹) m * ((d ^ k1)⁻¹ * I.sin (e + f * x) ^ k1)) 1 (-k1) H2 rfl
      (by push_cast; ring) (by
          rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hm1 : PowerHasValue P (I.sin (e + f * x) * d⁻¹) (m + -1 * (k1 : 𝕜)) ((P.pow (d * (I.sin
      (e + f * x))⁻¹) m * ((d ^ k1)⁻¹ * I.sin (e + f * x) ^ k1))⁻¹) := (Mo.inv hp1).congr
      (by
      have hz0 : d ≠ 0 := hn1; have hz1 : I.sin (e + f * x) ≠ 0 :=
        (L.fn.csc_ne _ H1); first | ring1 | (field_simp <;> ring))
  have hp2 := L.shift (v := I.sin (e + f * x) * d⁻¹) (e := m + -1 * (k1 : 𝕜)) (r := (P.pow (d *
      (I.sin (e + f * x))⁻¹) m * ((d ^ k1)⁻¹ * I.sin (e + f * x) ^ k1))⁻¹) 1 0 hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hz2 : d ^ (-k1 - 1) = (d ^ k1)⁻¹ * d⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn1 (-1) (-1) (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz3 : I.sin (e + f * x) ^ (k1 + 1) = I.sin (e + f * x) ^ k1 * I.sin (e + f * x) :=
      zpow_eq_of_exponent_shift (n := k1) (L.fn.csc_ne _ H1) 1 1 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb2 : (d * (I.sin (e + f * x))⁻¹) ^ (-k1 - 1) = (d ^ k1)⁻¹ * d⁻¹ * (I.sin
      (e + f * x) ^ k1 * I.sin (e + f * x)) := by
    rw [show d * (I.sin (e + f * x))⁻¹ = d * I.sin (e + f * x) ^ (-1 : ℤ) by
        (generalize I.sin (e + f * x) = X1 at *; field_simp <;> ring), mul_zpow, ← zpow_mul (I.sin
          (e + f * x)), show (-1 : ℤ) * (-k1 - 1) = k1 + 1 by ring, hz2, hz3]
  have hp3 := L.shift (v := d * (I.sin (e + f * x))⁻¹) (e := m + -1 * (k1 : 𝕜) + -1) (r := P.pow
      (d * (I.sin (e + f * x))⁻¹) m * ((d ^ k1)⁻¹ * d⁻¹ * (I.sin (e + f * x) ^ k1 * I.sin
      (e + f * x)))) 1 (-k1 - 1) H2 rfl
      (by push_cast; ring) (by
          rw [hb2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := I.sin (e + f * x) * d⁻¹) (e := m + -1 * (k1 : 𝕜) + -1) (r := (P.pow
      (d * (I.sin (e + f * x))⁻¹) m * ((d ^ k1)⁻¹ * I.sin (e + f * x) ^ k1))⁻¹ * (I.sin
      (e + f * x) * d⁻¹)⁻¹) 1 (-1) hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hz4 : I.sin (e + f * x) ^ (-k1) = (I.sin (e + f * x) ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1)
      (L.fn.csc_ne _ H1) (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb3 : (I.sin (e + f * x) * d⁻¹) ^ (-k1) = (I.sin (e + f * x) ^ k1)⁻¹ * d ^ k1 := by
    rw [show I.sin (e + f * x) * d⁻¹ = I.sin (e + f * x) * d ^ (-1 : ℤ) by
        (generalize I.sin (e + f * x) = X1 at *; field_simp <;> ring), mul_zpow, ← zpow_mul d, show
          (-1 : ℤ) * (-k1) = k1 by ring, hz4]
  have hp5 := L.shift (v := I.sin (e + f * x) * d⁻¹) (e := -1 * m) (r := (P.pow (d * (I.sin
      (e + f * x))⁻¹) m * ((d ^ k1)⁻¹ * I.sin (e + f * x) ^ k1))⁻¹⁻¹ * ((I.sin
      (e + f * x) ^ k1)⁻¹ * d ^ k1)) (-1) (-k1) hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2, hb3] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  refine ⟨⟨⟨hn1, hp5.1⟩, ⟨H3, H4⟩, H5⟩, ⟨⟨⟨H1, hp1.1⟩, hn1, hp2.1⟩,
      fun _ => FunctionHasDerivativeAt.csc L.fn H1 rfl⟩, fun ψ => ?_⟩
  have hx2 : P.pow (d * (I.sin (e + f * x))⁻¹) m ≠ 0 := (L.pow_ne H2)
  have hx3 : d ^ k1 ≠ 0 := (zpow_ne_zero k1 hn1)
  have hx4 : I.sin (e + f * x) ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.fn.csc_ne _ H1))
  generalize I.sin (e + f * x) = X1 at *
  generalize I.cos (e + f * x) = X2 at *
  generalize P.pow (d * X1⁻¹) m = X3 at *
  generalize P.pow (c * X2⁻¹) n = X4 at *
  generalize d ^ k1 = X5 at *
  generalize X1 ^ k1 = X6 at *
  generalize P.pow (a + b * X4) p = X7 at *
  field_simp
  ring

theorem rubi04_05_07Rule032CscPowerTimesPowerOfBinomialInSecRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_07Rule032CscPowerTimesPowerOfBinomialInSecRewriting.heads rubi04_05_07Rule032CscPowerTimesPowerOfBinomialInSecRewriting .real :=
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_05_07Rule032CscPowerTimesPowerOfBinomialInSecRewriting.heads], fun E _ => rubi04_05_07Rule032CscPowerTimesPowerOfBinomialInSecRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)
        (MonomialLaws.realWithHeads E) (ArccoshDerivativeLaws.real_with_heads E)⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def rubi04_05_07Rule004SecPowerRewritingNondegenerate : CalculusRule := { rubi04_05_07Rule004SecPowerRewriting with
  id := rubi04_05_07Rule004SecPowerRewriting.id ++ "Nondegenerate"
  conditions := [.int (.fn "k" (.args [(.var "p")])), .or (.int (.app2 .mul (.var "n") (.var "p")))
      (.or (.int (.app2 .mul (.app2 .add (.var "n") (.int (-1))) (.pow (.int 2) (.int (-1)))))
      (.nint (.var "n"))), .or (.int (.app2 .mul (.var "n") (.var "p"))) (.or (.nint (.var "n"))
      (.gt (.var "b") (.int 0)))] }

noncomputable def rubi04_05_07Rule004SecPowerRewritingNondegenerate.heads : List HeadSemantics := rubi04_05_07Rule004SecPowerRewriting.heads

theorem rubi04_05_07Rule004SecPowerRewritingNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (Mo : MonomialLaws I P)
    (hc : ArccoshDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_07Rule004SecPowerRewritingNondegenerate.conditions rubi04_05_07Rule004SecPowerRewritingNondegenerate.body
        rubi04_05_07Rule004SecPowerRewritingNondegenerate.result rubi04_05_07Rule004SecPowerRewritingNondegenerate.integrals := by
  refine L.reduction_holds_of_pulled_out_factor (derivative% (InterpretationLaws.constantFactorRule rubi04_05_07Rule004SecPowerRewritingNondegenerate)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rubi04_05_07Rule004SecPowerRewritingNondegenerate, rubi04_05_07Rule004SecPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers,
      DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "b" = b, env "c" = c, env "e" = e, env "f" = f, env "n" = n, env "p" = p at *
  have hdk : I.ext.fnDefined "k" [p] := hc.1.1
  simp only [hdk, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "k" [p] = k at *
  obtain ⟨⟨k1, rfl⟩, Ho1, Ho2⟩ := hc
  obtain ⟨⟨H1, H2⟩, H3⟩ := hF
  have hp1 := L.shift (v := c * I.fn .sec (e + f * x)) (e := n + -1) (r := P.pow (c * I.fn .sec
      (e + f * x)) n * (c * I.fn .sec (e + f * x))⁻¹) 1 (-1) H2 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, and_true]
  have hn1 : b ≠ 0 := fun h => (L.pow.ne_zero _ _ H3) (by
      linear_combination P.pow (c * I.fn .sec (e + f * x)) n * h)
  have hp2 := L.pow_eq_of_zpow_eq (v := b) (e := (k1 : 𝕜)) (r := b ^ k1) k1 (hn1)
      (by push_cast; ring) (rfl)
  have hz1 : P.pow (c * I.fn .sec (e + f * x)) n ^ (-k1) = (P.pow (c * I.fn .sec
      (e + f * x)) n ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow_ne H2) (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz2 : b ^ (-k1) = (b ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn1 (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb1 : (b * P.pow (c * I.fn .sec (e + f * x)) n) ^ (-k1) = (P.pow (c * I.fn .sec
      (e + f * x)) n ^ k1)⁻¹ * (b ^ k1)⁻¹ := by
    rw [show b * P.pow (c * I.fn .sec (e + f * x)) n = P.pow (c * I.fn .sec
        (e + f * x)) n * b by ring, mul_zpow, hz1, hz2]
  have hp3 := L.shift (v := b * P.pow (c * I.fn .sec (e + f * x)) n) (e := p + -1 * (k1 : 𝕜)) (r :=
      P.pow (b * P.pow (c * I.fn .sec (e + f * x)) n) p * ((P.pow (c * I.fn .sec
      (e + f * x)) n ^ k1)⁻¹ * (b ^ k1)⁻¹)) 1 (-k1) H3 rfl
      (by push_cast; ring) (by
          rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hd1 : P.powDefined (b * P.pow (c * I.fn .sec (e + f * x)) n) p := (show b * P.pow
      (c * I.fn .sec (e + f * x)) n = b * P.pow (c * I.fn .sec (e + f * x)) n by ring) ▸ H3
  have hl1 : P.powDefined (c * I.fn .sec (e + f * x)) (n * (p + -1 * (k1 : 𝕜))) :=
      Mo.powDefined_of_nested_power H2 hd1 (fun ⟨u, hu⟩ ⟨w, hw⟩ => ⟨1 * u * w + ((-k1)) * w + 0,
      by push_cast; linear_combination (1 * n) * hu + ((1 : 𝕜) * u + (-(k1 : 𝕜))) * hw⟩) Mo.one
      (Ho1.elim (fun ⟨z, hz⟩ => (em (∃ j : ℤ, n = j)).elim (fun ⟨j, hj⟩ => .inl ⟨1 * z +
      ((-k1)) * j + 0, by
      push_cast; linear_combination (1) * hz + (-(k1 : 𝕜)) * hj⟩) fun hj => .inr
        (.inr hj)) fun h => .inr (by simpa only [sub_eq_add_neg] using h)) (Ho2.elim (fun ⟨z,
        hz⟩ => (em (∃ j : ℤ, n = j)).elim (fun ⟨j, hj⟩ => .inl ⟨1 * z + ((-k1)) * j + 0,
        by push_cast; linear_combination (1) * hz + (-(k1 : 𝕜)) * hj⟩) fun hj => .inr
        (.inl hj)) fun h => .inr (by simpa only [sub_eq_add_neg] using h))
  have hz3 : P.pow (c * I.fn .sec (e + f * x)) n ^ (-k1 - 1) = (P.pow (c * I.fn .sec
      (e + f * x)) n ^ k1)⁻¹ * (P.pow (c * I.fn .sec (e + f * x)) n)⁻¹ := zpow_eq_of_exponent_shift (n := k1)
      (L.pow_ne H2) (-1) (-1) (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz4 : b ^ (-k1 - 1) = (b ^ k1)⁻¹ * b⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn1 (-1) (-1) (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb2 : (b * P.pow (c * I.fn .sec (e + f * x)) n) ^ (-k1 - 1) = (P.pow (c * I.fn .sec
      (e + f * x)) n ^ k1)⁻¹ * (P.pow (c * I.fn .sec (e + f * x)) n)⁻¹ * ((b ^ k1)⁻¹ * b⁻¹) := by
    rw [show b * P.pow (c * I.fn .sec (e + f * x)) n = P.pow (c * I.fn .sec
        (e + f * x)) n * b by ring, mul_zpow, hz3, hz4]
  have hp4 := L.shift (v := b * P.pow (c * I.fn .sec (e + f * x)) n) (e := p + -1 * (k1 : 𝕜) + -1)
      (r := P.pow (b * P.pow (c * I.fn .sec (e + f * x)) n) p * ((P.pow (c * I.fn .sec
      (e + f * x)) n ^ k1)⁻¹ * (P.pow (c * I.fn .sec (e + f * x)) n)⁻¹ * ((b ^ k1)⁻¹ * b⁻¹))) 1
      (-k1 - 1) H3 rfl
      (by push_cast; ring) (by
          rw [hb2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.shift (v := c * I.fn .sec (e + f * x)) (e := n * (p + -1 * (k1 : 𝕜)) + -1) (r :=
      P.pow (c * I.fn .sec (e + f * x)) (n * (p + -1 * (k1 : 𝕜))) * (c * I.fn .sec
      (e + f * x))⁻¹) 1 (-1) hl1 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp6 := L.pow_eq_of_two_exponent_integer_shift (v := c * I.fn .sec (e + f * x)) (e := n * p) (r := P.pow (c * I.fn .sec
      (e + f * x)) (n * (p + -1 * (k1 : 𝕜))) * P.pow (c * I.fn .sec
      (e + f * x)) n ^ k1) 1 k1 0 hl1 H2
      rfl (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, and_true]
  refine ⟨⟨H1, hp6.1⟩, ⟨⟨⟨hp2.1, ⟨H1, H2⟩, hp3.1⟩, ⟨H1, hl1⟩, (L.pow_ne hl1)⟩,
      fun _ => FunctionHasDerivativeAt.sec L.fn H1 rfl, fun _ => FunctionHasDerivativeAt.sec L.fn H1 rfl⟩, fun ψ => ?_⟩
  have hx1 : P.pow (c * I.fn .sec (e + f * x)) (n * (p + -1 * (k1 : 𝕜))) ≠ 0 := (L.pow_ne hl1)
  have hx2 : P.pow (c * I.fn .sec (e + f * x)) n ≠ 0 := (L.pow_ne H2)
  have hx3 : P.pow (c * I.fn .sec (e + f * x)) n ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow_ne H2))
  have hx4 : b ^ k1 ≠ 0 := (zpow_ne_zero k1 hn1)
  have hn3 : c ≠ 0 := fun h => (L.pow.ne_zero _ _ H2) (by
      linear_combination I.fn .sec (e + f * x) * h)
  have hx5 : I.fn .sec (e + f * x) ≠ 0 := (L.fn.sec_ne_zero H1)
  generalize I.fn .sec (e + f * x) = X1 at *
  generalize P.pow (c * X1) n = X2 at *
  generalize P.pow (b * X2) p = X3 at *
  generalize b ^ k1 = X4 at *
  generalize X2 ^ k1 = X5 at *
  generalize P.pow (c * X1) (n * (p + -1 * (k1 : 𝕜))) = X6 at *
  generalize I.tan (e + f * x) = X7 at *
  field_simp
  ring

theorem rubi04_05_07Rule004SecPowerRewritingNondegenerate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_07Rule004SecPowerRewritingNondegenerate.heads
    rubi04_05_07Rule004SecPowerRewritingNondegenerate .real :=
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_05_07Rule004SecPowerRewritingNondegenerate.heads, rubi04_05_07Rule004SecPowerRewriting.heads],
        fun E _ => rubi04_05_07Rule004SecPowerRewritingNondegenerate_holds_of_laws (InterpretationLaws.realWithHeads E) (MonomialLaws.realWithHeads E)
        (ArccoshDerivativeLaws.real_with_heads E)⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_05_07Rule002FunctionTimesPowerOfQuadraticBinomialInSecRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_07Rule002FunctionTimesPowerOfQuadraticBinomialInSecRewriting.conditions rubi04_05_07Rule002FunctionTimesPowerOfQuadraticBinomialInSecRewriting.body rubi04_05_07Rule002FunctionTimesPowerOfQuadraticBinomialInSecRewriting.result rubi04_05_07Rule002FunctionTimesPowerOfQuadraticBinomialInSecRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi04_05_07Rule002FunctionTimesPowerOfQuadraticBinomialInSecRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_07Rule002FunctionTimesPowerOfQuadraticBinomialInSecRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "a" = a, env "b" = b, env "p" = p at *
  have hdu : I.ext.fnDefined "u" [x] := hF.1
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  have hs : I.cos (e + f * x) ≠ 0 := L.fn.sec_ne _ (by tauto)
  have hb₀ : a + b * I.fn .sec (e + f * x) ^ 2 =
      b * I.tan (e + f * x) ^ 2 := by
    linear_combination hc.1 - b * L.fn.tan_sq_sec hs
  simp only [hb₀] at hF ⊢
  have ht := L.fn.tan_of _ hs
  refine ⟨by tauto, ?_⟩
  first
    | trivial
    | ring1
    | exact ⟨by tauto, by ring1⟩

theorem rubi04_05_07Rule002FunctionTimesPowerOfQuadraticBinomialInSecRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_07Rule002FunctionTimesPowerOfQuadraticBinomialInSecRewriting.heads rubi04_05_07Rule002FunctionTimesPowerOfQuadraticBinomialInSecRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_05_07Rule002FunctionTimesPowerOfQuadraticBinomialInSecRewriting.heads], fun E _ => rubi04_05_07Rule002FunctionTimesPowerOfQuadraticBinomialInSecRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi04_05_07Rule002FunctionTimesPowerOfQuadraticBinomialInSecRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_07Rule002FunctionTimesPowerOfQuadraticBinomialInSecRewriting.heads rubi04_05_07Rule002FunctionTimesPowerOfQuadraticBinomialInSecRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_05_07Rule002FunctionTimesPowerOfQuadraticBinomialInSecRewriting.heads], fun E _ => rubi04_05_07Rule002FunctionTimesPowerOfQuadraticBinomialInSecRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi04_05_07Rule001FunctionTimesPowerOfQuadraticBinomialInSecRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_07Rule001FunctionTimesPowerOfQuadraticBinomialInSecRewriting.conditions rubi04_05_07Rule001FunctionTimesPowerOfQuadraticBinomialInSecRewriting.body rubi04_05_07Rule001FunctionTimesPowerOfQuadraticBinomialInSecRewriting.result rubi04_05_07Rule001FunctionTimesPowerOfQuadraticBinomialInSecRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi04_05_07Rule001FunctionTimesPowerOfQuadraticBinomialInSecRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_07Rule001FunctionTimesPowerOfQuadraticBinomialInSecRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "a" = a, env "b" = b, env "p" = p at *
  have hdu : I.ext.fnDefined "u" [x] := hF.1
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  have hs : I.cos (e + f * x) ≠ 0 := L.fn.sec_ne _ (by tauto)
  have hb₀ : a + b * I.fn .sec (e + f * x) ^ 2 =
      b * I.tan (e + f * x) ^ 2 := by
    linear_combination hc.1 - b * L.fn.tan_sq_sec hs
  simp only [hb₀] at hF ⊢
  have ht := L.fn.tan_of _ hs
  obtain ⟨-, ⟨k, rfl⟩, -⟩ := hc
  have hp : P.powDefined (b * I.tan (e + f * x) ^ 2) k := by tauto
  have h₀ := L.pow.ne_zero _ _ hp
  have h₁ : b ≠ 0 := left_ne_zero_of_mul h₀
  have h₂ : I.tan (e + f * x) ≠ 0 := fun h => h₀ (by rw [h]; ring)
  have e₂ := L.pow.int_defined b k h₁
  have e₃ := L.pow.int_defined (I.tan (e + f * x)) (2 * k) h₂
  have e₄ := L.pow.pow_int (I.tan (e + f * x)) (2 * k)
  rw [show ((2 * k : ℤ) : 𝕜) = 2 * k by push_cast; rfl] at e₃ e₄
  refine ⟨by tauto, by tauto, ?_⟩
  rw [e₄, L.pow.pow_int, L.pow.pow_int, mul_zpow, zpow_mul, zpow_ofNat]
  ring

theorem rubi04_05_07Rule001FunctionTimesPowerOfQuadraticBinomialInSecRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_07Rule001FunctionTimesPowerOfQuadraticBinomialInSecRewriting.heads rubi04_05_07Rule001FunctionTimesPowerOfQuadraticBinomialInSecRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_05_07Rule001FunctionTimesPowerOfQuadraticBinomialInSecRewriting.heads], fun E _ => rubi04_05_07Rule001FunctionTimesPowerOfQuadraticBinomialInSecRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi04_05_07Rule001FunctionTimesPowerOfQuadraticBinomialInSecRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_07Rule001FunctionTimesPowerOfQuadraticBinomialInSecRewriting.heads rubi04_05_07Rule001FunctionTimesPowerOfQuadraticBinomialInSecRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_05_07Rule001FunctionTimesPowerOfQuadraticBinomialInSecRewriting.heads], fun E _ => rubi04_05_07Rule001FunctionTimesPowerOfQuadraticBinomialInSecRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end

end OSR.Rubi
