module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_01_03.StatedRule004
public import OSR.Toolkit.MonomialPower
import OSR.Toolkit.FactorReduction
import OSR.Toolkit.ReductionScale

@[expose] public section
noncomputable section

/-! # Rubi section 4.3.1.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_03_01_03Rule004CscPowerTimesPowerOfLinearInTanRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (Mo : MonomialLaws I P) (hc : ArccoshDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_01_03Rule004CscPowerTimesPowerOfLinearInTanRewriting.conditions rubi04_03_01_03Rule004CscPowerTimesPowerOfLinearInTanRewriting.body rubi04_03_01_03Rule004CscPowerTimesPowerOfLinearInTanRewriting.result rubi04_03_01_03Rule004CscPowerTimesPowerOfLinearInTanRewriting.integrals := by
  refine L.reduction_holds_of_pulled_out_factor (derivative% (InterpretationLaws.constantFactorRule rubi04_03_01_03Rule004CscPowerTimesPowerOfLinearInTanRewriting)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rubi04_03_01_03Rule004CscPowerTimesPowerOfLinearInTanRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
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
      env "n" = n at *
  have hdk : I.ext.fnDefined "k" [m] := hc.1
  simp only [hdk, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "k" [m] = k at *
  obtain ⟨k1, rfl⟩ := hc
  obtain ⟨⟨H1, H2⟩, H3, H4⟩ := hF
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
  have hb3 : (I.sin (e + f * x) * d⁻¹) ^ k1 = I.sin (e + f * x) ^ k1 * (d ^ k1)⁻¹ := by
    rw [show I.sin (e + f * x) * d⁻¹ = I.sin (e + f * x) * d ^ (-1 : ℤ) by
        (generalize I.sin (e + f * x) = X1 at *; field_simp <;> ring), mul_zpow, ← zpow_mul d, show
          (-1 : ℤ) * k1 = -k1 by ring, hz1]
  have hp5 := L.shift (v := I.sin (e + f * x) * d⁻¹) (e := m) (r := (P.pow (d * (I.sin
      (e + f * x))⁻¹) m * ((d ^ k1)⁻¹ * I.sin (e + f * x) ^ k1))⁻¹ * (I.sin (e + f * x) ^ k1 *
      (d ^ k1)⁻¹)) 1 k1 hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2, hb3] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  refine ⟨⟨⟨H3, H4⟩, ⟨hn1, hp5.1⟩, mul_ne_zero (inv_ne_zero (mul_ne_zero ((L.pow_ne H2))
      (mul_ne_zero (inv_ne_zero ((zpow_ne_zero k1 hn1))) ((zpow_ne_zero k1 (L.fn.csc_ne _ H1))))))
      (mul_ne_zero ((zpow_ne_zero k1 (L.fn.csc_ne _ H1))) (inv_ne_zero ((zpow_ne_zero k1 hn1))))⟩,
      ⟨⟨⟨H1, hp1.1⟩, hn1, hp2.1⟩, fun _ => FunctionHasDerivativeAt.csc L.fn H1 rfl⟩, fun ψ => ?_⟩
  have hx2 : P.pow (d * (I.sin (e + f * x))⁻¹) m ≠ 0 := (L.pow_ne H2)
  have hx3 : d ^ k1 ≠ 0 := (zpow_ne_zero k1 hn1)
  have hx4 : I.sin (e + f * x) ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.fn.csc_ne _ H1))
  generalize I.sin (e + f * x) = X1 at *
  generalize I.cos (e + f * x) = X2 at *
  generalize P.pow (d * X1⁻¹) m = X3 at *
  generalize P.pow (a + b * (X1 * X2⁻¹)) n = X4 at *
  generalize d ^ k1 = X5 at *
  generalize X1 ^ k1 = X6 at *
  field_simp
  ring

theorem rubi04_03_01_03Rule004CscPowerTimesPowerOfLinearInTanRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_01_03Rule004CscPowerTimesPowerOfLinearInTanRewriting.heads rubi04_03_01_03Rule004CscPowerTimesPowerOfLinearInTanRewriting .real :=
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_03_01_03Rule004CscPowerTimesPowerOfLinearInTanRewriting.heads], fun E _ => rubi04_03_01_03Rule004CscPowerTimesPowerOfLinearInTanRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)
        (MonomialLaws.realWithHeads E) (ArccoshDerivativeLaws.real_with_heads E)⟩

end

end OSR.Rubi
