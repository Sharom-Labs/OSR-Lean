module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_02.StatedRules001To019
public import OSR.Toolkit.MonomialPower
import OSR.Toolkit.FactorReduction
import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! # Rubi section 4.7.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def rubi04_07_02Rule001FunctionTimesCotPowerTimesTanPowerRewritingNondegenerate : CalculusRule := { rubi04_07_02Rule001FunctionTimesCotPowerTimesTanPowerRewriting with
  id := rubi04_07_02Rule001FunctionTimesCotPowerTimesTanPowerRewriting.id ++ "Nondegenerate"
  conditions := [.or (.int (.var "m")) (.gt (.app2 .mul (.var "c") (.var "d")) (.int 0))] }

noncomputable def rubi04_07_02Rule001FunctionTimesCotPowerTimesTanPowerRewritingNondegenerate.heads : List HeadSemantics := rubi04_07_02Rule001FunctionTimesCotPowerTimesTanPowerRewriting.heads

theorem rubi04_07_02Rule001FunctionTimesCotPowerTimesTanPowerRewritingNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (Mo : MonomialLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_02Rule001FunctionTimesCotPowerTimesTanPowerRewritingNondegenerate.conditions rubi04_07_02Rule001FunctionTimesCotPowerTimesTanPowerRewritingNondegenerate.body
        rubi04_07_02Rule001FunctionTimesCotPowerTimesTanPowerRewritingNondegenerate.result rubi04_07_02Rule001FunctionTimesCotPowerTimesTanPowerRewritingNondegenerate.integrals := by
  refine L.reduction_holds_of_pulled_out_factor (derivative% (InterpretationLaws.constantFactorRule rubi04_07_02Rule001FunctionTimesCotPowerTimesTanPowerRewritingNondegenerate)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rubi04_07_02Rule001FunctionTimesCotPowerTimesTanPowerRewritingNondegenerate, rubi04_07_02Rule001FunctionTimesCotPowerTimesTanPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers,
      DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "a" = a, env "b" = b, env "m" = m, env "d" = d, env "n" = n at *
  have hdu : I.ext.fnDefined "u" [x] := hF.1.1
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  have Ho1 := hc
  obtain ⟨⟨H1, H2⟩, H3, H4⟩ := hF
  have hn1 : c ≠ 0 := fun h => (L.pow.ne_zero _ _ H2) (by
      linear_combination I.fn .cot (a + b * x) * h)
  have hn2 : d ≠ 0 := fun h => (L.pow.ne_zero _ _ H4) (by linear_combination I.tan (a + b * x) * h)
  have hn3 : c * d ≠ 0 := by
    rw [show c * d = c * d by ring]
    exact mul_ne_zero (hn1) (hn2)
  have hc1 : PowerHasValue P (c * d) m _ := Mo.powerHasValue_const_mul_sq Ho1 (1) one_ne_zero (by
      first | ring1 | (field_simp <;> ring)) L.pow hn3
  have hn5 : I.fn .cot (a + b * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H2)
      (by linear_combination c * h)
  have hn6 : I.cos (a + b * x) ≠ 0 := L.fn.cos_ne_zero_of_cot_ne_zero hn5
  have hn9 : I.tan (a + b * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H4) (by linear_combination d * h)
  have hn10 : I.sin (a + b * x) ≠ 0 := L.fn.sin_ne_zero_of_tan_ne_zero hn9
  have hm1 : PowerHasValue P (d * I.tan (a + b * x)) m ((P.pow (c * I.fn .cot (a + b * x)) m)⁻¹ * P.pow
      (c * d) m) := (Mo.mul (Mo.inv (PowerHasValue.of H2)) hc1).congr (by
      have hz0 : d ≠ 0 := hn2; have hz1 : I.cos (a + b*x) ≠ 0 := hn6; have hz2 : c ≠ 0 :=
        hn1; have hz3 : I.sin (a + b*x) ≠ 0 := hn10; simp only [L.fn.tan_eq,
        L.fn.cot_eq]; first | ring1 | (field_simp <;> ring))
  have hp1 := L.shift (v := d * I.tan (a + b * x)) (e := m) (r := (P.pow (c * I.fn .cot
      (a + b * x)) m)⁻¹ * P.pow (c * d) m) 1 0 hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := c * I.fn .cot (a + b * x)) (e := m + -1) (r := P.pow (c * I.fn .cot
      (a + b * x)) m * (c * I.fn .cot (a + b * x))⁻¹) 1 (-1) H2 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := d * I.tan (a + b * x)) (e := m + -1) (r := (P.pow (c * I.fn .cot
      (a + b * x)) m)⁻¹ * P.pow (c * d) m * (d * I.tan (a + b * x))⁻¹) 1 (-1) hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.pow_eq_of_two_exponent_integer_shift (v := d * I.tan (a + b * x)) (e := n + -1 * m) (r := P.pow (d * I.tan
      (a + b * x)) n * ((P.pow (c * I.fn .cot (a + b * x)) m)⁻¹ * P.pow (c * d) m)⁻¹) 1
      (-1) 0 H4 hm1.1
      rfl (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  refine ⟨⟨H3, hp4.1⟩, ⟨⟨⟨H1, H2⟩, H3, hp1.1⟩, fun _ => FunctionHasDerivativeAt.cot L.fn H1 rfl,
      fun _ => FunctionHasDerivativeAt.tan L.fn H3 rfl⟩, fun ψ => ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (c * d) m * b * m * ψ * (I.fn .cot (a + b * x) - I.tan
      (a + b * x)))) / I.fn .cot (a + b * x)) (L.fn.cot_eq_inv_tan (a + b * x)) ?_
  have hc2 : PowerHasValue P (c * d) m _ := Mo.powerHasValue_const_mul_sq Ho1 (1) one_ne_zero (by
      first | ring1 | (field_simp <;> ring)) L.pow hn3
  have hm2 : PowerHasValue P (c * d) m (P.pow (c * d) m) := hc2.congr (by
      have hz0 : c ≠ 0 := hn1; have hz1 : d ≠ 0 := hn2; first | ring1 | (field_simp <;> ring))
  have hp5 := L.shift (v := c * d) (e := m) (r := P.pow (c * d) m) 1 0 hm2.1 rfl
      (by push_cast; ring) (by
          rw [hm2.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hx1 : P.pow (c * I.fn .cot (a + b * x)) m ≠ 0 := (L.pow_ne H2)
  have hx2 : P.pow (c * d) m ≠ 0 := (L.pow_ne hc1.1)
  generalize I.fn .cot (a + b * x) = X1 at *
  generalize I.tan (a + b * x) = X2 at *
  generalize P.pow (c * X1) m = X3 at *
  generalize P.pow (d * X2) n = X4 at *
  generalize P.pow (c * d) m = X5 at *
  field_simp
  ring

theorem rubi04_07_02Rule001FunctionTimesCotPowerTimesTanPowerRewritingNondegenerate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_02Rule001FunctionTimesCotPowerTimesTanPowerRewritingNondegenerate.heads
    rubi04_07_02Rule001FunctionTimesCotPowerTimesTanPowerRewritingNondegenerate .real :=
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_07_02Rule001FunctionTimesCotPowerTimesTanPowerRewritingNondegenerate.heads, rubi04_07_02Rule001FunctionTimesCotPowerTimesTanPowerRewriting.heads],
        fun E _ => rubi04_07_02Rule001FunctionTimesCotPowerTimesTanPowerRewritingNondegenerate_holds_of_laws (InterpretationLaws.realWithHeads E) (MonomialLaws.realWithHeads E)⟩

def rubi04_07_02Rule002FunctionTimesTanPowerTimesCosPowerRewritingNondegenerate : CalculusRule := { rubi04_07_02Rule002FunctionTimesTanPowerTimesCosPowerRewriting with
  id := rubi04_07_02Rule002FunctionTimesTanPowerTimesCosPowerRewriting.id ++ "Nondegenerate"
  conditions := [.or (.int (.var "m")) (.nint (.var "n")), .or (.int (.var "m")) (.gt (.var "c")
      (.int 0))] }

noncomputable def rubi04_07_02Rule002FunctionTimesTanPowerTimesCosPowerRewritingNondegenerate.heads : List HeadSemantics := rubi04_07_02Rule002FunctionTimesTanPowerTimesCosPowerRewriting.heads

theorem rubi04_07_02Rule002FunctionTimesTanPowerTimesCosPowerRewritingNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (Mo : MonomialLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_02Rule002FunctionTimesTanPowerTimesCosPowerRewritingNondegenerate.conditions rubi04_07_02Rule002FunctionTimesTanPowerTimesCosPowerRewritingNondegenerate.body
        rubi04_07_02Rule002FunctionTimesTanPowerTimesCosPowerRewritingNondegenerate.result rubi04_07_02Rule002FunctionTimesTanPowerTimesCosPowerRewritingNondegenerate.integrals := by
  refine L.reduction_holds_of_pulled_out_factor (derivative% (InterpretationLaws.constantFactorRule rubi04_07_02Rule002FunctionTimesTanPowerTimesCosPowerRewritingNondegenerate)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rubi04_07_02Rule002FunctionTimesTanPowerTimesCosPowerRewritingNondegenerate, rubi04_07_02Rule002FunctionTimesTanPowerTimesCosPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers,
      DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "a" = a, env "b" = b, env "m" = m, env "d" = d, env "n" = n at *
  have hdu : I.ext.fnDefined "u" [x] := hF.1.1
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  obtain ⟨Ho1, Ho2⟩ := hc
  obtain ⟨⟨H1, H2⟩, H3⟩ := hF
  have hl1 : P.powDefined (d * I.cos (a + b * x)) m := Mo.powDefined_of_powDefined_not_int L.pow H3 Ho1
  have hn1 : d ≠ 0 := fun h => (L.pow.ne_zero _ _ H3) (by linear_combination I.cos (a + b * x) * h)
  have hn3 : I.cos (a + b * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H3) (by linear_combination d * h)
  have hm1 : PowerHasValue P (d * I.cos (a + b * x)) m (P.pow (d * I.cos (a + b * x)) m) :=
      (PowerHasValue.of hl1).congr (by
      have hz0 : d ≠ 0 := hn1; have hz1 : I.cos (a + b * x) ≠ 0 := hn3; first | ring1 |
        (field_simp <;> ring))
  have hn5 : c ≠ 0 := fun h => (L.pow.ne_zero _ _ H2) (by linear_combination I.tan (a + b * x) * h)
  have hn6 : 1 / c ≠ 0 := by
    rw [show 1 / c = (1) / (c) by (field_simp <;> ring)]
    exact div_ne_zero (one_ne_zero) (hn5)
  have hc1 : PowerHasValue P (1 / c) m _ := Mo.powerHasValue_const_mul_sq Ho2 (1 / c) hn6 (by
      first | ring1 | (field_simp <;> ring)) L.pow hn5
  have hn11 : I.tan (a + b * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H2) (by linear_combination c * h)
  have hn12 : I.sin (a + b * x) ≠ 0 := L.fn.sin_ne_zero_of_tan_ne_zero hn11
  have hm2 : PowerHasValue P (d * I.sin (a + b * x)) m (P.pow (c * I.tan (a + b * x)) m * (P.pow
      (d * I.cos (a + b * x)) m * P.pow (1 / c) m)) := (Mo.mul (PowerHasValue.of H2) (Mo.mul
      (PowerHasValue.of hm1.1) hc1)).congr (by
      have hz0 : d ≠ 0 := hn1; have hz1 : I.cos (a + b * x) ≠ 0 := hn3; have hz2 : c ≠ 0 :=
        hn5; have hz3 : I.sin (a + b * x) ≠ 0 := hn12; simp only [L.fn.tan_eq]; first | ring1 |
        (field_simp <;> ring))
  have hp1 := L.shift (v := d * I.sin (a + b * x)) (e := m) (r := P.pow (c * I.tan (a + b * x)) m *
      (P.pow (d * I.cos (a + b * x)) m * P.pow (1 / c) m)) 1 0 hm2.1 rfl
      (by push_cast; ring) (by
          rw [hm2.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := c * I.tan (a + b * x)) (e := m + -1) (r := P.pow (c * I.tan
      (a + b * x)) m * (c * I.tan (a + b * x))⁻¹) 1 (-1) H2 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := d * I.cos (a + b * x)) (e := m + -1) (r := P.pow (d * I.cos
      (a + b * x)) m * (d * I.cos (a + b * x))⁻¹) 1 (-1) hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := d * I.sin (a + b * x)) (e := m + -1) (r := P.pow (c * I.tan
      (a + b * x)) m * (P.pow (d * I.cos (a + b * x)) m * P.pow (1 / c) m) * (d * I.sin
      (a + b * x))⁻¹) 1 (-1) hm2.1 rfl
      (by push_cast; ring) (by
          rw [hm2.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.pow_eq_of_two_exponent_integer_shift (v := d * I.cos (a + b * x)) (e := m + -1 * n) (r := P.pow (d * I.cos
      (a + b * x)) m * (P.pow (d * I.cos (a + b * x)) n)⁻¹) 1 (-1) 0 hm1.1 H3
      rfl (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  refine ⟨⟨hp1.1, hp5.1, mul_ne_zero ((L.pow_ne hl1)) (inv_ne_zero ((L.pow_ne H3)))⟩, ⟨⟨⟨⟨H1, H2⟩,
      hm1.1⟩, hp1.1, mul_ne_zero ((L.pow_ne H2)) (mul_ne_zero ((L.pow_ne hl1))
      ((L.pow_ne hc1.1)))⟩, fun _ => FunctionHasDerivativeAt.tan L.fn H1 rfl⟩, fun ψ => ?_⟩
  refine eq_of_eq_add_mul_sub ((-(b * m * ψ * (I.cos (a + b * x) - I.sin (a + b * x) * I.tan
      (a + b * x)))) / (P.pow (1 / c) m * I.sin (a + b * x) * I.tan (a + b * x))) (L.fn.tan_eq
      (a + b * x)) ?_
  have hc2 : PowerHasValue P (1 / c) m _ := Mo.powerHasValue_const_mul_sq Ho2 (1 / c) hn6 (by
      first | ring1 | (field_simp <;> ring)) L.pow hn5
  have hm3 : PowerHasValue P (1 / c) m (P.pow (1 / c) m) := hc2.congr (by
      have hz0 : c ≠ 0 := hn5; first | ring1 | (field_simp <;> ring))
  have hp6 := L.shift (v := 1 / c) (e := m) (r := P.pow (1 / c) m) 1 0 hm3.1 rfl
      (by push_cast; ring) (by
          rw [hm3.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hx1 : P.pow (1 / c) m ≠ 0 := (L.pow_ne hc1.1)
  have hx2 : P.pow (c * I.tan (a + b * x)) m ≠ 0 := (L.pow_ne H2)
  have hx3 : P.pow (d * I.cos (a + b * x)) m ≠ 0 := (L.pow_ne hl1)
  have hx4 : P.pow (d * I.cos (a + b * x)) n ≠ 0 := (L.pow_ne H3)
  generalize I.tan (a + b * x) = X1 at *
  generalize I.cos (a + b * x) = X2 at *
  generalize P.pow (c * X1) m = X3 at *
  generalize P.pow (d * X2) n = X4 at *
  generalize P.pow (d * X2) m = X5 at *
  generalize I.sin (a + b * x) = X6 at *
  generalize P.pow (1 / c) m = X7 at *
  field_simp
  ring

theorem rubi04_07_02Rule002FunctionTimesTanPowerTimesCosPowerRewritingNondegenerate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_02Rule002FunctionTimesTanPowerTimesCosPowerRewritingNondegenerate.heads
    rubi04_07_02Rule002FunctionTimesTanPowerTimesCosPowerRewritingNondegenerate .real :=
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_07_02Rule002FunctionTimesTanPowerTimesCosPowerRewritingNondegenerate.heads, rubi04_07_02Rule002FunctionTimesTanPowerTimesCosPowerRewriting.heads],
        fun E _ => rubi04_07_02Rule002FunctionTimesTanPowerTimesCosPowerRewritingNondegenerate_holds_of_laws (InterpretationLaws.realWithHeads E) (MonomialLaws.realWithHeads E)⟩

end

end OSR.Rubi
