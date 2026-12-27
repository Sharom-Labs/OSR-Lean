module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_03.StatedRules001To024
public import OSR.Toolkit.MonomialPower
import OSR.Toolkit.FactorReduction
import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! # Rubi section 4.7.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def rubi04_07_03Rule001FunctionTimesSinPowerTimesCscPowerRewritingNondegenerate : CalculusRule := { rubi04_07_03Rule001FunctionTimesSinPowerTimesCscPowerRewriting with
  id := rubi04_07_03Rule001FunctionTimesSinPowerTimesCscPowerRewriting.id ++ "Nondegenerate"
  conditions := [.or (.int (.var "m")) (.gt (.app2 .mul (.var "c") (.var "d")) (.int 0))] }

noncomputable def rubi04_07_03Rule001FunctionTimesSinPowerTimesCscPowerRewritingNondegenerate.heads : List HeadSemantics := rubi04_07_03Rule001FunctionTimesSinPowerTimesCscPowerRewriting.heads

theorem rubi04_07_03Rule001FunctionTimesSinPowerTimesCscPowerRewritingNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (Mo : MonomialLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_03Rule001FunctionTimesSinPowerTimesCscPowerRewritingNondegenerate.conditions rubi04_07_03Rule001FunctionTimesSinPowerTimesCscPowerRewritingNondegenerate.body
        rubi04_07_03Rule001FunctionTimesSinPowerTimesCscPowerRewritingNondegenerate.result rubi04_07_03Rule001FunctionTimesSinPowerTimesCscPowerRewritingNondegenerate.integrals := by
  refine L.reduction_holds_of_pulled_out_factor (derivative% (InterpretationLaws.constantFactorRule rubi04_07_03Rule001FunctionTimesSinPowerTimesCscPowerRewritingNondegenerate)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rubi04_07_03Rule001FunctionTimesSinPowerTimesCscPowerRewritingNondegenerate, rubi04_07_03Rule001FunctionTimesSinPowerTimesCscPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers,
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
  obtain ⟨H1, H2, H3⟩ := hF
  have hn1 : c ≠ 0 := fun h => (L.pow.ne_zero _ _ H1) (by linear_combination I.sin (a + b * x) * h)
  have hn2 : d ≠ 0 := fun h => (L.pow.ne_zero _ _ H3) (by
      linear_combination I.fn .csc (a + b * x) * h)
  have hn3 : c * d ≠ 0 := by
    rw [show c * d = c * d by ring]
    exact mul_ne_zero (hn1) (hn2)
  have hc1 : PowerHasValue P (c * d) m _ := Mo.powerHasValue_const_mul_sq Ho1 (1) one_ne_zero (by
      first | ring1 | (field_simp <;> ring)) L.pow hn3
  have hn6 : I.sin (a + b * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H1) (by linear_combination c * h)
  have hm1 : PowerHasValue P (d * I.fn .csc (a + b * x)) m ((P.pow (c * I.sin (a + b * x)) m)⁻¹ * P.pow
      (c * d) m) := (Mo.mul (Mo.inv (PowerHasValue.of H1)) hc1).congr (by
      have hz0 : d ≠ 0 := hn2; have hz1 : c ≠ 0 := hn1; have hz2 : I.sin (a + b * x) ≠ 0 :=
        hn6; simp only [L.fn.csc_eq]; first | ring1 | (field_simp <;> ring))
  have hp1 := L.shift (v := d * I.fn .csc (a + b * x)) (e := m) (r := (P.pow (c * I.sin
      (a + b * x)) m)⁻¹ * P.pow (c * d) m) 1 0 hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := c * I.sin (a + b * x)) (e := m + -1) (r := P.pow (c * I.sin
      (a + b * x)) m * (c * I.sin (a + b * x))⁻¹) 1 (-1) H1 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := d * I.fn .csc (a + b * x)) (e := m + -1) (r := (P.pow (c * I.sin
      (a + b * x)) m)⁻¹ * P.pow (c * d) m * (d * I.fn .csc (a + b * x))⁻¹) 1 (-1) hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.pow_eq_of_two_exponent_integer_shift (v := d * I.fn .csc (a + b * x)) (e := n + -1 * m) (r := P.pow
      (d * I.fn .csc (a + b * x)) n * ((P.pow (c * I.sin (a + b * x)) m)⁻¹ * P.pow (c * d) m)⁻¹) 1
      (-1) 0 H3 hm1.1
      rfl (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  refine ⟨⟨H2, hp4.1⟩, ⟨⟨H1, H2, hp1.1⟩, fun _ => FunctionHasDerivativeAt.csc L.fn H2 rfl⟩, fun ψ => ?_⟩
  refine eq_of_eq_add_mul_sub (-(P.pow (c * d) m * b * m * ψ)) (L.fn.cot_csc (a + b * x)) ?_
  refine eq_of_eq_add_mul_sub ((-(P.pow (c * d) m * b * I.cos (a + b * x) * I.fn .csc
      (a + b * x) * m * ψ)) / I.sin (a + b * x)) (L.fn.sin_csc (a + b * x)) ?_
  have hc2 : PowerHasValue P (c * d) m _ := Mo.powerHasValue_const_mul_sq Ho1 (1) one_ne_zero (by
      first | ring1 | (field_simp <;> ring)) L.pow hn3
  have hm2 : PowerHasValue P (c * d) m (P.pow (c * d) m) := hc2.congr (by
      have hz0 : c ≠ 0 := hn1; have hz1 : d ≠ 0 := hn2; first | ring1 | (field_simp <;> ring))
  have hp5 := L.shift (v := c * d) (e := m) (r := P.pow (c * d) m) 1 0 hm2.1 rfl
      (by push_cast; ring) (by
          rw [hm2.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hx1 : P.pow (c * d) m ≠ 0 := (L.pow_ne hc1.1)
  have hx2 : P.pow (c * I.sin (a + b * x)) m ≠ 0 := (L.pow_ne H1)
  have hx3 : I.fn .csc (a + b * x) ≠ 0 := (L.fn.csc_ne_zero H2)
  generalize I.sin (a + b * x) = X1 at *
  generalize I.fn .csc (a + b * x) = X2 at *
  generalize P.pow (c * X1) m = X3 at *
  generalize P.pow (d * X2) n = X4 at *
  generalize P.pow (c * d) m = X5 at *
  generalize I.cos (a + b * x) = X6 at *
  generalize I.fn .cot (a + b * x) = X7 at *
  field_simp
  ring

theorem rubi04_07_03Rule001FunctionTimesSinPowerTimesCscPowerRewritingNondegenerate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_03Rule001FunctionTimesSinPowerTimesCscPowerRewritingNondegenerate.heads
    rubi04_07_03Rule001FunctionTimesSinPowerTimesCscPowerRewritingNondegenerate .real :=
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_07_03Rule001FunctionTimesSinPowerTimesCscPowerRewritingNondegenerate.heads, rubi04_07_03Rule001FunctionTimesSinPowerTimesCscPowerRewriting.heads],
        fun E _ => rubi04_07_03Rule001FunctionTimesSinPowerTimesCscPowerRewritingNondegenerate_holds_of_laws (InterpretationLaws.realWithHeads E) (MonomialLaws.realWithHeads E)⟩

def rubi04_07_03Rule002FunctionTimesCosPowerTimesSecPowerRewritingNondegenerate : CalculusRule := { rubi04_07_03Rule002FunctionTimesCosPowerTimesSecPowerRewriting with
  id := rubi04_07_03Rule002FunctionTimesCosPowerTimesSecPowerRewriting.id ++ "Nondegenerate"
  conditions := [.or (.int (.var "m")) (.gt (.app2 .mul (.var "c") (.var "d")) (.int 0))] }

noncomputable def rubi04_07_03Rule002FunctionTimesCosPowerTimesSecPowerRewritingNondegenerate.heads : List HeadSemantics := rubi04_07_03Rule002FunctionTimesCosPowerTimesSecPowerRewriting.heads

theorem rubi04_07_03Rule002FunctionTimesCosPowerTimesSecPowerRewritingNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (Mo : MonomialLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_03Rule002FunctionTimesCosPowerTimesSecPowerRewritingNondegenerate.conditions rubi04_07_03Rule002FunctionTimesCosPowerTimesSecPowerRewritingNondegenerate.body
        rubi04_07_03Rule002FunctionTimesCosPowerTimesSecPowerRewritingNondegenerate.result rubi04_07_03Rule002FunctionTimesCosPowerTimesSecPowerRewritingNondegenerate.integrals := by
  refine L.reduction_holds_of_pulled_out_factor (derivative% (InterpretationLaws.constantFactorRule rubi04_07_03Rule002FunctionTimesCosPowerTimesSecPowerRewritingNondegenerate)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rubi04_07_03Rule002FunctionTimesCosPowerTimesSecPowerRewritingNondegenerate, rubi04_07_03Rule002FunctionTimesCosPowerTimesSecPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers,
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
  obtain ⟨H1, H2, H3⟩ := hF
  have hn1 : c ≠ 0 := fun h => (L.pow.ne_zero _ _ H1) (by linear_combination I.cos (a + b * x) * h)
  have hn2 : d ≠ 0 := fun h => (L.pow.ne_zero _ _ H3) (by
      linear_combination I.fn .sec (a + b * x) * h)
  have hn3 : c * d ≠ 0 := by
    rw [show c * d = c * d by ring]
    exact mul_ne_zero (hn1) (hn2)
  have hc1 : PowerHasValue P (c * d) m _ := Mo.powerHasValue_const_mul_sq Ho1 (1) one_ne_zero (by
      first | ring1 | (field_simp <;> ring)) L.pow hn3
  have hn5 : I.cos (a + b * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H1) (by linear_combination c * h)
  have hm1 : PowerHasValue P (d * I.fn .sec (a + b * x)) m ((P.pow (c * I.cos (a + b * x)) m)⁻¹ * P.pow
      (c * d) m) := (Mo.mul (Mo.inv (PowerHasValue.of H1)) hc1).congr (by
      have hz0 : d ≠ 0 := hn2; have hz1 : I.cos (a + b * x) ≠ 0 := hn5; have hz2 : c ≠ 0 :=
        hn1; simp only [L.fn.sec_eq]; first | ring1 | (field_simp <;> ring))
  have hp1 := L.shift (v := d * I.fn .sec (a + b * x)) (e := m) (r := (P.pow (c * I.cos
      (a + b * x)) m)⁻¹ * P.pow (c * d) m) 1 0 hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := c * I.cos (a + b * x)) (e := m + -1) (r := P.pow (c * I.cos
      (a + b * x)) m * (c * I.cos (a + b * x))⁻¹) 1 (-1) H1 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := d * I.fn .sec (a + b * x)) (e := m + -1) (r := (P.pow (c * I.cos
      (a + b * x)) m)⁻¹ * P.pow (c * d) m * (d * I.fn .sec (a + b * x))⁻¹) 1 (-1) hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.pow_eq_of_two_exponent_integer_shift (v := d * I.fn .sec (a + b * x)) (e := n + -1 * m) (r := P.pow
      (d * I.fn .sec (a + b * x)) n * ((P.pow (c * I.cos (a + b * x)) m)⁻¹ * P.pow (c * d) m)⁻¹) 1
      (-1) 0 H3 hm1.1
      rfl (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  refine ⟨⟨H2, hp4.1⟩, ⟨⟨H1, H2, hp1.1⟩, fun _ => FunctionHasDerivativeAt.sec L.fn H2 rfl⟩, fun ψ => ?_⟩
  refine eq_of_eq_add_mul_sub (P.pow (c * d) m * b * m * ψ) (L.fn.tan_eq_sin_mul_sec (a + b * x)) ?_
  refine eq_of_eq_add_mul_sub ((P.pow (c * d) m * b * m * I.fn .sec (a + b * x) * I.sin
      (a + b * x) * ψ) / I.cos (a + b * x)) (L.fn.cos_eq_inv_sec (a + b * x)) ?_
  have hc2 : PowerHasValue P (c * d) m _ := Mo.powerHasValue_const_mul_sq Ho1 (1) one_ne_zero (by
      first | ring1 | (field_simp <;> ring)) L.pow hn3
  have hm2 : PowerHasValue P (c * d) m (P.pow (c * d) m) := hc2.congr (by
      have hz0 : c ≠ 0 := hn1; have hz1 : d ≠ 0 := hn2; first | ring1 | (field_simp <;> ring))
  have hp5 := L.shift (v := c * d) (e := m) (r := P.pow (c * d) m) 1 0 hm2.1 rfl
      (by push_cast; ring) (by
          rw [hm2.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hx1 : P.pow (c * I.cos (a + b * x)) m ≠ 0 := (L.pow_ne H1)
  have hx2 : P.pow (c * d) m ≠ 0 := (L.pow_ne hc1.1)
  have hx3 : I.fn .sec (a + b * x) ≠ 0 := (L.fn.sec_ne_zero H2)
  generalize I.cos (a + b * x) = X1 at *
  generalize I.fn .sec (a + b * x) = X2 at *
  generalize P.pow (c * X1) m = X3 at *
  generalize P.pow (d * X2) n = X4 at *
  generalize P.pow (c * d) m = X5 at *
  generalize I.sin (a + b * x) = X6 at *
  generalize I.tan (a + b * x) = X7 at *
  field_simp
  ring

theorem rubi04_07_03Rule002FunctionTimesCosPowerTimesSecPowerRewritingNondegenerate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_03Rule002FunctionTimesCosPowerTimesSecPowerRewritingNondegenerate.heads
    rubi04_07_03Rule002FunctionTimesCosPowerTimesSecPowerRewritingNondegenerate .real :=
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_07_03Rule002FunctionTimesCosPowerTimesSecPowerRewritingNondegenerate.heads, rubi04_07_03Rule002FunctionTimesCosPowerTimesSecPowerRewriting.heads],
        fun E _ => rubi04_07_03Rule002FunctionTimesCosPowerTimesSecPowerRewritingNondegenerate_holds_of_laws (InterpretationLaws.realWithHeads E) (MonomialLaws.realWithHeads E)⟩

end

end OSR.Rubi
