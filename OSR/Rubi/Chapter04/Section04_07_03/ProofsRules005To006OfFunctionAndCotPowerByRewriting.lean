module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_03.StatedRules001To024
public import OSR.Toolkit.MonomialPower
public import OSR.Toolkit.ReductionScale
import OSR.Toolkit.FactorReduction

@[expose] public section
noncomputable section

/-! # Rubi section 4.7.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def rubi04_07_03Rule005FunctionTimesCotPowerTimesSecPowerRewritingNondegenerate : CalculusRule := { rubi04_07_03Rule005FunctionTimesCotPowerTimesSecPowerRewriting with
  id := rubi04_07_03Rule005FunctionTimesCotPowerTimesSecPowerRewriting.id ++ "Nondegenerate"
  conditions := [.or (.int (.var "m")) (.nint (.var "n")), .or (.int (.var "m")) (.gt (.var "c")
      (.int 0))] }

noncomputable def rubi04_07_03Rule005FunctionTimesCotPowerTimesSecPowerRewritingNondegenerate.heads : List HeadSemantics := rubi04_07_03Rule005FunctionTimesCotPowerTimesSecPowerRewriting.heads

theorem rubi04_07_03Rule005FunctionTimesCotPowerTimesSecPowerRewritingNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (Mo : MonomialLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_03Rule005FunctionTimesCotPowerTimesSecPowerRewritingNondegenerate.conditions rubi04_07_03Rule005FunctionTimesCotPowerTimesSecPowerRewritingNondegenerate.body
        rubi04_07_03Rule005FunctionTimesCotPowerTimesSecPowerRewritingNondegenerate.result rubi04_07_03Rule005FunctionTimesCotPowerTimesSecPowerRewritingNondegenerate.integrals := by
  refine L.reduction_holds_of_pulled_out_factor (derivative% (InterpretationLaws.constantFactorRule rubi04_07_03Rule005FunctionTimesCotPowerTimesSecPowerRewritingNondegenerate)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rubi04_07_03Rule005FunctionTimesCotPowerTimesSecPowerRewritingNondegenerate, rubi04_07_03Rule005FunctionTimesCotPowerTimesSecPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers,
      DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at hF ⊢
  generalize env "c" = c, env "a" = a, env "b" = b, env "m" = m, env "d" = d, env "n" = n at *
  have hdu : I.ext.fnDefined "u" [x] := hF.1.1
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  obtain ⟨Ho1, Ho2⟩ := hc
  obtain ⟨⟨H1, H2⟩, H3, H4⟩ := hF
  have hl1 : P.powDefined (d * (I.cos (a + b * x))⁻¹) m := Mo.powDefined_of_powDefined_not_int L.pow H4 Ho1
  have hx1 : I.cos (a + b * x) ≠ 0 := (L.fn.sec_ne _ H3)
  have hn1 : d ≠ 0 := fun h => (L.pow.ne_zero _ _ H4) (by
    rw [show d * (I.cos (a + b * x))⁻¹ = d * (1 / I.cos (a + b * x)) by
        (generalize I.cos (a + b * x) = X2 at *; field_simp <;> ring), h, zero_mul])
  have hm1 : PowerHasValue P (d * (I.cos (a + b * x))⁻¹) m (P.pow (d * (I.cos (a + b * x))⁻¹) m) :=
      (PowerHasValue.of hl1).congr (by
      have hz0 : d ≠ 0 := hn1; have hz1 : I.cos (a + b * x) ≠ 0 :=
        (L.fn.sec_ne _ H3); first | ring1 | (field_simp <;> ring))
  have hx2 : I.sin (a + b * x) ≠ 0 := (L.fn.cot_ne _ H1)
  have hn3 : c ≠ 0 := fun h => (L.pow.ne_zero _ _ H2) (by
    rw [show c * (I.cos (a + b * x) * (I.sin (a + b * x))⁻¹) = c * (I.cos (a + b * x) / I.sin
        (a + b * x)) by
        (generalize I.cos (a + b * x) = X2 at *; generalize I.sin
          (a + b * x) = X1 at *; field_simp <;> ring), h, zero_mul])
  have hn4 : 1 / c ≠ 0 := by
    rw [show 1 / c = (1) / (c) by (field_simp <;> ring)]
    exact div_ne_zero (one_ne_zero) (hn3)
  have hc1 : PowerHasValue P (1 / c) m _ := Mo.powerHasValue_const_mul_sq Ho2 (1 / c) hn4 (by
      first | ring1 | (field_simp <;> ring)) L.pow hn3
  have hm2 : PowerHasValue P (d * (I.sin (a + b * x))⁻¹) m (P.pow (c * (I.cos (a + b * x) * (I.sin
      (a + b * x))⁻¹)) m * (P.pow (d * (I.cos (a + b * x))⁻¹) m * P.pow (1 / c) m)) := (Mo.mul
      (PowerHasValue.of H2) (Mo.mul (PowerHasValue.of hm1.1) hc1)).congr (by
      have hz0 : d ≠ 0 := hn1; have hz1 : I.cos (a + b * x) ≠ 0 :=
        (L.fn.sec_ne _ H3); have hz2 : c ≠ 0 := hn3; have hz3 : I.sin (a + b * x) ≠ 0 :=
        (L.fn.cot_ne _ H1); first | ring1 | (field_simp <;> ring))
  have hp1 := L.shift (v := d * (I.sin (a + b * x))⁻¹) (e := m) (r := P.pow (c * (I.cos
      (a + b * x) * (I.sin (a + b * x))⁻¹)) m * (P.pow (d * (I.cos (a + b * x))⁻¹) m * P.pow
      (1 / c) m)) 1 0 hm2.1 rfl
      (by push_cast; ring) (by
          rw [hm2.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := c * (I.cos (a + b * x) * (I.sin (a + b * x))⁻¹)) (e := m + -1) (r :=
      P.pow (c * (I.cos (a + b * x) * (I.sin (a + b * x))⁻¹)) m * (c * (I.cos (a + b * x) * (I.sin
      (a + b * x))⁻¹))⁻¹) 1 (-1) H2 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := d * (I.cos (a + b * x))⁻¹) (e := m + -1) (r := P.pow (d * (I.cos
      (a + b * x))⁻¹) m * (d * (I.cos (a + b * x))⁻¹)⁻¹) 1 (-1) hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := d * (I.sin (a + b * x))⁻¹) (e := m + -1) (r := P.pow (c * (I.cos
      (a + b * x) * (I.sin (a + b * x))⁻¹)) m * (P.pow (d * (I.cos (a + b * x))⁻¹) m * P.pow
      (1 / c) m) * (d * (I.sin (a + b * x))⁻¹)⁻¹) 1 (-1) hm2.1 rfl
      (by push_cast; ring) (by
          rw [hm2.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.pow_eq_of_two_exponent_integer_shift (v := d * (I.cos (a + b * x))⁻¹) (e := m + -1 * n) (r := P.pow (d * (I.cos
      (a + b * x))⁻¹) m * (P.pow (d * (I.cos (a + b * x))⁻¹) n)⁻¹) 1 (-1) 0 hm1.1 H4
      rfl (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  refine ⟨⟨⟨(L.fn.csc_of _ (L.fn.cot_ne _ H1)), hp1.1⟩, ⟨H3, hp5.1⟩, mul_ne_zero ((L.pow_ne hl1))
      (inv_ne_zero ((L.pow_ne H4)))⟩, ⟨⟨⟨⟨H1, H2⟩, H3, hm1.1⟩, ⟨(L.fn.csc_of _ (L.fn.cot_ne _ H1)),
      hp1.1⟩, mul_ne_zero ((L.pow_ne H2)) (mul_ne_zero ((L.pow_ne hl1)) ((L.pow_ne hc1.1)))⟩,
      ⟨fun _ => FunctionHasDerivativeAt.cot L.fn H1 rfl, fun _ => FunctionHasDerivativeAt.sec L.fn H3 rfl⟩,
      fun _ => FunctionHasDerivativeAt.csc L.fn (L.fn.csc_of _ (L.fn.cot_ne _ H1)) rfl⟩, fun ψ => ?_⟩
  have hc2 : PowerHasValue P (1 / c) m _ := Mo.powerHasValue_const_mul_sq Ho2 (1 / c) hn4 (by
      first | ring1 | (field_simp <;> ring)) L.pow hn3
  have hm3 : PowerHasValue P (1 / c) m (P.pow (1 / c) m) := hc2.congr (by
      have hz0 : c ≠ 0 := hn3; first | ring1 | (field_simp <;> ring))
  have hp6 := L.shift (v := 1 / c) (e := m) (r := P.pow (1 / c) m) 1 0 hm3.1 rfl
      (by push_cast; ring) (by
          rw [hm3.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hx3 : P.pow (1 / c) m ≠ 0 := (L.pow_ne hc1.1)
  have hx4 : P.pow (c * (I.cos (a + b * x) * (I.sin (a + b * x))⁻¹)) m ≠ 0 := (L.pow_ne H2)
  have hx5 : P.pow (d * (I.cos (a + b * x))⁻¹) m ≠ 0 := (L.pow_ne hl1)
  have hx6 : P.pow (d * (I.cos (a + b * x))⁻¹) n ≠ 0 := (L.pow_ne H4)
  generalize I.sin (a + b * x) = X1 at *
  generalize I.cos (a + b * x) = X2 at *
  generalize P.pow (c * (X2 * X1⁻¹)) m = X3 at *
  generalize P.pow (d * X2⁻¹) n = X4 at *
  generalize P.pow (d * X2⁻¹) m = X5 at *
  generalize P.pow (1 / c) m = X6 at *
  field_simp
  ring

theorem rubi04_07_03Rule005FunctionTimesCotPowerTimesSecPowerRewritingNondegenerate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_03Rule005FunctionTimesCotPowerTimesSecPowerRewritingNondegenerate.heads
    rubi04_07_03Rule005FunctionTimesCotPowerTimesSecPowerRewritingNondegenerate .real :=
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_07_03Rule005FunctionTimesCotPowerTimesSecPowerRewritingNondegenerate.heads, rubi04_07_03Rule005FunctionTimesCotPowerTimesSecPowerRewriting.heads],
        fun E _ => rubi04_07_03Rule005FunctionTimesCotPowerTimesSecPowerRewritingNondegenerate_holds_of_laws (InterpretationLaws.realWithHeads E) (MonomialLaws.realWithHeads E)⟩

def rubi04_07_03Rule006FunctionTimesCotPowerTimesCscPowerRewritingNondegenerate : CalculusRule := { rubi04_07_03Rule006FunctionTimesCotPowerTimesCscPowerRewriting with
  id := rubi04_07_03Rule006FunctionTimesCotPowerTimesCscPowerRewriting.id ++ "Nondegenerate"
  conditions := [.or (.int (.var "m")) (.gt (.var "c") (.int 0)), .or (.int (.var "m")) (.nint
      (.var "n"))] }

noncomputable def rubi04_07_03Rule006FunctionTimesCotPowerTimesCscPowerRewritingNondegenerate.heads : List HeadSemantics := rubi04_07_03Rule006FunctionTimesCotPowerTimesCscPowerRewriting.heads

theorem rubi04_07_03Rule006FunctionTimesCotPowerTimesCscPowerRewritingNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (S : PositiveScaleLaws I P)
    (Mo : MonomialLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_03Rule006FunctionTimesCotPowerTimesCscPowerRewritingNondegenerate.conditions rubi04_07_03Rule006FunctionTimesCotPowerTimesCscPowerRewritingNondegenerate.body
        rubi04_07_03Rule006FunctionTimesCotPowerTimesCscPowerRewritingNondegenerate.result rubi04_07_03Rule006FunctionTimesCotPowerTimesCscPowerRewritingNondegenerate.integrals := by
  refine L.reduction_holds_of_pulled_out_factor (derivative% (InterpretationLaws.constantFactorRule rubi04_07_03Rule006FunctionTimesCotPowerTimesCscPowerRewritingNondegenerate)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rubi04_07_03Rule006FunctionTimesCotPowerTimesCscPowerRewritingNondegenerate, rubi04_07_03Rule006FunctionTimesCotPowerTimesCscPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers,
      DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at hF ⊢
  generalize env "c" = c, env "a" = a, env "b" = b, env "m" = m, env "d" = d, env "n" = n at *
  have hdu : I.ext.fnDefined "u" [x] := hF.1.1
  simp only [hdu, true_and, and_true] at hc hF ⊢
  generalize I.ext.fn "u" [x] = u at *
  obtain ⟨Ho1, Ho2⟩ := hc
  obtain ⟨⟨H1, H2⟩, H3, H4⟩ := hF
  have hl1 : P.powDefined (d * (I.sin (a + b * x))⁻¹) m := Mo.powDefined_of_powDefined_not_int L.pow H4 Ho2
  have hx1 : I.sin (a + b * x) ≠ 0 := (L.fn.cot_ne _ H1)
  have hn1 : c ≠ 0 := fun h => (L.pow.ne_zero _ _ H2) (by
    rw [show c * (I.cos (a + b * x) * (I.sin (a + b * x))⁻¹) = c * (I.cos (a + b * x) / I.sin
        (a + b * x)) by
        (generalize I.cos (a + b * x) = X2 at *; generalize I.sin
          (a + b * x) = X1 at *; field_simp <;> ring), h, zero_mul])
  have hc1 : PowerHasValue P (c) m _ := Mo.powerHasValue_const_mul_sq Ho1 (1) one_ne_zero (by
      first | ring1 | (field_simp <;> ring)) L.pow hn1
  have hn3 : d ≠ 0 := fun h => (L.pow.ne_zero _ _ H4) (by
    rw [show d * (I.sin (a + b * x))⁻¹ = d * (1 / I.sin (a + b * x)) by
        (generalize I.sin (a + b * x) = X1 at *; field_simp <;> ring), h, zero_mul])
  have hn5 : I.cos (a + b * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H2) (by
    rw [show c * (I.cos (a + b * x) * (I.sin (a + b * x))⁻¹) = I.cos (a + b * x) * (c / I.sin
        (a + b * x)) by
        (generalize I.cos (a + b * x) = X2 at *; generalize I.sin
          (a + b * x) = X1 at *; field_simp <;> ring), h, zero_mul])
  have hm1 : PowerHasValue P (d * (I.cos (a + b * x))⁻¹) m ((P.pow (c * (I.cos (a + b * x) * (I.sin
      (a + b * x))⁻¹)) m)⁻¹ * (P.pow (d * (I.sin (a + b * x))⁻¹) m * P.pow c m)) := (Mo.mul (Mo.inv
      (PowerHasValue.of H2)) (Mo.mul (PowerHasValue.of hl1) hc1)).congr (by
      have hz0 : I.sin (a + b * x) ≠ 0 := (L.fn.cot_ne _ H1); have hz1 : d ≠ 0 :=
        hn3; have hz2 : I.cos (a + b * x) ≠ 0 := hn5; have hz3 : c ≠ 0 := hn1; first | ring1 |
        (field_simp <;> ring))
  have hp1 := L.shift (v := d * (I.cos (a + b * x))⁻¹) (e := m) (r := (P.pow (c * (I.cos
      (a + b * x) * (I.sin (a + b * x))⁻¹)) m)⁻¹ * (P.pow (d * (I.sin
      (a + b * x))⁻¹) m * P.pow c m)) 1 0 hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := c * (I.cos (a + b * x) * (I.sin (a + b * x))⁻¹)) (e := m + -1) (r :=
      P.pow (c * (I.cos (a + b * x) * (I.sin (a + b * x))⁻¹)) m * (c * (I.cos (a + b * x) * (I.sin
      (a + b * x))⁻¹))⁻¹) 1 (-1) H2 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := d * (I.cos (a + b * x))⁻¹) (e := m + -1) (r := (P.pow (c * (I.cos
      (a + b * x) * (I.sin (a + b * x))⁻¹)) m)⁻¹ * (P.pow (d * (I.sin
      (a + b * x))⁻¹) m * P.pow c m) * (d * (I.cos (a + b * x))⁻¹)⁻¹) 1 (-1) hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := d * (I.sin (a + b * x))⁻¹) (e := m + -1) (r := P.pow (d * (I.sin
      (a + b * x))⁻¹) m * (d * (I.sin (a + b * x))⁻¹)⁻¹) 1 (-1) hl1 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp5 := L.pow_eq_of_two_exponent_integer_shift (v := d * (I.sin (a + b * x))⁻¹) (e := m + n) (r := P.pow (d * (I.sin
      (a + b * x))⁻¹) n * P.pow (d * (I.sin (a + b * x))⁻¹) m) 1 1 0 H4 hl1
      rfl (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  refine ⟨⟨⟨H3, hp5.1⟩, ⟨(L.fn.sec_of _ hn5), hp1.1⟩, mul_ne_zero (inv_ne_zero ((L.pow_ne H2)))
      (mul_ne_zero ((L.pow_ne hl1)) ((L.pow_ne hc1.1)))⟩, ⟨⟨⟨⟨H1, H2⟩, (L.fn.sec_of _ hn5), hp1.1⟩,
      ⟨H3, hl1⟩, (L.pow_ne hl1)⟩, ⟨fun _ => FunctionHasDerivativeAt.cot L.fn H1 rfl, fun _ => FunctionHasDerivativeAt.sec L.fn
      (L.fn.sec_of _ hn5) rfl⟩, fun _ => FunctionHasDerivativeAt.csc L.fn H3 rfl⟩, fun ψ => ?_⟩
  have hsd1 := S.scale (c) (c * (I.cos (a + b * x) * (I.sin (a + b * x))⁻¹)) _ Ho1 hn1 H2
  have hsc1 := L.alg.mul_base _ _ _ Ho1 hsd1 H2
  have hx2 : P.pow (c * (I.cos (a + b * x) * (I.sin (a + b * x))⁻¹)) m ≠ 0 := (L.pow_ne H2)
  have hx3 : P.pow c m ≠ 0 := (L.pow_ne hc1.1)
  have hx4 : P.pow (d * (I.sin (a + b * x))⁻¹) m ≠ 0 := (L.pow_ne hl1)
  generalize I.sin (a + b * x) = X1 at *
  generalize I.cos (a + b * x) = X2 at *
  generalize P.pow (c * (X2 * X1⁻¹)) m = X3 at *
  generalize P.pow (d * X1⁻¹) n = X4 at *
  generalize P.pow (d * X1⁻¹) m = X5 at *
  generalize P.pow c m = X6 at *
  generalize X6 = X7 at *
  field_simp
  ring

theorem rubi04_07_03Rule006FunctionTimesCotPowerTimesCscPowerRewritingNondegenerate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_03Rule006FunctionTimesCotPowerTimesCscPowerRewritingNondegenerate.heads
    rubi04_07_03Rule006FunctionTimesCotPowerTimesCscPowerRewritingNondegenerate .real :=
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_07_03Rule006FunctionTimesCotPowerTimesCscPowerRewritingNondegenerate.heads, rubi04_07_03Rule006FunctionTimesCotPowerTimesCscPowerRewriting.heads],
        fun E _ => rubi04_07_03Rule006FunctionTimesCotPowerTimesCscPowerRewritingNondegenerate_holds_of_laws (InterpretationLaws.realWithHeads E) (.realWithHeads E)
        (MonomialLaws.realWithHeads E)⟩

end

end OSR.Rubi
