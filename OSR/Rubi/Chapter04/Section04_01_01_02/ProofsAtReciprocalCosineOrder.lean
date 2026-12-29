module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_01_02.StatedRules001To038
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegerPowerShift
import OSR.Toolkit.ReductionFormula

@[expose] public section

/-! # The reduction at reciprocal cosine order

With `s = sin(e + f x)` and `Q = a + b s`, the identity
`b² (1 - s²) = (b² - a²) + 2 a Q - Q²` transfers two powers of `Q` to the
residuals. The explicit term is a primitive of the remaining cosine term.
Neither residual changes the cosine power or introduces a new varying divisor.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Replace the singular recurrence at `p = -1`, preserving the written integrand. -/
def rubi04_01_01_02Rule034CosPowerTimesPowerOfLinearInSinReductionAtReciprocalCosineOrder : CalculusRule :=
  {rubi04_01_01_02Rule034CosPowerTimesPowerOfLinearInSinReduction with
    id := rubi04_01_01_02Rule034CosPowerTimesPowerOfLinearInSinReduction.id ++ "AtReciprocalCosineOrder"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.1 Sine/4.1.1.2 (g cos)^p (a+b sin)^m.m:34"
    result := .app2 .add
      (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "g") (.var "f")) (.app2 .add (.pow (.var "b") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "a") (.int (2)))))) (.app2 .add (.var "m") (.int (1)))) (.int (-1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int (1))))) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-2)) (.var "a")) (.pow (.app2 .add (.pow (.var "b") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "a") (.int (2))))) (.int (-1)))) (.var "I1"))
        (.app2 .mul (.pow (.app2 .add (.pow (.var "b") (.int (2))) (.app2 .mul (.int (-1)) (.pow (.var "a") (.int (2))))) (.int (-1))) (.var "I2")))
    integrals :=
      [("I1", (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int (1)))))),
       ("I2", (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int (2))))))]
    conditions := [.eq (.var "p") (.int (-1)),
      .ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
      .ne (.var "f") (.int 0), .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

private theorem reciprocal_cosine_reduction {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_01_02Rule034CosPowerTimesPowerOfLinearInSinReductionAtReciprocalCosineOrder.conditions rubi04_01_01_02Rule034CosPowerTimesPowerOfLinearInSinReductionAtReciprocalCosineOrder.body rubi04_01_01_02Rule034CosPowerTimesPowerOfLinearInSinReductionAtReciprocalCosineOrder.result rubi04_01_01_02Rule034CosPowerTimesPowerOfLinearInSinReductionAtReciprocalCosineOrder.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_01_02Rule034CosPowerTimesPowerOfLinearInSinReductionAtReciprocalCosineOrder) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_01_02Rule034CosPowerTimesPowerOfLinearInSinReductionAtReciprocalCosineOrder, rubi04_01_01_02Rule034CosPowerTimesPowerOfLinearInSinReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "g" = g,
    env "m" = m, env "p" = p at *
  obtain ⟨rfl, hdet, hf, hm⟩ := hc
  have hD : b ^ 2 + -1 * a ^ 2 ≠ 0 := by
    intro h
    exact hdet (by linear_combination -h)
  obtain ⟨hC, hQ⟩ := hF
  have hz := L.pow.ne_zero _ _ hC
  have ⟨hg, hcos⟩ := mul_ne_zero_iff.1 hz
  have h1 := L.pow_shift_int hQ 1 (q := m + 1) (by push_cast; ring)
  have h2 := L.pow_shift_int hQ 2 (q := m + 2) (by push_cast; ring)
  have h1' : P.powDefined (a + b * I.sin (e + f * x)) (m + 1) ∧
      P.pow (a + b * I.sin (e + f * x)) (m + 1) = P.pow (a + b * I.sin (e + f * x)) m * (a + b * I.sin (e + f * x)) := by
    simpa using h1
  have h2' : P.powDefined (a + b * I.sin (e + f * x)) (m + 2) ∧
      P.pow (a + b * I.sin (e + f * x)) (m + 2) = P.pow (a + b * I.sin (e + f * x)) m * (a + b * I.sin (e + f * x)) ^ 2 := by
    simpa using h2
  have hpow : m + 1 + -1 = m := by ring
  have hscalar := mul_ne_zero (mul_ne_zero (mul_ne_zero hg hf) hD) hm
  simp only [h1'.1, h2'.1, hC, hD, hscalar, true_and, and_true, hpow,
    h1'.2, h2'.2, L.pow.pow_neg_one]
  have htrig := L.fn.sq (e + f * x)
  generalize P.pow (a + b * I.sin (e + f * x)) m = Y
  generalize I.sin (e + f * x) = S at *
  generalize I.cos (e + f * x) = C at *
  have hs : b ^ 2 + -1 * a ^ 2 + 2 * a * (a + b * S) - (a + b * S) ^ 2 = b ^ 2 * C ^ 2 := by
    linear_combination -b ^ 2 * htrig
  field_simp
  simp only [not_false_eq_true, true_and]
  have hd : b ^ 2 + -a ^ 2 ≠ 0 := by simpa using hD
  apply (div_eq_iff hd).2
  linear_combination -Y * hs

/-- The released strict order excludes the new primitive's only order divisor at `p = -1`. -/
theorem reciprocal_cosine_order_nonresonant_real {m p : ℝ} (hp : p = -1) (h : m + p + 2 < 0) : m + 1 ≠ 0 := by
  intro hz
  linarith

/-- The same implication for the ordered complex tests, which compare real parts. -/
theorem reciprocal_cosine_order_nonresonant_complex {m p : ℂ} (hp : p = -1)
    (h : FieldInterpretation.complex.lt (m + p + 2) 0) : m + 1 ≠ 0 := by
  have hpRe : p.re = -1 := by simpa using congrArg Complex.re hp
  have hRe : m.re + p.re + 2 < 0 := by simpa using h.2.2
  intro hz
  exact reciprocal_cosine_order_nonresonant_real hpRe hRe (by simpa using congrArg Complex.re hz)

theorem rubi04_01_01_02Rule034CosPowerTimesPowerOfLinearInSinReductionAtReciprocalCosineOrder_holds_real :
    rubi04_01_01_02Rule034CosPowerTimesPowerOfLinearInSinReductionAtReciprocalCosineOrder.HoldsForAllExponents .real :=
  reciprocal_cosine_reduction InterpretationLaws.real

theorem rubi04_01_01_02Rule034CosPowerTimesPowerOfLinearInSinReductionAtReciprocalCosineOrder_holds_complex :
    rubi04_01_01_02Rule034CosPowerTimesPowerOfLinearInSinReductionAtReciprocalCosineOrder.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| reciprocal_cosine_reduction InterpretationLaws.complex

end OSR.Rubi
