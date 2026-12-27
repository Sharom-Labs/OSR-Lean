module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_07_07.StatedRules001To040
public import OSR.Toolkit.ExponentialBase
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.ExponentialBases
import OSR.Toolkit.ReductionExponent
import OSR.Toolkit.ReductionScale

@[expose] public section
noncomputable section

/-! # Rubi section 6.7.7: proofs (core v2 layout, docs/core-v2.md) -/

/-! ## Rules proved by a record with the same or weaker conditions -/

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `rubi06_07_07Rule013ExpTimesSechPowerReduction` where the denominator of the result is not zero. -/
def rubi06_07_07Rule013ExpTimesSechPowerReductionNondegenerate : CalculusRule := {rubi06_07_07Rule013ExpTimesSechPowerReduction with
  id := rubi06_07_07Rule013ExpTimesSechPowerReduction.id ++ "Nondegenerate"
  conditions := rubi06_07_07Rule013ExpTimesSechPowerReduction.conditions ++ [.ne (.app2 .add (.app2 .mul (.pow (.var "e") (.int 2)) (.pow
      (.var "n") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b")
      (.int 2))) (.pow (.var "c") (.int 2))) (.pow (.app1 .ln (.var "F")) (.int 2)))) (.int 0)]}

theorem rubi06_07_07Rule013ExpTimesSechPowerReductionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (K : ExponentialBaseLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_07Rule013ExpTimesSechPowerReductionNondegenerate.conditions rubi06_07_07Rule013ExpTimesSechPowerReductionNondegenerate.body
        rubi06_07_07Rule013ExpTimesSechPowerReductionNondegenerate.result rubi06_07_07Rule013ExpTimesSechPowerReductionNondegenerate.integrals := by
  refine L.reduction_holds_with_exponentials (derivative% rubi06_07_07Rule013ExpTimesSechPowerReductionNondegenerate) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi06_07_07Rule013ExpTimesSechPowerReductionNondegenerate, rubi06_07_07Rule013ExpTimesSechPowerReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
    TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm, IsDifferentiableExponentialTerm] at hc hF hN ⊢
  generalize env "F" = F, env "c" = c, env "a" = a, env "b" = b, env "d" = d, env "e" = e,
      env "n" = n at *
  obtain ⟨⟨H1, H2⟩, Ho1, H3, H4, H5, H6, ⟨H7, hd⟩⟩ := hc
  obtain ⟨H11, H12, H13⟩ := hF
  have H8 : I.ln F * b * c + -1 * e
      * n ≠ 0 := fun h => hd (by linear_combination (-(b * c * I.ln F + e * n)) * h)
  have H10 : b * c * I.ln F + e
      * n ≠ 0 := fun h => hd (by linear_combination (-(b * c * I.ln F - e * n)) * h)
  have hp1 := L.shift (v := I.fn .sech (d + e * x)) (e := n + 1) (r := P.pow (I.fn .sech (d + e
      * x)) n * I.fn .sech (d + e * x)) 1 1 H13 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := I.fn .sech (d + e * x)) (e := n + -1) (r := P.pow (I.fn .sech (d + e
      * x)) n * (I.fn .sech (d + e * x))⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := I.fn .sech (d + e
      * x)) (e := n + 1 + -1) (r := P.pow (I.fn .sech (d + e * x)) n) 1 0 H13 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := I.fn .sech (d + e * x)) (e := n + 2) (r := P.pow (I.fn .sech (d + e
      * x)) n * I.fn .sech (d + e * x) ^ 2) 1 2 H13 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn1 : b * c ≠ 0 := by
    rw [show b * c = b * c by ring]
    exact mul_ne_zero (H4) (H3)
  obtain ⟨hb1, hb1p⟩ := K.defined F (a * c) (b * c) 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (P.powDefined _) (by ring)) hv.1) (Or.inl hn1)
  have hn2 : b * c * I.ln F - e * n ≠ 0 := fun h => H8 (by linear_combination h)
  have hn3 : e ^ 2 * n ^ 2 + -1 * b ^ 2 * c ^ 2 * I.ln F ^ 2 ≠ 0 := by
    rw [show e ^ 2 * n ^ 2 + -1 * b ^ 2 * c ^ 2 * I.ln F ^ 2 = (-1) * (b * c * I.ln F - e * n)
        * (b * c * I.ln F + e * n) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn2)) (H10)
  refine ⟨⟨H11, H12, hp4.1⟩, ⟨⟨⟨⟨⟨⟨hb1, H11⟩, H12, H13⟩, hb1, hn3⟩, ⟨⟨H11, H12, hp1.1⟩,
      L.sinh_defined _⟩, hb1, hn3⟩, hb1, hn3⟩, ⟨⟨⟨⟨fun h => absurd h (by decide),
      fun _ => FunctionHasDerivativeAt.sech L.fn H12 rfl⟩, fun h => absurd h (by decide)⟩,
      fun _ => FunctionHasDerivativeAt.sech L.fn H12 rfl, fun h => absurd h (by decide)⟩,
      fun h => absurd h (by decide)⟩, ⟨⟨⟨fun _ => ⟨rfl, hb1, hb1p⟩, fun h => absurd h (by decide)⟩,
      ⟨⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩,
      ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩,
      fun h => absurd h (by decide)⟩, fun h => absurd h (by decide)⟩, ⟨fun _ => ⟨rfl, hb1, hb1p⟩,
      fun h => absurd h (by decide)⟩, ⟨⟨fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩, ⟨fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩, fun h => absurd h (by decide)⟩,
      fun h => absurd h (by decide)⟩, fun h => absurd h (by decide),
      ⟨⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩,
      ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩,
      fun h => absurd h (by decide)⟩, fun h => absurd h (by decide)⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow F (c * (a + b * x)) * P.pow (I.fn .sech (d + e * x)) n * e * n
      * (b * c * I.ln F + e * n * I.fn .sech (d + e * x) * I.fn .sinh (d + e * x) + e
      * I.fn .sech (d + e * x) * I.fn .sinh (d + e * x)))) / ((b * c * I.ln F - e * n) * (b * c
      * I.ln F + e * n))) (tanh_eq_sinh_mul_sech L.fn (d + e * x)) ?_
  refine eq_of_eq_add_mul_sub ((P.pow F (c * (a + b * x)) * P.pow (I.fn .sech (d + e * x)) n * e ^ 2
      * n * I.fn .sech (d + e * x)) / ((b * c * I.ln F - e * n) * (b * c * I.ln F + e
      * n))) (cosh_eq_inv_sech L.fn (d + e * x)) ?_
  refine eq_of_eq_add_mul_sub ((-(P.pow F (c * (a + b * x)) * P.pow (I.fn .sech (d + e * x)) n * e ^ 2
      * n * I.fn .sech (d + e * x) ^ 2 * (n + 1))) / ((b * c * I.ln F - e * n) * (b * c
      * I.ln F + e * n))) (sinh_sq_eq_inv_sech_sq_sub_one L.fn (d + e * x)) ?_
  have hx1 : I.fn .sech (d + e * x) ≠ 0 := (L.pow.ne_zero _ _ H13)
  have hn4 : b * c * I.ln F - e * n ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize I.ln F = X1 at *
  generalize I.fn .sech (d + e * x) = X2 at *
  generalize P.pow X2 n = X3 at *
  generalize P.pow F (c * (a + b * x)) = X4 at *
  generalize I.fn .tanh (d + e * x) = X5 at *
  generalize I.fn .sinh (d + e * x) = X6 at *
  generalize I.fn .cosh (d + e * x) = X7 at *
  generalize eD1 : e ^ 2 * n ^ 2 + -1 * b ^ 2 * c ^ 2 * X1 ^ 2 = D1 at *
  generalize eD2 : b * c * X1 - e * n = D2 at *
  generalize eD3 : b * c * X1 + e * n = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi06_07_07Rule013ExpTimesSechPowerReductionNondegenerate_holds_real : rubi06_07_07Rule013ExpTimesSechPowerReductionNondegenerate.HoldsForAllExponents .real :=
    rubi06_07_07Rule013ExpTimesSechPowerReductionNondegenerate_holds_of_laws InterpretationLaws.real (.real .none)

theorem rubi06_07_07Rule013ExpTimesSechPowerReductionNondegenerate_holds_complex : rubi06_07_07Rule013ExpTimesSechPowerReductionNondegenerate.HoldsForAllExponents .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["F"] ["c"] (by decide) <|
    rubi06_07_07Rule013ExpTimesSechPowerReductionNondegenerate_holds_of_laws InterpretationLaws.complex (.complex .none)

/-- `rubi06_07_07Rule014ExpTimesCschPowerReduction` where the denominator of the result is not zero. -/
def rubi06_07_07Rule014ExpTimesCschPowerReductionNondegenerate : CalculusRule := {rubi06_07_07Rule014ExpTimesCschPowerReduction with
  id := rubi06_07_07Rule014ExpTimesCschPowerReduction.id ++ "Nondegenerate"
  conditions := rubi06_07_07Rule014ExpTimesCschPowerReduction.conditions ++ [.ne (.app2 .add (.app2 .mul (.pow (.var "e") (.int 2)) (.pow
      (.var "n") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b")
      (.int 2))) (.pow (.var "c") (.int 2))) (.pow (.app1 .ln (.var "F")) (.int 2)))) (.int 0)]}

theorem rubi06_07_07Rule014ExpTimesCschPowerReductionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (K : ExponentialBaseLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_07Rule014ExpTimesCschPowerReductionNondegenerate.conditions rubi06_07_07Rule014ExpTimesCschPowerReductionNondegenerate.body
        rubi06_07_07Rule014ExpTimesCschPowerReductionNondegenerate.result rubi06_07_07Rule014ExpTimesCschPowerReductionNondegenerate.integrals := by
  refine L.reduction_holds_with_exponentials (derivative% rubi06_07_07Rule014ExpTimesCschPowerReductionNondegenerate) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi06_07_07Rule014ExpTimesCschPowerReductionNondegenerate, rubi06_07_07Rule014ExpTimesCschPowerReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
    TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm, IsDifferentiableExponentialTerm] at hc hF hN ⊢
  generalize env "F" = F, env "c" = c, env "a" = a, env "b" = b, env "d" = d, env "e" = e,
      env "n" = n at *
  obtain ⟨⟨H1, H2⟩, Ho1, H3, H4, H5, H6, ⟨H7, hd⟩⟩ := hc
  obtain ⟨H11, H12, H13⟩ := hF
  have H8 : I.ln F * b * c + -1 * e
      * n ≠ 0 := fun h => hd (by linear_combination (-(b * c * I.ln F + e * n)) * h)
  have H10 : b * c * I.ln F + e
      * n ≠ 0 := fun h => hd (by linear_combination (-(b * c * I.ln F - e * n)) * h)
  have hp1 := L.shift (v := I.fn .csch (d + e * x)) (e := n + 1) (r := P.pow (I.fn .csch (d + e
      * x)) n * I.fn .csch (d + e * x)) 1 1 H13 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := I.fn .csch (d + e * x)) (e := n + -1) (r := P.pow (I.fn .csch (d + e
      * x)) n * (I.fn .csch (d + e * x))⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := I.fn .csch (d + e
      * x)) (e := n + 1 + -1) (r := P.pow (I.fn .csch (d + e * x)) n) 1 0 H13 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := I.fn .csch (d + e * x)) (e := n + 2) (r := P.pow (I.fn .csch (d + e
      * x)) n * I.fn .csch (d + e * x) ^ 2) 1 2 H13 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn1 : b * c ≠ 0 := by
    rw [show b * c = b * c by ring]
    exact mul_ne_zero (H4) (H3)
  obtain ⟨hb1, hb1p⟩ := K.defined F (a * c) (b * c) 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (P.powDefined _) (by ring)) hv.1) (Or.inl hn1)
  have hn2 : b * c * I.ln F - e * n ≠ 0 := fun h => H8 (by linear_combination h)
  have hn3 : e ^ 2 * n ^ 2 + -1 * b ^ 2 * c ^ 2 * I.ln F ^ 2 ≠ 0 := by
    rw [show e ^ 2 * n ^ 2 + -1 * b ^ 2 * c ^ 2 * I.ln F ^ 2 = (-1) * (b * c * I.ln F - e * n)
        * (b * c * I.ln F + e * n) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn2)) (H10)
  refine ⟨⟨H11, H12, hp4.1⟩, ⟨⟨⟨⟨⟨⟨hb1, H11⟩, H12, H13⟩, hb1, hn3⟩, ⟨⟨H11, H12, hp1.1⟩,
      L.cosh_defined _⟩, hb1, hn3⟩, hb1, hn3⟩, ⟨⟨⟨⟨fun h => absurd h (by decide),
      fun _ => FunctionHasDerivativeAt.csch L.fn H12 rfl⟩, fun h => absurd h (by decide)⟩,
      fun _ => FunctionHasDerivativeAt.csch L.fn H12 rfl, fun h => absurd h (by decide)⟩,
      fun h => absurd h (by decide)⟩, ⟨⟨⟨fun _ => ⟨rfl, hb1, hb1p⟩, fun h => absurd h (by decide)⟩,
      ⟨⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩,
      ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩,
      fun h => absurd h (by decide)⟩, fun h => absurd h (by decide)⟩, ⟨fun _ => ⟨rfl, hb1, hb1p⟩,
      fun h => absurd h (by decide)⟩, ⟨⟨fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩, ⟨fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩, fun h => absurd h (by decide)⟩,
      fun h => absurd h (by decide)⟩, fun h => absurd h (by decide),
      ⟨⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩,
      ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩,
      fun h => absurd h (by decide)⟩, fun h => absurd h (by decide)⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow F (c * (a + b * x)) * P.pow (I.fn .csch (d + e * x)) n * e * n
      * (b * c * I.ln F + I.fn .cosh (d + e * x) * I.fn .csch (d + e * x) * e
      * n + I.fn .cosh (d + e * x) * I.fn .csch (d + e * x) * e))) / ((b * c * I.ln F - e * n)
      * (b * c * I.ln F + e * n))) (coth_eq_cosh_mul_csch L.fn (d + e * x)) ?_
  refine eq_of_eq_add_mul_sub ((P.pow F (c * (a + b * x)) * P.pow (I.fn .csch (d + e * x)) n
      * I.fn .csch (d + e * x) * e ^ 2 * n) / ((b * c * I.ln F - e * n) * (b * c * I.ln F + e
      * n))) (sinh_eq_inv_csch L.fn (d + e * x)) ?_
  refine eq_of_eq_add_mul_sub ((-(P.pow F (c * (a + b * x)) * P.pow (I.fn .csch (d + e * x)) n
      * I.fn .csch (d + e * x) ^ 2 * e ^ 2 * n * (n + 1))) / ((b * c * I.ln F - e * n) * (b * c
      * I.ln F + e * n))) (cosh_sq_eq_one_add_inv_csch_sq L.fn (d + e * x)) ?_
  have hx1 : I.fn .csch (d + e * x) ≠ 0 := (L.pow.ne_zero _ _ H13)
  have hn4 : b * c * I.ln F - e * n ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize I.ln F = X1 at *
  generalize I.fn .csch (d + e * x) = X2 at *
  generalize P.pow X2 n = X3 at *
  generalize P.pow F (c * (a + b * x)) = X4 at *
  generalize I.fn .coth (d + e * x) = X5 at *
  generalize I.fn .cosh (d + e * x) = X6 at *
  generalize I.fn .sinh (d + e * x) = X7 at *
  generalize eD1 : e ^ 2 * n ^ 2 + -1 * b ^ 2 * c ^ 2 * X1 ^ 2 = D1 at *
  generalize eD2 : b * c * X1 - e * n = D2 at *
  generalize eD3 : b * c * X1 + e * n = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi06_07_07Rule014ExpTimesCschPowerReductionNondegenerate_holds_real : rubi06_07_07Rule014ExpTimesCschPowerReductionNondegenerate.HoldsForAllExponents .real :=
    rubi06_07_07Rule014ExpTimesCschPowerReductionNondegenerate_holds_of_laws InterpretationLaws.real (.real .none)

theorem rubi06_07_07Rule014ExpTimesCschPowerReductionNondegenerate_holds_complex : rubi06_07_07Rule014ExpTimesCschPowerReductionNondegenerate.HoldsForAllExponents .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["F"] ["c"] (by decide) <|
    rubi06_07_07Rule014ExpTimesCschPowerReductionNondegenerate_holds_of_laws InterpretationLaws.complex (.complex .none)

end

end OSR.Rubi
