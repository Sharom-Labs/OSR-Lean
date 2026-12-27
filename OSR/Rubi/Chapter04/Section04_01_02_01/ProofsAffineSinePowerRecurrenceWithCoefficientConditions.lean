module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_02_01.StatedRules001To013OfTwoPowersOfLinearInSin
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! # Affine sine power recurrence with coefficient conditions -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The order-raising recurrence, with the coefficients of its residual required to vanish. -/
def rubi04_01_02_01Rule010TwoPowersOfLinearInSinReductionWithDenominatorConditions : CalculusRule := { rubi04_01_02_01Rule010TwoPowersOfLinearInSinReduction with
  id := "integration.rubi04_01_02_01Rule010TwoPowersOfLinearInSinReductionWithDenominatorConditions"
  conditions := [.ne (.var "a") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1)) (.int 0),
    .eq (.app2 .mul (.app2 .mul (.var "n") (.var "b")) (.app2 .add (.app2 .mul (.var "a") (.var "d")) (.app2 .mul (.var "b") (.var "c")))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "d") (.app2 .mul (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "m"))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.var "b")) (.app2 .add (.app2 .mul (.var "a") (.var "c")) (.app2 .mul (.var "b") (.var "d"))))) (.int 0),
    .eq (.app2 .mul (.var "c") (.app2 .mul (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.var "m"))))) (.int 0)] }

theorem rubi04_01_02_01Rule010TwoPowersOfLinearInSinReductionWithDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_01Rule010TwoPowersOfLinearInSinReductionWithDenominatorConditions.conditions rubi04_01_02_01Rule010TwoPowersOfLinearInSinReductionWithDenominatorConditions.body rubi04_01_02_01Rule010TwoPowersOfLinearInSinReductionWithDenominatorConditions.result rubi04_01_02_01Rule010TwoPowersOfLinearInSinReductionWithDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_02_01Rule010TwoPowersOfLinearInSinReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_02_01Rule010TwoPowersOfLinearInSinReductionWithDenominatorConditions, rubi04_01_02_01Rule010TwoPowersOfLinearInSinReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c,
      env "d" = d, env "n" = n at *
  obtain ⟨ha, hf, hm, hqc, hqs, hq0⟩ := hc
  obtain ⟨H9, H10⟩ := hF
  have hp1 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + -1) (r := P.pow
      (a + b * I.sin (e + f * x)) (m) * (a + b * I.sin (e + f * x))⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := c + d * I.sin (e + f * x)) (e := n + -1) (r := P.pow
      (c + d * I.sin (e + f * x)) n * (c + d * I.sin (e + f * x))⁻¹) 1
      (-1) H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + 1) (r := P.pow
      (a + b * I.sin (e + f * x)) (m) * (a + b * I.sin (e + f * x))) 1 1 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  have hn2 := mul_ne_zero (mul_ne_zero ha hf) hm
  have hn3 := mul_ne_zero ha hm
  refine ⟨⟨hp3.1, H10⟩, ⟨⟨⟨H9, H10⟩, hn2⟩, hn3⟩, ?_⟩
  have hcos := L.fn.cos_sq_eq (e + f * x)
  have hx1 := L.pow.ne_zero _ _ H9
  have hx2 := L.pow.ne_zero _ _ H10
  generalize I.sin (e + f * x) = S at *
  generalize I.cos (e + f * x) = C at *
  generalize P.pow (a + b * S) m = U at *
  generalize P.pow (c + d * S) n = V at *
  refine eq_of_eq_add_mul_sub (b * U * V * (m * b * (c + d * S) + n * d * (a + b * S)) /
    (a * (2 * m + 1) * (a + b * S) * (c + d * S))) hcos ?_
  generalize eD1 : a + b * S = D1 at *
  generalize eD2 : c + d * S = D2 at *
  generalize eD3 : 2 * m + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  linear_combination U * V * ((S ^ 2 + 1) * hqc + S * hqs + hq0)

theorem rubi04_01_02_01Rule010TwoPowersOfLinearInSinReductionWithDenominatorConditions_holds_real : rubi04_01_02_01Rule010TwoPowersOfLinearInSinReductionWithDenominatorConditions.HoldsForAllExponents .real := rubi04_01_02_01Rule010TwoPowersOfLinearInSinReductionWithDenominatorConditions_holds_of_laws InterpretationLaws.real

theorem rubi04_01_02_01Rule010TwoPowersOfLinearInSinReductionWithDenominatorConditions_holds_complex : rubi04_01_02_01Rule010TwoPowersOfLinearInSinReductionWithDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_02_01Rule010TwoPowersOfLinearInSinReductionWithDenominatorConditions_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
