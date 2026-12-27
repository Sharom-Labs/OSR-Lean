module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_03_01.StatedRules002To013WithPowersOfLinearInSin
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.3.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_03_01Rule010TwoPowersOfLinearInSinTimesLinearInSinReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_03_01Rule010TwoPowersOfLinearInSinTimesLinearInSinReduction.conditions rubi04_01_03_01Rule010TwoPowersOfLinearInSinTimesLinearInSinReduction.body rubi04_01_03_01Rule010TwoPowersOfLinearInSinTimesLinearInSinReduction.result rubi04_01_03_01Rule010TwoPowersOfLinearInSinTimesLinearInSinReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_03_01Rule010TwoPowersOfLinearInSinTimesLinearInSinReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_03_01Rule010TwoPowersOfLinearInSinTimesLinearInSinReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c,
      env "d" = d, env "n" = n, env "A" = A, env "B" = B at *
  obtain ⟨H1, hq1, H2, Ho1, Ho2, ⟨k1, hi1⟩, -, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain rfl : m = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  have hv1 : a * d + b * c ≠ 0 := fun h => mul_ne_zero (pow_ne_zero 2 H4) H2 (by
      linear_combination (b * c - a * d) * h + d ^ 2 * hq1)
  obtain ⟨H9, H10⟩ := hF
  have hp1 := L.shift (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜) / 2 + -1 * 1) (r := P.pow
      (a + b * I.sin (e + f * x)) ((k1 : 𝕜) / 2) * (a + b * I.sin (e + f * x))⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := c + d * I.sin (e + f * x)) (e := n + 1) (r := P.pow (c + d * I.sin
      (e + f * x)) n * (c + d * I.sin (e + f * x))) 1 1 H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜) / 2 + -1 * 1 + -1) (r :=
      P.pow (a + b * I.sin (e + f * x)) ((k1 : 𝕜) / 2) * ((a + b * I.sin (e + f * x)) ^ 2)⁻¹) 1
      (-2) H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := c + d * I.sin (e + f * x)) (e := n + 1 + -1) (r := P.pow (c + d * I.sin
      (e + f * x)) n) 1 0 H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn1 : n + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho2 Ho2
      (by push_cast; linear_combination -h)
  have hn2 : d * f * (n + 1) * (b * c + a * d) ≠ 0 := by
    rw [show d * f * (n + 1) * (b * c + a * d) = (n + 1) * d * f * (a * d + b * c) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hn1) (H7)) (H5)) (hv1)
  have hn3 : d * (n + 1) * (b * c + a * d) ≠ 0 := by
    rw [show d * (n + 1) * (b * c + a * d) = (n + 1) * d * (a * d + b * c) by ring]
    exact mul_ne_zero (mul_ne_zero (hn1) (H7)) (hv1)
  refine ⟨⟨hp1.1, hp2.1⟩, ⟨⟨⟨hp1.1, hp2.1⟩, hn2⟩, hn3⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.sin (e + f * x)) ((k1 : 𝕜) / 2) * P.pow (c + d * I.sin
      (e + f * x)) n * b ^ 2 * (-(A * d) + B * c) * (2 * a * d * n + 2 * a * d + b * c *
      (k1 : 𝕜) - 2 * b * c + 2 * b * d * n * I.sin (e + f * x) + b * d * I.sin (e + f * x) *
      (k1 : 𝕜)))) / (2 * d * (n + 1) * (a + b * I.sin (e + f * x)) ^ 2 * (a * d + b * c)))
      (L.fn.cos_sq_eq (e + f * x)) ?_
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.sin (e + f * x)) ((k1 : 𝕜) / 2) * P.pow (c + d * I.sin
      (e + f * x)) n * (2 * A * a * d ^ 2 * n + 2 * A * a * d ^ 2 + A * b * c * d *
      (k1 : 𝕜) - 2 * A * b * c * d + 2 * A * b * d ^ 2 * n * I.sin
      (e + f * x) + A * b * d ^ 2 * I.sin (e + f * x) * (k1 : 𝕜) + 2 * B * a * d ^ 2 * n * I.sin
      (e + f * x) + 2 * B * a * d ^ 2 * I.sin (e + f * x) - B * b * c ^ 2 *
      (k1 : 𝕜) + 2 * B * b * c ^ 2 - B * b * c * d * I.sin (e + f * x) *
      (k1 : 𝕜) + 2 * B * b * c * d * I.sin (e + f * x) + 2 * B * b * d ^ 2 * n * I.sin
      (e + f * x) ^ 2 + 2 * B * b * d ^ 2 * I.sin (e + f * x) ^ 2))) / (2 * d * (n + 1) *
      (a + b * I.sin (e + f * x)) ^ 2 * (a * d + b * c))) hq1 ?_
  have hx1 : a + b * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hn4 : n + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn5 : b * c + a * d ≠ 0 := fun h => hv1 (by linear_combination h)
  rw [show a * d + b * c = b * c + a * d by ring]
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) ((k1 : 𝕜) / 2) = X2 at *
  generalize P.pow (c + d * X1) n = X3 at *
  generalize I.cos (e + f * x) = X4 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : n + 1 = D2 at *
  generalize eD3 : b * c + a * d = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi04_01_03_01Rule010TwoPowersOfLinearInSinTimesLinearInSinReduction_holds_real : rubi04_01_03_01Rule010TwoPowersOfLinearInSinTimesLinearInSinReduction.HoldsForAllExponents .real := rubi04_01_03_01Rule010TwoPowersOfLinearInSinTimesLinearInSinReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi04_01_03_01Rule010TwoPowersOfLinearInSinTimesLinearInSinReduction_holds_complex : rubi04_01_03_01Rule010TwoPowersOfLinearInSinTimesLinearInSinReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_03_01Rule010TwoPowersOfLinearInSinTimesLinearInSinReduction_holds_of_laws InterpretationLaws.complex .complex

theorem rubi04_01_03_01Rule012TwoPowersOfLinearInSinTimesLinearInSinReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_03_01Rule012TwoPowersOfLinearInSinTimesLinearInSinReduction.conditions rubi04_01_03_01Rule012TwoPowersOfLinearInSinTimesLinearInSinReduction.body rubi04_01_03_01Rule012TwoPowersOfLinearInSinTimesLinearInSinReduction.result rubi04_01_03_01Rule012TwoPowersOfLinearInSinTimesLinearInSinReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_03_01Rule012TwoPowersOfLinearInSinTimesLinearInSinReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_03_01Rule012TwoPowersOfLinearInSinTimesLinearInSinReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c,
      env "d" = d, env "n" = n, env "A" = A, env "B" = B at *
  obtain ⟨H1, hq1, H2, Ho1, Hg1, ⟨k1, hi1⟩, -, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain rfl : m = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain ⟨H9, H10⟩ := hF
  have hp1 := L.shift (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜) / 2 + -1) (r := P.pow
      (a + b * I.sin (e + f * x)) ((k1 : 𝕜) / 2) * (a + b * I.sin (e + f * x))⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := c + d * I.sin (e + f * x)) (e := n + -1) (r := P.pow (c + d * I.sin
      (e + f * x)) n * (c + d * I.sin (e + f * x))⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜) / 2 + 1) (r := P.pow
      (a + b * I.sin (e + f * x)) ((k1 : 𝕜) / 2) * (a + b * I.sin (e + f * x))) 1 1 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := c + d * I.sin (e + f * x)) (e := n + -1 * 1) (r := P.pow (c + d * I.sin
      (e + f * x)) n * (c + d * I.sin (e + f * x))⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn1 : (k1 : 𝕜) + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 1 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : a * f * (2 * ((k1 : 𝕜) / 2) + 1) ≠ 0 := by
    rw [show a * f * (2 * ((k1 : 𝕜) / 2) + 1) = a * f * ((k1 : 𝕜) + 1) by (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (H3) (H5)) (hn1)
  have hn3 : a * b * (2 * ((k1 : 𝕜) / 2) + 1) ≠ 0 := by
    rw [show a * b * (2 * ((k1 : 𝕜) / 2) + 1) = a * b * ((k1 : 𝕜) + 1) by (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (H3) (H4)) (hn1)
  refine ⟨⟨hp3.1, hp4.1⟩, ⟨⟨⟨H9, H10⟩, hn2⟩, hn3⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.sin (e + f * x)) ((k1 : 𝕜) / 2) * P.pow (c + d * I.sin
      (e + f * x)) n * (-(A * b) + B * a) * (2 * a * d * n + b * c *
      (k1 : 𝕜) + 2 * b * d * n * I.sin (e + f * x) + b * d * I.sin (e + f * x) * (k1 : 𝕜)))) /
      (2 * a * ((k1 : 𝕜) + 1) * (a + b * I.sin (e + f * x)) * (c + d * I.sin (e + f * x))))
      (L.fn.cos_sq_eq (e + f * x)) ?_
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.sin (e + f * x)) ((k1 : 𝕜) / 2) * P.pow (c + d * I.sin
      (e + f * x)) n * ((-1) * 2 * A * a * d * n - A * b * c * (k1 : 𝕜) - 2 * A * b * d * n * I.sin
      (e + f * x) - A * b * d * I.sin (e + f * x) * (k1 : 𝕜) + B * a * c *
      (k1 : 𝕜) - 2 * B * a * d * n * I.sin (e + f * x) + B * a * d * I.sin (e + f * x) *
      (k1 : 𝕜) - 2 * B * b * d * n * I.sin (e + f * x) ^ 2)) / (2 * a * b * ((k1 : 𝕜) + 1) *
      (a + b * I.sin (e + f * x)) * (c + d * I.sin (e + f * x)))) hq1 ?_
  have hx1 : a + b * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hx2 : c + d * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hn4 : 2 * ((k1 : 𝕜) / 2) + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  rw [show (k1 : 𝕜) + 1 = 2 * ((k1 : 𝕜) / 2) + 1 by ring]
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) ((k1 : 𝕜) / 2) = X2 at *
  generalize P.pow (c + d * X1) n = X3 at *
  generalize I.cos (e + f * x) = X4 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : c + d * X1 = D2 at *
  generalize eD3 : 2 * ((k1 : 𝕜) / 2) + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi04_01_03_01Rule012TwoPowersOfLinearInSinTimesLinearInSinReduction_holds_real : rubi04_01_03_01Rule012TwoPowersOfLinearInSinTimesLinearInSinReduction.HoldsForAllExponents .real := rubi04_01_03_01Rule012TwoPowersOfLinearInSinTimesLinearInSinReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi04_01_03_01Rule012TwoPowersOfLinearInSinTimesLinearInSinReduction_holds_complex : rubi04_01_03_01Rule012TwoPowersOfLinearInSinTimesLinearInSinReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_03_01Rule012TwoPowersOfLinearInSinTimesLinearInSinReduction_holds_of_laws InterpretationLaws.complex .complex

end

end OSR.Rubi
