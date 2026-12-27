module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_03.StatedRules025To056WithPowersOfLinear
public import OSR.Rubi.Chapter01.Section01_01_01_03.StatedVersion4_16Rules006To021WithPowersOfLinear
public import OSR.Rubi.Chapter01.Section01_01_01_03.StatedVersion4_16Rules022To029OfThreeLinearPowers
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionScale
import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! Variants of rules in section 1.1.1.3 that are refuted as RUBI prints them. -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
/-- `rubi01_01_01_03Rule025ThreeLinearPowersClosedForm` with a change: the conditions a d ≠ b c and a f ≠ b e. Without it: the result divides
by (b c - a d)(b e - a f), so it has no value where that is 0, although the integrand has one. -/
def rubi01_01_01_03Rule025ThreeLinearPowersClosedFormNondegenerate : CalculusRule := {rubi01_01_01_03Rule025ThreeLinearPowersClosedForm with
  id := rubi01_01_01_03Rule025ThreeLinearPowersClosedForm.id ++ "Nondegenerate"
  conditions := rubi01_01_01_03Rule025ThreeLinearPowersClosedForm.conditions ++ [.ne (.app2 .add (.app2 .mul (.var "a") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c"))) (.int 0), .ne (.app2 .add (.app2 .mul (.var "a") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0)]}

theorem rubi01_01_01_03Rule025ThreeLinearPowersClosedFormNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Rule025ThreeLinearPowersClosedFormNondegenerate.conditions rubi01_01_01_03Rule025ThreeLinearPowersClosedFormNondegenerate.body rubi01_01_01_03Rule025ThreeLinearPowersClosedFormNondegenerate.result rubi01_01_01_03Rule025ThreeLinearPowersClosedFormNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_01_03Rule025ThreeLinearPowersClosedFormNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_03Rule025ThreeLinearPowersClosedFormNondegenerate, rubi01_01_01_03Rule025ThreeLinearPowersClosedForm, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "e" = e, env "f" = f, env "p" = p at *
  obtain ⟨hq1, hq2, H1, H2, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain rfl : m = -n - p - 3 := by linear_combination hq1
  have hn1 : n + p + 2 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination -1 * h)
  obtain ⟨⟨H10, H11⟩, H12⟩ := hF
  have hp1 := L.shift (v := a + b * x) (e := (-n - p - 3) + 1) (r := P.pow (a + b * x) (-n - p - 3) * (a + b * x)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := c + d * x) (e := n + 1) (r := P.pow (c + d * x) n * (c + d * x)) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := e + f * x) (e := p + 1) (r := P.pow (e + f * x) p * (e + f * x)) 1 1 H12 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := a + b * x) (e := (-n - p - 3) + 1 + -1) (r := P.pow (a + b * x) (-n - p - 3)) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.shift (v := c + d * x) (e := n + 1 + -1) (r := P.pow (c + d * x) n) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp6 := L.shift (v := e + f * x) (e := p + 1 + -1) (r := P.pow (e + f * x) p) 1 0 H12 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, and_true]
  have hn8 : (-n - p - 3) + 1 ≠ 0 := fun h => hn1 (by linear_combination -h)
  have hn9 : b * c + -1 * a * d ≠ 0 := fun h => H8 (by linear_combination -h)
  have hn10 : b * e + -1 * a * f ≠ 0 := fun h => H9 (by linear_combination -h)
  refine ⟨⟨⟨⟨hp1.1, hp2.1⟩, hp3.1⟩, mul_ne_zero (mul_ne_zero hn8 hn9) hn10⟩, ?_⟩
  refine eq_of_eq_add_mul_sub (-(P.pow (a + b * x) (-n - p - 3) * P.pow (c + d * x) n *
    P.pow (e + f * x) p * (a + b * x)) / ((-n - p - 3 + 1) * (b * c + -1 * a * d) *
    (b * e + -1 * a * f))) hq2 ?_
  generalize P.pow (c + d * x) n = X1 at *
  generalize P.pow (e + f * x) p = X2 at *
  generalize P.pow (a + b * x) (-n - p - 3) = X3 at *
  generalize eD2 : (-n - p - 3) + 1 = D2 at *
  generalize eD3 : b * c + -1 * a * d = D3 at *
  generalize eD4 : b * e + -1 * a * f = D4 at *
  field_simp
  subst eD2 eD3 eD4
  ring

theorem rubi01_01_01_03Rule025ThreeLinearPowersClosedFormNondegenerate_holds_real : rubi01_01_01_03Rule025ThreeLinearPowersClosedFormNondegenerate.HoldsForAllExponents .real := (rubi01_01_01_03Rule025ThreeLinearPowersClosedFormNondegenerate_holds_of_laws InterpretationLaws.real).antiderivative_holds_of_no_integrals

theorem rubi01_01_01_03Rule025ThreeLinearPowersClosedFormNondegenerate_holds_complex : rubi01_01_01_03Rule025ThreeLinearPowersClosedFormNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| (rubi01_01_01_03Rule025ThreeLinearPowersClosedFormNondegenerate_holds_of_laws InterpretationLaws.complex).antiderivative_holds_of_no_integrals

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
/-- `rubi01_01_01_03Rule056LinearPowerOverTwoCubeRootsOfLinearReduction` with a change: the condition c f ≠ d e; the tests that m is an integer below -1 are
replaced by m ≠ -1. Without it: the result divides by (b c - a d)(b e - a f), and with 2 b d e = b c
f + a d f both factors are 0 exactly if c f = d e, so it has no value where that is 0, although the
integrand has one. -/
def rubi01_01_01_03Rule056LinearPowerOverTwoCubeRootsOfLinearReductionNondegenerate : CalculusRule := {rubi01_01_01_03Rule056LinearPowerOverTwoCubeRootsOfLinearReduction with
  id := rubi01_01_01_03Rule056LinearPowerOverTwoCubeRootsOfLinearReduction.id ++ "Nondegenerate"
  conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "d")) (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "f"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")) (.var "f"))) (.int 0), .ne (.var "b") (.int 0), .ne (.var "d") (.int 0), .ne (.var "f") (.int 0), .ne (.app2 .add (.var "m") (.int 1)) (.int 0), .ne (.app2 .add (.app2 .mul (.var "c") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "e"))) (.int 0)]}

theorem rubi01_01_01_03Rule056LinearPowerOverTwoCubeRootsOfLinearReductionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Rule056LinearPowerOverTwoCubeRootsOfLinearReductionNondegenerate.conditions rubi01_01_01_03Rule056LinearPowerOverTwoCubeRootsOfLinearReductionNondegenerate.body rubi01_01_01_03Rule056LinearPowerOverTwoCubeRootsOfLinearReductionNondegenerate.result rubi01_01_01_03Rule056LinearPowerOverTwoCubeRootsOfLinearReductionNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_01_03Rule056LinearPowerOverTwoCubeRootsOfLinearReductionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_03Rule056LinearPowerOverTwoCubeRootsOfLinearReductionNondegenerate, rubi01_01_01_03Rule056LinearPowerOverTwoCubeRootsOfLinearReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨hq1, H1, H2, H3, H4, H5⟩ := hc
  have hn1 : -(d * f) ≠ 0 := by
    rw [show -(d * f) = (-1) * d * f by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H2)) (H3)
  obtain rfl : a = b * (c * f - 2 * d * e) / -(d * f) := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨H6, ⟨H7, H8⟩, H9⟩ := hF
  replace H7 := H7.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 1 3 (by decide) (by norm_num))
  replace H8 := H8.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 1 3 (by decide) (by norm_num))
  have hp1 := L.shift (v := b * (c * f - 2 * d * e) / -(d * f) + b * x) (e := m + 1) (r := P.pow (b * (c * f - 2 * d * e) / -(d * f) + b * x) m * (b * (c * f - 2 * d * e) / -(d * f) + b * x)) 1 1 H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := c + d * x) (e := 2 * 3⁻¹) (r := P.pow (c + d * x) (1 * 3⁻¹) ^ 2) 2 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := e + f * x) (e := 2 * 3⁻¹) (r := P.pow (e + f * x) (1 * 3⁻¹) ^ 2) 2 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := b * (c * f - 2 * d * e) / -(d * f) + b * x) (e := m + 1 + -1) (r := P.pow (b * (c * f - 2 * d * e) / -(d * f) + b * x) m) 1 0 H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.shift (v := c + d * x) (e := 2 * 3⁻¹ + -1) (r := P.pow (c + d * x) (1 * 3⁻¹) ^ 2 * (c + d * x)⁻¹) 2 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp6 := L.shift (v := e + f * x) (e := 2 * 3⁻¹ + -1) (r := P.pow (e + f * x) (1 * 3⁻¹) ^ 2 * (e + f * x)⁻¹) 2 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, and_true]
  have hn2 : c * f - d * e ≠ 0 := fun h => H5 (by linear_combination h)
  have hn3 : (m + 1) * (b * c + -1 * (b * (c * f - 2 * d * e) / -(d * f)) * d) * (b * e + -1 * (b * (c * f - 2 * d * e) / -(d * f)) * f) ≠ 0 := by
    rw [show (m + 1) * (b * c + -1 * (b * (c * f - 2 * d * e) / -(d * f)) * d) * (b * e + -1 * (b * (c * f - 2 * d * e) / -(d * f)) * f) = (2 * (m + 1) * b ^ 2 * (c * f - d * e) ^ 2) / (d * f) by (field_simp <;> ring)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (pow_ne_zero _ H1)) (pow_ne_zero _ hn2)) (mul_ne_zero (H2) (H3))
  have hn4 : 6 * (m + 1) * (b * c + -1 * (b * (c * f - 2 * d * e) / -(d * f)) * d) * (b * e + -1 * (b * (c * f - 2 * d * e) / -(d * f)) * f) ≠ 0 := by
    rw [show 6 * (m + 1) * (b * c + -1 * (b * (c * f - 2 * d * e) / -(d * f)) * d) * (b * e + -1 * (b * (c * f - 2 * d * e) / -(d * f)) * f) = (12 * (m + 1) * b ^ 2 * (c * f - d * e) ^ 2) / (d * f) by (field_simp <;> ring)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (pow_ne_zero _ H1)) (pow_ne_zero _ hn2)) (mul_ne_zero (H2) (H3))
  refine ⟨⟨hp1.1, ⟨Or.inr H7, Or.inr H8⟩, H9⟩, ⟨⟨⟨⟨hp1.1, Or.inr hp2.1⟩, Or.inr hp3.1⟩, hn3⟩, hn4⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (b * (c * f - 2 * d * e) / -(d * f) + b * x) m * P.pow (e + f * x) (1 * 3⁻¹) ^ 2 * ((-1) * 2 * c ^ 2 * f ^ 2 + 3 * c * d * e * f * m + 5 * c * d * e * f + 3 * c * d * f ^ 2 * m * x + c * d * f ^ 2 * x + 4 * d ^ 2 * e ^ 2 + 3 * d ^ 2 * e * f * m * x + 13 * d ^ 2 * e * f * x + 3 * d ^ 2 * f ^ 2 * m * x ^ 2 + 7 * d ^ 2 * f ^ 2 * x ^ 2)) / (6 * P.pow (c + d * x) (1 * 3⁻¹) * (m + 1) * (c + d * x) * (e + f * x) * (c * f - d * e) ^ 2)) (pow_fraction_pow_denominator L H7 (q := 3) (k := 1) (by push_cast; ring)) ?_
  refine eq_of_eq_add_mul_sub ((P.pow (b * (c * f - 2 * d * e) / -(d * f) + b * x) m * ((-1) * 2 * c ^ 2 * f ^ 2 + 3 * c * d * e * f * m + 5 * c * d * e * f + 3 * c * d * f ^ 2 * m * x + c * d * f ^ 2 * x + 4 * d ^ 2 * e ^ 2 + 3 * d ^ 2 * e * f * m * x + 13 * d ^ 2 * e * f * x + 3 * d ^ 2 * f ^ 2 * m * x ^ 2 + 7 * d ^ 2 * f ^ 2 * x ^ 2)) / (6 * P.pow (c + d * x) (1 * 3⁻¹) * P.pow (e + f * x) (1 * 3⁻¹) * (m + 1) * (e + f * x) * (c * f - d * e) ^ 2)) (pow_fraction_pow_denominator L H8 (q := 3) (k := 1) (by push_cast; ring)) ?_
  have hx1 : P.pow (c + d * x) (1 * 3⁻¹) ≠ 0 := (L.pow_ne H7)
  have hx2 : P.pow (e + f * x) (1 * 3⁻¹) ≠ 0 := (L.pow_ne H8)
  have hx3 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hx4 : e + f * x ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hn5 : b * c + -1 * (b * (c * f - 2 * d * e) / -(d * f)) * d ≠ 0 := by
    rw [show b * c + -1 * (b * (c * f - 2 * d * e) / -(d * f)) * d = (2 * b * (c * f - d * e)) / (f) by (field_simp <;> ring)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H1)) (hn2)) (H3)
  have hn6 : b * e + -1 * (b * (c * f - 2 * d * e) / -(d * f)) * f ≠ 0 := by
    rw [show b * e + -1 * (b * (c * f - 2 * d * e) / -(d * f)) * f = (b * (c * f - d * e)) / (d) by (field_simp <;> ring)]
    exact div_ne_zero (mul_ne_zero (H1) (hn2)) (H2)
  have hn7 : c * f - d * e ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize P.pow (c + d * x) (1 * 3⁻¹) = X1 at *
  generalize P.pow (e + f * x) (1 * 3⁻¹) = X2 at *
  generalize P.pow (b * (c * f - 2 * d * e) / -(d * f) + b * x) m = X3 at *
  generalize eD1 : c + d * x = D1 at *
  generalize eD2 : e + f * x = D2 at *
  generalize eD3 : m + 1 = D3 at *
  generalize eD4 : b * c + -1 * (b * (c * f - 2 * d * e) / -(d * f)) * d = D4 at *
  generalize eD5 : b * e + -1 * (b * (c * f - 2 * d * e) / -(d * f)) * f = D5 at *
  generalize eD6 : c * f - d * e = D6 at *
  field_simp
  subst eD1 eD2 eD3 eD4 eD5 eD6
  field_simp
  ring

theorem rubi01_01_01_03Rule056LinearPowerOverTwoCubeRootsOfLinearReductionNondegenerate_holds_real : rubi01_01_01_03Rule056LinearPowerOverTwoCubeRootsOfLinearReductionNondegenerate.HoldsForAllExponents .real := rubi01_01_01_03Rule056LinearPowerOverTwoCubeRootsOfLinearReductionNondegenerate_holds_of_laws InterpretationLaws.real

theorem rubi01_01_01_03Rule056LinearPowerOverTwoCubeRootsOfLinearReductionNondegenerate_holds_complex : rubi01_01_01_03Rule056LinearPowerOverTwoCubeRootsOfLinearReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_01_03Rule056LinearPowerOverTwoCubeRootsOfLinearReductionNondegenerate_holds_of_laws InterpretationLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
/-- `rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansion` with a change: the condition a d ≠ b c; the test 0 < p < 1 is not needed. Without
it: the result divides by b c - a d, so it has no value where that is 0, although the integrand has
one. -/
def rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansionNondegenerate : CalculusRule := {rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansion with
  id := rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansion.id ++ "Nondegenerate"
  conditions := [.ne (.var "f") (.int 0), .ne (.var "p") (.int 0), .ne (.var "b") (.int 0), .ne (.var "d") (.int 0), .ne (.app2 .add (.app2 .mul (.var "a") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c"))) (.int 0)]}

theorem rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansionNondegenerate.conditions rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansionNondegenerate.body rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansionNondegenerate.result rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansionNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansionNondegenerate, rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansion, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "p" = p, env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨H6, H7⟩ := hF
  have hp1 := L.shift (v := e + f * x) (e := p + -1 * 1) (r := P.pow (e + f * x) p * (e + f * x)⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, and_true]
  have hn1 : a + b * x ≠ 0 := fun h => H7 (by linear_combination (c + d * x) * h)
  have hn2 : a + b * x ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn3 : c + d * x ≠ 0 := fun h => H7 (by linear_combination (a + b * x) * h)
  have hn4 : c + d * x ≠ 0 := fun h => hn3 (by linear_combination h)
  have hn5 : a * d - b * c ≠ 0 := fun h => H5 (by linear_combination h)
  have hn6 : b * c + -1 * a * d ≠ 0 := fun h => hn5 (by linear_combination -h)
  refine ⟨⟨⟨hp1.1, hn2⟩, hp1.1, hn4⟩, ⟨hn6, hn6⟩, ?_⟩
  have hx1 : e + f * x ≠ 0 := (L.pow.ne_zero _ _ H6)
  generalize P.pow (e + f * x) p = X1 at *
  generalize eD1 : b * c + -1 * a * d = D1 at *
  generalize eD2 : e + f * x = D2 at *
  generalize eD3 : a + b * x = D3 at *
  generalize eD4 : c + d * x = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  ring

theorem rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansionNondegenerate_holds_real : rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansionNondegenerate.HoldsForAllExponents .real := rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansionNondegenerate_holds_of_laws InterpretationLaws.real

theorem rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansionNondegenerate_holds_complex : rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansionNondegenerate_holds_of_laws InterpretationLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
/-- `rubi01_01_01_03Version4_16Rule022ThreeLinearPowersClosedForm` with a change: the conditions a d ≠ b c and a f ≠ b e. Without it: the result
divides by (b c - a d)(b e - a f), so it has no value where that is 0, although the integrand has
one. -/
def rubi01_01_01_03Version4_16Rule022ThreeLinearPowersClosedFormNondegenerate : CalculusRule := {rubi01_01_01_03Version4_16Rule022ThreeLinearPowersClosedForm with
  id := rubi01_01_01_03Version4_16Rule022ThreeLinearPowersClosedForm.id ++ "Nondegenerate"
  conditions := rubi01_01_01_03Version4_16Rule022ThreeLinearPowersClosedForm.conditions ++ [.ne (.app2 .add (.app2 .mul (.var "a") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c"))) (.int 0), .ne (.app2 .add (.app2 .mul (.var "a") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0)]}

theorem rubi01_01_01_03Version4_16Rule022ThreeLinearPowersClosedFormNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Version4_16Rule022ThreeLinearPowersClosedFormNondegenerate.conditions rubi01_01_01_03Version4_16Rule022ThreeLinearPowersClosedFormNondegenerate.body rubi01_01_01_03Version4_16Rule022ThreeLinearPowersClosedFormNondegenerate.result rubi01_01_01_03Version4_16Rule022ThreeLinearPowersClosedFormNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_01_03Version4_16Rule022ThreeLinearPowersClosedFormNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_03Version4_16Rule022ThreeLinearPowersClosedFormNondegenerate, rubi01_01_01_03Version4_16Rule022ThreeLinearPowersClosedForm, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "e" = e, env "f" = f, env "p" = p at *
  obtain ⟨hq1, hq2, H1, H2, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain rfl : m = -n - p - 3 := by linear_combination hq1
  have hn1 : n + p + 2 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination -1 * h)
  obtain ⟨⟨H10, H11⟩, H12⟩ := hF
  have hp1 := L.shift (v := a + b * x) (e := (-n - p - 3) + 1) (r := P.pow (a + b * x) (-n - p - 3) * (a + b * x)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := c + d * x) (e := n + 1) (r := P.pow (c + d * x) n * (c + d * x)) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := e + f * x) (e := p + 1) (r := P.pow (e + f * x) p * (e + f * x)) 1 1 H12 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := a + b * x) (e := (-n - p - 3) + 1 + -1) (r := P.pow (a + b * x) (-n - p - 3)) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.shift (v := c + d * x) (e := n + 1 + -1) (r := P.pow (c + d * x) n) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp6 := L.shift (v := e + f * x) (e := p + 1 + -1) (r := P.pow (e + f * x) p) 1 0 H12 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, and_true]
  have hn8 : (-n - p - 3) + 1 ≠ 0 := fun h => hn1 (by linear_combination -h)
  have hn9 : b * c + -1 * a * d ≠ 0 := fun h => H8 (by linear_combination -h)
  have hn10 : b * e + -1 * a * f ≠ 0 := fun h => H9 (by linear_combination -h)
  refine ⟨⟨⟨⟨hp1.1, hp2.1⟩, hp3.1⟩, mul_ne_zero (mul_ne_zero hn8 hn9) hn10⟩, ?_⟩
  refine eq_of_eq_add_mul_sub (-(P.pow (a + b * x) (-n - p - 3) * P.pow (c + d * x) n *
    P.pow (e + f * x) p * (a + b * x)) / ((-n - p - 3 + 1) * (b * c + -1 * a * d) *
    (b * e + -1 * a * f))) hq2 ?_
  generalize P.pow (c + d * x) n = X1 at *
  generalize P.pow (e + f * x) p = X2 at *
  generalize P.pow (a + b * x) (-n - p - 3) = X3 at *
  generalize eD2 : (-n - p - 3) + 1 = D2 at *
  generalize eD3 : b * c + -1 * a * d = D3 at *
  generalize eD4 : b * e + -1 * a * f = D4 at *
  field_simp
  subst eD2 eD3 eD4
  ring

theorem rubi01_01_01_03Version4_16Rule022ThreeLinearPowersClosedFormNondegenerate_holds_real : rubi01_01_01_03Version4_16Rule022ThreeLinearPowersClosedFormNondegenerate.HoldsForAllExponents .real := (rubi01_01_01_03Version4_16Rule022ThreeLinearPowersClosedFormNondegenerate_holds_of_laws InterpretationLaws.real).antiderivative_holds_of_no_integrals

theorem rubi01_01_01_03Version4_16Rule022ThreeLinearPowersClosedFormNondegenerate_holds_complex : rubi01_01_01_03Version4_16Rule022ThreeLinearPowersClosedFormNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| (rubi01_01_01_03Version4_16Rule022ThreeLinearPowersClosedFormNondegenerate_holds_of_laws InterpretationLaws.complex).antiderivative_holds_of_no_integrals

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
/-- `rubi01_01_01_03Version4_16Rule049LinearPowerOverTwoCubeRootsOfLinearReduction` with a change: the condition c f ≠ d e; the tests that m is an integer below -1 are
replaced by m ≠ -1. Without it: the result divides by (b c - a d)(b e - a f), and with 2 b d e = b c
f + a d f both factors are 0 exactly if c f = d e, so it has no value where that is 0, although the
integrand has one. -/
def rubi01_01_01_03Version4_16Rule049LinearPowerOverTwoCubeRootsOfLinearReductionNondegenerate : CalculusRule := {rubi01_01_01_03Version4_16Rule049LinearPowerOverTwoCubeRootsOfLinearReduction with
  id := rubi01_01_01_03Version4_16Rule049LinearPowerOverTwoCubeRootsOfLinearReduction.id ++ "Nondegenerate"
  conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "d")) (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "f"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")) (.var "f"))) (.int 0), .ne (.var "b") (.int 0), .ne (.var "d") (.int 0), .ne (.var "f") (.int 0), .ne (.app2 .add (.var "m") (.int 1)) (.int 0), .ne (.app2 .add (.app2 .mul (.var "c") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "e"))) (.int 0)]}

theorem rubi01_01_01_03Version4_16Rule049LinearPowerOverTwoCubeRootsOfLinearReductionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Version4_16Rule049LinearPowerOverTwoCubeRootsOfLinearReductionNondegenerate.conditions rubi01_01_01_03Version4_16Rule049LinearPowerOverTwoCubeRootsOfLinearReductionNondegenerate.body rubi01_01_01_03Version4_16Rule049LinearPowerOverTwoCubeRootsOfLinearReductionNondegenerate.result rubi01_01_01_03Version4_16Rule049LinearPowerOverTwoCubeRootsOfLinearReductionNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_01_03Version4_16Rule049LinearPowerOverTwoCubeRootsOfLinearReductionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_03Version4_16Rule049LinearPowerOverTwoCubeRootsOfLinearReductionNondegenerate, rubi01_01_01_03Version4_16Rule049LinearPowerOverTwoCubeRootsOfLinearReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨hq1, H1, H2, H3, H4, H5⟩ := hc
  have hn1 : -(d * f) ≠ 0 := by
    rw [show -(d * f) = (-1) * d * f by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H2)) (H3)
  obtain rfl : a = b * (c * f - 2 * d * e) / -(d * f) := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨H6, ⟨H7, H8⟩, H9⟩ := hF
  replace H7 := H7.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 1 3 (by decide) (by norm_num))
  replace H8 := H8.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 1 3 (by decide) (by norm_num))
  have hp1 := L.shift (v := b * (c * f - 2 * d * e) / -(d * f) + b * x) (e := m + 1) (r := P.pow (b * (c * f - 2 * d * e) / -(d * f) + b * x) m * (b * (c * f - 2 * d * e) / -(d * f) + b * x)) 1 1 H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := c + d * x) (e := 2 * 3⁻¹) (r := P.pow (c + d * x) (1 * 3⁻¹) ^ 2) 2 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := e + f * x) (e := 2 * 3⁻¹) (r := P.pow (e + f * x) (1 * 3⁻¹) ^ 2) 2 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := b * (c * f - 2 * d * e) / -(d * f) + b * x) (e := m + 1 + -1) (r := P.pow (b * (c * f - 2 * d * e) / -(d * f) + b * x) m) 1 0 H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.shift (v := c + d * x) (e := 2 * 3⁻¹ + -1) (r := P.pow (c + d * x) (1 * 3⁻¹) ^ 2 * (c + d * x)⁻¹) 2 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp6 := L.shift (v := e + f * x) (e := 2 * 3⁻¹ + -1) (r := P.pow (e + f * x) (1 * 3⁻¹) ^ 2 * (e + f * x)⁻¹) 2 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, and_true]
  have hn2 : c * f - d * e ≠ 0 := fun h => H5 (by linear_combination h)
  have hn3 : (m + 1) * (b * c + -1 * (b * (c * f - 2 * d * e) / -(d * f)) * d) * (b * e + -1 * (b * (c * f - 2 * d * e) / -(d * f)) * f) ≠ 0 := by
    rw [show (m + 1) * (b * c + -1 * (b * (c * f - 2 * d * e) / -(d * f)) * d) * (b * e + -1 * (b * (c * f - 2 * d * e) / -(d * f)) * f) = (2 * (m + 1) * b ^ 2 * (c * f - d * e) ^ 2) / (d * f) by (field_simp <;> ring)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (pow_ne_zero _ H1)) (pow_ne_zero _ hn2)) (mul_ne_zero (H2) (H3))
  have hn4 : 6 * (m + 1) * (b * c + -1 * (b * (c * f - 2 * d * e) / -(d * f)) * d) * (b * e + -1 * (b * (c * f - 2 * d * e) / -(d * f)) * f) ≠ 0 := by
    rw [show 6 * (m + 1) * (b * c + -1 * (b * (c * f - 2 * d * e) / -(d * f)) * d) * (b * e + -1 * (b * (c * f - 2 * d * e) / -(d * f)) * f) = (12 * (m + 1) * b ^ 2 * (c * f - d * e) ^ 2) / (d * f) by (field_simp <;> ring)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (pow_ne_zero _ H1)) (pow_ne_zero _ hn2)) (mul_ne_zero (H2) (H3))
  refine ⟨⟨hp1.1, ⟨Or.inr H7, Or.inr H8⟩, H9⟩, ⟨⟨⟨⟨hp1.1, Or.inr hp2.1⟩, Or.inr hp3.1⟩, hn3⟩, hn4⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (b * (c * f - 2 * d * e) / -(d * f) + b * x) m * P.pow (e + f * x) (1 * 3⁻¹) ^ 2 * ((-1) * 2 * c ^ 2 * f ^ 2 + 3 * c * d * e * f * m + 5 * c * d * e * f + 3 * c * d * f ^ 2 * m * x + c * d * f ^ 2 * x + 4 * d ^ 2 * e ^ 2 + 3 * d ^ 2 * e * f * m * x + 13 * d ^ 2 * e * f * x + 3 * d ^ 2 * f ^ 2 * m * x ^ 2 + 7 * d ^ 2 * f ^ 2 * x ^ 2)) / (6 * P.pow (c + d * x) (1 * 3⁻¹) * (m + 1) * (c + d * x) * (e + f * x) * (c * f - d * e) ^ 2)) (pow_fraction_pow_denominator L H7 (q := 3) (k := 1) (by push_cast; ring)) ?_
  refine eq_of_eq_add_mul_sub ((P.pow (b * (c * f - 2 * d * e) / -(d * f) + b * x) m * ((-1) * 2 * c ^ 2 * f ^ 2 + 3 * c * d * e * f * m + 5 * c * d * e * f + 3 * c * d * f ^ 2 * m * x + c * d * f ^ 2 * x + 4 * d ^ 2 * e ^ 2 + 3 * d ^ 2 * e * f * m * x + 13 * d ^ 2 * e * f * x + 3 * d ^ 2 * f ^ 2 * m * x ^ 2 + 7 * d ^ 2 * f ^ 2 * x ^ 2)) / (6 * P.pow (c + d * x) (1 * 3⁻¹) * P.pow (e + f * x) (1 * 3⁻¹) * (m + 1) * (e + f * x) * (c * f - d * e) ^ 2)) (pow_fraction_pow_denominator L H8 (q := 3) (k := 1) (by push_cast; ring)) ?_
  have hx1 : P.pow (c + d * x) (1 * 3⁻¹) ≠ 0 := (L.pow_ne H7)
  have hx2 : P.pow (e + f * x) (1 * 3⁻¹) ≠ 0 := (L.pow_ne H8)
  have hx3 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hx4 : e + f * x ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hn5 : b * c + -1 * (b * (c * f - 2 * d * e) / -(d * f)) * d ≠ 0 := by
    rw [show b * c + -1 * (b * (c * f - 2 * d * e) / -(d * f)) * d = (2 * b * (c * f - d * e)) / (f) by (field_simp <;> ring)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H1)) (hn2)) (H3)
  have hn6 : b * e + -1 * (b * (c * f - 2 * d * e) / -(d * f)) * f ≠ 0 := by
    rw [show b * e + -1 * (b * (c * f - 2 * d * e) / -(d * f)) * f = (b * (c * f - d * e)) / (d) by (field_simp <;> ring)]
    exact div_ne_zero (mul_ne_zero (H1) (hn2)) (H2)
  have hn7 : c * f - d * e ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize P.pow (c + d * x) (1 * 3⁻¹) = X1 at *
  generalize P.pow (e + f * x) (1 * 3⁻¹) = X2 at *
  generalize P.pow (b * (c * f - 2 * d * e) / -(d * f) + b * x) m = X3 at *
  generalize eD1 : c + d * x = D1 at *
  generalize eD2 : e + f * x = D2 at *
  generalize eD3 : m + 1 = D3 at *
  generalize eD4 : b * c + -1 * (b * (c * f - 2 * d * e) / -(d * f)) * d = D4 at *
  generalize eD5 : b * e + -1 * (b * (c * f - 2 * d * e) / -(d * f)) * f = D5 at *
  generalize eD6 : c * f - d * e = D6 at *
  field_simp
  subst eD1 eD2 eD3 eD4 eD5 eD6
  field_simp
  ring

theorem rubi01_01_01_03Version4_16Rule049LinearPowerOverTwoCubeRootsOfLinearReductionNondegenerate_holds_real : rubi01_01_01_03Version4_16Rule049LinearPowerOverTwoCubeRootsOfLinearReductionNondegenerate.HoldsForAllExponents .real := rubi01_01_01_03Version4_16Rule049LinearPowerOverTwoCubeRootsOfLinearReductionNondegenerate_holds_of_laws InterpretationLaws.real

theorem rubi01_01_01_03Version4_16Rule049LinearPowerOverTwoCubeRootsOfLinearReductionNondegenerate_holds_complex : rubi01_01_01_03Version4_16Rule049LinearPowerOverTwoCubeRootsOfLinearReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_01_03Version4_16Rule049LinearPowerOverTwoCubeRootsOfLinearReductionNondegenerate_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
