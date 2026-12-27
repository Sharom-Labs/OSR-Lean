module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_05.StatedRules001To040
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! Variants of rules in section 1.1.2.5 that are refuted as RUBI prints them. -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
/-- `rubi01_01_02_05Rule022ThreeQuadraticBinomialPowersExpansion` with a change: the condition a d ≠ b c; the tests on the signs of quotients of the
parameters are not needed. Without it: the result divides by b c - a d, so it has no value where
that is 0, although the integrand has one. -/
def rubi01_01_02_05Rule022ThreeQuadraticBinomialPowersExpansionNondegenerate : CalculusRule := {rubi01_01_02_05Rule022ThreeQuadraticBinomialPowersExpansion with
  id := rubi01_01_02_05Rule022ThreeQuadraticBinomialPowersExpansion.id ++ "Nondegenerate"
  conditions := [.ne (.var "e") (.int 0), .ne (.var "f") (.int 0), .ne (.var "a") (.int 0), .ne (.var "b") (.int 0), .ne (.var "c") (.int 0), .ne (.var "d") (.int 0), .ne (.app2 .add (.app2 .mul (.var "a") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c"))) (.int 0)]}

theorem rubi01_01_02_05Rule022ThreeQuadraticBinomialPowersExpansionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_05Rule022ThreeQuadraticBinomialPowersExpansionNondegenerate.conditions rubi01_01_02_05Rule022ThreeQuadraticBinomialPowersExpansionNondegenerate.body rubi01_01_02_05Rule022ThreeQuadraticBinomialPowersExpansionNondegenerate.result rubi01_01_02_05Rule022ThreeQuadraticBinomialPowersExpansionNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_05Rule022ThreeQuadraticBinomialPowersExpansionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_05Rule022ThreeQuadraticBinomialPowersExpansionNondegenerate, rubi01_01_02_05Rule022ThreeQuadraticBinomialPowersExpansion, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨H8, H9, H10⟩ := hF
  replace H9 := H9.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 3 2 (by decide) (by norm_num))
  have hr1 := L.root_of_half _ _ 2 H9 (by push_cast; ring)
  have hp1 := L.pow_eq_of_half_integer_exponent (v := c + d * x ^ 2) (e := 3 * 2⁻¹) (r := I.root (c + d * x ^ 2) 2 * (c + d * x ^ 2)) 1 H9
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, and_true] at H10 ⊢
  have hn1 : a + b * x ^ 2 ≠ 0 := fun h => H10 (by linear_combination (I.root (c + d * x ^ 2) 2 * (c + d * x ^ 2)) * h)
  have hn2 : (a + b * x ^ 2) * I.root (c + d * x ^ 2) 2 ≠ 0 := by
    rw [show (a + b * x ^ 2) * I.root (c + d * x ^ 2) 2 = I.root (c + d * x ^ 2) 2 * (a + b * x ^ 2) by ring]
    exact mul_ne_zero ((L.root_ne_zero hr1 (L.pow.ne_zero _ _ H9))) (hn1)
  have hn3 : I.root (c + d * x ^ 2) 2 * (c + d * x ^ 2) ≠ 0 := by
    rw [show I.root (c + d * x ^ 2) 2 * (c + d * x ^ 2) = I.root (c + d * x ^ 2) 2 * (c + d * x ^ 2) by ring]
    exact mul_ne_zero ((L.root_ne_zero hr1 (L.pow.ne_zero _ _ H9))) ((L.pow.ne_zero _ _ H9))
  have hn4 : a * d - b * c ≠ 0 := fun h => H7 (by linear_combination h)
  have hn5 : b * c + -1 * a * d ≠ 0 := fun h => hn4 (by linear_combination -h)
  refine ⟨⟨⟨H8, hr1, hn2⟩, H8, Or.inr hp1.1, hn3⟩, ⟨hn5, hn5⟩, ?_⟩
  have hx1 : I.root (c + d * x ^ 2) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H9))
  have hn6 : a + b * x ^ 2 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hx2 : c + d * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H9)
  generalize I.root (c + d * x ^ 2) 2 = X1 at *
  generalize I.root (e + f * x ^ 2) 2 = X2 at *
  generalize eD1 : b * c + -1 * a * d = D1 at *
  generalize eD2 : a + b * x ^ 2 = D2 at *
  generalize eD3 : c + d * x ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi01_01_02_05Rule022ThreeQuadraticBinomialPowersExpansionNondegenerate_holds_real : rubi01_01_02_05Rule022ThreeQuadraticBinomialPowersExpansionNondegenerate.HoldsForAllExponents .real := rubi01_01_02_05Rule022ThreeQuadraticBinomialPowersExpansionNondegenerate_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_05Rule022ThreeQuadraticBinomialPowersExpansionNondegenerate_holds_complex : rubi01_01_02_05Rule022ThreeQuadraticBinomialPowersExpansionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_05Rule022ThreeQuadraticBinomialPowersExpansionNondegenerate_holds_of_laws InterpretationLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
/-- `rubi01_01_02_05Rule023ThreeQuadraticBinomialPowersExpansion` with a change: the condition a d ≠ b c; the tests on the signs of quotients of the
parameters are not needed. Without it: the result divides by b c - a d, so it has no value where
that is 0, although the integrand has one. -/
def rubi01_01_02_05Rule023ThreeQuadraticBinomialPowersExpansionNondegenerate : CalculusRule := {rubi01_01_02_05Rule023ThreeQuadraticBinomialPowersExpansion with
  id := rubi01_01_02_05Rule023ThreeQuadraticBinomialPowersExpansion.id ++ "Nondegenerate"
  conditions := [.ne (.var "e") (.int 0), .ne (.var "f") (.int 0), .ne (.var "a") (.int 0), .ne (.var "b") (.int 0), .ne (.var "c") (.int 0), .ne (.var "d") (.int 0), .ne (.app2 .add (.app2 .mul (.var "a") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c"))) (.int 0)]}

theorem rubi01_01_02_05Rule023ThreeQuadraticBinomialPowersExpansionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_05Rule023ThreeQuadraticBinomialPowersExpansionNondegenerate.conditions rubi01_01_02_05Rule023ThreeQuadraticBinomialPowersExpansionNondegenerate.body rubi01_01_02_05Rule023ThreeQuadraticBinomialPowersExpansionNondegenerate.result rubi01_01_02_05Rule023ThreeQuadraticBinomialPowersExpansionNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_05Rule023ThreeQuadraticBinomialPowersExpansionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_05Rule023ThreeQuadraticBinomialPowersExpansionNondegenerate, rubi01_01_02_05Rule023ThreeQuadraticBinomialPowersExpansion, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨H8, H9, H10⟩ := hF
  replace H8 := H8.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 3 2 (by decide) (by norm_num))
  replace H9 := H9.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 3 2 (by decide) (by norm_num))
  have hr1 := L.root_of_half _ _ 2 H8 (by push_cast; ring)
  have hp1 := L.pow_eq_of_half_integer_exponent (v := e + f * x ^ 2) (e := 3 * 2⁻¹) (r := I.root (e + f * x ^ 2) 2 * (e + f * x ^ 2)) 1 H8
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hr2 := L.root_of_half _ _ 2 H9 (by push_cast; ring)
  have hp2 := L.pow_eq_of_half_integer_exponent (v := c + d * x ^ 2) (e := 3 * 2⁻¹) (r := I.root (c + d * x ^ 2) 2 * (c + d * x ^ 2)) 1 H9
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true] at H10 ⊢
  have hn1 : a + b * x ^ 2 ≠ 0 := fun h => H10 (by linear_combination (I.root (c + d * x ^ 2) 2 * (c + d * x ^ 2)) * h)
  have hn2 : (a + b * x ^ 2) * I.root (c + d * x ^ 2) 2 ≠ 0 := by
    rw [show (a + b * x ^ 2) * I.root (c + d * x ^ 2) 2 = I.root (c + d * x ^ 2) 2 * (a + b * x ^ 2) by ring]
    exact mul_ne_zero ((L.root_ne_zero hr2 (L.pow.ne_zero _ _ H9))) (hn1)
  have hn3 : I.root (c + d * x ^ 2) 2 * (c + d * x ^ 2) ≠ 0 := by
    rw [show I.root (c + d * x ^ 2) 2 * (c + d * x ^ 2) = I.root (c + d * x ^ 2) 2 * (c + d * x ^ 2) by ring]
    exact mul_ne_zero ((L.root_ne_zero hr2 (L.pow.ne_zero _ _ H9))) ((L.pow.ne_zero _ _ H9))
  have hn4 : a * d - b * c ≠ 0 := fun h => H7 (by linear_combination h)
  have hn5 : b * c + -1 * a * d ≠ 0 := fun h => hn4 (by linear_combination -h)
  refine ⟨⟨⟨hr1, hr2, hn2⟩, hr1, Or.inr hp2.1, hn3⟩, ⟨hn5, hn5⟩, ?_⟩
  have hx1 : I.root (c + d * x ^ 2) 2 ≠ 0 := (L.root_ne_zero hr2 (L.pow.ne_zero _ _ H9))
  have hn6 : a + b * x ^ 2 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hx2 : c + d * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H9)
  generalize I.root (e + f * x ^ 2) 2 = X1 at *
  generalize I.root (c + d * x ^ 2) 2 = X2 at *
  generalize eD1 : b * c + -1 * a * d = D1 at *
  generalize eD2 : a + b * x ^ 2 = D2 at *
  generalize eD3 : c + d * x ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi01_01_02_05Rule023ThreeQuadraticBinomialPowersExpansionNondegenerate_holds_real : rubi01_01_02_05Rule023ThreeQuadraticBinomialPowersExpansionNondegenerate.HoldsForAllExponents .real := rubi01_01_02_05Rule023ThreeQuadraticBinomialPowersExpansionNondegenerate_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_05Rule023ThreeQuadraticBinomialPowersExpansionNondegenerate_holds_complex : rubi01_01_02_05Rule023ThreeQuadraticBinomialPowersExpansionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_05Rule023ThreeQuadraticBinomialPowersExpansionNondegenerate_holds_of_laws InterpretationLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
/-- `rubi01_01_02_05Rule005ThreeQuadraticBinomialPowersExpansion` with a change: the condition a d ≠ b c; the tests on the signs of quotients of the
parameters are not needed. Without it: the result divides by b c - a d, so it has no value where
that is 0, although the integrand has one. -/
def rubi01_01_02_05Rule005ThreeQuadraticBinomialPowersExpansionNondegenerate : CalculusRule := {rubi01_01_02_05Rule005ThreeQuadraticBinomialPowersExpansion with
  id := rubi01_01_02_05Rule005ThreeQuadraticBinomialPowersExpansion.id ++ "Nondegenerate"
  conditions := [.ne (.var "e") (.int 0), .ne (.var "f") (.int 0), .ne (.var "a") (.int 0), .ne (.var "b") (.int 0), .ne (.var "c") (.int 0), .ne (.var "d") (.int 0), .ne (.app2 .add (.app2 .mul (.var "a") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c"))) (.int 0)]}

theorem rubi01_01_02_05Rule005ThreeQuadraticBinomialPowersExpansionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (E : QuadraticRadicandNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_05Rule005ThreeQuadraticBinomialPowersExpansionNondegenerate.conditions rubi01_01_02_05Rule005ThreeQuadraticBinomialPowersExpansionNondegenerate.body rubi01_01_02_05Rule005ThreeQuadraticBinomialPowersExpansionNondegenerate.result rubi01_01_02_05Rule005ThreeQuadraticBinomialPowersExpansionNondegenerate.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi01_01_02_05Rule005ThreeQuadraticBinomialPowersExpansionNondegenerate) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi01_01_02_05Rule005ThreeQuadraticBinomialPowersExpansionNondegenerate, rubi01_01_02_05Rule005ThreeQuadraticBinomialPowersExpansion, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF hN ⊢
  generalize env "e" = e, env "f" = f, env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨⟨H8, H9⟩, H10⟩ := hF
  replace H9 := H9.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 3 2 (by decide) (by norm_num))
  have hr1 := L.root_of_half _ _ 2 H9 (by push_cast; ring)
  have hp1 := L.pow_eq_of_half_integer_exponent (v := c + d * x ^ 2) (e := 3 * 2⁻¹) (r := I.root (c + d * x ^ 2) 2 * (c + d * x ^ 2)) 1 H9
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, and_true] at H10 ⊢
  have hn1 : 0 ^ 2 - 4 * a * b ≠ 0 := by
    rw [show 0 ^ 2 - 4 * a * b = (-4) * a * b by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (H4)
  have hn2 : a + b * x ^ 2 ≠ 0 := fun h => E.quadratic a 0 b x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.1) hn1 (by linear_combination 1 * h)
  have hn3 : a + b * x ^ 2 ≠ 0 := fun h => hn2 (by linear_combination h)
  have hn4 : I.root (a + b * x ^ 2) 2 * I.root (c + d * x ^ 2) 2 ≠ 0 := by
    rw [show I.root (a + b * x ^ 2) 2 * I.root (c + d * x ^ 2) 2 = I.root (a + b * x ^ 2) 2 * I.root (c + d * x ^ 2) 2 by ring]
    exact mul_ne_zero ((L.root_ne_zero H8 hn3)) ((L.root_ne_zero hr1 (L.pow.ne_zero _ _ H9)))
  have hn5 : I.root (c + d * x ^ 2) 2 * (c + d * x ^ 2) ≠ 0 := by
    rw [show I.root (c + d * x ^ 2) 2 * (c + d * x ^ 2) = I.root (c + d * x ^ 2) 2 * (c + d * x ^ 2) by ring]
    exact mul_ne_zero ((L.root_ne_zero hr1 (L.pow.ne_zero _ _ H9))) ((L.pow.ne_zero _ _ H9))
  have hn6 : a * d - b * c ≠ 0 := fun h => H7 (by linear_combination h)
  have hn7 : b * c + -1 * a * d ≠ 0 := fun h => hn6 (by linear_combination -h)
  refine ⟨⟨⟨⟨H8, hr1⟩, hn4⟩, H8, Or.inr hp1.1, hn5⟩, ⟨hn7, hn7⟩, ?_⟩
  have hx1 : I.root (a + b * x ^ 2) 2 ≠ 0 := (L.root_ne_zero H8 hn3)
  have hx2 : I.root (c + d * x ^ 2) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H9))
  have hx3 : c + d * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hs1 := L.root_sq _ hr1
  have hs2 := L.root_sq _ H8
  generalize I.root (c + d * x ^ 2) 2 = X1 at *
  generalize I.root (a + b * x ^ 2) 2 = X2 at *
  obtain rfl : c = -(d * x ^ 2) + X1 ^ 2 := by linear_combination -hs1
  obtain rfl : a = -(b * x ^ 2) + X2 ^ 2 := by linear_combination -hs2
  generalize eD1 : b * (-(d * x ^ 2) + X1 ^ 2) + -1 * (-(b * x ^ 2) + X2 ^ 2) * d = D1 at *
  generalize eD2 : (-(d * x ^ 2) + X1 ^ 2) + d * x ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_02_05Rule005ThreeQuadraticBinomialPowersExpansionNondegenerate_holds_real : rubi01_01_02_05Rule005ThreeQuadraticBinomialPowersExpansionNondegenerate.HoldsForAllExponents .real := rubi01_01_02_05Rule005ThreeQuadraticBinomialPowersExpansionNondegenerate_holds_of_laws InterpretationLaws.real .real

theorem rubi01_01_02_05Rule005ThreeQuadraticBinomialPowersExpansionNondegenerate_holds_complex : rubi01_01_02_05Rule005ThreeQuadraticBinomialPowersExpansionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_05Rule005ThreeQuadraticBinomialPowersExpansionNondegenerate_holds_of_laws InterpretationLaws.complex .complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
/-- `rubi01_01_02_05Rule009ThreeQuarticBinomialPowersExpansion` with a change: the condition a d ≠ b c. Without it: the result divides by b c - a d, so
it has no value where that is 0, although the integrand has one. -/
def rubi01_01_02_05Rule009ThreeQuarticBinomialPowersExpansionNondegenerate : CalculusRule := {rubi01_01_02_05Rule009ThreeQuarticBinomialPowersExpansion with
  id := rubi01_01_02_05Rule009ThreeQuarticBinomialPowersExpansion.id ++ "Nondegenerate"
  conditions := rubi01_01_02_05Rule009ThreeQuarticBinomialPowersExpansion.conditions ++ [.ne (.app2 .add (.app2 .mul (.var "a") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c"))) (.int 0)]}

theorem rubi01_01_02_05Rule009ThreeQuarticBinomialPowersExpansionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_05Rule009ThreeQuarticBinomialPowersExpansionNondegenerate.conditions rubi01_01_02_05Rule009ThreeQuarticBinomialPowersExpansionNondegenerate.body rubi01_01_02_05Rule009ThreeQuarticBinomialPowersExpansionNondegenerate.result rubi01_01_02_05Rule009ThreeQuarticBinomialPowersExpansionNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_05Rule009ThreeQuarticBinomialPowersExpansionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_05Rule009ThreeQuarticBinomialPowersExpansionNondegenerate, rubi01_01_02_05Rule009ThreeQuarticBinomialPowersExpansion, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨H8, H9⟩ := hF
  replace H8 := H8.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 3 4 (by decide) (by norm_num))
  have hp1 := L.shift (v := a + b * x ^ 4) (e := 1 * 4⁻¹) (r := (P.pow (a + b * x ^ 4) (3 * 4⁻¹))⁻¹ * (a + b * x ^ 4)) (-1) 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, and_true]
  have hn1 : c + d * x ^ 4 ≠ 0 := fun h => H9 (by linear_combination P.pow (a + b * x ^ 4) (3 * 4⁻¹) * h)
  have hn2 : c + d * x ^ 4 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn3 : a * d - b * c ≠ 0 := fun h => H7 (by linear_combination h)
  have hn4 : b * c + -1 * a * d ≠ 0 := fun h => hn3 (by linear_combination -h)
  refine ⟨⟨⟨Or.inr H8, (L.pow_ne H8)⟩, Or.inr hp1.1, hn2⟩, ⟨hn4, hn4⟩, ?_⟩
  have hx1 : P.pow (a + b * x ^ 4) (3 * 4⁻¹) ≠ 0 := (L.pow_ne H8)
  generalize P.pow (a + b * x ^ 4) (3 * 4⁻¹) = X1 at *
  generalize eD1 : b * c + -1 * a * d = D1 at *
  generalize eD2 : c + d * x ^ 4 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_02_05Rule009ThreeQuarticBinomialPowersExpansionNondegenerate_holds_real : rubi01_01_02_05Rule009ThreeQuarticBinomialPowersExpansionNondegenerate.HoldsForAllExponents .real := rubi01_01_02_05Rule009ThreeQuarticBinomialPowersExpansionNondegenerate_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_05Rule009ThreeQuarticBinomialPowersExpansionNondegenerate_holds_complex : rubi01_01_02_05Rule009ThreeQuarticBinomialPowersExpansionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_05Rule009ThreeQuarticBinomialPowersExpansionNondegenerate_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
