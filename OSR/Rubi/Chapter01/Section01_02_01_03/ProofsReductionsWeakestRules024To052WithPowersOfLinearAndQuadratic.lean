module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_03.StatedRules001To024WithPowersOfLinearAndQuadratic
public import OSR.Rubi.Chapter01.Section01_02_01_03.StatedRules025To042WithPowersOfLinearAndQuadratic
public import OSR.Rubi.Chapter01.Section01_02_01_03.StatedRules043To060WithPowersOfLinear
public import OSR.Toolkit.HalfShift
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.3: reductions with denominators as their only conditions -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_01_03Rule026TwoLinearPowersTimesQuadraticPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Rule026TwoLinearPowersTimesQuadraticPowerRewriting.conditions rubi01_02_01_03Rule026TwoLinearPowersTimesQuadraticPowerRewriting.body rubi01_02_01_03Rule026TwoLinearPowersTimesQuadraticPowerRewriting.result rubi01_02_01_03Rule026TwoLinearPowersTimesQuadraticPowerRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_03Rule026TwoLinearPowersTimesQuadraticPowerRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_03Rule026TwoLinearPowersTimesQuadraticPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨k1, rfl⟩ := hc
  obtain ⟨⟨H1, H2⟩, H3⟩ := hF
  have hn1 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H3) (by linear_combination (b + c * x) * h)
  have hn2 : b + c * x ≠ 0 := fun h => (L.pow.ne_zero _ _ H3) (by linear_combination x * h)
  have hp1 := L.pow_eq_of_zpow_eq (v := b * x + c * x ^ 2) (e := (k1 : 𝕜)) (r := x ^ k1 * (b + c * x) ^ k1) k1 (L.pow.ne_zero _ _ H3)
      (by push_cast; ring) (by
      rw [show b * x + c * x ^ 2 = x * (b + c * x) by ring, mul_zpow])
  have hp2 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (hn1)
      (by push_cast; ring) (rfl)
  have hn4 : b + c * x ≠ 0 := fun h => hn2 (by linear_combination h)
  have hp3 := L.pow_eq_of_zpow_eq (v := b + c * x) (e := (k1 : 𝕜)) (r := (b + c * x) ^ k1) k1 (hn4)
      (by push_cast; ring) (rfl)
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  refine ⟨⟨⟨⟨hp2.1, H1⟩, H2⟩, hp3.1⟩, ?_⟩
  ring

theorem rubi01_02_01_03Rule026TwoLinearPowersTimesQuadraticPowerRewriting_holds_real : rubi01_02_01_03Rule026TwoLinearPowersTimesQuadraticPowerRewriting.HoldsForAllExponents .real := rubi01_02_01_03Rule026TwoLinearPowersTimesQuadraticPowerRewriting_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_03Rule026TwoLinearPowersTimesQuadraticPowerRewriting_holds_complex : rubi01_02_01_03Rule026TwoLinearPowersTimesQuadraticPowerRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_03Rule026TwoLinearPowersTimesQuadraticPowerRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_01_03Rule024LinearPowerOverProductOfSqrtLinearAndQuadraticRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (S : PowAddHalfEqMulRootLaw I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Rule024LinearPowerOverProductOfSqrtLinearAndQuadraticRewriting.conditions rubi01_02_01_03Rule024LinearPowerOverProductOfSqrtLinearAndQuadraticRewriting.body rubi01_02_01_03Rule024LinearPowerOverProductOfSqrtLinearAndQuadraticRewriting.result rubi01_02_01_03Rule024LinearPowerOverProductOfSqrtLinearAndQuadraticRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_03Rule024LinearPowerOverProductOfSqrtLinearAndQuadraticRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_03Rule024LinearPowerOverProductOfSqrtLinearAndQuadraticRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨H1, H2, H3⟩ := hF
  obtain ⟨hr1, hp2⟩ := S (d + e * x) m (by simpa using hc) H1
  have hv : d + e * x ≠ 0 := L.pow.ne_zero _ _ H1
  simp only [hp2.2, and_true]
  have hn1 : I.root (f + g * x) 2 ≠ 0 := fun h => H3 (by linear_combination (a + b * x + c * x ^ 2) * h)
  have hn2 : I.root (d + e * x) 2 * I.root (f + g * x) 2 ≠ 0 := by
    rw [show I.root (d + e * x) 2 * I.root (f + g * x) 2 = I.root (d + e * x) 2 * I.root (f + g * x) 2 by ring]
    exact mul_ne_zero ((L.root_ne_zero hr1 hv)) (hn1)
  have hn3 : a + b * x + c * x ^ 2 ≠ 0 := fun h => H3 (by linear_combination I.root (f + g * x) 2 * h)
  have hn4 : a + b * x + c * x ^ 2 ≠ 0 := fun h => hn3 (by linear_combination h)
  refine ⟨⟨⟨⟨hr1, H2⟩, hn2⟩, hp2.1, hn4⟩, ?_⟩
  have hx1 : I.root (d + e * x) 2 ≠ 0 := (L.root_ne_zero hr1 hv)
  generalize I.root (d + e * x) 2 = X1 at *
  generalize P.pow (d + e * x) m = X2 at *
  generalize I.root (f + g * x) 2 = X3 at *
  field_simp

theorem rubi01_02_01_03Rule024LinearPowerOverProductOfSqrtLinearAndQuadraticRewriting_holds_real : rubi01_02_01_03Rule024LinearPowerOverProductOfSqrtLinearAndQuadraticRewriting.HoldsForAllExponents .real := rubi01_02_01_03Rule024LinearPowerOverProductOfSqrtLinearAndQuadraticRewriting_holds_of_laws InterpretationLaws.real .real

theorem rubi01_02_01_03Rule024LinearPowerOverProductOfSqrtLinearAndQuadraticRewriting_holds_complex : rubi01_02_01_03Rule024LinearPowerOverProductOfSqrtLinearAndQuadraticRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_03Rule024LinearPowerOverProductOfSqrtLinearAndQuadraticRewriting_holds_of_laws InterpretationLaws.complex .complex

theorem rubi01_02_01_03Rule025TwoLinearPowersOverQuadraticRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Rule025TwoLinearPowersOverQuadraticRewriting.conditions rubi01_02_01_03Rule025TwoLinearPowersOverQuadraticRewriting.body rubi01_02_01_03Rule025TwoLinearPowersOverQuadraticRewriting.result rubi01_02_01_03Rule025TwoLinearPowersOverQuadraticRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_03Rule025TwoLinearPowersOverQuadraticRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_03Rule025TwoLinearPowersOverQuadraticRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨⟨H1, H2⟩, H3⟩ := hF
  refine ⟨⟨⟨H1, H2⟩, H3⟩, ?_⟩
  ring

theorem rubi01_02_01_03Rule025TwoLinearPowersOverQuadraticRewriting_holds_real : rubi01_02_01_03Rule025TwoLinearPowersOverQuadraticRewriting.HoldsForAllExponents .real := rubi01_02_01_03Rule025TwoLinearPowersOverQuadraticRewriting_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_03Rule025TwoLinearPowersOverQuadraticRewriting_holds_complex : rubi01_02_01_03Rule025TwoLinearPowersOverQuadraticRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_03Rule025TwoLinearPowersOverQuadraticRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_01_03Rule052LinearPowerTimesLinearTimesQuadraticPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Rule052LinearPowerTimesLinearTimesQuadraticPowerRewriting.conditions rubi01_02_01_03Rule052LinearPowerTimesLinearTimesQuadraticPowerRewriting.body rubi01_02_01_03Rule052LinearPowerTimesLinearTimesQuadraticPowerRewriting.result rubi01_02_01_03Rule052LinearPowerTimesLinearTimesQuadraticPowerRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_03Rule052LinearPowerTimesLinearTimesQuadraticPowerRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_03Rule052LinearPowerTimesLinearTimesQuadraticPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨H1, H2⟩ := hF
  refine ⟨⟨H2, H1⟩, ?_⟩
  ring

theorem rubi01_02_01_03Rule052LinearPowerTimesLinearTimesQuadraticPowerRewriting_holds_real : rubi01_02_01_03Rule052LinearPowerTimesLinearTimesQuadraticPowerRewriting.HoldsForAllExponents .real := rubi01_02_01_03Rule052LinearPowerTimesLinearTimesQuadraticPowerRewriting_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_03Rule052LinearPowerTimesLinearTimesQuadraticPowerRewriting_holds_complex : rubi01_02_01_03Rule052LinearPowerTimesLinearTimesQuadraticPowerRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_03Rule052LinearPowerTimesLinearTimesQuadraticPowerRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_01_03Rule044TwoLinearsTimesQuadraticPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Rule044TwoLinearsTimesQuadraticPowerReduction.conditions rubi01_02_01_03Rule044TwoLinearsTimesQuadraticPowerReduction.body rubi01_02_01_03Rule044TwoLinearsTimesQuadraticPowerReduction.result rubi01_02_01_03Rule044TwoLinearsTimesQuadraticPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_03Rule044TwoLinearsTimesQuadraticPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_03Rule044TwoLinearsTimesQuadraticPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨H1, H2, H3⟩ := hc
  have hp1 := L.shift (v := a + b * x + c * x ^ 2) (e := p + 1) (r := P.pow (a + b * x + c * x ^ 2) p * (a + b * x + c * x ^ 2)) 1 1 hF rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := a + b * x + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b * x + c * x ^ 2) p) 1 0 hF rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn1 : 4 * a * c - b ^ 2 ≠ 0 := fun h => H2 (by linear_combination h)
  have hn2 : c * (p + 1) * (b ^ 2 + -1 * 4 * a * c) ≠ 0 := by
    rw [show c * (p + 1) * (b ^ 2 + -1 * 4 * a * c) = (-1) * (4 * a * c - b ^ 2) * c * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (H1)) (H3)
  refine ⟨hp1.1, ⟨⟨hp1.1, hn2⟩, hn2⟩, ?_⟩
  have hn3 : b ^ 2 + -1 * 4 * a * c ≠ 0 := fun h => hn1 (by linear_combination -h)
  generalize P.pow (a + b * x + c * x ^ 2) p = X1 at *
  generalize eD1 : p + 1 = D1 at *
  generalize eD2 : b ^ 2 + -1 * 4 * a * c = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_01_03Rule044TwoLinearsTimesQuadraticPowerReduction_holds_real : rubi01_02_01_03Rule044TwoLinearsTimesQuadraticPowerReduction.HoldsForAllExponents .real := rubi01_02_01_03Rule044TwoLinearsTimesQuadraticPowerReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_03Rule044TwoLinearsTimesQuadraticPowerReduction_holds_complex : rubi01_02_01_03Rule044TwoLinearsTimesQuadraticPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_03Rule044TwoLinearsTimesQuadraticPowerReduction_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_01_03Rule049LinearPowerTimesLinearTimesQuadraticPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Rule049LinearPowerTimesLinearTimesQuadraticPowerReduction.conditions rubi01_02_01_03Rule049LinearPowerTimesLinearTimesQuadraticPowerReduction.body rubi01_02_01_03Rule049LinearPowerTimesLinearTimesQuadraticPowerReduction.result rubi01_02_01_03Rule049LinearPowerTimesLinearTimesQuadraticPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_03Rule049LinearPowerTimesLinearTimesQuadraticPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_03Rule049LinearPowerTimesLinearTimesQuadraticPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨H1, H2, H3, H4⟩ := hc
  obtain ⟨H5, H6⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + 1) (r := P.pow (d + e * x) m * (d + e * x)) 1 1 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := d + e * x) (e := m + 1 + -1) (r := P.pow (d + e * x) m) 1 0 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := a + b * x + c * x ^ 2) (e := p + -1) (r := P.pow (a + b * x + c * x ^ 2) p * (a + b * x + c * x ^ 2)⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := d + e * x) (e := m + 2) (r := P.pow (d + e * x) m * (d + e * x) ^ 2) 1 2 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.shift (v := a + b * x + c * x ^ 2) (e := p + -1 * 1) (r := P.pow (a + b * x + c * x ^ 2) p * (a + b * x + c * x ^ 2)⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  have hn1 : a * e ^ 2 - b * d * e + c * d ^ 2 ≠ 0 := fun h => H4 (by linear_combination h)
  have hn2 : e ^ 2 * (m + 1) * (m + 2) * (c * d ^ 2 + -1 * b * d * e + a * e ^ 2) ≠ 0 := by
    rw [show e ^ 2 * (m + 1) * (m + 2) * (c * d ^ 2 + -1 * b * d * e + a * e ^ 2) = (m + 1) * (m + 2) * e ^ 2 * (a * e ^ 2 - b * d * e + c * d ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H2) (H3)) (pow_ne_zero _ H1)) (hn1)
  refine ⟨⟨hp4.1, hp5.1⟩, ⟨⟨⟨hp1.1, H6⟩, hn2⟩, hn2⟩, ?_⟩
  have hx1 : a + b * x + c * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hn3 : c * d ^ 2 + -1 * b * d * e + a * e ^ 2 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (a + b * x + c * x ^ 2) p = X2 at *
  generalize eD1 : a + b * x + c * x ^ 2 = D1 at *
  generalize eD2 : m + 1 = D2 at *
  generalize eD3 : m + 2 = D3 at *
  generalize eD4 : c * d ^ 2 + -1 * b * d * e + a * e ^ 2 = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  ring

theorem rubi01_02_01_03Rule049LinearPowerTimesLinearTimesQuadraticPowerReduction_holds_real : rubi01_02_01_03Rule049LinearPowerTimesLinearTimesQuadraticPowerReduction.HoldsForAllExponents .real := rubi01_02_01_03Rule049LinearPowerTimesLinearTimesQuadraticPowerReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_03Rule049LinearPowerTimesLinearTimesQuadraticPowerReduction_holds_complex : rubi01_02_01_03Rule049LinearPowerTimesLinearTimesQuadraticPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_03Rule049LinearPowerTimesLinearTimesQuadraticPowerReduction_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
