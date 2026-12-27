module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_04.StatedRules017To036WithPowersOfLinear
public import OSR.Rubi.Chapter01.Section01_01_01_04.StatedRules038To050AndVersion4_16Rules001To007WithPowersOfLinear
public import OSR.Rubi.Chapter01.Section01_01_01_04.StatedVersion4_16Rules008To024WithPowersOfLinear
public import OSR.Rubi.Chapter01.Section01_01_01_04.StatedVersion4_16Rules025To042WithPowersOfLinear
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.1.4: reduction formulas and closed results, for every exponent -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_01_04Rule021LinearPowerTimesThreeSqrtsOfLinearReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (E : QuadraticRadicandNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_04Rule021LinearPowerTimesThreeSqrtsOfLinearReduction.conditions rubi01_01_01_04Rule021LinearPowerTimesThreeSqrtsOfLinearReduction.body rubi01_01_01_04Rule021LinearPowerTimesThreeSqrtsOfLinearReduction.result rubi01_01_01_04Rule021LinearPowerTimesThreeSqrtsOfLinearReduction.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi01_01_01_04Rule021LinearPowerTimesThreeSqrtsOfLinearReduction) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi01_01_01_04Rule021LinearPowerTimesThreeSqrtsOfLinearReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF hN ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "h" = h₀ at *
  obtain ⟨H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨⟨⟨H6, H7⟩, H8⟩, H9⟩ := hF
  have hp1 := L.shift (v := a + b * x) (e := m + 1) (r := P.pow (a + b * x) m * (a + b * x)) 1 1 H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := a + b * x) (e := m + 1 + -1) (r := P.pow (a + b * x) m) 1 0 H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn1 : d ^ 2 - 4 * c * 0 ≠ 0 := by
    rw [show d ^ 2 - 4 * c * 0 = d ^ 2 by ring]
    exact pow_ne_zero _ H2
  have hn2 : c + d * x ≠ 0 := fun h => E.quadratic c d 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.1.2) hn1 (by linear_combination 1 * h)
  have hn3 : c + d * x ≠ 0 := fun h => hn2 (by linear_combination h)
  have hn4 : f ^ 2 - 4 * e * 0 ≠ 0 := by
    rw [show f ^ 2 - 4 * e * 0 = f ^ 2 by ring]
    exact pow_ne_zero _ H3
  have hn5 : e + f * x ≠ 0 := fun h => E.quadratic e f 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.2) hn4 (by linear_combination 1 * h)
  have hn6 : e + f * x ≠ 0 := fun h => hn5 (by linear_combination h)
  have hn7 : h₀ ^ 2 - 4 * g * 0 ≠ 0 := by
    rw [show h₀ ^ 2 - 4 * g * 0 = h₀ ^ 2 by ring]
    exact pow_ne_zero _ H4
  have hn8 : g + h₀ * x ≠ 0 := fun h => E.quadratic g h₀ 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.2) hn7 (by linear_combination 1 * h)
  have hn9 : g + h₀ * x ≠ 0 := fun h => hn8 (by linear_combination h)
  have hn10 : I.root (c + d * x) 2 * I.root (e + f * x) 2 * I.root (g + h₀ * x) 2 ≠ 0 := by
    rw [show I.root (c + d * x) 2 * I.root (e + f * x) 2 * I.root (g + h₀ * x) 2 = I.root (c + d * x) 2 * I.root (e + f * x) 2 * I.root (g + h₀ * x) 2 by ring]
    exact mul_ne_zero (mul_ne_zero ((L.root_ne_zero H7 hn3)) ((L.root_ne_zero H8 hn6))) ((L.root_ne_zero H9 hn9))
  refine ⟨⟨H6, ⟨⟨H7, H8⟩, H9⟩, hn10⟩, ⟨⟨⟨⟨⟨⟨hp1.1, H7⟩, H8⟩, H9⟩, mul_ne_zero (H1) (H5)⟩, mul_ne_zero (H1) (H5)⟩, ⟨fun _ => hn3, fun _ => hn6⟩, fun _ => hn9⟩, ?_⟩
  have hx1 : I.root (c + d * x) 2 ≠ 0 := (L.root_ne_zero H7 hn3)
  have hx2 : I.root (e + f * x) 2 ≠ 0 := (L.root_ne_zero H8 hn6)
  have hx3 : I.root (g + h₀ * x) 2 ≠ 0 := (L.root_ne_zero H9 hn9)
  have hs1 := L.root_sq _ H7
  have hs2 := L.root_sq _ H8
  have hs3 := L.root_sq _ H9
  generalize P.pow (a + b * x) m = X1 at *
  generalize I.root (c + d * x) 2 = X2 at *
  generalize I.root (e + f * x) 2 = X3 at *
  generalize I.root (g + h₀ * x) 2 = X4 at *
  obtain rfl : c = -(d * x) + X2 ^ 2 := by linear_combination -hs1
  obtain rfl : e = -(f * x) + X3 ^ 2 := by linear_combination -hs2
  obtain rfl : g = -(h₀ * x) + X4 ^ 2 := by linear_combination -hs3
  generalize eD1 : (-(d * x) + X2 ^ 2) + d * x = D1 at *
  generalize eD2 : (-(f * x) + X3 ^ 2) + f * x = D2 at *
  generalize eD3 : (-(h₀ * x) + X4 ^ 2) + h₀ * x = D3 at *
  generalize eD4 : 2 * m + 5 = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  ring

theorem rubi01_01_01_04Rule021LinearPowerTimesThreeSqrtsOfLinearReduction_holds_real : rubi01_01_01_04Rule021LinearPowerTimesThreeSqrtsOfLinearReduction.HoldsForAllExponents .real := rubi01_01_01_04Rule021LinearPowerTimesThreeSqrtsOfLinearReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi01_01_01_04Rule021LinearPowerTimesThreeSqrtsOfLinearReduction_holds_complex : rubi01_01_01_04Rule021LinearPowerTimesThreeSqrtsOfLinearReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_01_04Rule021LinearPowerTimesThreeSqrtsOfLinearReduction_holds_of_laws InterpretationLaws.complex .complex

theorem rubi01_01_01_04Version4_16Rule021LinearPowerTimesThreeSqrtsOfLinearReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (E : QuadraticRadicandNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_04Version4_16Rule021LinearPowerTimesThreeSqrtsOfLinearReduction.conditions rubi01_01_01_04Version4_16Rule021LinearPowerTimesThreeSqrtsOfLinearReduction.body rubi01_01_01_04Version4_16Rule021LinearPowerTimesThreeSqrtsOfLinearReduction.result rubi01_01_01_04Version4_16Rule021LinearPowerTimesThreeSqrtsOfLinearReduction.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi01_01_01_04Version4_16Rule021LinearPowerTimesThreeSqrtsOfLinearReduction) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi01_01_01_04Version4_16Rule021LinearPowerTimesThreeSqrtsOfLinearReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF hN ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "h" = h₀ at *
  obtain ⟨H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨⟨⟨H6, H7⟩, H8⟩, H9⟩ := hF
  have hp1 := L.shift (v := a + b * x) (e := m + 1) (r := P.pow (a + b * x) m * (a + b * x)) 1 1 H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := a + b * x) (e := m + 1 + -1) (r := P.pow (a + b * x) m) 1 0 H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn1 : d ^ 2 - 4 * c * 0 ≠ 0 := by
    rw [show d ^ 2 - 4 * c * 0 = d ^ 2 by ring]
    exact pow_ne_zero _ H2
  have hn2 : c + d * x ≠ 0 := fun h => E.quadratic c d 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.1.2) hn1 (by linear_combination 1 * h)
  have hn3 : c + d * x ≠ 0 := fun h => hn2 (by linear_combination h)
  have hn4 : f ^ 2 - 4 * e * 0 ≠ 0 := by
    rw [show f ^ 2 - 4 * e * 0 = f ^ 2 by ring]
    exact pow_ne_zero _ H3
  have hn5 : e + f * x ≠ 0 := fun h => E.quadratic e f 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.2) hn4 (by linear_combination 1 * h)
  have hn6 : e + f * x ≠ 0 := fun h => hn5 (by linear_combination h)
  have hn7 : h₀ ^ 2 - 4 * g * 0 ≠ 0 := by
    rw [show h₀ ^ 2 - 4 * g * 0 = h₀ ^ 2 by ring]
    exact pow_ne_zero _ H4
  have hn8 : g + h₀ * x ≠ 0 := fun h => E.quadratic g h₀ 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.2) hn7 (by linear_combination 1 * h)
  have hn9 : g + h₀ * x ≠ 0 := fun h => hn8 (by linear_combination h)
  have hn10 : I.root (c + d * x) 2 * I.root (e + f * x) 2 * I.root (g + h₀ * x) 2 ≠ 0 := by
    rw [show I.root (c + d * x) 2 * I.root (e + f * x) 2 * I.root (g + h₀ * x) 2 = I.root (c + d * x) 2 * I.root (e + f * x) 2 * I.root (g + h₀ * x) 2 by ring]
    exact mul_ne_zero (mul_ne_zero ((L.root_ne_zero H7 hn3)) ((L.root_ne_zero H8 hn6))) ((L.root_ne_zero H9 hn9))
  refine ⟨⟨H6, ⟨⟨H7, H8⟩, H9⟩, hn10⟩, ⟨⟨⟨⟨⟨⟨hp1.1, H7⟩, H8⟩, H9⟩, mul_ne_zero (H1) (H5)⟩, mul_ne_zero (H1) (H5)⟩, ⟨fun _ => hn3, fun _ => hn6⟩, fun _ => hn9⟩, ?_⟩
  have hx1 : I.root (c + d * x) 2 ≠ 0 := (L.root_ne_zero H7 hn3)
  have hx2 : I.root (e + f * x) 2 ≠ 0 := (L.root_ne_zero H8 hn6)
  have hx3 : I.root (g + h₀ * x) 2 ≠ 0 := (L.root_ne_zero H9 hn9)
  have hs1 := L.root_sq _ H7
  have hs2 := L.root_sq _ H8
  have hs3 := L.root_sq _ H9
  generalize P.pow (a + b * x) m = X1 at *
  generalize I.root (c + d * x) 2 = X2 at *
  generalize I.root (e + f * x) 2 = X3 at *
  generalize I.root (g + h₀ * x) 2 = X4 at *
  obtain rfl : c = -(d * x) + X2 ^ 2 := by linear_combination -hs1
  obtain rfl : e = -(f * x) + X3 ^ 2 := by linear_combination -hs2
  obtain rfl : g = -(h₀ * x) + X4 ^ 2 := by linear_combination -hs3
  generalize eD1 : (-(d * x) + X2 ^ 2) + d * x = D1 at *
  generalize eD2 : (-(f * x) + X3 ^ 2) + f * x = D2 at *
  generalize eD3 : (-(h₀ * x) + X4 ^ 2) + h₀ * x = D3 at *
  generalize eD4 : 2 * m + 5 = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  ring

theorem rubi01_01_01_04Version4_16Rule021LinearPowerTimesThreeSqrtsOfLinearReduction_holds_real : rubi01_01_01_04Version4_16Rule021LinearPowerTimesThreeSqrtsOfLinearReduction.HoldsForAllExponents .real := rubi01_01_01_04Version4_16Rule021LinearPowerTimesThreeSqrtsOfLinearReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi01_01_01_04Version4_16Rule021LinearPowerTimesThreeSqrtsOfLinearReduction_holds_complex : rubi01_01_01_04Version4_16Rule021LinearPowerTimesThreeSqrtsOfLinearReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_01_04Version4_16Rule021LinearPowerTimesThreeSqrtsOfLinearReduction_holds_of_laws InterpretationLaws.complex .complex

theorem rubi01_01_01_04Rule041TwoLinearPowersOverTwoSqrtsOfLinearRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_04Rule041TwoLinearPowersOverTwoSqrtsOfLinearRewriting.conditions rubi01_01_01_04Rule041TwoLinearPowersOverTwoSqrtsOfLinearRewriting.body rubi01_01_01_04Rule041TwoLinearPowersOverTwoSqrtsOfLinearRewriting.result rubi01_01_01_04Rule041TwoLinearPowersOverTwoSqrtsOfLinearRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_01_04Rule041TwoLinearPowersOverTwoSqrtsOfLinearRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_04Rule041TwoLinearPowersOverTwoSqrtsOfLinearRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "e" = e, env "f" = f, env "g" = g, env "h" = h₀ at *
  obtain ⟨k1, hi1⟩ := hc
  obtain rfl : n = (k1 : 𝕜) - 1 / 2 := by linear_combination hi1
  obtain ⟨⟨H1, H2⟩, ⟨H3, H4⟩, H5⟩ := hF
  have hr1 := L.root_of_half _ _ k1 H2 (by push_cast; ring)
  have hz1 : (c + d * x) ^ (k1 - 1) = (c + d * x) ^ k1 * (c + d * x)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H2) 1 (-1) (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hb1 : (c + d * x) ^ (k1 - 1) = (c + d * x) ^ k1 * (c + d * x)⁻¹ := hz1
  have hp1 := L.pow_eq_of_half_integer_exponent (v := c + d * x) (e := (k1 : 𝕜) - 1 / 2) (r := I.root (c + d * x) 2 * ((c + d * x) ^ k1 * (c + d * x)⁻¹)) (k1 - 1) H2
      (by push_cast; ring) (by rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.pow_eq_of_zpow_eq (v := c + d * x) (e := (k1 : 𝕜) - 1 / 2 + 1 * 2⁻¹) (r := (c + d * x) ^ k1) k1 ((L.pow.ne_zero _ _ H2))
      (by push_cast; ring) (rfl)
  simp only [hp1.2, hp2.2, and_true]
  have hn1 : I.root (e + f * x) 2 ≠ 0 := fun h => H5 (by linear_combination I.root (g + h₀ * x) 2 * h)
  have hn2 : I.root (g + h₀ * x) 2 ≠ 0 := fun h => H5 (by linear_combination I.root (e + f * x) 2 * h)
  have hn3 : I.root (c + d * x) 2 * I.root (e + f * x) 2 * I.root (g + h₀ * x) 2 ≠ 0 := by
    rw [show I.root (c + d * x) 2 * I.root (e + f * x) 2 * I.root (g + h₀ * x) 2 = I.root (c + d * x) 2 * I.root (e + f * x) 2 * I.root (g + h₀ * x) 2 by ring]
    exact mul_ne_zero (mul_ne_zero ((L.root_ne_zero hr1 (L.pow.ne_zero _ _ H2))) (hn1)) (hn2)
  refine ⟨⟨⟨⟨⟨hr1, H3⟩, H4⟩, hn3⟩, H1, hp2.1⟩, ?_⟩
  have hx1 : I.root (c + d * x) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H2))
  have hx2 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H2)
  have hs1 := L.root_sq _ hr1
  generalize P.pow (a + b * x) m = X1 at *
  generalize I.root (c + d * x) 2 = X2 at *
  generalize (c + d * x) ^ k1 = X3 at *
  generalize I.root (e + f * x) 2 = X4 at *
  generalize I.root (g + h₀ * x) 2 = X5 at *
  obtain rfl : c = -(d * x) + X2 ^ 2 := by linear_combination -hs1
  generalize eD1 : (-(d * x) + X2 ^ 2) + d * x = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_01_01_04Rule041TwoLinearPowersOverTwoSqrtsOfLinearRewriting_holds_real : rubi01_01_01_04Rule041TwoLinearPowersOverTwoSqrtsOfLinearRewriting.HoldsForAllExponents .real := rubi01_01_01_04Rule041TwoLinearPowersOverTwoSqrtsOfLinearRewriting_holds_of_laws InterpretationLaws.real

theorem rubi01_01_01_04Rule041TwoLinearPowersOverTwoSqrtsOfLinearRewriting_holds_complex : rubi01_01_01_04Rule041TwoLinearPowersOverTwoSqrtsOfLinearRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_01_04Rule041TwoLinearPowersOverTwoSqrtsOfLinearRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi01_01_01_04Version4_16Rule039TwoLinearPowersOverTwoSqrtsOfLinearRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_04Version4_16Rule039TwoLinearPowersOverTwoSqrtsOfLinearRewriting.conditions rubi01_01_01_04Version4_16Rule039TwoLinearPowersOverTwoSqrtsOfLinearRewriting.body rubi01_01_01_04Version4_16Rule039TwoLinearPowersOverTwoSqrtsOfLinearRewriting.result rubi01_01_01_04Version4_16Rule039TwoLinearPowersOverTwoSqrtsOfLinearRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_01_04Version4_16Rule039TwoLinearPowersOverTwoSqrtsOfLinearRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_04Version4_16Rule039TwoLinearPowersOverTwoSqrtsOfLinearRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "e" = e, env "f" = f, env "g" = g, env "h" = h₀ at *
  obtain ⟨k1, hi1⟩ := hc
  obtain rfl : n = (k1 : 𝕜) - 1 / 2 := by linear_combination hi1
  obtain ⟨⟨H1, H2⟩, ⟨H3, H4⟩, H5⟩ := hF
  have hr1 := L.root_of_half _ _ k1 H2 (by push_cast; ring)
  have hz1 : (c + d * x) ^ (k1 - 1) = (c + d * x) ^ k1 * (c + d * x)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H2) 1 (-1) (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hb1 : (c + d * x) ^ (k1 - 1) = (c + d * x) ^ k1 * (c + d * x)⁻¹ := hz1
  have hp1 := L.pow_eq_of_half_integer_exponent (v := c + d * x) (e := (k1 : 𝕜) - 1 / 2) (r := I.root (c + d * x) 2 * ((c + d * x) ^ k1 * (c + d * x)⁻¹)) (k1 - 1) H2
      (by push_cast; ring) (by rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.pow_eq_of_zpow_eq (v := c + d * x) (e := (k1 : 𝕜) - 1 / 2 + 1 * 2⁻¹) (r := (c + d * x) ^ k1) k1 ((L.pow.ne_zero _ _ H2))
      (by push_cast; ring) (rfl)
  simp only [hp1.2, hp2.2, and_true]
  have hn1 : I.root (e + f * x) 2 ≠ 0 := fun h => H5 (by linear_combination I.root (g + h₀ * x) 2 * h)
  have hn2 : I.root (g + h₀ * x) 2 ≠ 0 := fun h => H5 (by linear_combination I.root (e + f * x) 2 * h)
  have hn3 : I.root (c + d * x) 2 * I.root (e + f * x) 2 * I.root (g + h₀ * x) 2 ≠ 0 := by
    rw [show I.root (c + d * x) 2 * I.root (e + f * x) 2 * I.root (g + h₀ * x) 2 = I.root (c + d * x) 2 * I.root (e + f * x) 2 * I.root (g + h₀ * x) 2 by ring]
    exact mul_ne_zero (mul_ne_zero ((L.root_ne_zero hr1 (L.pow.ne_zero _ _ H2))) (hn1)) (hn2)
  refine ⟨⟨⟨⟨⟨hr1, H3⟩, H4⟩, hn3⟩, H1, hp2.1⟩, ?_⟩
  have hx1 : I.root (c + d * x) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H2))
  have hx2 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H2)
  have hs1 := L.root_sq _ hr1
  generalize P.pow (a + b * x) m = X1 at *
  generalize I.root (c + d * x) 2 = X2 at *
  generalize (c + d * x) ^ k1 = X3 at *
  generalize I.root (e + f * x) 2 = X4 at *
  generalize I.root (g + h₀ * x) 2 = X5 at *
  obtain rfl : c = -(d * x) + X2 ^ 2 := by linear_combination -hs1
  generalize eD1 : (-(d * x) + X2 ^ 2) + d * x = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_01_01_04Version4_16Rule039TwoLinearPowersOverTwoSqrtsOfLinearRewriting_holds_real : rubi01_01_01_04Version4_16Rule039TwoLinearPowersOverTwoSqrtsOfLinearRewriting.HoldsForAllExponents .real := rubi01_01_01_04Version4_16Rule039TwoLinearPowersOverTwoSqrtsOfLinearRewriting_holds_of_laws InterpretationLaws.real

theorem rubi01_01_01_04Version4_16Rule039TwoLinearPowersOverTwoSqrtsOfLinearRewriting_holds_complex : rubi01_01_01_04Version4_16Rule039TwoLinearPowersOverTwoSqrtsOfLinearRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_01_04Version4_16Rule039TwoLinearPowersOverTwoSqrtsOfLinearRewriting_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
