module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_02_03.StatedRules012To022
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Rubi section 3.2.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

end OSR.Rubi

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi03_02_03Rule019PolynomialTimesPowerOfLogOfPowerOfTwoLinearPowersOverPolynomialRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi03_02_03Rule019PolynomialTimesPowerOfLogOfPowerOfTwoLinearPowersOverPolynomialRewriting.conditions rubi03_02_03Rule019PolynomialTimesPowerOfLogOfPowerOfTwoLinearPowersOverPolynomialRewriting.body rubi03_02_03Rule019PolynomialTimesPowerOfLogOfPowerOfTwoLinearPowersOverPolynomialRewriting.result rubi03_02_03Rule019PolynomialTimesPowerOfLogOfPowerOfTwoLinearPowersOverPolynomialRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi03_02_03Rule019PolynomialTimesPowerOfLogOfPowerOfTwoLinearPowersOverPolynomialRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_zero] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "a" = a, env "b" = b, env "p" = p, env "c" = c,
      env "d" = d, env "q" = q, env "r" = r, env "s" = s at *
  obtain ⟨⟨k1, rfl⟩, Hg1, -, -, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨⟨H8, H9, H10⟩, ⟨⟨⟨H11, H12⟩, H13⟩, H14⟩, H15⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := I.ln (e * P.pow (f * P.pow (a + b * x) p * P.pow (c + d
      * x) q) r)) (e := (k1 : 𝕜)) (r := I.ln (e * P.pow (f * P.pow (a + b * x) p * P.pow (c + d
      * x) q) r) ^ k1) k1 (L.pow.ne_zero _ _ H15)
      (by ring) (rfl)
  simp only [hp1.2]
  refine ⟨⟨⟨⟨⟨⟨H11, H12⟩, H13⟩, H14⟩, hp1.1⟩, H8, H9, H10⟩, ?_⟩
  ring

theorem rubi03_02_03Rule019PolynomialTimesPowerOfLogOfPowerOfTwoLinearPowersOverPolynomialRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_02_03Rule019PolynomialTimesPowerOfLogOfPowerOfTwoLinearPowersOverPolynomialRewriting.heads rubi03_02_03Rule019PolynomialTimesPowerOfLogOfPowerOfTwoLinearPowersOverPolynomialRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_02_03Rule019PolynomialTimesPowerOfLogOfPowerOfTwoLinearPowersOverPolynomialRewriting.heads, Heads.isPolynomial], fun E _ => rubi03_02_03Rule019PolynomialTimesPowerOfLogOfPowerOfTwoLinearPowersOverPolynomialRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi03_02_03Rule019PolynomialTimesPowerOfLogOfPowerOfTwoLinearPowersOverPolynomialRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_02_03Rule019PolynomialTimesPowerOfLogOfPowerOfTwoLinearPowersOverPolynomialRewriting.heads rubi03_02_03Rule019PolynomialTimesPowerOfLogOfPowerOfTwoLinearPowersOverPolynomialRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi03_02_03Rule019PolynomialTimesPowerOfLogOfPowerOfTwoLinearPowersOverPolynomialRewriting.heads, Heads.isPolynomial], fun E _ => rubi03_02_03Rule019PolynomialTimesPowerOfLogOfPowerOfTwoLinearPowersOverPolynomialRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi03_02_03Rule020PolynomialTimesPowerOfLogOfPowerOfTwoLinearPowersOverPolynomialUnevaluated_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi03_02_03Rule020PolynomialTimesPowerOfLogOfPowerOfTwoLinearPowersOverPolynomialUnevaluated.conditions rubi03_02_03Rule020PolynomialTimesPowerOfLogOfPowerOfTwoLinearPowersOverPolynomialUnevaluated.body rubi03_02_03Rule020PolynomialTimesPowerOfLogOfPowerOfTwoLinearPowersOverPolynomialUnevaluated.result rubi03_02_03Rule020PolynomialTimesPowerOfLogOfPowerOfTwoLinearPowersOverPolynomialUnevaluated.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi03_02_03Rule020PolynomialTimesPowerOfLogOfPowerOfTwoLinearPowersOverPolynomialUnevaluated, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_zero] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "a" = a, env "b" = b, env "p" = p, env "c" = c,
      env "d" = d, env "q" = q, env "r" = r, env "s" = s at *
  obtain ⟨-, -, H1, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain ⟨⟨H9, H10, H11⟩, ⟨⟨⟨H12, H13⟩, H14⟩, H15⟩, H16⟩ := hF
  exact ⟨⟨H9, H10, H11⟩, ⟨⟨⟨H12, H13⟩, H14⟩, H15⟩, H16⟩

theorem rubi03_02_03Rule020PolynomialTimesPowerOfLogOfPowerOfTwoLinearPowersOverPolynomialUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_02_03Rule020PolynomialTimesPowerOfLogOfPowerOfTwoLinearPowersOverPolynomialUnevaluated.heads rubi03_02_03Rule020PolynomialTimesPowerOfLogOfPowerOfTwoLinearPowersOverPolynomialUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_02_03Rule020PolynomialTimesPowerOfLogOfPowerOfTwoLinearPowersOverPolynomialUnevaluated.heads, Heads.isPolynomial], fun E _ => rubi03_02_03Rule020PolynomialTimesPowerOfLogOfPowerOfTwoLinearPowersOverPolynomialUnevaluated_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi03_02_03Rule020PolynomialTimesPowerOfLogOfPowerOfTwoLinearPowersOverPolynomialUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_02_03Rule020PolynomialTimesPowerOfLogOfPowerOfTwoLinearPowersOverPolynomialUnevaluated.heads rubi03_02_03Rule020PolynomialTimesPowerOfLogOfPowerOfTwoLinearPowersOverPolynomialUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi03_02_03Rule020PolynomialTimesPowerOfLogOfPowerOfTwoLinearPowersOverPolynomialUnevaluated.heads, Heads.isPolynomial], fun E _ => rubi03_02_03Rule020PolynomialTimesPowerOfLogOfPowerOfTwoLinearPowersOverPolynomialUnevaluated_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi03_02_03Rule022FunctionTimesPowerOfLogOfPowerOfLinearInProductOfFunctionAndLinearRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi03_02_03Rule022FunctionTimesPowerOfLogOfPowerOfLinearInProductOfFunctionAndLinearRewriting.conditions rubi03_02_03Rule022FunctionTimesPowerOfLogOfPowerOfLinearInProductOfFunctionAndLinearRewriting.body rubi03_02_03Rule022FunctionTimesPowerOfLogOfPowerOfLinearInProductOfFunctionAndLinearRewriting.result rubi03_02_03Rule022FunctionTimesPowerOfLogOfPowerOfLinearInProductOfFunctionAndLinearRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi03_02_03Rule022FunctionTimesPowerOfLogOfPowerOfLinearInProductOfFunctionAndLinearRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_zero] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "g" = g, env "w0" = w0, env "w1" = w1, env "r" = r,
      env "s" = s at *
  obtain ⟨H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨H7, ⟨⟨⟨H8, H9⟩, H10⟩, H11⟩, H12⟩ := hF
  have hp1 := L.shift (v := f * (I.ext.fn "v" [x] + g * (w0 + w1 * x)) * (w0 + w1
      * x)⁻¹) (e := r) (r := P.pow (f * (g + I.ext.fn "v" [x] * (w0 + w1
      * x)⁻¹)) r) 1 0 H10 (by (generalize I.ext.fn "v" [x] = X1 at *; field_simp; ring))
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, and_true]
  exact ⟨H7, ⟨⟨⟨H8, H9⟩, hp1.1⟩, H11⟩, H12⟩

theorem rubi03_02_03Rule022FunctionTimesPowerOfLogOfPowerOfLinearInProductOfFunctionAndLinearRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_02_03Rule022FunctionTimesPowerOfLogOfPowerOfLinearInProductOfFunctionAndLinearRewriting.heads rubi03_02_03Rule022FunctionTimesPowerOfLogOfPowerOfLinearInProductOfFunctionAndLinearRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_02_03Rule022FunctionTimesPowerOfLogOfPowerOfLinearInProductOfFunctionAndLinearRewriting.heads], fun E _ => rubi03_02_03Rule022FunctionTimesPowerOfLogOfPowerOfLinearInProductOfFunctionAndLinearRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi03_02_03Rule022FunctionTimesPowerOfLogOfPowerOfLinearInProductOfFunctionAndLinearRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_02_03Rule022FunctionTimesPowerOfLogOfPowerOfLinearInProductOfFunctionAndLinearRewriting.heads rubi03_02_03Rule022FunctionTimesPowerOfLogOfPowerOfLinearInProductOfFunctionAndLinearRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi03_02_03Rule022FunctionTimesPowerOfLogOfPowerOfLinearInProductOfFunctionAndLinearRewriting.heads], fun E _ => rubi03_02_03Rule022FunctionTimesPowerOfLogOfPowerOfLinearInProductOfFunctionAndLinearRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi03_02_03Rule013LogOfExpOfFunctionTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_02_03Rule013LogOfExpOfFunctionTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReduction.conditions rubi03_02_03Rule013LogOfExpOfFunctionTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReduction.body rubi03_02_03Rule013LogOfExpOfFunctionTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReduction.result rubi03_02_03Rule013LogOfExpOfFunctionTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReduction.integrals := by
  refine L.reduction_holds (derivative% rubi03_02_03Rule013LogOfExpOfFunctionTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi03_02_03Rule013LogOfExpOfFunctionTimesPowerOfLogOfPowerOfTwoLinearPowersOverTwoLinearsReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    IsDifferentiableTerm] at hc hF ⊢
  generalize env "k" = k, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "i" = i,
      env "j" = j, env "g" = g, env "h" = h₀, env "t" = t, env "u" = u, env "e" = e, env "f" = f,
      env "p" = p, env "q" = q, env "r" = r, env "s" = s at *
  obtain ⟨H1, hq1, H2, H3, H4, H5, H6, H7, H8, H9, H10, H11, H12, H13, H14, H15, H16⟩ := hc
  obtain rfl : p = -q := by linear_combination hq1
  obtain ⟨⟨H17, ⟨H18, H19⟩, H20⟩, ⟨⟨⟨H21, H22⟩, H23⟩, H24⟩, H25⟩ := hF
  have hp1 := L.shift (v := g + h₀ * x) (e := t + -1) (r := P.pow (g + h₀ * x) t * (g + h₀
      * x)⁻¹) 1 (-1) H18 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x) (e := (-q) + -1) (r := P.pow (a + b * x) (-q) * (a + b
      * x)⁻¹) 1 (-1) H21 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := c + d * x) (e := q + -1) (r := P.pow (c + d * x) q * (c + d
      * x)⁻¹) 1 (-1) H22 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2]
  have hp4 := L.shift (v := j * P.pow (g + h₀ * x) t) (e := u + -1) (r := P.pow (j
      * P.pow (g + h₀ * x) t) u * (j * P.pow (g + h₀ * x) t)⁻¹) 1 (-1) H19 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := f * P.pow (a + b * x) (-q) * P.pow (c + d
      * x) q) (e := r + -1) (r := P.pow (f * P.pow (a + b * x) (-q) * P.pow (c + d * x) q) r * (f
      * P.pow (a + b * x) (-q) * P.pow (c + d * x) q)⁻¹) 1 (-1) H23 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp4.2, hp5.2]
  have hp6 := L.shift (v := I.ln (e * P.pow (f * P.pow (a + b * x) (-q) * P.pow (c + d
      * x) q) r)) (e := s + 1) (r := P.pow (I.ln (e * P.pow (f * P.pow (a + b * x) (-q)
      * P.pow (c + d * x) q) r)) s * I.ln (e * P.pow (f * P.pow (a + b * x) (-q) * P.pow (c + d
      * x) q) r)) 1 1 H25 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp7 := L.shift (v := I.ln (e * P.pow (f * P.pow (a + b * x) (-q) * P.pow (c + d
      * x) q) r)) (e := s + 1 + -1) (r := P.pow (I.ln (e * P.pow (f * P.pow (a + b * x) (-q)
      * P.pow (c + d * x) q) r)) s) 1 0 H25 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp6.2, hp7.2]
  have hn1 : a * d - b * c ≠ 0 := fun h => H1 (by linear_combination -1 * h)
  have hn2 : s + 1 ≠ 0 := fun h => (sub_ne_zero.2 H2) (by linear_combination h)
  have hn3 : (-q) * r * (s + 1) * (b * c + -1 * a * d) ≠ 0 := by
    rw [show (-q) * r * (s + 1) * (b * c + -1 * a * d) = (a * d - b * c) * q * r * (s + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hn1) (H14)) (H15)) (hn2)
  refine ⟨⟨⟨⟨⟨⟨H21, H22⟩, H23⟩, H24⟩, hp6.1⟩, (L.pow.ne_zero _ _ H18)⟩, ⟨⟨⟨⟨⟨⟨H18, H19⟩, H20⟩,
      ⟨⟨⟨H21, H22⟩, H23⟩, H24⟩, hp6.1⟩, hn3⟩, hn3⟩, fun _ => FunctionHasDerivativeAt.ln lc H20 rfl,
      fun _ => FunctionHasDerivativeAt.ln lc H24 rfl⟩, ?_⟩
  have hx1 : P.pow (f * P.pow (a + b * x) (-q) * P.pow (c + d * x) q) r ≠ 0 := (L.pow_ne H23)
  have hx2 : P.pow (j * P.pow (g + h₀ * x) t) u ≠ 0 := (L.pow_ne H19)
  have hx3 : P.pow (a + b * x) (-q) ≠ 0 := (L.pow_ne H21)
  have hx4 : P.pow (c + d * x) q ≠ 0 := (L.pow_ne H22)
  have hx5 : P.pow (g + h₀ * x) t ≠ 0 := (L.pow_ne H18)
  have hx6 : g + h₀ * x ≠ 0 := (L.pow.ne_zero _ _ H18)
  have hx7 : a + b * x ≠ 0 := (L.pow.ne_zero _ _ H21)
  have hx8 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H22)
  have hn4 : s + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize P.pow (g + h₀ * x) t = X1 at *
  generalize P.pow (a + b * x) (-q) = X2 at *
  generalize P.pow (c + d * x) q = X3 at *
  generalize P.pow (j * X1) u = X4 at *
  generalize P.pow (f * X2 * X3) r = X5 at *
  generalize I.ln (e * X5) = X6 at *
  generalize P.pow X6 s = X7 at *
  generalize I.ln (i * X4) = X8 at *
  generalize eD1 : g + h₀ * x = D1 at *
  generalize eD2 : a + b * x = D2 at *
  generalize eD3 : c + d * x = D3 at *
  generalize eD4 : s + 1 = D4 at *
  generalize eD5 : b * c + -1 * a * d = D5 at *
  field_simp
  subst eD1 eD2 eD3 eD4 eD5
  ring

end

end OSR.Rubi
