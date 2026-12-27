module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_01.StatedRules007To022AndVersion4_16Rule003
public import OSR.Toolkit.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.LocallyConstantBases
import OSR.Toolkit.LogAbs

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.1.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

end OSR.Rubi

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_01_01Rule007FunctionTimesFunctionPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_01Rule007FunctionTimesFunctionPowerRewriting.conditions rubi01_01_01_01Rule007FunctionTimesFunctionPowerRewriting.body rubi01_01_01_01Rule007FunctionTimesFunctionPowerRewriting.result rubi01_01_01_01Rule007FunctionTimesFunctionPowerRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_01Rule007FunctionTimesFunctionPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨H1, H2⟩ := hc
  obtain ⟨H3, ⟨⟨H4, H5⟩, H6⟩, H7, H8⟩ := hF
  have hp1 := L.shift (v := (a + b)
      * I.ext.fn "v" [x] + I.ext.fn "w" [x]) (e := I.ext.fn "p" [x]) (r := P.pow (a
      * I.ext.fn "v" [x] + b
      * I.ext.fn "v" [x] + I.ext.fn "w" [x]) (I.ext.fn "p" [x])) 1 0 H8 (by ring)
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, and_true]
  exact ⟨H3, ⟨H5, H6⟩, H7, hp1.1⟩

theorem rubi01_01_01_01Rule007FunctionTimesFunctionPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_01Rule007FunctionTimesFunctionPowerRewriting.heads rubi01_01_01_01Rule007FunctionTimesFunctionPowerRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_01Rule007FunctionTimesFunctionPowerRewriting.heads], fun E _ => rubi01_01_01_01Rule007FunctionTimesFunctionPowerRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_01_01_01Rule007FunctionTimesFunctionPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_01Rule007FunctionTimesFunctionPowerRewriting.heads rubi01_01_01_01Rule007FunctionTimesFunctionPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_01Rule007FunctionTimesFunctionPowerRewriting.heads], fun E _ => rubi01_01_01_01Rule007FunctionTimesFunctionPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi01_01_01_01Rule008FunctionTimesPolynomialPowerUnevaluated_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_01Rule008FunctionTimesPolynomialPowerUnevaluated.conditions rubi01_01_01_01Rule008FunctionTimesPolynomialPowerUnevaluated.body rubi01_01_01_01Rule008FunctionTimesPolynomialPowerUnevaluated.result rubi01_01_01_01Rule008FunctionTimesPolynomialPowerUnevaluated.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_01Rule008FunctionTimesPolynomialPowerUnevaluated, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.cast_zero] at hc hF ⊢
  generalize env "p" = p at *
  obtain ⟨-, -, H1⟩ := hc
  obtain ⟨H2, H3, H4⟩ := hF
  exact ⟨H2, H3, H4⟩

theorem rubi01_01_01_01Rule008FunctionTimesPolynomialPowerUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_01Rule008FunctionTimesPolynomialPowerUnevaluated.heads rubi01_01_01_01Rule008FunctionTimesPolynomialPowerUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_01Rule008FunctionTimesPolynomialPowerUnevaluated.heads, Heads.isPolynomial], fun E _ => rubi01_01_01_01Rule008FunctionTimesPolynomialPowerUnevaluated_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_01_01_01Rule008FunctionTimesPolynomialPowerUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_01Rule008FunctionTimesPolynomialPowerUnevaluated.heads rubi01_01_01_01Rule008FunctionTimesPolynomialPowerUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_01Rule008FunctionTimesPolynomialPowerUnevaluated.heads, Heads.isPolynomial], fun E _ => rubi01_01_01_01Rule008FunctionTimesPolynomialPowerUnevaluated_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi01_01_01_01Rule010FunctionTimesXPowerTimesPowerOfProductOfXPowerAndPolynomialRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_01Rule010FunctionTimesXPowerTimesPowerOfProductOfXPowerAndPolynomialRewriting.conditions rubi01_01_01_01Rule010FunctionTimesXPowerTimesPowerOfProductOfXPowerAndPolynomialRewriting.body rubi01_01_01_01Rule010FunctionTimesXPowerTimesPowerOfProductOfXPowerAndPolynomialRewriting.result rubi01_01_01_01Rule010FunctionTimesXPowerTimesPowerOfProductOfXPowerAndPolynomialRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_01Rule010FunctionTimesXPowerTimesPowerOfProductOfXPowerAndPolynomialRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_one, Int.cast_zero] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "r" = r, env "p" = p at *
  obtain ⟨-, ⟨k1, rfl⟩, ⟨k2, rfl⟩, Hg1, H1, H2, H3⟩ := hc
  obtain ⟨⟨H4, H5⟩, ⟨H6, H7⟩, H8⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k2 : 𝕜)) (r := x ^ k2) k2 (L.pow.ne_zero _ _ H6)
      (by ring) (rfl)
  have hp2 := L.pow_eq_of_zpow_eq (v := e) (e := (k1 : 𝕜) * (k2 : 𝕜)) (r := e ^ (k1 * k2)) (k1 * k2) (H1)
      (by push_cast; ring) (rfl)
  have hb1 : (e * x) ^ (k1 * k2) = e ^ (k1 * k2) * x ^ (k1 * k2) := by
    rw [show e * x = e * x by ring, mul_zpow]
  have hp3 := L.shift (v := e * x) (e := m + (k1 : 𝕜) * (k2 : 𝕜)) (r := P.pow (e * x) m
      * (e ^ (k1 * k2) * x ^ (k1 * k2))) 1 (k1 * k2) H5 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2] at H8 ⊢
  have hz1 : (x ^ k2) ^ k1 = x ^ (k1 * k2) := by
    rw [← zpow_mul, show k2 * k1 = k1 * k2 by ring]
  have hn1 : I.ext.fn "Px" [x] ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by linear_combination x ^ k2 * h)
  have hp4 := L.pow_eq_of_zpow_eq (v := x ^ k2 * I.ext.fn "Px" [x]) (e := (k1 : 𝕜)) (r := x ^ (k1 * k2)
      * I.ext.fn "Px" [x] ^ k1) k1 (L.pow.ne_zero _ _ H8)
      (by ring) (by
      rw [show x ^ k2 * I.ext.fn "Px" [x] = x ^ k2 * I.ext.fn "Px" [x] by ring, mul_zpow, hz1])
  have hp5 := L.pow_eq_of_zpow_eq (v := I.ext.fn "Px" [x]) (e := (k1 : 𝕜)) (r := I.ext.fn "Px" [x] ^ k1) k1 (hn1)
      (by ring) (rfl)
  simp only [hp4.2, hp5.2]
  refine ⟨⟨⟨H4, hp3.1⟩, H7, hp5.1⟩, ⟨hp2.1, (zpow_ne_zero (k1 * k2) H1)⟩, ?_⟩
  have hx1 : e ^ (k1 * k2) ≠ 0 := (zpow_ne_zero (k1 * k2) H1)
  generalize I.ext.fn "Px" [x] = X1 at *
  generalize P.pow (e * x) m = X2 at *
  generalize x ^ k2 = X3 at *
  generalize e ^ (k1 * k2) = X4 at *
  generalize x ^ (k1 * k2) = X5 at *
  generalize X1 ^ k1 = X6 at *
  generalize I.ext.fn "u" [x] = X7 at *
  field_simp

theorem rubi01_01_01_01Rule010FunctionTimesXPowerTimesPowerOfProductOfXPowerAndPolynomialRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_01Rule010FunctionTimesXPowerTimesPowerOfProductOfXPowerAndPolynomialRewriting.heads rubi01_01_01_01Rule010FunctionTimesXPowerTimesPowerOfProductOfXPowerAndPolynomialRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_01Rule010FunctionTimesXPowerTimesPowerOfProductOfXPowerAndPolynomialRewriting.heads, Heads.isPolynomial], fun E _ => rubi01_01_01_01Rule010FunctionTimesXPowerTimesPowerOfProductOfXPowerAndPolynomialRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_01_01_01Rule010FunctionTimesXPowerTimesPowerOfProductOfXPowerAndPolynomialRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_01Rule010FunctionTimesXPowerTimesPowerOfProductOfXPowerAndPolynomialRewriting.heads rubi01_01_01_01Rule010FunctionTimesXPowerTimesPowerOfProductOfXPowerAndPolynomialRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_01Rule010FunctionTimesXPowerTimesPowerOfProductOfXPowerAndPolynomialRewriting.heads, Heads.isPolynomial], fun E _ => rubi01_01_01_01Rule010FunctionTimesXPowerTimesPowerOfProductOfXPowerAndPolynomialRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private theorem hasDerivAt_scaled_linear_log {𝕜 : Type} [NontriviallyNormedField 𝕜]
    {log : 𝕜 → 𝕜} {a b c k t : 𝕜} (hb : b ≠ 0) (hk : k ≠ 0)
    (hl : HasDerivAt log (k * (a + b * t))⁻¹ (k * (a + b * t))) :
    HasDerivAt (fun w => c * log (k * (a + b * w)) * b⁻¹) (c * (a + b * t)⁻¹) t := by
  have hx : HasDerivAt (fun w => k * (a + b * w)) (k * b) t := by
    simpa only [one_mul, mul_one, id] using
      (((hasDerivAt_id t).const_mul b).const_add a).const_mul k
  exact (((hl.comp t hx).const_mul c).mul_const b⁻¹).congr_deriv (by
    rw [mul_inv]
    calc
      _ = c * (a + b * t)⁻¹ * ((k⁻¹ * k) * (b * b⁻¹)) := by ring
      _ = _ := by simp [hb, hk])

/-- Over the reals, write the logarithm of the absolute value. -/
def rubi01_01_01_01Rule022OneOverLinearClosedFormAbsoluteValueForm : CalculusRule := { rubi01_01_01_01Rule022OneOverLinearClosedForm with
  id := "integration.rubi01_01_01_01Rule022OneOverLinearClosedFormAbsoluteValueForm"
  result := .app2 .mul (.app2 .mul (.var "c") (.app1 .ln (.app1 .abs (.app2 .mul (.fn "k" (.args [(.var "a"), (.var "b")])) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))))) (.pow (.var "b") (.int (-1)))
  description := "Reciprocal of a linear function, with the real logarithm of an absolute value" }

def rubi01_01_01_01Rule022OneOverLinearClosedFormAbsoluteValueForm.heads : List HeadSemantics := []

/-- Instance: `a = b = k(a,b) = 1`, with unit numerator, near `x = -2`. -/
theorem rubi01_01_01_01Rule022OneOverLinearClosedFormAbsoluteValueForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_01Rule022OneOverLinearClosedFormAbsoluteValueForm.heads rubi01_01_01_01Rule022OneOverLinearClosedFormAbsoluteValueForm .real := by
  refine ⟨by simp [rubi01_01_01_01Rule022OneOverLinearClosedFormAbsoluteValueForm.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  change AntiderivativeHoldsForAllExponents _ _ "x" rubi01_01_01_01Rule022OneOverLinearClosedFormAbsoluteValueForm.conditions rubi01_01_01_01Rule022OneOverLinearClosedFormAbsoluteValueForm.body rubi01_01_01_01Rule022OneOverLinearClosedFormAbsoluteValueForm.result
  intro env hc t hF
  have K := PowerDerivativeLaws.realWithHeads E
  simp [rubi01_01_01_01Rule022OneOverLinearClosedFormAbsoluteValueForm, rubi01_01_01_01Rule022OneOverLinearClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, evalArgumentsWithPowers, K.pow_neg_one, ln_defined_abs_real, ln_abs_real] at hc hF ⊢
  generalize env "a" = a, env "b" = b at *
  generalize (FieldInterpretation.real.withHeadInterpretation E).ext.fn "k" [a, b] = k at *
  generalize env "c" = c at *
  obtain ⟨⟨kd, k0⟩, -, b0⟩ := hc
  have h0 : ∀ᶠ w in 𝓝 t, a + b * w ≠ 0 := hF.mono fun w hw =>
    hw.elim id fun hd => (InterpretationLaws.realWithHeads E).pow.ne_zero _ _ hd
  refine ⟨⟨⟨⟨kd, .of_forall fun w => abs_defined_real E _⟩, k0, h0⟩, .inl b0⟩, ?_⟩
  simpa only [one_mul] using hasDerivAt_scaled_linear_log (a := a) (c := c) b0 k0
    (Real.hasDerivAt_log (mul_ne_zero k0 h0.self_of_nhds))

/-- Keep the complex result unchanged, removing only the principal logarithm's cut. -/
def rubi01_01_01_01Rule022OneOverLinearClosedFormAwayFromBranchCuts : CalculusRule := { rubi01_01_01_01Rule022OneOverLinearClosedForm with
  id := "integration.rubi01_01_01_01Rule022OneOverLinearClosedFormAwayFromBranchCuts"
  offCutComplex := [(.app2 .mul (.fn "k" (.args [(.var "a"), (.var "b")])) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))]
  description := "Reciprocal of a linear function, off the principal logarithm's cut" }

def rubi01_01_01_01Rule022OneOverLinearClosedFormAwayFromBranchCuts.heads : List HeadSemantics := []

private theorem rubi01_01_01_01Rule022OneOverLinearClosedFormAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x" rubi01_01_01_01Rule022OneOverLinearClosedFormAwayFromBranchCuts.conditions rubi01_01_01_01Rule022OneOverLinearClosedFormAwayFromBranchCuts.body rubi01_01_01_01Rule022OneOverLinearClosedFormAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t _ _ e he => ?_
  obtain rfl := List.mem_singleton.1 he
  simp only [rubi01_01_01_01Rule022OneOverLinearClosedFormAwayFromBranchCuts] at hc
  slope_values [rubi01_01_01_01Rule022OneOverLinearClosedForm] at hc
  have hb : env "b" ≠ 0 := by tauto
  have hk : (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "k" [env "a", env "b"] ≠ 0 := by tauto
  exact ⟨.of_forall fun w => by slope_values [rubi01_01_01_01Rule022OneOverLinearClosedFormAwayFromBranchCuts]; tauto,
    (((HasNonzeroDerivativeNear.var t).const_mul hb).const_add (env "a")).const_mul hk⟩

/-- Instance: `a = b = k(a,b) = 1`, with unit numerator, near `x = I`. -/
theorem rubi01_01_01_01Rule022OneOverLinearClosedFormAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_01Rule022OneOverLinearClosedFormAwayFromBranchCuts.heads rubi01_01_01_01Rule022OneOverLinearClosedFormAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [rubi01_01_01_01Rule022OneOverLinearClosedFormAwayFromBranchCuts.heads, AllHeadsHaveMeaning], fun E _ => ⟨rubi01_01_01_01Rule022OneOverLinearClosedFormAwayFromBranchCuts_branch_cuts_thin_complex E, ?_⟩⟩
  change AntiderivativeHoldsForAllExponents _ _ "x" rubi01_01_01_01Rule022OneOverLinearClosedFormAwayFromBranchCuts.conditions (undefinedOnBranchCutsOf rubi01_01_01_01Rule022OneOverLinearClosedFormAwayFromBranchCuts.body rubi01_01_01_01Rule022OneOverLinearClosedFormAwayFromBranchCuts.offCutComplex) rubi01_01_01_01Rule022OneOverLinearClosedFormAwayFromBranchCuts.result
  intro env hc t ht
  have hF := ht.mono fun w hw => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 hw).1
  have hC := ht.mono fun w hw => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 hw).2
  rw [evalWithPowers_undefinedOnBranchCutsOf]
  clear ht
  have K := PowerDerivativeLaws.complexWithHeads E
  simp [rubi01_01_01_01Rule022OneOverLinearClosedFormAwayFromBranchCuts, rubi01_01_01_01Rule022OneOverLinearClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, evalArgumentsWithPowers, K.pow_neg_one] at hc hF hC ⊢
  generalize env "a" = a, env "b" = b at *
  generalize (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "k" [a, b] = k at *
  generalize env "c" = c at *
  obtain ⟨⟨kd, k0⟩, -, b0⟩ := hc
  have hs := hC.2.self_of_nhds
  refine ⟨⟨⟨kd, hC.2.mono fun w hw => show _ from Complex.slitPlane_ne_zero hw⟩, .inl b0⟩, ?_⟩
  simp only [show ∀ w, (FieldInterpretation.complex.withHeadInterpretation E).ln w = Complex.log w from fun _ => rfl]
  simpa only [one_mul] using hasDerivAt_scaled_linear_log (a := a) (c := c) b0 k0
    (Complex.hasDerivAt_log hs)

/-- Over the reals, write the logarithm of the absolute value. -/
def rubi01_01_01_01Version4_16Rule003OneOverLinearClosedFormAbsoluteValueForm : CalculusRule := { rubi01_01_01_01Version4_16Rule003OneOverLinearClosedForm with
  id := "integration.rubi01_01_01_01Version4_16Rule003OneOverLinearClosedFormAbsoluteValueForm"
  result := .app2 .mul (.app1 .ln (.app1 .abs (.app2 .mul (.fn "k" (.args [(.var "a"), (.var "b")])) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.pow (.var "b") (.int (-1)))
  description := "Reciprocal of a linear function, with the real logarithm of an absolute value" }

def rubi01_01_01_01Version4_16Rule003OneOverLinearClosedFormAbsoluteValueForm.heads : List HeadSemantics := []

/-- Instance: `a = b = k(a,b) = 1`, with unit numerator, near `x = -2`. -/
theorem rubi01_01_01_01Version4_16Rule003OneOverLinearClosedFormAbsoluteValueForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_01Version4_16Rule003OneOverLinearClosedFormAbsoluteValueForm.heads rubi01_01_01_01Version4_16Rule003OneOverLinearClosedFormAbsoluteValueForm .real := by
  refine ⟨by simp [rubi01_01_01_01Version4_16Rule003OneOverLinearClosedFormAbsoluteValueForm.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  change AntiderivativeHoldsForAllExponents _ _ "x" rubi01_01_01_01Version4_16Rule003OneOverLinearClosedFormAbsoluteValueForm.conditions rubi01_01_01_01Version4_16Rule003OneOverLinearClosedFormAbsoluteValueForm.body rubi01_01_01_01Version4_16Rule003OneOverLinearClosedFormAbsoluteValueForm.result
  intro env hc t hF
  have K := PowerDerivativeLaws.realWithHeads E
  simp [rubi01_01_01_01Version4_16Rule003OneOverLinearClosedFormAbsoluteValueForm, rubi01_01_01_01Version4_16Rule003OneOverLinearClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, evalArgumentsWithPowers, K.pow_neg_one, ln_defined_abs_real, ln_abs_real] at hc hF ⊢
  generalize env "a" = a, env "b" = b at *
  generalize (FieldInterpretation.real.withHeadInterpretation E).ext.fn "k" [a, b] = k at *
  obtain ⟨⟨kd, k0⟩, -, b0⟩ := hc
  have h0 : ∀ᶠ w in 𝓝 t, a + b * w ≠ 0 := hF.mono fun w hw =>
    hw.elim id fun hd => (InterpretationLaws.realWithHeads E).pow.ne_zero _ _ hd
  refine ⟨⟨⟨⟨kd, .of_forall fun w => abs_defined_real E _⟩, k0, h0⟩, .inl b0⟩, ?_⟩
  simpa only [one_mul] using hasDerivAt_scaled_linear_log (a := a) (c := 1) b0 k0
    (Real.hasDerivAt_log (mul_ne_zero k0 h0.self_of_nhds))

/-- Keep the complex result unchanged, removing only the principal logarithm's cut. -/
def rubi01_01_01_01Version4_16Rule003OneOverLinearClosedFormAwayFromBranchCuts : CalculusRule := { rubi01_01_01_01Version4_16Rule003OneOverLinearClosedForm with
  id := "integration.rubi01_01_01_01Version4_16Rule003OneOverLinearClosedFormAwayFromBranchCuts"
  offCutComplex := [(.app2 .mul (.fn "k" (.args [(.var "a"), (.var "b")])) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))]
  description := "Reciprocal of a linear function, off the principal logarithm's cut" }

def rubi01_01_01_01Version4_16Rule003OneOverLinearClosedFormAwayFromBranchCuts.heads : List HeadSemantics := []

private theorem rubi01_01_01_01Version4_16Rule003OneOverLinearClosedFormAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x" rubi01_01_01_01Version4_16Rule003OneOverLinearClosedFormAwayFromBranchCuts.conditions rubi01_01_01_01Version4_16Rule003OneOverLinearClosedFormAwayFromBranchCuts.body rubi01_01_01_01Version4_16Rule003OneOverLinearClosedFormAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t _ _ e he => ?_
  obtain rfl := List.mem_singleton.1 he
  simp only [rubi01_01_01_01Version4_16Rule003OneOverLinearClosedFormAwayFromBranchCuts] at hc
  slope_values [rubi01_01_01_01Version4_16Rule003OneOverLinearClosedForm] at hc
  have hb : env "b" ≠ 0 := by tauto
  have hk : (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "k" [env "a", env "b"] ≠ 0 := by tauto
  exact ⟨.of_forall fun w => by slope_values [rubi01_01_01_01Version4_16Rule003OneOverLinearClosedFormAwayFromBranchCuts]; tauto,
    (((HasNonzeroDerivativeNear.var t).const_mul hb).const_add (env "a")).const_mul hk⟩

/-- Instance: `a = b = k(a,b) = 1`, with unit numerator, near `x = I`. -/
theorem rubi01_01_01_01Version4_16Rule003OneOverLinearClosedFormAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_01Version4_16Rule003OneOverLinearClosedFormAwayFromBranchCuts.heads rubi01_01_01_01Version4_16Rule003OneOverLinearClosedFormAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [rubi01_01_01_01Version4_16Rule003OneOverLinearClosedFormAwayFromBranchCuts.heads, AllHeadsHaveMeaning], fun E _ => ⟨rubi01_01_01_01Version4_16Rule003OneOverLinearClosedFormAwayFromBranchCuts_branch_cuts_thin_complex E, ?_⟩⟩
  change AntiderivativeHoldsForAllExponents _ _ "x" rubi01_01_01_01Version4_16Rule003OneOverLinearClosedFormAwayFromBranchCuts.conditions (undefinedOnBranchCutsOf rubi01_01_01_01Version4_16Rule003OneOverLinearClosedFormAwayFromBranchCuts.body rubi01_01_01_01Version4_16Rule003OneOverLinearClosedFormAwayFromBranchCuts.offCutComplex) rubi01_01_01_01Version4_16Rule003OneOverLinearClosedFormAwayFromBranchCuts.result
  intro env hc t ht
  have hF := ht.mono fun w hw => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 hw).1
  have hC := ht.mono fun w hw => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 hw).2
  rw [evalWithPowers_undefinedOnBranchCutsOf]
  clear ht
  have K := PowerDerivativeLaws.complexWithHeads E
  simp [rubi01_01_01_01Version4_16Rule003OneOverLinearClosedFormAwayFromBranchCuts, rubi01_01_01_01Version4_16Rule003OneOverLinearClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, evalArgumentsWithPowers, K.pow_neg_one] at hc hF hC ⊢
  generalize env "a" = a, env "b" = b at *
  generalize (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "k" [a, b] = k at *
  obtain ⟨⟨kd, k0⟩, -, b0⟩ := hc
  have hs := hC.2.self_of_nhds
  refine ⟨⟨⟨kd, hC.2.mono fun w hw => show _ from Complex.slitPlane_ne_zero hw⟩, .inl b0⟩, ?_⟩
  simp only [show ∀ w, (FieldInterpretation.complex.withHeadInterpretation E).ln w = Complex.log w from fun _ => rfl]
  simpa only [one_mul] using hasDerivAt_scaled_linear_log (a := a) (c := 1) b0 k0
    (Complex.hasDerivAt_log hs)

end

end OSR.Rubi
