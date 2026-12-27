module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_02.StatedRules001To033
public import OSR.Toolkit.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.LocallyConstantBases
import OSR.Toolkit.LogAbs

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

end OSR.Rubi

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_02_02Rule015XPowerOverQuadraticBinomialUnevaluated_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_02Rule015XPowerOverQuadraticBinomialUnevaluated.conditions rubi01_01_02_02Rule015XPowerOverQuadraticBinomialUnevaluated.body rubi01_01_02_02Rule015XPowerOverQuadraticBinomialUnevaluated.result rubi01_01_02_02Rule015XPowerOverQuadraticBinomialUnevaluated.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_02Rule015XPowerOverQuadraticBinomialUnevaluated, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b at *
  obtain ⟨⟨k1, rfl⟩, -, H1, H2⟩ := hc
  obtain ⟨H3, H4⟩ := hF
  exact ⟨H3, H4⟩

theorem rubi01_01_02_02Rule015XPowerOverQuadraticBinomialUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_02Rule015XPowerOverQuadraticBinomialUnevaluated.heads rubi01_01_02_02Rule015XPowerOverQuadraticBinomialUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_02Rule015XPowerOverQuadraticBinomialUnevaluated.heads], fun E _ => rubi01_01_02_02Rule015XPowerOverQuadraticBinomialUnevaluated_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_01_02_02Rule015XPowerOverQuadraticBinomialUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_02Rule015XPowerOverQuadraticBinomialUnevaluated.heads rubi01_01_02_02Rule015XPowerOverQuadraticBinomialUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_02Rule015XPowerOverQuadraticBinomialUnevaluated.heads], fun E _ => rubi01_01_02_02Rule015XPowerOverQuadraticBinomialUnevaluated_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private theorem hasDerivAt_scaled_quadratic_log {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {log : 𝕜 → 𝕜} {a b k t : 𝕜} (hb : b ≠ 0) (hk : k ≠ 0)
    (hl : HasDerivAt log (k * (a + b * t ^ 2))⁻¹ (k * (a + b * t ^ 2))) :
    HasDerivAt (fun w => log (k * (a + b * w ^ 2)) * (2 * b)⁻¹) (t * (a + b * t ^ 2)⁻¹) t := by
  have hx : HasDerivAt (fun w => k * (a + b * w ^ 2)) (k * (2 * b) * t) t := by
    apply ((((hasDerivAt_id t).pow 2).const_mul b).const_add a |>.const_mul k).congr_deriv
    simp only [id, Nat.cast_ofNat, Nat.add_sub_cancel, pow_one, mul_one]
    ring
  exact ((hl.comp t hx).mul_const (2 * b)⁻¹).congr_deriv (by
    rw [mul_inv]
    calc
      _ = t * (a + b * t ^ 2)⁻¹ * ((k⁻¹ * k) * ((2 * b) * (2 * b)⁻¹)) := by ring
      _ = _ := by rw [inv_mul_cancel₀ hk, mul_inv_cancel₀ (mul_ne_zero two_ne_zero hb), mul_one, mul_one])

/-- Over the reals, write the logarithm of the absolute value. -/
def rubi01_01_02_02Rule001XOverQuadraticBinomialClosedFormAbsoluteValueForm : CalculusRule := { rubi01_01_02_02Rule001XOverQuadraticBinomialClosedForm with
  id := "integration.rubi01_01_02_02Rule001XOverQuadraticBinomialClosedFormAbsoluteValueForm"
  result := .app2 .mul (.app1 .ln (.app1 .abs (.app2 .mul (.fn "k" (.args [(.var "a"), (.var "b")])) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))))) (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))
  description := "x over a quadratic binomial, with the real logarithm of an absolute value" }

def rubi01_01_02_02Rule001XOverQuadraticBinomialClosedFormAbsoluteValueForm.heads : List HeadSemantics := []

/-- Instance: `a = -2`, `b = k(a,b) = 1`, near `x = 1`. -/
theorem rubi01_01_02_02Rule001XOverQuadraticBinomialClosedFormAbsoluteValueForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_02Rule001XOverQuadraticBinomialClosedFormAbsoluteValueForm.heads rubi01_01_02_02Rule001XOverQuadraticBinomialClosedFormAbsoluteValueForm .real := by
  refine ⟨by simp [rubi01_01_02_02Rule001XOverQuadraticBinomialClosedFormAbsoluteValueForm.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  change AntiderivativeHoldsForAllExponents _ _ "x" rubi01_01_02_02Rule001XOverQuadraticBinomialClosedFormAbsoluteValueForm.conditions rubi01_01_02_02Rule001XOverQuadraticBinomialClosedFormAbsoluteValueForm.body rubi01_01_02_02Rule001XOverQuadraticBinomialClosedFormAbsoluteValueForm.result
  intro env hc t hF
  have K := PowerDerivativeLaws.realWithHeads E
  simp [rubi01_01_02_02Rule001XOverQuadraticBinomialClosedFormAbsoluteValueForm, rubi01_01_02_02Rule001XOverQuadraticBinomialClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, evalArgumentsWithPowers, K.pow_neg_one, K.pow_two, ln_defined_abs_real, ln_abs_real] at hc hF ⊢
  generalize env "a" = a, env "b" = b at *
  generalize (FieldInterpretation.real.withHeadInterpretation E).ext.fn "k" [a, b] = k at *
  obtain ⟨⟨kd, k0⟩, -, b0⟩ := hc
  have h0 : ∀ᶠ w in 𝓝 t, a + b * w ^ 2 ≠ 0 := hF.mono fun w hw =>
    hw.elim id fun hd => (InterpretationLaws.realWithHeads E).pow.ne_zero _ _ hd
  refine ⟨⟨⟨⟨kd, .of_forall fun w => abs_defined_real E _⟩, k0, h0⟩, .inl b0⟩, ?_⟩
  simpa only [one_mul, mul_inv, mul_comm (2⁻¹) b⁻¹] using hasDerivAt_scaled_quadratic_log (a := a) b0 k0
    (Real.hasDerivAt_log (mul_ne_zero k0 h0.self_of_nhds))

/-- Keep the complex result unchanged, removing only the principal logarithm's cut. -/
def rubi01_01_02_02Rule001XOverQuadraticBinomialClosedFormAwayFromBranchCuts : CalculusRule := { rubi01_01_02_02Rule001XOverQuadraticBinomialClosedForm with
  id := "integration.rubi01_01_02_02Rule001XOverQuadraticBinomialClosedFormAwayFromBranchCuts"
  offCutComplex := [(.app2 .mul (.fn "k" (.args [(.var "a"), (.var "b")])) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))))]
  description := "x over a quadratic binomial, off the principal logarithm's cut" }

def rubi01_01_02_02Rule001XOverQuadraticBinomialClosedFormAwayFromBranchCuts.heads : List HeadSemantics := []

private theorem rubi01_01_02_02Rule001XOverQuadraticBinomialClosedFormAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x" rubi01_01_02_02Rule001XOverQuadraticBinomialClosedFormAwayFromBranchCuts.conditions rubi01_01_02_02Rule001XOverQuadraticBinomialClosedFormAwayFromBranchCuts.body rubi01_01_02_02Rule001XOverQuadraticBinomialClosedFormAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t _ _ e he => ?_
  obtain rfl := List.mem_singleton.1 he
  simp only [rubi01_01_02_02Rule001XOverQuadraticBinomialClosedFormAwayFromBranchCuts] at hc
  slope_values [rubi01_01_02_02Rule001XOverQuadraticBinomialClosedForm] at hc
  have hb : env "b" ≠ 0 := by tauto
  have hk : (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "k" [env "a", env "b"] ≠ 0 := by tauto
  exact ⟨.of_forall fun w => by slope_values [rubi01_01_02_02Rule001XOverQuadraticBinomialClosedFormAwayFromBranchCuts]; tauto,
    ((((HasNonzeroDerivativeNear.sq t).const_mul hb).const_add (env "a")).const_mul hk).congr fun v => by
      simp [exprValue, evalWithPowers, evalArgumentsWithPowers, (InterpretationLaws.complexWithHeads E).pow.pow_two]⟩

/-- Instance: `a = -2`, `b = k(a,b) = 1`, near `x = 1+I`. -/
theorem rubi01_01_02_02Rule001XOverQuadraticBinomialClosedFormAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_02Rule001XOverQuadraticBinomialClosedFormAwayFromBranchCuts.heads rubi01_01_02_02Rule001XOverQuadraticBinomialClosedFormAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [rubi01_01_02_02Rule001XOverQuadraticBinomialClosedFormAwayFromBranchCuts.heads, AllHeadsHaveMeaning], fun E _ => ⟨rubi01_01_02_02Rule001XOverQuadraticBinomialClosedFormAwayFromBranchCuts_branch_cuts_thin_complex E, ?_⟩⟩
  change AntiderivativeHoldsForAllExponents _ _ "x" rubi01_01_02_02Rule001XOverQuadraticBinomialClosedFormAwayFromBranchCuts.conditions (undefinedOnBranchCutsOf rubi01_01_02_02Rule001XOverQuadraticBinomialClosedFormAwayFromBranchCuts.body rubi01_01_02_02Rule001XOverQuadraticBinomialClosedFormAwayFromBranchCuts.offCutComplex) rubi01_01_02_02Rule001XOverQuadraticBinomialClosedFormAwayFromBranchCuts.result
  intro env hc t ht
  have hF := ht.mono fun w hw => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 hw).1
  have hC := ht.mono fun w hw => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 hw).2
  rw [evalWithPowers_undefinedOnBranchCutsOf]
  clear ht
  have K := PowerDerivativeLaws.complexWithHeads E
  simp [rubi01_01_02_02Rule001XOverQuadraticBinomialClosedFormAwayFromBranchCuts, rubi01_01_02_02Rule001XOverQuadraticBinomialClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, evalArgumentsWithPowers, K.pow_neg_one, K.pow_two] at hc hF hC ⊢
  generalize env "a" = a, env "b" = b at *
  generalize (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "k" [a, b] = k at *
  obtain ⟨⟨kd, k0⟩, -, b0⟩ := hc
  have hs := hC.2.self_of_nhds
  refine ⟨⟨⟨kd, hC.2.mono fun w hw => show _ from Complex.slitPlane_ne_zero hw⟩, .inl b0⟩, ?_⟩
  simp only [show ∀ w, (FieldInterpretation.complex.withHeadInterpretation E).ln w = Complex.log w from fun _ => rfl]
  simpa only [one_mul, mul_inv, mul_comm (2⁻¹) b⁻¹] using hasDerivAt_scaled_quadratic_log (a := a) b0 k0
    (Complex.hasDerivAt_log hs)

end

end OSR.Rubi
