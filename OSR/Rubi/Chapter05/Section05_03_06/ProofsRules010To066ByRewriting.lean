module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_06.StatedRules007To078
public import OSR.Rubi.Chapter05.Section05_03_06.StatedRules019To040OfExpOfArctanTimesXPowersOrOfLinear
public import OSR.Rubi.Chapter05.Section05_03_06.StatedRules043To056OfExpOfArccot
public import OSR.Rubi.Chapter05.Section05_03_06.StatedRules058To071OfExpOfArccotAndPowersOfQuadraticBinomial
import OSR.Toolkit.ExponentialPowerQuadratic
import OSR.Toolkit.LocallyConstantPowers
import OSR.Toolkit.LogAbs
import OSR.Toolkit.ReciprocalQuadratic
import OSR.Toolkit.ReductionTwoIntegrals
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! # Rubi section 5.3.6: factors taken out of the integral over ℝ, with absolute values

Over ℝ a power of `x` has a value for `x > 0` only, unless the exponent is an integer.  The forms `rule<n>_real_form` have absolute
values in the result and in the remaining integral, and hold for `x < 0` too. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

set_option linter.unusedSimpArgs false

/-- `|x|` for `x`, and the absolute value of the other new base. -/
def rubi05_03_06Rule010FunctionTimesBinomialPowerTimesExpOfArctanRewritingRealForm : CalculusRule := {rubi05_03_06Rule010FunctionTimesBinomialPowerTimesExpOfArctanRewriting with
  id := rubi05_03_06Rule010FunctionTimesBinomialPowerTimesExpOfArctanRewriting.id ++ "RealForm"
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app1 .abs (.var "x")) (.var "p")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int (-1))))) (.var "p"))) (.pow (.pow (.app1 .abs (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.var "d") (.int (-1)))))) (.var "p")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.pow (.app1 .abs (.var "x")) (.var "p")) (.int (-1)))) (.pow (.app1 .abs (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.var "d") (.int (-1)))))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.app2 .mul (.var "a") (.var "x")))))))]
  offCutComplex := []}

/-- The heads `rubi05_03_06Rule010FunctionTimesBinomialPowerTimesExpOfArctanRewritingRealForm` uses. -/
noncomputable def rubi05_03_06Rule010FunctionTimesBinomialPowerTimesExpOfArctanRewritingRealForm.heads : List HeadSemantics := []

/-- `|x|` for `x`. -/
def rubi05_03_06Rule036FunctionTimesBinomialPowerTimesExpOfArctanRewritingRealForm : CalculusRule := {rubi05_03_06Rule036FunctionTimesBinomialPowerTimesExpOfArctanRewriting with
  id := rubi05_03_06Rule036FunctionTimesBinomialPowerTimesExpOfArctanRewriting.id ++ "RealForm"
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app1 .abs (.var "x")) (.app2 .mul (.int 2) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.pow (.var "x") (.int 2)) (.int (-1))))) (.var "p"))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.var "x") (.int 2)))) (.var "p")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.pow (.app1 .abs (.var "x")) (.app2 .mul (.int 2) (.var "p"))) (.int (-1)))) (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.var "x") (.int 2)))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.app2 .mul (.var "a") (.var "x")))))))]
  offCutComplex := []}

/-- The heads `rubi05_03_06Rule036FunctionTimesBinomialPowerTimesExpOfArctanRewritingRealForm` uses. -/
noncomputable def rubi05_03_06Rule036FunctionTimesBinomialPowerTimesExpOfArctanRewritingRealForm.heads : List HeadSemantics := []

/-- `|x|` for `x`, and the absolute value of the other new base. -/
def rubi05_03_06Rule051FunctionTimesLinearPowerTimesExpOfArccotRewritingRealForm : CalculusRule := {rubi05_03_06Rule051FunctionTimesLinearPowerTimesExpOfArccotRewriting with
  id := rubi05_03_06Rule051FunctionTimesLinearPowerTimesExpOfArccotRewriting.id ++ "RealForm"
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "p")) (.pow (.app2 .mul (.pow (.app1 .abs (.var "x")) (.var "p")) (.pow (.app1 .abs (.app2 .add (.int 1) (.app2 .mul (.var "c") (.pow (.app2 .mul (.var "d") (.var "x")) (.int (-1)))))) (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app1 .abs (.var "x")) (.var "p"))) (.pow (.app1 .abs (.app2 .add (.int 1) (.app2 .mul (.var "c") (.pow (.app2 .mul (.var "d") (.var "x")) (.int (-1)))))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1))))))))]
  offCutComplex := []}

/-- The heads `rubi05_03_06Rule051FunctionTimesLinearPowerTimesExpOfArccotRewritingRealForm` uses. -/
noncomputable def rubi05_03_06Rule051FunctionTimesLinearPowerTimesExpOfArccotRewritingRealForm.heads : List HeadSemantics := []

/-- `|x|` for `x`. -/
def rubi05_03_06Rule066FunctionTimesQuadraticBinomialPowerTimesExpOfArccotRewritingRealForm : CalculusRule := {rubi05_03_06Rule066FunctionTimesQuadraticBinomialPowerTimesExpOfArccotRewriting with
  id := rubi05_03_06Rule066FunctionTimesQuadraticBinomialPowerTimesExpOfArccotRewriting.id ++ "RealForm"
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .mul (.pow (.app1 .abs (.var "x")) (.app2 .mul (.int 2) (.var "p"))) (.pow (.app2 .add (.int 1) (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.var "x") (.int 2))) (.int (-1))))) (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app1 .abs (.var "x")) (.app2 .mul (.int 2) (.var "p")))) (.pow (.app2 .add (.int 1) (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.var "a") (.int 2)) (.pow (.var "x") (.int 2))) (.int (-1))))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1))))))))]
  offCutComplex := []}

/-- The heads `rubi05_03_06Rule066FunctionTimesQuadraticBinomialPowerTimesExpOfArccotRewritingRealForm` uses. -/
noncomputable def rubi05_03_06Rule066FunctionTimesQuadraticBinomialPowerTimesExpOfArccotRewritingRealForm.heads : List HeadSemantics := []

theorem rubi05_03_06Rule010FunctionTimesBinomialPowerTimesExpOfArctanRewritingRealForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_06Rule010FunctionTimesBinomialPowerTimesExpOfArctanRewritingRealForm.heads rubi05_03_06Rule010FunctionTimesBinomialPowerTimesExpOfArctanRewritingRealForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_03_06Rule010FunctionTimesBinomialPowerTimesExpOfArctanRewritingRealForm.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  have L := InterpretationLaws.realWithHeads E
  simp only [rubi05_03_06Rule010FunctionTimesBinomialPowerTimesExpOfArctanRewritingRealForm, rubi05_03_06Rule010FunctionTimesBinomialPowerTimesExpOfArctanRewriting] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨hu, t0, hU⟩, hA⟩ := ht
  have dz := hc
  have sX := hasLogarithmicDerivativeAt_id t0
  have z0 : 1 + env "c" * t * (env "d")⁻¹ ≠ 0 := fun h => L.pow.ne_zero _ _ hU (by
    rw [show env "c" + env "d" * t⁻¹ = env "d" * (t⁻¹ * (1 + env "c" * t * (env "d")⁻¹)) by
      field_simp
      ring, h]; ring)
  have sZ := HasLogarithmicDerivativeAt.of_deriv (f := fun v => 1 + env "c" * v * (env "d")⁻¹) (hasDerivAt_one_add_mul_div _ _ _) z0
  have sU : HasLogarithmicDerivativeAt (fun v => env "c" + env "d" * v⁻¹) _ t := ((HasLogarithmicDerivativeAt.const dz t).mul (sX.inv.mul sZ)).congr
    ((eventually_ne_nhds t0).mono fun v v0 => by
      field_simp
      ring)
  have dZ : (PowerExtension.realWithHeads E).powDefined ((FieldInterpretation.real.withHeadInterpretation E).fn .abs (1 + env "c" * t * (env "d")⁻¹)) (env "p") := .inl (abs_pos.2 z0)
  have dX : ∀ q, (PowerExtension.realWithHeads E).powDefined ((FieldInterpretation.real.withHeadInterpretation E).fn .abs t) q := fun q => .inl (abs_pos.2 t0)
  have X0 := L.pow_ne (dX (env "p"))
  have Z0 := L.pow_ne dZ
  refine ⟨fun _ => 0, fun v => (PowerExtension.realWithHeads E).pow ((FieldInterpretation.real.withHeadInterpretation E).fn .abs v) (env "p") * (PowerExtension.realWithHeads E).pow (env "c" + env "d" * v⁻¹) (env "p") * ((PowerExtension.realWithHeads E).pow ((FieldInterpretation.real.withHeadInterpretation E).fn .abs (1 + env "c" * v * (env "d")⁻¹)) (env "p"))⁻¹, 0, fun v z => by ring, hasDerivAt_const _ _,
    L.hasDerivAt_pow_mul_pow_div_pow_eq_zero (sX.abs E) sU (sZ.abs E) (dX _) hU dZ (by ring), ?_, ?_, ?_⟩
  · simp [-mul_inv_rev, -one_mul, abs_defined_real, *]
  · simp [-mul_inv_rev, -one_mul, abs_defined_real, *]
  · exact mul_ratio_cancel X0 Z0

theorem rubi05_03_06Rule051FunctionTimesLinearPowerTimesExpOfArccotRewritingRealForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_06Rule051FunctionTimesLinearPowerTimesExpOfArccotRewritingRealForm.heads rubi05_03_06Rule051FunctionTimesLinearPowerTimesExpOfArccotRewritingRealForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_03_06Rule051FunctionTimesLinearPowerTimesExpOfArccotRewritingRealForm.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  have L := InterpretationLaws.realWithHeads E
  simp only [rubi05_03_06Rule051FunctionTimesLinearPowerTimesExpOfArccotRewritingRealForm, rubi05_03_06Rule051FunctionTimesLinearPowerTimesExpOfArccotRewriting] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨hu, hU⟩, w0, hA⟩ := ht
  have dz := hc
  have t0 := right_ne_zero_of_mul w0
  have a0 := left_ne_zero_of_mul w0
  have sX := hasLogarithmicDerivativeAt_id t0
  have z0 : 1 + env "c" * (env "d" * t)⁻¹ ≠ 0 := fun h => L.pow.ne_zero _ _ hU (by
    rw [show env "c" + env "d" * t = env "d" * (t * (1 + env "c" * (env "d" * t)⁻¹)) by
      field_simp
      ring, h]; ring)
  have sZ := HasLogarithmicDerivativeAt.of_deriv (f := fun v => 1 + env "c" * (env "d" * v)⁻¹) (hasDerivAt_one_add_div_mul _ _ t0) z0
  have sU : HasLogarithmicDerivativeAt (fun v => env "c" + env "d" * v) _ t := ((HasLogarithmicDerivativeAt.const dz t).mul (sX.mul sZ)).congr
    ((eventually_ne_nhds t0).mono fun v v0 => by
      field_simp
      ring)
  have dZ : (PowerExtension.realWithHeads E).powDefined ((FieldInterpretation.real.withHeadInterpretation E).fn .abs (1 + env "c" * (env "d" * t)⁻¹)) (env "p") := .inl (abs_pos.2 z0)
  have dX : ∀ q, (PowerExtension.realWithHeads E).powDefined ((FieldInterpretation.real.withHeadInterpretation E).fn .abs t) q := fun q => .inl (abs_pos.2 t0)
  have X0 := L.pow_ne (dX (env "p"))
  have Z0 := L.pow_ne dZ
  refine ⟨fun _ => 0, fun v => (PowerExtension.realWithHeads E).pow (env "c" + env "d" * v) (env "p") * ((PowerExtension.realWithHeads E).pow ((FieldInterpretation.real.withHeadInterpretation E).fn .abs v) (env "p") * ((PowerExtension.realWithHeads E).pow ((FieldInterpretation.real.withHeadInterpretation E).fn .abs (1 + env "c" * (env "d" * v)⁻¹)) (env "p")))⁻¹, 0, fun v z => by ring, hasDerivAt_const _ _,
    L.hasDerivAt_pow_div_pow_mul_pow_eq_zero (sX.abs E) sU (sZ.abs E) (dX _) hU dZ (by ring), ?_, ?_, ?_⟩
  · simp [-mul_inv_rev, -one_mul, abs_defined_real, *]
  · simp [-mul_inv_rev, -one_mul, abs_defined_real, *]
  · exact ratio_mul_cancel X0 Z0

theorem rubi05_03_06Rule036FunctionTimesBinomialPowerTimesExpOfArctanRewritingRealForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_06Rule036FunctionTimesBinomialPowerTimesExpOfArctanRewritingRealForm.heads rubi05_03_06Rule036FunctionTimesBinomialPowerTimesExpOfArctanRewritingRealForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_03_06Rule036FunctionTimesBinomialPowerTimesExpOfArctanRewritingRealForm.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  have L := InterpretationLaws.realWithHeads E
  simp only [rubi05_03_06Rule036FunctionTimesBinomialPowerTimesExpOfArctanRewritingRealForm, rubi05_03_06Rule036FunctionTimesBinomialPowerTimesExpOfArctanRewriting] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨hu, q0, hU⟩, hA⟩ := ht
  have hd := hc
  have t0 : t ≠ 0 := fun h => q0 (by rw [h]; ring)
  have dz : env "d" ≠ 0 := fun h => L.pow.ne_zero _ _ hU (by
    rw [show env "c" = env "a" ^ 2 * env "d" by linear_combination hd, h]; ring)
  have sX := hasLogarithmicDerivativeAt_id t0
  have z0 : 1 + env "a" ^ 2 * t ^ 2 ≠ 0 := by positivity
  have sZ := HasLogarithmicDerivativeAt.of_deriv (f := fun v => 1 + env "a" ^ 2 * v ^ 2) (hasDerivAt_const_add_mul_sq _ _ _) z0
  have sU : HasLogarithmicDerivativeAt (fun v => env "c" + env "d" * (v ^ 2)⁻¹) _ t := ((HasLogarithmicDerivativeAt.const dz t).mul ((sX.mul sX).inv.mul sZ)).congr
    ((eventually_ne_nhds t0).mono fun v v0 => by
      rw [show env "c" = env "a" ^ 2 * env "d" by linear_combination hd]
      field_simp
      ring)
  have dZ : (PowerExtension.realWithHeads E).powDefined (1 + env "a" ^ 2 * t ^ 2) (env "p") := .inl (by positivity)
  have dX : ∀ q, (PowerExtension.realWithHeads E).powDefined ((FieldInterpretation.real.withHeadInterpretation E).fn .abs t) q := fun q => .inl (abs_pos.2 t0)
  have X0 := L.pow_ne (dX (2 * env "p"))
  have Z0 := L.pow_ne dZ
  refine ⟨fun _ => 0, fun v => (PowerExtension.realWithHeads E).pow ((FieldInterpretation.real.withHeadInterpretation E).fn .abs v) (2 * env "p") * (PowerExtension.realWithHeads E).pow (env "c" + env "d" * (v ^ 2)⁻¹) (env "p") * ((PowerExtension.realWithHeads E).pow (1 + env "a" ^ 2 * v ^ 2) (env "p"))⁻¹, 0, fun v z => by ring, hasDerivAt_const _ _,
    L.hasDerivAt_pow_mul_pow_div_pow_eq_zero (sX.abs E) sU sZ (dX _) hU dZ (by ring), ?_, ?_, ?_⟩
  · clear hc hd; simp [-mul_inv_rev, -one_mul, abs_defined_real, *]
  · clear hc hd; simp [-mul_inv_rev, -one_mul, abs_defined_real, *]
  · exact mul_ratio_cancel X0 Z0

theorem rubi05_03_06Rule066FunctionTimesQuadraticBinomialPowerTimesExpOfArccotRewritingRealForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_06Rule066FunctionTimesQuadraticBinomialPowerTimesExpOfArccotRewritingRealForm.heads rubi05_03_06Rule066FunctionTimesQuadraticBinomialPowerTimesExpOfArccotRewritingRealForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_03_06Rule066FunctionTimesQuadraticBinomialPowerTimesExpOfArccotRewritingRealForm.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  have L := InterpretationLaws.realWithHeads E
  simp only [rubi05_03_06Rule066FunctionTimesQuadraticBinomialPowerTimesExpOfArccotRewritingRealForm, rubi05_03_06Rule066FunctionTimesQuadraticBinomialPowerTimesExpOfArccotRewriting] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨hu, hU⟩, w0, hA⟩ := ht
  have hd := hc
  have t0 := right_ne_zero_of_mul w0
  have a0 := left_ne_zero_of_mul w0
  have dz : env "d" ≠ 0 := by
    rw [hd]
    refine mul_ne_zero (pow_ne_zero 2 (left_ne_zero_of_mul w0)) fun h => L.pow.ne_zero _ _ hU ?_
    rw [hd, h]; ring
  have sX := hasLogarithmicDerivativeAt_id t0
  have z0 : 1 + 1 * (env "a" ^ 2 * t ^ 2)⁻¹ ≠ 0 := by positivity
  have sZ := HasLogarithmicDerivativeAt.of_deriv (f := fun v => 1 + 1 * (env "a" ^ 2 * v ^ 2)⁻¹) ((hasDerivAt_const_add_div_sq 1 (1 * (env "a" ^ 2)⁻¹) t0).congr_of_eventuallyEq (.of_forall fun v => by simp only [mul_inv]; ring)) z0
  have sU : HasLogarithmicDerivativeAt (fun v => env "c" + env "d" * v ^ 2) _ t := ((HasLogarithmicDerivativeAt.const dz t).mul ((sX.mul sX).mul sZ)).congr
    ((eventually_ne_nhds t0).mono fun v v0 => by
      have a0 := left_ne_zero_of_mul w0
      rw [hd]
      field_simp
      ring)
  have dZ : (PowerExtension.realWithHeads E).powDefined (1 + 1 * (env "a" ^ 2 * t ^ 2)⁻¹) (env "p") := .inl (by positivity)
  have dX : ∀ q, (PowerExtension.realWithHeads E).powDefined ((FieldInterpretation.real.withHeadInterpretation E).fn .abs t) q := fun q => .inl (abs_pos.2 t0)
  have X0 := L.pow_ne (dX (2 * env "p"))
  have Z0 := L.pow_ne dZ
  refine ⟨fun _ => 0, fun v => (PowerExtension.realWithHeads E).pow (env "c" + env "d" * v ^ 2) (env "p") * ((PowerExtension.realWithHeads E).pow ((FieldInterpretation.real.withHeadInterpretation E).fn .abs v) (2 * env "p") * ((PowerExtension.realWithHeads E).pow (1 + 1 * (env "a" ^ 2 * v ^ 2)⁻¹) (env "p")))⁻¹, 0, fun v z => by ring, hasDerivAt_const _ _,
    L.hasDerivAt_pow_div_pow_mul_pow_eq_zero (sX.abs E) sU sZ (dX _) hU dZ (by ring), ?_, ?_, ?_⟩
  · clear hc hd; simp [-mul_inv_rev, -one_mul, abs_defined_real, *]
  · clear hc hd; simp [-mul_inv_rev, -one_mul, abs_defined_real, *]
  · exact ratio_mul_cancel X0 Z0

end OSR.Rubi
