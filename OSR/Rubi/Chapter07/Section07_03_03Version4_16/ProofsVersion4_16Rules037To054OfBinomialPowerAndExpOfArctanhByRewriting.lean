module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_03Version4_16.StatedLocallyConstantFactor
import OSR.Toolkit.ConjugatePowers
import OSR.Toolkit.ExponentialPowerQuadratic
import OSR.Toolkit.LocallyConstantPowers
import OSR.Toolkit.LogAbs
import OSR.Toolkit.LogarithmSlopes
import OSR.Toolkit.ReciprocalQuadratic
import OSR.Toolkit.ReductionTwoIntegrals
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.3: factors taken out of the integral over ℝ, with absolute values

Over ℝ a power has a value for a positive base only, unless the exponent is an integer.  The forms `listRule<n>_real_form` have `|x|`
for `x`, and hold wherever the integrand has a value. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

set_option linter.unusedSimpArgs false

/-- One of `1 + w` and `1 - w` for `d = a c` or `d = -a c`. -/
private theorem Section07_03_03Version4_16.one_add_div_eq_one_add_or_sub_inv {F : Type} [Field F] {a c d t : F} (h : a ^ 2 * c ^ 2 + -1 * d ^ 2 = 0) (d0 : d ≠ 0) (w0 : a * t ≠ 0) :
    1 + c * (d * t)⁻¹ = 1 + (a * t)⁻¹ ∨ 1 + c * (d * t)⁻¹ = 1 + -(a * t)⁻¹ := by
  have a0 := left_ne_zero_of_mul w0
  have t0 := right_ne_zero_of_mul w0
  have hs : (a * c - d) * (a * c + d) = 0 := by linear_combination h
  refine (mul_eq_zero.1 hs).imp (fun h => ?_) fun h => ?_
  · obtain rfl : d = a * c := by linear_combination -h
    have c0 := right_ne_zero_of_mul d0
    field_simp
  · obtain rfl : d = -(a * c) := by linear_combination h
    have c0 := right_ne_zero_of_mul (neg_ne_zero.1 d0)
    field_simp

/-- `|x|` for `x`. -/
def rubi07_03_03Version4_16Rule038FunctionTimesBinomialPowerTimesExpOfArctanhRewritingRealForm : CalculusRule := {rubi07_03_03Version4_16Rule038FunctionTimesBinomialPowerTimesExpOfArctanhRewriting with
  id := rubi07_03_03Version4_16Rule038FunctionTimesBinomialPowerTimesExpOfArctanhRewriting.id ++ "RealForm"
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app1 .abs (.var "x")) (.app2 .mul (.int 2) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.pow (.var "x") (.int 2)) (.int (-1))))) (.var "p"))) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))) (.pow (.var "d") (.int (-1))))) (.var "p")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.var "u") (.pow (.pow (.app1 .abs (.var "x")) (.app2 .mul (.int 2) (.var "p"))) (.int (-1)))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))) (.pow (.var "d") (.int (-1))))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.app2 .mul (.var "a") (.var "x")))))))]
  offCutComplex := []}

/-- The heads `rubi07_03_03Version4_16Rule038FunctionTimesBinomialPowerTimesExpOfArctanhRewritingRealForm` uses. -/
noncomputable def rubi07_03_03Version4_16Rule038FunctionTimesBinomialPowerTimesExpOfArctanhRewritingRealForm.heads : List HeadSemantics := []

theorem rubi07_03_03Version4_16Rule038FunctionTimesBinomialPowerTimesExpOfArctanhRewritingRealForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_03Version4_16Rule038FunctionTimesBinomialPowerTimesExpOfArctanhRewritingRealForm.heads rubi07_03_03Version4_16Rule038FunctionTimesBinomialPowerTimesExpOfArctanhRewritingRealForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi07_03_03Version4_16Rule038FunctionTimesBinomialPowerTimesExpOfArctanhRewritingRealForm.heads], fun E _ => ?_⟩
  have F := InverseFunctionLawsNearPoint.realWithHeads E
  have J := PowerIdentities.realWithHeads E
  have L := F.toInterpretationLaws
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_03Version4_16Rule038FunctionTimesBinomialPowerTimesExpOfArctanhRewritingRealForm, rubi07_03_03Version4_16Rule038FunctionTimesBinomialPowerTimesExpOfArctanhRewriting] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨q0, hU⟩, hs⟩ := ht
  obtain ⟨hd, c0, dz⟩ := hc
  have t0 : t ≠ 0 := fun h => q0 (by rw [h]; ring)
  have sX := hasLogarithmicDerivativeAt_id t0
  have dX : ∀ q, (PowerExtension.realWithHeads E).powDefined ((FieldInterpretation.real.withHeadInterpretation E).fn .abs t) q := fun q => .inl (abs_pos.2 t0)
  obtain ⟨C, X⟩ := conjugatePowers_arctanh F J hs
  have eV : ∀ v, 1 + env "c" * v ^ 2 * (env "d")⁻¹ = 1 + -(env "a" * v) ^ 2 := fun v => by
    rw [show env "c" = -(env "a" ^ 2 * env "d") by linear_combination hd]
    field_simp
  have dZ : (PowerExtension.realWithHeads E).powDefined (1 + -(env "a" * t) ^ 2) (env "p") := (C.prod _).1
  have sZ : HasLogarithmicDerivativeAt (fun v => 1 + -(env "a" * v) ^ 2) _ t := (HasLogarithmicDerivativeAt.of_deriv (f := fun v => 1 + -1 * env "a" ^ 2 * v ^ 2)
    (hasDerivAt_const_add_mul_sq _ _ _) (by
      rw [show 1 + -1 * env "a" ^ 2 * t ^ 2 = 1 + -(env "a" * t) ^ 2 by ring]
      exact L.pow.ne_zero _ _ dZ)).congr (.of_forall fun v => by ring)
  have sU : HasLogarithmicDerivativeAt (fun v => env "c" + env "d" * (v ^ 2)⁻¹) _ t := ((HasLogarithmicDerivativeAt.const dz t).mul ((sX.mul sX).inv.mul sZ)).congr
    ((eventually_ne_nhds t0).mono fun v v0 => by
      rw [show env "c" = -(env "a" ^ 2 * env "d") by linear_combination hd]
      field_simp
      ring)
  have hm := L.hasDerivAt_pow_mul_pow_div_pow_eq_zero (sX.abs E) sU sZ (dX (2 * env "p")) hU dZ (by ring)
  simp only [eV]
  have X1 := L.pow_ne (dX (2 * env "p"))
  have Z1 := L.pow_ne dZ
  refine ⟨fun _ => 0, fun v => (PowerExtension.realWithHeads E).pow ((FieldInterpretation.real.withHeadInterpretation E).fn .abs v) (2 * env "p") * (PowerExtension.realWithHeads E).pow (env "c" + env "d" * (v ^ 2)⁻¹) (env "p") * ((PowerExtension.realWithHeads E).pow (1 + -(env "a" * v) ^ 2) (env "p"))⁻¹, 0, fun v z => by ring, hasDerivAt_const _ _, hm, ?_, ?_, ?_⟩
  · simp [-mul_inv_rev, -inv_pow, -abs_inv, abs_defined_real, *]
  · simp [-mul_inv_rev, -inv_pow, -abs_inv, abs_defined_real, *]
  · beta_reduce
    generalize (PowerExtension.realWithHeads E).pow ((FieldInterpretation.real.withHeadInterpretation E).fn .abs t) (2 * env "p") = Y at X1 ⊢
    generalize (PowerExtension.realWithHeads E).pow (1 + -(env "a" * t) ^ 2) (env "p") = Z at Z1 ⊢
    field_simp
    ring

/-- `|x|` for `x`. -/
def rubi07_03_03Version4_16Rule037FunctionTimesBinomialPowerTimesExpOfArctanhRewritingRealForm : CalculusRule := {rubi07_03_03Version4_16Rule037FunctionTimesBinomialPowerTimesExpOfArctanhRewriting with
  id := rubi07_03_03Version4_16Rule037FunctionTimesBinomialPowerTimesExpOfArctanhRewriting.id ++ "RealForm"
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app1 .abs (.var "x")) (.app2 .mul (.int 2) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.pow (.var "x") (.int 2)) (.int (-1))))) (.var "p"))) (.pow (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "x"))) (.var "p")) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "a") (.var "x"))) (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "u") (.pow (.pow (.app1 .abs (.var "x")) (.app2 .mul (.int 2) (.var "p"))) (.int (-1)))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "x"))) (.var "p"))) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "a") (.var "x"))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.app2 .mul (.var "a") (.var "x")))))))]
  offCutComplex := []}

/-- The heads `rubi07_03_03Version4_16Rule037FunctionTimesBinomialPowerTimesExpOfArctanhRewritingRealForm` uses. -/
noncomputable def rubi07_03_03Version4_16Rule037FunctionTimesBinomialPowerTimesExpOfArctanhRewritingRealForm.heads : List HeadSemantics := []

theorem rubi07_03_03Version4_16Rule037FunctionTimesBinomialPowerTimesExpOfArctanhRewritingRealForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_03Version4_16Rule037FunctionTimesBinomialPowerTimesExpOfArctanhRewritingRealForm.heads rubi07_03_03Version4_16Rule037FunctionTimesBinomialPowerTimesExpOfArctanhRewritingRealForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi07_03_03Version4_16Rule037FunctionTimesBinomialPowerTimesExpOfArctanhRewritingRealForm.heads], fun E _ => ?_⟩
  have F := InverseFunctionLawsNearPoint.realWithHeads E
  have J := PowerIdentities.realWithHeads E
  have L := F.toInterpretationLaws
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_03Version4_16Rule037FunctionTimesBinomialPowerTimesExpOfArctanhRewritingRealForm, rubi07_03_03Version4_16Rule037FunctionTimesBinomialPowerTimesExpOfArctanhRewriting] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨q0, hU⟩, hs⟩ := ht
  obtain ⟨hd, a0⟩ := hc
  have t0 : t ≠ 0 := fun h => q0 (by rw [h]; ring)
  have sX := hasLogarithmicDerivativeAt_id t0
  have dX : ∀ q, (PowerExtension.realWithHeads E).powDefined ((FieldInterpretation.real.withHeadInterpretation E).fn .abs t) q := fun q => .inl (abs_pos.2 t0)
  obtain ⟨C, X⟩ := conjugatePowers_arctanh F J hs
  have dA := C.left (env "p")
  have dB : (PowerExtension.realWithHeads E).powDefined (1 + -1 * env "a" * t) (env "p") := by
    rw [show 1 + -1 * env "a" * t = 1 + -(env "a" * t) by ring]
    exact C.right _
  have A1 := L.pow_ne dA
  have B1 := L.pow_ne dB
  have dB2 := C.right (env "p")
  have B2 := L.pow_ne dB2
  have dz : env "d" ≠ 0 := fun h => L.pow.ne_zero _ _ hU (by
    rw [show env "c" = -(env "a" ^ 2 * env "d") by linear_combination hd, h]; ring)
  have sA := hasLogarithmicDerivativeAt_linear (L.pow.ne_zero _ _ dA)
  have sB := hasLogarithmicDerivativeAt_linear (L.pow.ne_zero _ _ dB)
  have sU : HasLogarithmicDerivativeAt (fun v => env "c" + env "d" * (v ^ 2)⁻¹) _ t := ((HasLogarithmicDerivativeAt.const dz t).mul ((sX.mul sX).inv.mul (sB.mul sA))).congr
    ((eventually_ne_nhds t0).mono fun v v0 => by
      rw [show env "c" = -(env "a" ^ 2 * env "d") by linear_combination hd]
      field_simp
      ring)
  have X1 := L.pow_ne (dX (2 * env "p"))
  refine ⟨fun _ => 0, fun v => (PowerExtension.realWithHeads E).pow ((FieldInterpretation.real.withHeadInterpretation E).fn .abs v) (2 * env "p") * (PowerExtension.realWithHeads E).pow (env "c" + env "d" * (v ^ 2)⁻¹) (env "p") * ((PowerExtension.realWithHeads E).pow (1 + -1 * env "a" * v) (env "p") * (PowerExtension.realWithHeads E).pow (1 + env "a" * v) (env "p"))⁻¹, 0, fun v z => by ring, hasDerivAt_const _ _, ((((sX.abs E).pow L (dX (2 * env "p"))).mul (sU.pow L hU)).mul ((sB.pow L dB).mul (sA.pow L dA)).inv).hasDerivAt_zero (by ring), ?_, ?_, ?_⟩
  · simp [-mul_inv_rev, -inv_pow, -abs_inv, abs_defined_real, *]
  · simp [-mul_inv_rev, -inv_pow, -abs_inv, abs_defined_real, *]
  · beta_reduce
    generalize (PowerExtension.realWithHeads E).pow ((FieldInterpretation.real.withHeadInterpretation E).fn .abs t) (2 * env "p") = Y at X1 ⊢
    generalize (PowerExtension.realWithHeads E).pow (1 + -1 * env "a" * t) (env "p") = Z at B1 ⊢
    generalize (PowerExtension.realWithHeads E).pow (1 + env "a" * t) (env "p") = W at A1 ⊢
    field_simp
    ring

/-- `|x|` for `x`. -/
def rubi07_03_03Version4_16Rule054FunctionTimesLinearPowerTimesExpOfArccothRewritingRealForm : CalculusRule := {rubi07_03_03Version4_16Rule054FunctionTimesLinearPowerTimesExpOfArccothRewriting with
  id := rubi07_03_03Version4_16Rule054FunctionTimesLinearPowerTimesExpOfArccothRewriting.id ++ "RealForm"
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "p")) (.pow (.app2 .mul (.pow (.app1 .abs (.var "x")) (.var "p")) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "c") (.pow (.app2 .mul (.var "d") (.var "x")) (.int (-1))))) (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.var "u") (.pow (.app1 .abs (.var "x")) (.var "p"))) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "c") (.pow (.app2 .mul (.var "d") (.var "x")) (.int (-1))))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1))))))))]
  offCutComplex := []}

/-- The heads `rubi07_03_03Version4_16Rule054FunctionTimesLinearPowerTimesExpOfArccothRewritingRealForm` uses. -/
noncomputable def rubi07_03_03Version4_16Rule054FunctionTimesLinearPowerTimesExpOfArccothRewritingRealForm.heads : List HeadSemantics := []

theorem rubi07_03_03Version4_16Rule054FunctionTimesLinearPowerTimesExpOfArccothRewritingRealForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_03Version4_16Rule054FunctionTimesLinearPowerTimesExpOfArccothRewritingRealForm.heads rubi07_03_03Version4_16Rule054FunctionTimesLinearPowerTimesExpOfArccothRewritingRealForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi07_03_03Version4_16Rule054FunctionTimesLinearPowerTimesExpOfArccothRewritingRealForm.heads], fun E _ => ?_⟩
  have F := InverseFunctionLawsNearPoint.realWithHeads E
  have J := PowerIdentities.realWithHeads E
  have L := F.toInterpretationLaws
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_03Version4_16Rule054FunctionTimesLinearPowerTimesExpOfArccothRewritingRealForm, rubi07_03_03Version4_16Rule054FunctionTimesLinearPowerTimesExpOfArccothRewriting] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨hU, w0, hs⟩ := ht
  obtain ⟨hd, dz, c0⟩ := hc
  have t0 : t ≠ 0 := right_ne_zero_of_mul w0
  have sX := hasLogarithmicDerivativeAt_id t0
  have dX : ∀ q, (PowerExtension.realWithHeads E).powDefined ((FieldInterpretation.real.withHeadInterpretation E).fn .abs t) q := fun q => .inl (abs_pos.2 t0)
  obtain ⟨C, X⟩ := conjugatePowers_arctanh F J hs
  have dV : (PowerExtension.realWithHeads E).powDefined (1 + env "c" * (env "d" * t)⁻¹) (env "p") := by
    rcases Section07_03_03Version4_16.one_add_div_eq_one_add_or_sub_inv hd dz w0 with h | h <;> rw [h]
    exacts [C.left _, C.right _]
  have V1 := L.pow_ne dV
  have X1 := L.pow_ne (dX (env "p"))
  have dw : HasDerivAt (fun v => env "d" * v) (env "d") t := by simpa using (hasDerivAt_id' t).const_mul (env "d")
  have q0 := mul_ne_zero dz t0
  have sV := HasLogarithmicDerivativeAt.of_deriv (((dw.fun_inv q0).const_mul (env "c")).const_add 1) (L.pow.ne_zero _ _ dV)
  have sU : HasLogarithmicDerivativeAt (fun v => env "c" + env "d" * v) _ t := ((HasLogarithmicDerivativeAt.const dz t).mul (sX.mul sV)).congr
    ((eventually_ne_nhds t0).mono fun v v0 => by
      field_simp
      ring)
  refine ⟨fun _ => 0, fun v => (PowerExtension.realWithHeads E).pow (env "c" + env "d" * v) (env "p") * ((PowerExtension.realWithHeads E).pow ((FieldInterpretation.real.withHeadInterpretation E).fn .abs v) (env "p") * (PowerExtension.realWithHeads E).pow (1 + env "c" * (env "d" * v)⁻¹) (env "p"))⁻¹, 0, fun v z => by ring, hasDerivAt_const _ _, ((sU.pow L hU).mul (((sX.abs E).pow L (dX (env "p"))).mul (sV.pow L dV)).inv).hasDerivAt_zero (by ring), ?_, ?_, ?_⟩
  · simp [-mul_inv_rev, -inv_pow, -abs_inv, abs_defined_real, *]
  · simp [-mul_inv_rev, -inv_pow, -abs_inv, abs_defined_real, *]
  · beta_reduce
    generalize (PowerExtension.realWithHeads E).pow ((FieldInterpretation.real.withHeadInterpretation E).fn .abs t) (env "p") = Y at X1 ⊢
    generalize (PowerExtension.realWithHeads E).pow (1 + env "c" * (env "d" * t)⁻¹) (env "p") = Z at V1 ⊢
    field_simp
    ring

end OSR.Rubi
