module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_06.StatedConstantFactor
public import OSR.Toolkit.LinearCombinationFunctions
public import OSR.Toolkit.PowerIdentities
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.BranchCutShapes
import OSR.Toolkit.ConjugatePowers
import OSR.Toolkit.CutResultLaws
import OSR.Toolkit.LocallyConstantPowers
import OSR.Toolkit.LogAbs
import OSR.Toolkit.ReductionTwoIntegrals
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.6: a power of a quadratic polynomial with the zeros of `1 - (a + b x)^2`

In the rules 45 and 87 RUBI prints `arctanh(a x)` and `arctanh(1/(a x))` in the remaining integral.  With `a + b x` for `a x` the
rules hold; RUBI's own `Int` gives results that agree with the corrected form. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

set_option linter.unusedSimpArgs false

/-- `rubi07_03_06Rule045FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewriting` with `a + b x` for `a x` in the remaining integral.  The function `u` can be any function of `x`. -/
def rubi07_03_06Rule045FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingCorrected : CalculusRule := {rubi07_03_06Rule045FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewriting with
  id := rubi07_03_06Rule045FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewriting.id ++ "Corrected"
  body := (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "b")) (.var "x"))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.pow (.var "x") (.int 2)))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))))))]
  independent := ["c", "d", "e", "p", "n", "a", "b"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "e"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.pow (.var "b") (.int 2)) (.var "c")) (.app2 .mul (.var "e") (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2)))))) (.int 0),
    .ne (.var "b") (.int 0)]}

/-- The heads `rubi07_03_06Rule045FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingCorrected` uses. -/
noncomputable def rubi07_03_06Rule045FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingCorrected.heads : List HeadSemantics := []

/-- `rubi07_03_06Rule087FunctionTimesQuadraticPowerTimesExpOfArccothOfLinearRewriting` with `a + b x` for `a x` in the remaining integral.  The function `u` can be any function of `x`. -/
def rubi07_03_06Rule087FunctionTimesQuadraticPowerTimesExpOfArccothOfLinearRewritingCorrected : CalculusRule := {rubi07_03_06Rule087FunctionTimesQuadraticPowerTimesExpOfArccothOfLinearRewriting with
  id := rubi07_03_06Rule087FunctionTimesQuadraticPowerTimesExpOfArccothOfLinearRewriting.id ++ "Corrected"
  body := (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1)))))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "b")) (.var "x"))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.pow (.var "x") (.int 2)))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1))))))))]
  independent := ["c", "d", "e", "p", "n", "a", "b"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "e"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.pow (.var "b") (.int 2)) (.var "c")) (.app2 .mul (.var "e") (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2)))))) (.int 0),
    .ne (.var "b") (.int 0)]
  offCutComplex := [(.app2 .add (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "b")) (.var "x"))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.pow (.var "x") (.int 2))))]}

/-- The heads `rubi07_03_06Rule087FunctionTimesQuadraticPowerTimesExpOfArccothOfLinearRewritingCorrected` uses. -/
noncomputable def rubi07_03_06Rule087FunctionTimesQuadraticPowerTimesExpOfArccothOfLinearRewritingCorrected.heads : List HeadSemantics := []

/-- `rubi07_03_06Rule087FunctionTimesQuadraticPowerTimesExpOfArccothOfLinearRewritingCorrected` with `|1 - (a + b x)^2|`, which is negative inside, over ℝ. -/
def rubi07_03_06Rule087FunctionTimesQuadraticPowerTimesExpOfArccothOfLinearRewritingCorrectedRealForm : CalculusRule := {rubi07_03_06Rule087FunctionTimesQuadraticPowerTimesExpOfArccothOfLinearRewritingCorrected with
  id := rubi07_03_06Rule087FunctionTimesQuadraticPowerTimesExpOfArccothOfLinearRewritingCorrected.id ++ "RealForm"
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.pow (.app1 .abs (.app2 .add (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "b")) (.var "x"))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.pow (.var "x") (.int 2))))) (.var "p")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app1 .abs (.app2 .add (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.var "a") (.int 2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "b")) (.var "x"))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.pow (.var "x") (.int 2))))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctanh (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1))))))))]
  offCutComplex := []}

/-- The heads `rubi07_03_06Rule087FunctionTimesQuadraticPowerTimesExpOfArccothOfLinearRewritingCorrectedRealForm` uses. -/
noncomputable def rubi07_03_06Rule087FunctionTimesQuadraticPowerTimesExpOfArccothOfLinearRewritingCorrectedRealForm.heads : List HeadSemantics := []

variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `c + d x + e x²` and `1 - (a + b x)²` have the same zeros, so their logarithmic derivatives agree. -/
private theorem Section07_03_06.exists_common_logarithmic_derivative_of_proportional_quadratics {a b c d e t : 𝕜} (h1 : b * d + -1 * 2 * a * e = 0) (h2 : b ^ 2 * c + e * (1 + -1 * a ^ 2) = 0) (b0 : b ≠ 0)
    (u0 : c + d * t + e * t ^ 2 ≠ 0) : ∃ l, HasLogarithmicDerivativeAt (fun v => c + d * v + e * v ^ 2) l t ∧
      HasLogarithmicDerivativeAt (fun v => 1 + -1 * a ^ 2 + -1 * 2 * a * b * v + -1 * b ^ 2 * v ^ 2) l t := by
  have eU : ∀ v, c + d * v + e * v ^ 2 = -(e * (b ^ 2)⁻¹) * (1 + -1 * a ^ 2 + -1 * 2 * a * b * v + -1 * b ^ 2 * v ^ 2) := fun v => by
    field_simp
    linear_combination b * v * h1 + h2
  rw [eU] at u0
  have sZ := HasLogarithmicDerivativeAt.of_deriv (f := fun v => 1 + -1 * a ^ 2 + -1 * 2 * a * b * v + -1 * b ^ 2 * v ^ 2)
    ((((hasDerivAt_id' t).const_mul (-1 * 2 * a * b)).const_add (1 + -1 * a ^ 2)).add ((hasDerivAt_pow 2 t).const_mul (-1 * b ^ 2)))
    (right_ne_zero_of_mul u0)
  exact ⟨_, (((HasLogarithmicDerivativeAt.const (left_ne_zero_of_mul u0) t).mul sZ).congr (.of_forall eU)).congr_logarithmic_derivative (zero_add _), sZ⟩

theorem rubi07_03_06Rule045FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingCorrected_holds_of_laws (F : InverseFunctionLawsNearPoint I P) (J : PowerIdentities I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_06Rule045FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingCorrected.conditions rubi07_03_06Rule045FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingCorrected.body rubi07_03_06Rule045FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingCorrected.result rubi07_03_06Rule045FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingCorrected.integrals := by
  have L := F.toInterpretationLaws
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_06Rule045FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingCorrected, rubi07_03_06Rule045FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewriting] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨hu, hU⟩, hs⟩ := ht
  obtain ⟨h1, h2, b0⟩ := hc
  obtain ⟨l, sU, sZ⟩ := Section07_03_06.exists_common_logarithmic_derivative_of_proportional_quadratics h1 h2 b0 (L.pow.ne_zero _ _ hU)
  obtain ⟨C, -⟩ := conjugatePowers_arctanh F J hs
  have dZ := (C.prod (env "p")).1
  rw [show 1 + -(env "a" + env "b" * t) ^ 2 = 1 + -1 * env "a" ^ 2 + -1 * 2 * env "a" * env "b" * t + -1 * env "b" ^ 2 * t ^ 2 by ring] at dZ
  have Z0 := L.pow_ne dZ
  refine ⟨fun _ => 0, fun v => P.pow (env "c" + env "d" * v + env "e" * v ^ 2) (env "p") *
    (P.pow (1 + -1 * env "a" ^ 2 + -1 * 2 * env "a" * env "b" * v + -1 * env "b" ^ 2 * v ^ 2) (env "p"))⁻¹, 0, fun v z => by ring,
    hasDerivAt_const _ _, L.hasDerivAt_pow_div_pow_eq_zero sU sZ hU dZ (by ring), ⟨⟨hu, dZ⟩, hs⟩, ?_, ?_⟩
  · simp only [hU, dZ, Z0, ne_eq, not_false_eq_true, and_self, true_and, and_true, implies_true]
  · exact ratio_cancel Z0

theorem rubi07_03_06Rule045FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule045FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingCorrected.heads rubi07_03_06Rule045FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingCorrected .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_06Rule045FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingCorrected.heads], fun E _ => rubi07_03_06Rule045FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingCorrected_holds_of_laws (InverseFunctionLawsNearPoint.realWithHeads E) (PowerIdentities.realWithHeads E)⟩

theorem rubi07_03_06Rule045FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingCorrected_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule045FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingCorrected.heads rubi07_03_06Rule045FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingCorrected .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_06Rule045FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingCorrected.heads], fun E _ => rubi07_03_06Rule045FunctionTimesQuadraticPowerTimesExpOfArctanhOfLinearRewritingCorrected_holds_of_laws (InverseFunctionLawsNearPoint.complexWithHeads E) (PowerIdentities.complexWithHeads E)⟩

/-- Off the cut of `1 - (a + b x)²`, over ℂ. -/
theorem rubi07_03_06Rule087FunctionTimesQuadraticPowerTimesExpOfArccothOfLinearRewritingCorrected_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule087FunctionTimesQuadraticPowerTimesExpOfArccothOfLinearRewritingCorrected.heads rubi07_03_06Rule087FunctionTimesQuadraticPowerTimesExpOfArccothOfLinearRewritingCorrected .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_one_integral_reduction_off_cuts (n := "I1") ⟨rfl, rfl, rfl, rfl⟩ rfl (by simp [AllHeadsHaveMeaning, rubi07_03_06Rule087FunctionTimesQuadraticPowerTimesExpOfArccothOfLinearRewritingCorrected.heads])
    (fun E => branchCutsAreThin_cons_of_deriv (branchCutsAreThin_of_moves (by decide)) fun env hc t hF =>
      ⟨fun v => -2 * env "b" * (env "a" + env "b" * v), hF.mono fun v hv => by
        replace hv := hv.1
        simp only [rubi07_03_06Rule087FunctionTimesQuadraticPowerTimesExpOfArccothOfLinearRewritingCorrected, rubi07_03_06Rule087FunctionTimesQuadraticPowerTimesExpOfArccothOfLinearRewriting] at hc hv ⊢
        read_rule at hc hv ⊢
        refine ⟨?_, mul_ne_zero (mul_ne_zero (by norm_num) hc.2.2) hv.2.1⟩
        refine ((((hasDerivAt_id' v).const_mul (-1 * 2 * env "a" * env "b")).const_add (1 + -1 * env "a" ^ 2)).add
          ((hasDerivAt_pow 2 v).const_mul (-1 * env "b" ^ 2))).congr_deriv ?_
        simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
        ring⟩)
    fun E _ env hc t hF => ?_
  have ht := hF.self_of_nhds
  have L := InterpretationLaws.complexWithHeads E
  simp only [rubi07_03_06Rule087FunctionTimesQuadraticPowerTimesExpOfArccothOfLinearRewritingCorrected, rubi07_03_06Rule087FunctionTimesQuadraticPowerTimesExpOfArccothOfLinearRewriting, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨⟨hu, hU⟩, w0, hs⟩, hz⟩ := ht
  obtain ⟨h1, h2, b0⟩ := hc
  obtain ⟨l, sU, sZ⟩ := Section07_03_06.exists_common_logarithmic_derivative_of_proportional_quadratics h1 h2 b0 (L.pow.ne_zero _ _ hU)
  have dZ : (PowerExtension.complexWithHeads E).powDefined (1 + -1 * env "a" ^ 2 + -1 * 2 * env "a" * env "b" * t + -1 * env "b" ^ 2 * t ^ 2) (env "p") := .inl hz
  have Z0 := L.pow_ne dZ
  refine ⟨fun _ => 0, fun v => (PowerExtension.complexWithHeads E).pow (env "c" + env "d" * v + env "e" * v ^ 2) (env "p") *
    ((PowerExtension.complexWithHeads E).pow (1 + -1 * env "a" ^ 2 + -1 * 2 * env "a" * env "b" * v + -1 * env "b" ^ 2 * v ^ 2) (env "p"))⁻¹, 0, fun v z => by ring,
    hasDerivAt_const _ _, L.hasDerivAt_pow_div_pow_eq_zero sU sZ hU dZ (by ring), ⟨⟨hu, dZ⟩, w0, hs⟩, ?_, ?_⟩
  · simp only [hU, dZ, Z0, ne_eq, not_false_eq_true, and_self, true_and, and_true, implies_true]
  · exact ratio_cancel Z0

theorem rubi07_03_06Rule087FunctionTimesQuadraticPowerTimesExpOfArccothOfLinearRewritingCorrectedRealForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule087FunctionTimesQuadraticPowerTimesExpOfArccothOfLinearRewritingCorrectedRealForm.heads rubi07_03_06Rule087FunctionTimesQuadraticPowerTimesExpOfArccothOfLinearRewritingCorrectedRealForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi07_03_06Rule087FunctionTimesQuadraticPowerTimesExpOfArccothOfLinearRewritingCorrectedRealForm.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.realWithHeads E
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_06Rule087FunctionTimesQuadraticPowerTimesExpOfArccothOfLinearRewritingCorrectedRealForm, rubi07_03_06Rule087FunctionTimesQuadraticPowerTimesExpOfArccothOfLinearRewritingCorrected, rubi07_03_06Rule087FunctionTimesQuadraticPowerTimesExpOfArccothOfLinearRewriting] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨hu, hU⟩, w0, hs⟩ := ht
  obtain ⟨h1, h2, b0⟩ := hc
  obtain ⟨l, sU, sZ⟩ := Section07_03_06.exists_common_logarithmic_derivative_of_proportional_quadratics h1 h2 b0 (L.pow.ne_zero _ _ hU)
  have dZ : (PowerExtension.realWithHeads E).powDefined ((FieldInterpretation.real.withHeadInterpretation E).fn .abs
    (1 + -1 * env "a" ^ 2 + -1 * 2 * env "a" * env "b" * t + -1 * env "b" ^ 2 * t ^ 2)) (env "p") := .inl (abs_pos.2 sZ.1)
  have Z0 := L.pow_ne dZ
  refine ⟨fun _ => 0, fun v => (PowerExtension.realWithHeads E).pow (env "c" + env "d" * v + env "e" * v ^ 2) (env "p") *
    ((PowerExtension.realWithHeads E).pow ((FieldInterpretation.real.withHeadInterpretation E).fn .abs
      (1 + -1 * env "a" ^ 2 + -1 * 2 * env "a" * env "b" * v + -1 * env "b" ^ 2 * v ^ 2)) (env "p"))⁻¹, 0, fun v z => by ring,
    hasDerivAt_const _ _, L.hasDerivAt_pow_div_pow_eq_zero sU (sZ.abs E) hU dZ (by ring), ?_, ?_, ?_⟩
  · simp only [abs_defined_real, hu, hU, dZ, Z0, w0, hs, ne_eq, not_false_eq_true, and_self, true_and, and_true, implies_true]
  · simp only [abs_defined_real, hu, hU, dZ, Z0, w0, hs, ne_eq, not_false_eq_true, and_self, true_and, and_true, implies_true]
  · exact ratio_cancel Z0

end OSR.Rubi
