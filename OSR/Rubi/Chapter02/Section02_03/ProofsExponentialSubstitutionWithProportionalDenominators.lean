module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter02.Section02_03.StatedRules001To035OfExpOfLinearOrBinomialInLinear
public import OSR.Rubi.Chapter02.Section02_03.StatedRules036To051OfExpOfLinearInLinearOrQuadratic
import OSR.FractionalPower.PrincipalValues.ExponentialBases
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.ExponentialRules
import OSR.Toolkit.SubstitutionRule
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.FractionalPower.RealCounterexample Filter Topology

private def proportionalSample {𝕜 : Type} [Ring 𝕜] (s : String) : 𝕜 := if s = "F" then 2 else 1

local macro "principal_defined" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| norm_num [$ts,*, ConditionHoldsWithPrincipalValues, HasValueOffCuts, Function.update,
    evalWithPowers, intValue?_eq_some_iff, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables,
    CalculusRule.residualIntegralHoles, PrincipalDomain.complex, PowerExtension.complex,
    substitutedValueAtWithPowers, Complex.mem_slitPlane_iff])

section
variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

private theorem affine_eq_scaled (c d a b : 𝕜) (hd : d ≠ 0) (h : d * a + -(c * b) = 0) (v : 𝕜) :
    a + b * v = b / d * (c + d * v) := by
  field_simp
  linear_combination h

end

/-- The release rule, before the second determinant was required to be nonzero. -/
def rubi02_03Rule035ExpOfBinomialInLinearOverTwoLinearsSubstitutionAsPrinted : CalculusRule := { rubi02_03Rule035ExpOfBinomialInLinearOverTwoLinearsSubstitution with
  id := "integration.rubi02_03Rule035ExpOfBinomialInLinearOverTwoLinearsSubstitutionAsPrinted"
  legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:31"
  conditions := rubi02_03Rule035ExpOfBinomialInLinearOverTwoLinearsSubstitution.conditions.take 2 }

/-- At unit line coefficients the written residual divides by a zero determinant, even at a regular source point. -/
theorem rubi02_03Rule035ExpOfBinomialInLinearOverTwoLinearsSubstitutionAsPrinted_not_holds_real : ¬ rubi02_03Rule035ExpOfBinomialInLinearOverTwoLinearsSubstitutionAsPrinted.HoldsForAllExponents .real := by
  let R := rubi02_03Rule035ExpOfBinomialInLinearOverTwoLinearsSubstitutionAsPrinted
  refine not_holdsOnDomain_of_substitution_residual_undefined (r := R) rfl
    (proportionalSample (𝕜 := ℝ)) 0 ?_ ?_ ("I1", (R.integrals.head!).2) (by exact List.mem_cons_self) ?_
  · real_defined [R, rubi02_03Rule035ExpOfBinomialInLinearOverTwoLinearsSubstitutionAsPrinted, rubi02_03Rule035ExpOfBinomialInLinearOverTwoLinearsSubstitution, proportionalSample, FieldInterpretation.real, PowerExtension.real]
  · filter_upwards [lt_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with y hy
    have hY : 0 < 1 + y := by linarith
    real_defined [R, rubi02_03Rule035ExpOfBinomialInLinearOverTwoLinearsSubstitutionAsPrinted, rubi02_03Rule035ExpOfBinomialInLinearOverTwoLinearsSubstitution, proportionalSample, Function.update, hY, hY.ne', FieldInterpretation.real, PowerExtension.real]
  · real_defined [R, rubi02_03Rule035ExpOfBinomialInLinearOverTwoLinearsSubstitutionAsPrinted, rubi02_03Rule035ExpOfBinomialInLinearOverTwoLinearsSubstitution, proportionalSample, FieldInterpretation.real, PowerExtension.real, Complex.cpow_neg_one]

/-- At unit line coefficients the written residual divides by a zero determinant, even at a regular source point. -/
theorem rubi02_03Rule035ExpOfBinomialInLinearOverTwoLinearsSubstitutionAsPrinted_not_holds_complex : ¬ rubi02_03Rule035ExpOfBinomialInLinearOverTwoLinearsSubstitutionAsPrinted.HoldsForAllExponents .complex := by
  let R := rubi02_03Rule035ExpOfBinomialInLinearOverTwoLinearsSubstitutionAsPrinted
  refine not_holdsOnDomain_of_substitution_residual_undefined (r := R) rfl
    (proportionalSample (𝕜 := ℂ)) 0 ?_ ?_ ("I1", (R.integrals.head!).2) (by exact List.mem_cons_self) ?_
  · principal_defined [R, rubi02_03Rule035ExpOfBinomialInLinearOverTwoLinearsSubstitutionAsPrinted, rubi02_03Rule035ExpOfBinomialInLinearOverTwoLinearsSubstitution, proportionalSample, FieldInterpretation.complex, PowerExtension.complex]
  · have hN : ∀ᶠ y : ℂ in 𝓝 0, 1 + y ∈ Complex.slitPlane :=
      (show Continuous (fun y : ℂ => 1 + y) by fun_prop).continuousAt.eventually
        (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
    filter_upwards [hN] with y hy
    principal_defined [R, rubi02_03Rule035ExpOfBinomialInLinearOverTwoLinearsSubstitutionAsPrinted, rubi02_03Rule035ExpOfBinomialInLinearOverTwoLinearsSubstitution, proportionalSample, Complex.slitPlane_ne_zero hy, FieldInterpretation.complex, PowerExtension.complex]
  · principal_defined [R, rubi02_03Rule035ExpOfBinomialInLinearOverTwoLinearsSubstitutionAsPrinted, rubi02_03Rule035ExpOfBinomialInLinearOverTwoLinearsSubstitution, proportionalSample, FieldInterpretation.complex, PowerExtension.complex, Complex.cpow_neg_one]

/-- If the two denominator lines are both proportional to `c + d x`, use `1/(c + d x)` as the coordinate. -/
def rubi02_03Rule035ExpOfBinomialInLinearOverTwoLinearsSubstitutionWithReciprocalChart : CalculusRule := { rubi02_03Rule035ExpOfBinomialInLinearOverTwoLinearsSubstitution with
  id := "integration.rubi02_03Rule035ExpOfBinomialInLinearOverTwoLinearsSubstitutionWithReciprocalChart"
  conditions := rubi02_03Rule035ExpOfBinomialInLinearOverTwoLinearsSubstitutionAsPrinted.conditions ++ [.eq (.app2 .add (.app2 .mul (.var "d") (.var "g")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "c") (.var "h")))) (.int 0)]
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.app2 .mul (.var "f") (.var "h")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", .pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))]
  substs := [("I1", (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))] }

section
variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi02_03Rule035ExpOfBinomialInLinearOverTwoLinearsSubstitutionWithReciprocalChart_holds_of_laws (K : PowerDerivativeLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi02_03Rule035ExpOfBinomialInLinearOverTwoLinearsSubstitutionWithReciprocalChart.conditions rubi02_03Rule035ExpOfBinomialInLinearOverTwoLinearsSubstitutionWithReciprocalChart.body rubi02_03Rule035ExpOfBinomialInLinearOverTwoLinearsSubstitutionWithReciprocalChart.result rubi02_03Rule035ExpOfBinomialInLinearOverTwoLinearsSubstitutionWithReciprocalChart.integrals rubi02_03Rule035ExpOfBinomialInLinearOverTwoLinearsSubstitutionWithReciprocalChart.substs := by
  refine substitutionHoldsForAllExponents_of_locally_constant_factor (by decide) fun env hc t hF => ?_
  simp [rubi02_03Rule035ExpOfBinomialInLinearOverTwoLinearsSubstitutionWithReciprocalChart, rubi02_03Rule035ExpOfBinomialInLinearOverTwoLinearsSubstitutionAsPrinted, rubi02_03Rule035ExpOfBinomialInLinearOverTwoLinearsSubstitution, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hc hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d,
    env "e" = e, env "f" = f, env "g" = g, env "h" = h at *
  obtain ⟨hL, hr, hR⟩ := hc
  have ht := hF.self_of_nhds
  have hu := K.ne_zero_of_ne_zero_or_powDefined_neg_one ht.1.1
  have hd : d ≠ 0 := by
    rintro rfl
    have : c = 0 := by simpa [hr] using hL
    simp [this] at hu
  have hz := affine_eq_scaled c d e f hd hL
  have hy := affine_eq_scaled c d g h hd hR
  have hDen := ht.2.elim (fun h => mul_ne_zero h.1 h.2) (K.ne_zero _ _)
  have hv : h ≠ 0 := by
    intro h0
    apply hDen
    rw [hy, h0, zero_div, zero_mul, mul_zero]
  refine ⟨fun _ => -(d * (f * h)⁻¹), fun y => (c + d * y)⁻¹, _,
    hasStrictDerivAt_inv_of_ne_zero (hasStrictDerivAt_affine c d t) hu,
    div_ne_zero (neg_ne_zero.2 hd) (pow_ne_zero _ hu), hasDerivAt_const _ _, ?_, ?_⟩
  · beta_reduce
    rw [hz, hy]
    generalize P.pow F _ = V
    field_simp
  · filter_upwards [hF] with y hY
    have hu := K.ne_zero_of_ne_zero_or_powDefined_neg_one hY.1.1
    simp [hY.1.2, hu, hr, hv, hd]

end

theorem rubi02_03Rule035ExpOfBinomialInLinearOverTwoLinearsSubstitutionWithReciprocalChart_holds_real : rubi02_03Rule035ExpOfBinomialInLinearOverTwoLinearsSubstitutionWithReciprocalChart.HoldsForAllExponents .real :=
  rubi02_03Rule035ExpOfBinomialInLinearOverTwoLinearsSubstitutionWithReciprocalChart_holds_of_laws PowerDerivativeLaws.real

theorem rubi02_03Rule035ExpOfBinomialInLinearOverTwoLinearsSubstitutionWithReciprocalChart_holds_complex : rubi02_03Rule035ExpOfBinomialInLinearOverTwoLinearsSubstitutionWithReciprocalChart.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_doubled_exponents ["F"] ["a", "b"] (by decide) (rubi02_03Rule035ExpOfBinomialInLinearOverTwoLinearsSubstitutionWithReciprocalChart_holds_of_laws PowerDerivativeLaws.complex)

/-- The release rule, before the second determinant was required to be nonzero. -/
def rubi02_03Rule040ExpOfLinearInLinearOverTwoLinearsSubstitutionAsPrinted : CalculusRule := { rubi02_03Rule040ExpOfLinearInLinearOverTwoLinearsSubstitution with
  id := "integration.rubi02_03Rule040ExpOfLinearInLinearOverTwoLinearsSubstitutionAsPrinted"
  legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:36"
  conditions := rubi02_03Rule040ExpOfLinearInLinearOverTwoLinearsSubstitution.conditions.take 2 }

/-- At unit line coefficients the written residual divides by a zero determinant, even at a regular source point. -/
theorem rubi02_03Rule040ExpOfLinearInLinearOverTwoLinearsSubstitutionAsPrinted_not_holds_real : ¬ rubi02_03Rule040ExpOfLinearInLinearOverTwoLinearsSubstitutionAsPrinted.HoldsForAllExponents .real := by
  let R := rubi02_03Rule040ExpOfLinearInLinearOverTwoLinearsSubstitutionAsPrinted
  refine not_holdsOnDomain_of_substitution_residual_undefined (r := R) rfl
    (proportionalSample (𝕜 := ℝ)) 0 ?_ ?_ ("I1", (R.integrals.head!).2) (by exact List.mem_cons_self) ?_
  · real_defined [R, rubi02_03Rule040ExpOfLinearInLinearOverTwoLinearsSubstitutionAsPrinted, rubi02_03Rule040ExpOfLinearInLinearOverTwoLinearsSubstitution, proportionalSample, FieldInterpretation.real, PowerExtension.real]
  · filter_upwards [lt_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with y hy
    have hY : 0 < 1 + y := by linarith
    real_defined [R, rubi02_03Rule040ExpOfLinearInLinearOverTwoLinearsSubstitutionAsPrinted, rubi02_03Rule040ExpOfLinearInLinearOverTwoLinearsSubstitution, proportionalSample, Function.update, hY, hY.ne', FieldInterpretation.real, PowerExtension.real]
  · real_defined [R, rubi02_03Rule040ExpOfLinearInLinearOverTwoLinearsSubstitutionAsPrinted, rubi02_03Rule040ExpOfLinearInLinearOverTwoLinearsSubstitution, proportionalSample, FieldInterpretation.real, PowerExtension.real, Complex.cpow_neg_one]

/-- At unit line coefficients the written residual divides by a zero determinant, even at a regular source point. -/
theorem rubi02_03Rule040ExpOfLinearInLinearOverTwoLinearsSubstitutionAsPrinted_not_holds_complex : ¬ rubi02_03Rule040ExpOfLinearInLinearOverTwoLinearsSubstitutionAsPrinted.HoldsForAllExponents .complex := by
  let R := rubi02_03Rule040ExpOfLinearInLinearOverTwoLinearsSubstitutionAsPrinted
  refine not_holdsOnDomain_of_substitution_residual_undefined (r := R) rfl
    (proportionalSample (𝕜 := ℂ)) 0 ?_ ?_ ("I1", (R.integrals.head!).2) (by exact List.mem_cons_self) ?_
  · principal_defined [R, rubi02_03Rule040ExpOfLinearInLinearOverTwoLinearsSubstitutionAsPrinted, rubi02_03Rule040ExpOfLinearInLinearOverTwoLinearsSubstitution, proportionalSample, FieldInterpretation.complex, PowerExtension.complex]
  · have hN : ∀ᶠ y : ℂ in 𝓝 0, 1 + y ∈ Complex.slitPlane :=
      (show Continuous (fun y : ℂ => 1 + y) by fun_prop).continuousAt.eventually
        (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
    filter_upwards [hN] with y hy
    principal_defined [R, rubi02_03Rule040ExpOfLinearInLinearOverTwoLinearsSubstitutionAsPrinted, rubi02_03Rule040ExpOfLinearInLinearOverTwoLinearsSubstitution, proportionalSample, Complex.slitPlane_ne_zero hy, FieldInterpretation.complex, PowerExtension.complex]
  · principal_defined [R, rubi02_03Rule040ExpOfLinearInLinearOverTwoLinearsSubstitutionAsPrinted, rubi02_03Rule040ExpOfLinearInLinearOverTwoLinearsSubstitution, proportionalSample, FieldInterpretation.complex, PowerExtension.complex, Complex.cpow_neg_one]

/-- If the two denominator lines are both proportional to `c + d x`, use `1/(c + d x)` as the coordinate. -/
def rubi02_03Rule040ExpOfLinearInLinearOverTwoLinearsSubstitutionWithReciprocalChart : CalculusRule := { rubi02_03Rule040ExpOfLinearInLinearOverTwoLinearsSubstitution with
  id := "integration.rubi02_03Rule040ExpOfLinearInLinearOverTwoLinearsSubstitutionWithReciprocalChart"
  conditions := rubi02_03Rule040ExpOfLinearInLinearOverTwoLinearsSubstitutionAsPrinted.conditions ++ [.eq (.app2 .add (.app2 .mul (.var "d") (.var "i")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "c") (.var "j")))) (.int 0)]
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.app2 .mul (.var "h") (.var "j")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", .pow (.var "F") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.app2 .add (.app2 .mul (.var "b") (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.pow (.var "d") (.int (-1)))))) (.var "x"))))))]
  substs := [("I1", (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))] }

section
variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi02_03Rule040ExpOfLinearInLinearOverTwoLinearsSubstitutionWithReciprocalChart_holds_of_laws (K : PowerDerivativeLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi02_03Rule040ExpOfLinearInLinearOverTwoLinearsSubstitutionWithReciprocalChart.conditions rubi02_03Rule040ExpOfLinearInLinearOverTwoLinearsSubstitutionWithReciprocalChart.body rubi02_03Rule040ExpOfLinearInLinearOverTwoLinearsSubstitutionWithReciprocalChart.result rubi02_03Rule040ExpOfLinearInLinearOverTwoLinearsSubstitutionWithReciprocalChart.integrals rubi02_03Rule040ExpOfLinearInLinearOverTwoLinearsSubstitutionWithReciprocalChart.substs := by
  refine substitutionHoldsForAllExponents_of_locally_constant_factor (by decide) fun env hc t hF => ?_
  simp [rubi02_03Rule040ExpOfLinearInLinearOverTwoLinearsSubstitutionWithReciprocalChart, rubi02_03Rule040ExpOfLinearInLinearOverTwoLinearsSubstitutionAsPrinted, rubi02_03Rule040ExpOfLinearInLinearOverTwoLinearsSubstitution, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hc hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d,
    env "e" = e, env "f" = f, env "g" = g, env "h" = h, env "i" = i, env "j" = j at *
  obtain ⟨hL, hr, hR⟩ := hc
  have ht := hF.self_of_nhds
  have hu := K.ne_zero_of_ne_zero_or_powDefined_neg_one ht.1.1
  have hd : d ≠ 0 := by
    rintro rfl
    have : c = 0 := by simpa [hr] using hL
    simp [this] at hu
  have hz := affine_eq_scaled c d g h hd hL
  have hy := affine_eq_scaled c d i j hd hR
  have hDen := ht.2.elim (fun h => mul_ne_zero h.1 h.2) (K.ne_zero _ _)
  have hv : j ≠ 0 := by
    intro h0
    apply hDen
    rw [hy, h0, zero_div, zero_mul, mul_zero]
  have hx (y : 𝕜) (hy : c + d * y ≠ 0) :
      e + f * (b * d⁻¹ + (a + -(b * c * d⁻¹)) * (c + d * y)⁻¹) =
        e + f * (a + b * y) * (c + d * y)⁻¹ := by
    field_simp
    ring
  refine ⟨fun _ => -(d * (h * j)⁻¹), fun y => (c + d * y)⁻¹, _,
    hasStrictDerivAt_inv_of_ne_zero (hasStrictDerivAt_affine c d t) hu,
    div_ne_zero (neg_ne_zero.2 hd) (pow_ne_zero _ hu), hasDerivAt_const _ _, ?_, ?_⟩
  · beta_reduce
    rw [hx t hu, hz, hy]
    generalize P.pow F _ = V
    field_simp
  · filter_upwards [hF] with y hY
    have hu := K.ne_zero_of_ne_zero_or_powDefined_neg_one hY.1.1
    simp [hx y hu, hY.1.2, hu, hr, hv, hd]

end

theorem rubi02_03Rule040ExpOfLinearInLinearOverTwoLinearsSubstitutionWithReciprocalChart_holds_real : rubi02_03Rule040ExpOfLinearInLinearOverTwoLinearsSubstitutionWithReciprocalChart.HoldsForAllExponents .real :=
  rubi02_03Rule040ExpOfLinearInLinearOverTwoLinearsSubstitutionWithReciprocalChart_holds_of_laws PowerDerivativeLaws.real

theorem rubi02_03Rule040ExpOfLinearInLinearOverTwoLinearsSubstitutionWithReciprocalChart_holds_complex : rubi02_03Rule040ExpOfLinearInLinearOverTwoLinearsSubstitutionWithReciprocalChart.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_doubled_exponents ["F"] ["e", "f"] (by decide) (rubi02_03Rule040ExpOfLinearInLinearOverTwoLinearsSubstitutionWithReciprocalChart_holds_of_laws PowerDerivativeLaws.complex)

end OSR.Rubi
