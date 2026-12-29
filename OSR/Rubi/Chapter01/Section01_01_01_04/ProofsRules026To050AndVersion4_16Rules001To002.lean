module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_04.StatedRules017To036WithPowersOfLinear
public import OSR.Rubi.Chapter01.Section01_01_01_04.StatedRules038To050AndVersion4_16Rules001To007WithPowersOfLinear
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.LinearPowerRuleCopies
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.Rubi.Chapter01.Section01_01_01_04.ProofsExpansionsRefutedAtProportionalFactors -- shake: keep (export discovers the refutations here)
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.LiteralSubstitution
import OSR.Toolkit.RealPowerValues
import OSR.Toolkit.SampleValues
import OSR.Toolkit.SubstitutionRule
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.1.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

/-- 1.1.1.4 #31 fails over `ℝ` at `c = 0`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi01_01_01_04Rule031OneOverFourSqrtsOfLinearSubstitution_not_holds_real : ¬rubi01_01_01_04Rule031OneOverFourSqrtsOfLinearSubstitution.HoldsForAllExponents .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := RealCounterexample.exists_substitution_result_defined_at_one
    rubi01_01_01_04Rule031OneOverFourSqrtsOfLinearSubstitution h (by simp [rubi01_01_01_04Rule031OneOverFourSqrtsOfLinearSubstitution, List.lookup])
    (fun s => if s = "c" then 0 else 1)
    (by real_defined [rubi01_01_01_04Rule031OneOverFourSqrtsOfLinearSubstitution])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rubi01_01_01_04Rule031OneOverFourSqrtsOfLinearSubstitution, h0, h0.ne', pow_pos h0 2])
  real_defined [rubi01_01_01_04Rule031OneOverFourSqrtsOfLinearSubstitution] at hΦ

/-- 1.1.1.4 #33 fails over `ℝ` at `c = 0`, `m = -3`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi01_01_01_04Rule033LinearPowerOverThreeSqrtsOfLinearReduction_not_holds_real : ¬rubi01_01_01_04Rule033LinearPowerOverThreeSqrtsOfLinearReduction.HoldsForAllExponents .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := RealCounterexample.exists_result_defined_at_one
    rubi01_01_01_04Rule033LinearPowerOverThreeSqrtsOfLinearReduction h (by simp [rubi01_01_01_04Rule033LinearPowerOverThreeSqrtsOfLinearReduction, List.lookup])
    (fun s => if s = "c" then 0 else if s = "m" then -3 else 1)
    (by real_defined [rubi01_01_01_04Rule033LinearPowerOverThreeSqrtsOfLinearReduction])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rubi01_01_01_04Rule033LinearPowerOverThreeSqrtsOfLinearReduction, h0, h0.ne', pow_pos h0 2])
  real_defined [rubi01_01_01_04Rule033LinearPowerOverThreeSqrtsOfLinearReduction] at hΦ

/-- 1.1.1.4 #39 fails over `ℝ` at `c = 0`, `m = -3`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi01_01_01_04Rule039LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReduction_not_holds_real : ¬rubi01_01_01_04Rule039LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReduction.HoldsForAllExponents .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := RealCounterexample.exists_result_defined_at_one
    rubi01_01_01_04Rule039LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReduction h (by simp [rubi01_01_01_04Rule039LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReduction, List.lookup])
    (fun s => if s = "c" then 0 else if s = "m" then -3 else 1)
    (by real_defined [rubi01_01_01_04Rule039LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReduction])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rubi01_01_01_04Rule039LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReduction, h0, h0.ne', pow_pos h0 2])
  real_defined [rubi01_01_01_04Rule039LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReduction] at hΦ

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample
local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (RealCounterexample.real_root_ne_zero (by nlinarith))
              | exact Or.inl (by nlinarith)
              | exact Or.inl ⟨RealCounterexample.real_root_ne_zero (by nlinarith), RealCounterexample.real_root_ne_zero (by nlinarith)⟩
              | exact Or.inl (RealCounterexample.real_pow_ne_zero _ (by nlinarith))
              | positivity))

/-- 1.1.1.4 #32 fails over `ℝ` at , with `1` for every other parameter: the integrand is defined
near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi01_01_01_04Rule032OneOverProductOfLinearToThreeHalvesAndThreeSqrtsOfLinearExpansion_not_holds_real : ¬rubi01_01_01_04Rule032OneOverProductOfLinearToThreeHalvesAndThreeSqrtsOfLinearExpansion.HoldsForAllExponents .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := RealCounterexample.exists_result_defined_at_one rubi01_01_01_04Rule032OneOverProductOfLinearToThreeHalvesAndThreeSqrtsOfLinearExpansion h
    (by simp [rubi01_01_01_04Rule032OneOverProductOfLinearToThreeHalvesAndThreeSqrtsOfLinearExpansion, List.lookup])
    (fun s => 1)
    (by real_defined [rubi01_01_01_04Rule032OneOverProductOfLinearToThreeHalvesAndThreeSqrtsOfLinearExpansion, Toolkit.real_toInt_odd_halves_ne_some, Toolkit.sample_exponents_are_rational, Toolkit.real_toInt_thirds_and_quarters_ne_some, Toolkit.real_inverse_hyperbolic_defined_iff, Toolkit.real_inverse_hyperbolic_sample_values])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rubi01_01_01_04Rule032OneOverProductOfLinearToThreeHalvesAndThreeSqrtsOfLinearExpansion, h0, h0.ne', pow_pos h0 2, Toolkit.real_toInt_odd_halves_ne_some, Toolkit.sample_exponents_are_rational, Toolkit.real_toInt_thirds_and_quarters_ne_some,
        Toolkit.real_inverse_hyperbolic_defined_iff, Toolkit.real_inverse_hyperbolic_sample_values])
  real_defined [rubi01_01_01_04Rule032OneOverProductOfLinearToThreeHalvesAndThreeSqrtsOfLinearExpansion, substitutedValueAtWithPowers, List.lookup, Toolkit.real_root_one_and_four, Toolkit.real_toInt_odd_halves_ne_some, Toolkit.sample_exponents_are_rational,
    Toolkit.real_toInt_thirds_and_quarters_ne_some, Toolkit.real_inverse_hyperbolic_defined_iff, Toolkit.real_inverse_hyperbolic_sample_values] at hΦ

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.1.4 #42: rewriting as the same integral. -/
theorem rubi01_01_01_04Rule042FourLinearPowersUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_04Rule042FourLinearPowersUnevaluated.conditions
      rubi01_01_01_04Rule042FourLinearPowersUnevaluated.body rubi01_01_01_04Rule042FourLinearPowersUnevaluated.result
      rubi01_01_01_04Rule042FourLinearPowersUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi01_01_01_04Rule042FourLinearPowersUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "m" = m, env "n" = n, env "p" = p, env "q" = q at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi01_01_01_04Rule042FourLinearPowersUnevaluated_holds_real : rubi01_01_01_04Rule042FourLinearPowersUnevaluated.HoldsForAllExponents .real :=
  rubi01_01_01_04Rule042FourLinearPowersUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_01_04Rule042FourLinearPowersUnevaluated_holds_complex : rubi01_01_01_04Rule042FourLinearPowersUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_01_04Rule042FourLinearPowersUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 1.1.1.4 #44: rewriting as the same integral. -/
theorem rubi01_01_01_04Rule044FourLinearPowersUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_04Rule044FourLinearPowersUnevaluated.conditions
      rubi01_01_01_04Rule044FourLinearPowersUnevaluated.body rubi01_01_01_04Rule044FourLinearPowersUnevaluated.result
      rubi01_01_01_04Rule044FourLinearPowersUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi01_01_01_04Rule044FourLinearPowersUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "m" = m, env "n" = n, env "p" = p, env "q" = q at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi01_01_01_04Rule044FourLinearPowersUnevaluated_holds_real : rubi01_01_01_04Rule044FourLinearPowersUnevaluated.HoldsForAllExponents .real :=
  rubi01_01_01_04Rule044FourLinearPowersUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_01_04Rule044FourLinearPowersUnevaluated_holds_complex : rubi01_01_01_04Rule044FourLinearPowersUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_01_04Rule044FourLinearPowersUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 1.1.1.4 #1: rewriting as the same integral. -/
theorem rubi01_01_01_04Version4_16Rule001TwoLinearPowersTimesTwoLinearsUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_04Version4_16Rule001TwoLinearPowersTimesTwoLinearsUnevaluated.conditions
      rubi01_01_01_04Version4_16Rule001TwoLinearPowersTimesTwoLinearsUnevaluated.body rubi01_01_01_04Version4_16Rule001TwoLinearPowersTimesTwoLinearsUnevaluated.result
      rubi01_01_01_04Version4_16Rule001TwoLinearPowersTimesTwoLinearsUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi01_01_01_04Version4_16Rule001TwoLinearPowersTimesTwoLinearsUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi01_01_01_04Version4_16Rule001TwoLinearPowersTimesTwoLinearsUnevaluated_holds_real : rubi01_01_01_04Version4_16Rule001TwoLinearPowersTimesTwoLinearsUnevaluated.HoldsForAllExponents .real :=
  rubi01_01_01_04Version4_16Rule001TwoLinearPowersTimesTwoLinearsUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_01_04Version4_16Rule001TwoLinearPowersTimesTwoLinearsUnevaluated_holds_complex : rubi01_01_01_04Version4_16Rule001TwoLinearPowersTimesTwoLinearsUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_01_04Version4_16Rule001TwoLinearPowersTimesTwoLinearsUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

end

section
open OSR OSR.Calculus

/-- `r1114c33` with the conditions `m + 1 ≠ 0`, `b c - a d ≠ 0`, `b e - a f ≠ 0` and `b g - a h ≠
0`. -/
def rubi01_01_01_04Rule033LinearPowerOverThreeSqrtsOfLinearReductionNondegenerate : CalculusRule :=
  { rubi01_01_01_04Rule033LinearPowerOverThreeSqrtsOfLinearReduction with
    id := rubi01_01_01_04Rule033LinearPowerOverThreeSqrtsOfLinearReduction.id ++ "Nondegenerate"
    conditions := [.int (.app2 .mul (.int 2) (.var "m")),
    .ge (.int (-2)) (.var "m")] ++ [.ne (.app2 .add (.var "m") (.int 1))
      (.int 0), .ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2
      .mul (.var "a") (.var "d")))) (.int 0), .ne (.app2 .add (.app2 .mul (.var "b") (.var "e"))
      (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "f")))) (.int 0), .ne (.app2 .add
      (.app2 .mul (.var "b") (.var "g")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var
      "h")))) (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.1.4 #33: raising `m` by 1. -/
theorem rubi01_01_01_04Rule033LinearPowerOverThreeSqrtsOfLinearReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_04Rule033LinearPowerOverThreeSqrtsOfLinearReductionNondegenerate.conditions
      rubi01_01_01_04Rule033LinearPowerOverThreeSqrtsOfLinearReductionNondegenerate.body
        rubi01_01_01_04Rule033LinearPowerOverThreeSqrtsOfLinearReductionNondegenerate.result
      rubi01_01_01_04Rule033LinearPowerOverThreeSqrtsOfLinearReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_01_04Rule033LinearPowerOverThreeSqrtsOfLinearReductionNondegenerate, rubi01_01_01_04Rule033LinearPowerOverThreeSqrtsOfLinearReduction, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, ⟨⟨hbb, hbc⟩, hbd⟩, hbe⟩ := hF
  obtain ⟨hi1, -, hn1, hn2, hn3, hn4⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb2 := ic.root_sq _ hbb.self_of_nhds
  have hbc2 := ic.root_sq _ hbc.self_of_nhds
  have hbd2 := ic.root_sq _ hbd.self_of_nhds
  obtain ⟨⟨hbea0, hbeb0⟩, hbec0⟩ :=
    hbe.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((K.hasDerivAt_comp_div (f := fun v => a + b * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (hasDerivAt_fun_comp (f := fun v => c + d * v) (ic.root _ hbb.self_of_nhds (by grind))
    (((hasDerivAt_id' t).const_mul _).const_add _))).fun_mul
    (hasDerivAt_fun_comp (f := fun v => e + f * v) (ic.root _ hbc.self_of_nhds (by grind))
    (((hasDerivAt_id' t).const_mul _).const_add _))).fun_mul
    (hasDerivAt_fun_comp (f := fun v => g + h * v) (ic.root _ hbd.self_of_nhds (by grind))
    (((hasDerivAt_id' t).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * t) (m + 1) = P.pow (a + b * t) m * (a + b * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hbd hbe hd1 h1 hp1
  generalize P.pow (a + b * t) (m + 1) = W1 at *
  generalize I.root (c + d * t) 2 = z1 at *
  generalize I.root (e + f * t) 2 = z2 at *
  generalize I.root (g + h * t) 2 = z3 at *
  generalize P.pow (a + b * t) m = W2 at *
  generalize hz1 : a + b * t = z1 at *
  generalize hw1 : m + 1 = w1 at *
  generalize hw2 : b * c + -(a * d) = w2 at *
  generalize hw3 : b * e + -(a * f) = w3 at *
  generalize hw4 : b * g + -(a * h) = w4 at *
  field_simp
  subst hw1 hw2 hw3 hw4 hz1
  grind

theorem rubi01_01_01_04Rule033LinearPowerOverThreeSqrtsOfLinearReductionNondegenerate_holds_real : rubi01_01_01_04Rule033LinearPowerOverThreeSqrtsOfLinearReductionNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_01_04Rule033LinearPowerOverThreeSqrtsOfLinearReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi01_01_01_04Rule033LinearPowerOverThreeSqrtsOfLinearReductionNondegenerate_holds_complex : rubi01_01_01_04Rule033LinearPowerOverThreeSqrtsOfLinearReductionNondegenerate.HoldsForAllExponents .complex
  := .of_off_all_cuts (by decide) <|
  rubi01_01_01_04Rule033LinearPowerOverThreeSqrtsOfLinearReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

end

section
open OSR OSR.Calculus

/-- `r1114c27` with the conditions `d ≠ 0`, `f ≠ 0`, `h ≠ 0` and `2 m - 1 ≠ 0`. -/
def rubi01_01_01_04Rule027LinearPowerOverThreeSqrtsOfLinearReductionNondegenerate : CalculusRule :=
  { rubi01_01_01_04Rule027LinearPowerOverThreeSqrtsOfLinearReductionCopy with
    id := "integration.rubi01_01_01_04Rule027LinearPowerOverThreeSqrtsOfLinearReductionNondegenerate"
    conditions := rubi01_01_01_04Rule027LinearPowerOverThreeSqrtsOfLinearReductionCopy.conditions ++ [.ne (.var "d") (.int 0), .ne (.var
      "f") (.int 0), .ne (.var "h") (.int 0), .ne (.app2 .add (.app2 .mul (.int 2) (.var "m"))
      (.app2 .mul (.int (-1)) (.int 1))) (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.1.4 #27: lowering `m` by 3. -/
theorem rubi01_01_01_04Rule027LinearPowerOverThreeSqrtsOfLinearReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_04Rule027LinearPowerOverThreeSqrtsOfLinearReductionNondegenerate.conditions
      rubi01_01_01_04Rule027LinearPowerOverThreeSqrtsOfLinearReductionNondegenerate.body
        rubi01_01_01_04Rule027LinearPowerOverThreeSqrtsOfLinearReductionNondegenerate.result
      rubi01_01_01_04Rule027LinearPowerOverThreeSqrtsOfLinearReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_01_04Rule027LinearPowerOverThreeSqrtsOfLinearReductionNondegenerate, rubi01_01_01_04Rule027LinearPowerOverThreeSqrtsOfLinearReductionCopy, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e3 (x : 𝕜) : P.pow x 3 = x ^ 3 := by exact_mod_cast K.pow_int x 3
  simp only [e3] at *
  obtain ⟨hba, ⟨⟨hbb, hbc⟩, hbd⟩, hbe⟩ := hF
  obtain ⟨hi1, -, hn1, hn2, hn3, hn4⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb2 := ic.root_sq _ hbb.self_of_nhds
  have hbc2 := ic.root_sq _ hbc.self_of_nhds
  have hbd2 := ic.root_sq _ hbd.self_of_nhds
  obtain ⟨⟨hbea0, hbeb0⟩, hbec0⟩ :=
    hbe.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x) (m + (-3)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-3) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((K.hasDerivAt_comp_div (f := fun v => a + b * v) hd2.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (hasDerivAt_fun_comp (f := fun v => c + d * v) (ic.root _ hbb.self_of_nhds (by grind))
    (((hasDerivAt_id' t).const_mul _).const_add _))).fun_mul
    (hasDerivAt_fun_comp (f := fun v => e + f * v) (ic.root _ hbc.self_of_nhds (by grind))
    (((hasDerivAt_id' t).const_mul _).const_add _))).fun_mul
    (hasDerivAt_fun_comp (f := fun v => g + h * v) (ic.root _ hbd.self_of_nhds (by grind))
    (((hasDerivAt_id' t).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * t) (m + (-2)) = P.pow (a + b * t) m / (a + b * t) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp2 : P.pow (a + b * t) (m + (-3)) = P.pow (a + b * t) m / (a + b * t) ^ 3 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-3)) 3 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hbe hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t) (m + (-2)) = W1 at *
  generalize P.pow (a + b * t) (m + (-3)) = W2 at *
  generalize I.root (c + d * t) 2 = z1 at *
  generalize I.root (e + f * t) 2 = z2 at *
  generalize I.root (g + h * t) 2 = z3 at *
  generalize P.pow (a + b * t) m = W3 at *
  generalize hz1 : a + b * t = z1 at *
  generalize hw1 : 2 * m + -1 = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rubi01_01_01_04Rule027LinearPowerOverThreeSqrtsOfLinearReductionNondegenerate_holds_real : rubi01_01_01_04Rule027LinearPowerOverThreeSqrtsOfLinearReductionNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_01_04Rule027LinearPowerOverThreeSqrtsOfLinearReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi01_01_01_04Rule027LinearPowerOverThreeSqrtsOfLinearReductionNondegenerate_holds_off_all_cuts : rubi01_01_01_04Rule027LinearPowerOverThreeSqrtsOfLinearReductionNondegenerate.HoldsOffAllCuts .complex
  :=
  rubi01_01_01_04Rule027LinearPowerOverThreeSqrtsOfLinearReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

theorem rubi01_01_01_04Rule027LinearPowerOverThreeSqrtsOfLinearReductionNondegenerate_holds_complex : rubi01_01_01_04Rule027LinearPowerOverThreeSqrtsOfLinearReductionNondegenerate.HoldsForAllExponents .complex
  := .of_off_all_cuts (by decide) rubi01_01_01_04Rule027LinearPowerOverThreeSqrtsOfLinearReductionNondegenerate_holds_off_all_cuts

end

section
open OSR OSR.Calculus

/-- `r1114c40` with the condition `b c - a d ≠ 0`. -/
def rubi01_01_01_04Rule040TwoLinearPowersOverTwoLinearsExpansionNondegenerate : CalculusRule :=
  { rubi01_01_01_04Rule040TwoLinearPowersOverTwoLinearsExpansionCopy with
    id := "integration.rubi01_01_01_04Rule040TwoLinearPowersOverTwoLinearsExpansionNondegenerate"
    conditions := rubi01_01_01_04Rule040TwoLinearPowersOverTwoLinearsExpansionCopy.conditions ++ [.ne (.app2 .add (.app2 .mul (.var
      "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "d")))) (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.1.4 #40: splitting into two integrals. -/
theorem rubi01_01_01_04Rule040TwoLinearPowersOverTwoLinearsExpansionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_04Rule040TwoLinearPowersOverTwoLinearsExpansionNondegenerate.conditions
      rubi01_01_01_04Rule040TwoLinearPowersOverTwoLinearsExpansionNondegenerate.body
        rubi01_01_01_04Rule040TwoLinearPowersOverTwoLinearsExpansionNondegenerate.result
      rubi01_01_01_04Rule040TwoLinearPowersOverTwoLinearsExpansionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_01_04Rule040TwoLinearPowersOverTwoLinearsExpansionNondegenerate, rubi01_01_01_04Rule040TwoLinearPowersOverTwoLinearsExpansionCopy, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "p" = p, env "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨ho1, ho2, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho12n := oc.ne _ _ (oc.trans _ _ _ ho1 ho2)
  have ho2n := oc.ne _ _ ho2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  obtain ⟨hbca0, hbcb0⟩ :=
    hbc.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e + f * x) (p + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬a + b * x = 0 ∨ P.powDefined (a + b * x) (-1) := by
    filter_upwards [hba, hbb, hbc] with x hba hbb hbc
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := K.ne_zero _ _ hbb
    have hbc0 := hbc.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    exact Or.inl (by grind)
  have hdi2 : ∀ᶠ x in 𝓝 t, ¬c + d * x = 0 ∨ P.powDefined (c + d * x) (-1) := by
    filter_upwards [hba, hbb, hbc] with x hba hbb hbc
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := K.ne_zero _ _ hbb
    have hbc0 := hbc.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (e + f * t) (p + (-1)) = P.pow (e + f * t) p / (e + f * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1]
  clear hba hbb hbc hd1 h1 h2 hp1
  generalize P.pow (e + f * t) (p + (-1)) = W1 at *
  generalize P.pow (e + f * t) p = W2 at *
  generalize P.pow (g + h * t) q = W3 at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz2 : g + h * t = z2 at *
  generalize hz4 : a + b * t = z4 at *
  generalize hz5 : c + d * t = z5 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  field_simp
  subst hw1 hz1 hz2 hz4 hz5
  grind

theorem rubi01_01_01_04Rule040TwoLinearPowersOverTwoLinearsExpansionNondegenerate_holds_real : rubi01_01_01_04Rule040TwoLinearPowersOverTwoLinearsExpansionNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_01_04Rule040TwoLinearPowersOverTwoLinearsExpansionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real StrictOrderLaws.real

theorem rubi01_01_01_04Rule040TwoLinearPowersOverTwoLinearsExpansionNondegenerate_holds_complex : rubi01_01_01_04Rule040TwoLinearPowersOverTwoLinearsExpansionNondegenerate.HoldsForAllExponents .complex
  := .of_off_all_cuts (by decide) <|
  rubi01_01_01_04Rule040TwoLinearPowersOverTwoLinearsExpansionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex StrictOrderLaws.complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rubi01_01_01_04Rule047LinearPowerUnevaluated_holds_real : rubi01_01_01_04Rule047LinearPowerUnevaluated.HoldsForAllExponents .real :=
  reductionHoldsForAllExponents_self (by decide)

theorem rubi01_01_01_04Rule047LinearPowerUnevaluated_holds_complex : rubi01_01_01_04Rule047LinearPowerUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  reductionHoldsForAllExponents_self (by decide)

theorem rubi01_01_01_04Rule048TwoLinearPowersUnevaluated_holds_real : rubi01_01_01_04Rule048TwoLinearPowersUnevaluated.HoldsForAllExponents .real :=
  reductionHoldsForAllExponents_self (by decide)

theorem rubi01_01_01_04Rule048TwoLinearPowersUnevaluated_holds_complex : rubi01_01_01_04Rule048TwoLinearPowersUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  reductionHoldsForAllExponents_self (by decide)

theorem rubi01_01_01_04Rule049ThreeLinearPowersUnevaluated_holds_real : rubi01_01_01_04Rule049ThreeLinearPowersUnevaluated.HoldsForAllExponents .real :=
  reductionHoldsForAllExponents_self (by decide)

theorem rubi01_01_01_04Rule049ThreeLinearPowersUnevaluated_holds_complex : rubi01_01_01_04Rule049ThreeLinearPowersUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  reductionHoldsForAllExponents_self (by decide)

theorem rubi01_01_01_04Rule050FourLinearPowersUnevaluated_holds_real : rubi01_01_01_04Rule050FourLinearPowersUnevaluated.HoldsForAllExponents .real :=
  reductionHoldsForAllExponents_self (by decide)

theorem rubi01_01_01_04Rule050FourLinearPowersUnevaluated_holds_complex : rubi01_01_01_04Rule050FourLinearPowersUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  reductionHoldsForAllExponents_self (by decide)

end

/-! Rules that only undo a linear substitution. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi01_01_01_04Rule045FourLinearPowersSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi01_01_01_04Rule045FourLinearPowersSubstitution .real :=
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.real "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 1) rfl)

theorem rubi01_01_01_04Rule045FourLinearPowersSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi01_01_01_04Rule045FourLinearPowersSubstitution .complex := .of_off_all_cuts (by decide) <|
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.complex "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 1) rfl)

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_01_01_04Rule027LinearPowerOverThreeSqrtsOfLinearReduction_holds_complex : rubi01_01_01_04Rule027LinearPowerOverThreeSqrtsOfLinearReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_01_01_04Rule027LinearPowerOverThreeSqrtsOfLinearReductionNondegenerate) rfl [(.ne (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.app2 .mul (.int (-1)) (.int 1))) (.int 0))]
    (by simp [rubi01_01_01_04Rule027LinearPowerOverThreeSqrtsOfLinearReduction, rubi01_01_01_04Rule027LinearPowerOverThreeSqrtsOfLinearReductionNondegenerate, rubi01_01_01_04Rule027LinearPowerOverThreeSqrtsOfLinearReductionCopy]) (by
      intro env h
      have h0 := h (.int (.app2 .mul (.int 2) (.var "m"))) (by simp [rubi01_01_01_04Rule027LinearPowerOverThreeSqrtsOfLinearReduction])
      have h1 := h (.ge (.var "m") (.int 2)) (by simp [rubi01_01_01_04Rule027LinearPowerOverThreeSqrtsOfLinearReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_01_01_04Rule027LinearPowerOverThreeSqrtsOfLinearReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_01_01_04Rule027LinearPowerOverThreeSqrtsOfLinearReduction_holds_real : rubi01_01_01_04Rule027LinearPowerOverThreeSqrtsOfLinearReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_01_01_04Rule027LinearPowerOverThreeSqrtsOfLinearReductionNondegenerate) rfl [(.ne (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.app2 .mul (.int (-1)) (.int 1))) (.int 0))]
    (by simp [rubi01_01_01_04Rule027LinearPowerOverThreeSqrtsOfLinearReduction, rubi01_01_01_04Rule027LinearPowerOverThreeSqrtsOfLinearReductionNondegenerate, rubi01_01_01_04Rule027LinearPowerOverThreeSqrtsOfLinearReductionCopy]) (by
      intro env h
      have h0 := h (.int (.app2 .mul (.int 2) (.var "m"))) (by simp [rubi01_01_01_04Rule027LinearPowerOverThreeSqrtsOfLinearReduction])
      have h1 := h (.ge (.var "m") (.int 2)) (by simp [rubi01_01_01_04Rule027LinearPowerOverThreeSqrtsOfLinearReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_01_04Rule027LinearPowerOverThreeSqrtsOfLinearReductionNondegenerate_holds_real.off_all_cuts_real

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_01_04Rule043FourLinearPowersExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_04Rule043FourLinearPowersExpansion.conditions rubi01_01_01_04Rule043FourLinearPowersExpansion.body rubi01_01_01_04Rule043FourLinearPowersExpansion.result rubi01_01_01_04Rule043FourLinearPowersExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_04Rule043FourLinearPowersExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n,
      env "e" = e, env "f" = f, env "p" = p, env "g" = g, env "h" = h, env "q" = q at *
  obtain ⟨⟨k1, rfl⟩, Hg1, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨⟨⟨H8, H9⟩, H10⟩, H11⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := g + h * x) (e := (k1 : 𝕜)) (r := (g + h
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H11)
      (by ring) (rfl)
  have hp2 := L.shift (v := a + b * x) (e := m + 1) (r := P.pow (a + b * x) m * (a + b
      * x)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hz1 : (g + h * x) ^ (k1 - 1) = (g + h * x) ^ k1 * (g + h
      * x)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H11) 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := g + h * x) (e := (k1 : 𝕜) + -1 * 1) (r := (g + h * x) ^ k1 * (g + h
      * x)⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H11))
      (by push_cast; ring) (hz1)
  simp only [hp1.2, hp2.2, hp3.2]
  refine ⟨⟨⟨⟨⟨hp2.1, H9⟩, H10⟩, hp3.1⟩, ⟨⟨H8, H9⟩, H10⟩, hp3.1⟩, ⟨H1, H1⟩, ?_⟩
  have hx1 : g + h * x ≠ 0 := (L.pow.ne_zero _ _ H11)
  generalize P.pow (a + b * x) m = X1 at *
  generalize P.pow (c + d * x) n = X2 at *
  generalize P.pow (e + f * x) p = X3 at *
  generalize (g + h * x) ^ k1 = X4 at *
  generalize eD1 : g + h * x = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_01_01_04Rule043FourLinearPowersExpansion_holds_real : rubi01_01_01_04Rule043FourLinearPowersExpansion.HoldsForAllExponents .real := rubi01_01_01_04Rule043FourLinearPowersExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_01_01_04Rule043FourLinearPowersExpansion_holds_complex : rubi01_01_01_04Rule043FourLinearPowersExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_01_04Rule043FourLinearPowersExpansion_holds_of_laws InterpretationLaws.complex

theorem rubi01_01_01_04Rule026LinearToThreeHalvesOverThreeSqrtsOfLinearExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_04Rule026LinearToThreeHalvesOverThreeSqrtsOfLinearExpansion.conditions rubi01_01_01_04Rule026LinearToThreeHalvesOverThreeSqrtsOfLinearExpansion.body rubi01_01_01_04Rule026LinearToThreeHalvesOverThreeSqrtsOfLinearExpansion.result rubi01_01_01_04Rule026LinearToThreeHalvesOverThreeSqrtsOfLinearExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_04Rule026LinearToThreeHalvesOverThreeSqrtsOfLinearExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat,
    pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
      env "g" = g, env "h" = h₀ at *
  obtain ⟨H1, H2, H3, H4⟩ := hc
  obtain ⟨H5, ⟨⟨H6, H7⟩, H8⟩, H9⟩ := hF
  replace H5 := H5.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 3 2 (by decide) (by norm_num))
  have hr1 := L.root_of_half _ _ 2 H5 (by push_cast; ring)
  have hp1 := L.pow_eq_of_half_integer_exponent (v := a + b * x) (e := 3 * 2⁻¹) (r := I.root (a + b * x) 2 * (a + b
      * x)) 1 H5
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp1.2]
  have hn1 : I.root (e + f
      * x) 2 ≠ 0 := fun h => H9 (by linear_combination (I.root (c + d * x) 2 * I.root (g + h₀ * x) 2) * h)
  have hn2 := L.ne_zero_of_root_ne_zero H7 hn1
  have hn3 : -e - f * x ≠ 0 := fun h => hn2 (by linear_combination -h)
  have hn4 : I.root (e + f * x) 2 ≠ 0 := fun h => hn3 (by
    linear_combination -I.root (e + f * x) 2 * h + 1 * L.root_sq _ H7)
  have hn5 : I.root (g + h₀
      * x) 2 ≠ 0 := fun h => H9 (by linear_combination (I.root (c + d * x) 2 * I.root (e + f * x) 2) * h)
  have hn6 := L.ne_zero_of_root_ne_zero H8 hn5
  have hn7 : -g - h₀ * x ≠ 0 := fun h => hn6 (by linear_combination -h)
  have hn8 : I.root (g + h₀ * x) 2 ≠ 0 := fun h => hn7 (by
    linear_combination -I.root (g + h₀ * x) 2 * h + 1 * L.root_sq _ H8)
  have hn9 : I.root (e + f * x) 2 * I.root (g + h₀ * x) 2 ≠ 0 := by
    rw [show I.root (e + f * x) 2 * I.root (g + h₀ * x) 2 = I.root (e + f * x) 2 * I.root (g + h₀
        * x) 2 by ring]
    exact mul_ne_zero (hn4) (hn8)
  refine ⟨⟨⟨⟨hr1, H6⟩, ⟨H7, H8⟩, hn9⟩, hr1, ⟨⟨H6, H7⟩, H8⟩, H9⟩, ⟨H2, H2⟩, ?_⟩
  have hx1 : I.root (a + b * x) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H5))
  have hn10 : I.root (c + d
      * x) 2 ≠ 0 := fun h => H9 (by linear_combination (I.root (e + f * x) 2 * I.root (g + h₀ * x) 2) * h)
  have hn11 := L.ne_zero_of_root_ne_zero H6 hn10
  have hn12 : -c - d * x ≠ 0 := fun h => hn11 (by linear_combination -h)
  have hn13 : I.root (c + d * x) 2 ≠ 0 := fun h => hn12 (by
    linear_combination -I.root (c + d * x) 2 * h + 1 * L.root_sq _ H6)
  have hs1 := L.root_sq _ hr1
  have hs2 := L.root_sq _ H6
  generalize I.root (a + b * x) 2 = X1 at *
  generalize I.root (c + d * x) 2 = X2 at *
  generalize I.root (e + f * x) 2 = X3 at *
  generalize I.root (g + h₀ * x) 2 = X4 at *
  obtain rfl : a = -(b * x) + X1 ^ 2 := by linear_combination -hs1
  obtain rfl : c = -(d * x) + X2 ^ 2 := by linear_combination -hs2
  field_simp
  ring

theorem rubi01_01_01_04Rule026LinearToThreeHalvesOverThreeSqrtsOfLinearExpansion_holds_real : rubi01_01_01_04Rule026LinearToThreeHalvesOverThreeSqrtsOfLinearExpansion.HoldsForAllExponents .real := rubi01_01_01_04Rule026LinearToThreeHalvesOverThreeSqrtsOfLinearExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_01_01_04Rule026LinearToThreeHalvesOverThreeSqrtsOfLinearExpansion_holds_complex : rubi01_01_01_04Rule026LinearToThreeHalvesOverThreeSqrtsOfLinearExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_01_04Rule026LinearToThreeHalvesOverThreeSqrtsOfLinearExpansion_holds_of_laws InterpretationLaws.complex

theorem rubi01_01_01_04Rule036SqrtLinearOverProductOfLinearAndTwoSqrtsOfLinearExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_04Rule036SqrtLinearOverProductOfLinearAndTwoSqrtsOfLinearExpansion.conditions rubi01_01_01_04Rule036SqrtLinearOverProductOfLinearAndTwoSqrtsOfLinearExpansion.body rubi01_01_01_04Rule036SqrtLinearOverProductOfLinearAndTwoSqrtsOfLinearExpansion.result rubi01_01_01_04Rule036SqrtLinearOverProductOfLinearAndTwoSqrtsOfLinearExpansion.integrals := by
  refine L.linear_combination_holds_away_from_excluded [] (by decide) fun env hc x hN => ?_
  simp only [rubi01_01_01_04Rule036SqrtLinearOverProductOfLinearAndTwoSqrtsOfLinearExpansion, ExcludedExpressionsNonzero, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero] at hc hN ⊢
  generalize env "c" = c, env "d" = d, env "a" = a, env "b" = b, env "e" = e, env "f" = f,
      env "g" = g, env "h" = h₀ at *
  obtain ⟨H1, H2, H3, H4⟩ := hc
  have hF := hN.self_of_nhds
  obtain ⟨H5, ⟨H6, H7⟩, H8⟩ := hF
  have hr1 : c + d * x ≠ 0 := L.linear_base_ne_zero_of_eventually_defined (a := c) (b := d) (f := fun y => c + d * y)
      (hN.mono fun y hy => by
      obtain ⟨H, ⟨_, _⟩, _⟩ := hy
      exact H) (fun y => by ring) H1
  have hr2 : e + f * x ≠ 0 := L.linear_base_ne_zero_of_eventually_defined (a := e) (b := f) (f := fun y => e + f * y)
      (hN.mono fun y hy => by
      obtain ⟨_, ⟨H, _⟩, _⟩ := hy
      exact H) (fun y => by ring) H3
  have hr3 : g + h₀ * x ≠ 0 := L.linear_base_ne_zero_of_eventually_defined (a := g) (b := h₀) (f := fun y => g + h₀ * y)
      (hN.mono fun y hy => by
      obtain ⟨_, ⟨_, H⟩, _⟩ := hy
      exact H) (fun y => by ring) H4
  have hn1 : I.root (c + d * x) 2 * I.root (e + f * x) 2 * I.root (g + h₀ * x) 2 ≠ 0 := by
    rw [show I.root (c + d * x) 2 * I.root (e + f * x) 2 * I.root (g + h₀ * x) 2 = I.root (c + d
        * x) 2 * I.root (e + f * x) 2 * I.root (g + h₀ * x) 2 by ring]
    exact mul_ne_zero (mul_ne_zero ((L.root_ne_zero H5 hr1)) ((L.root_ne_zero H6 hr2))) ((L.root_ne_zero H7 hr3))
  have hn2 : a + b * x ≠ 0 := fun h => H8 (by linear_combination (I.root (e + f * x) 2 * I.root (g + h₀ * x) 2) * h)
  have hn3 : (a + b * x) * I.root (c + d * x) 2 * I.root (e + f * x) 2 * I.root (g + h₀
      * x) 2 ≠ 0 := by
    rw [show (a + b * x) * I.root (c + d * x) 2 * I.root (e + f * x) 2 * I.root (g + h₀
        * x) 2 = I.root (c + d * x) 2 * I.root (e + f * x) 2 * I.root (g + h₀ * x) 2 * (a + b
        * x) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero ((L.root_ne_zero H5 hr1)) ((L.root_ne_zero H6 hr2))) ((L.root_ne_zero H7 hr3))) (hn2)
  refine ⟨⟨⟨⟨⟨H5, H6⟩, H7⟩, hn1⟩, ⟨⟨H5, H6⟩, H7⟩, hn3⟩, ⟨H2, H2⟩, ?_⟩
  have hx1 : I.root (c + d * x) 2 ≠ 0 := (L.root_ne_zero H5 hr1)
  have hx2 : I.root (e + f * x) 2 ≠ 0 := (L.root_ne_zero H6 hr2)
  have hx3 : I.root (g + h₀ * x) 2 ≠ 0 := (L.root_ne_zero H7 hr3)
  have hn4 : a + b * x ≠ 0 := fun h => hn2 (by linear_combination h)
  have hs1 := L.root_sq _ H5
  generalize I.root (c + d * x) 2 = X1 at *
  generalize I.root (e + f * x) 2 = X2 at *
  generalize I.root (g + h₀ * x) 2 = X3 at *
  obtain rfl : c = -(d * x) + X1 ^ 2 := by linear_combination -hs1
  generalize eD1 : a + b * x = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_01_01_04Rule036SqrtLinearOverProductOfLinearAndTwoSqrtsOfLinearExpansion_holds_real : rubi01_01_01_04Rule036SqrtLinearOverProductOfLinearAndTwoSqrtsOfLinearExpansion.HoldsForAllExponents .real := rubi01_01_01_04Rule036SqrtLinearOverProductOfLinearAndTwoSqrtsOfLinearExpansion_holds_of_laws InterpretationLawsNearPoint.real

theorem rubi01_01_01_04Rule036SqrtLinearOverProductOfLinearAndTwoSqrtsOfLinearExpansion_holds_complex : rubi01_01_01_04Rule036SqrtLinearOverProductOfLinearAndTwoSqrtsOfLinearExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_01_04Rule036SqrtLinearOverProductOfLinearAndTwoSqrtsOfLinearExpansion_holds_of_laws InterpretationLawsNearPoint.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_01_04Rule034TwoSqrtsOfLinearOverTwoSqrtsOfLinearReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (E : QuadraticRadicandNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_04Rule034TwoSqrtsOfLinearOverTwoSqrtsOfLinearReduction.conditions rubi01_01_01_04Rule034TwoSqrtsOfLinearOverTwoSqrtsOfLinearReduction.body rubi01_01_01_04Rule034TwoSqrtsOfLinearOverTwoSqrtsOfLinearReduction.result rubi01_01_01_04Rule034TwoSqrtsOfLinearOverTwoSqrtsOfLinearReduction.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi01_01_01_04Rule034TwoSqrtsOfLinearOverTwoSqrtsOfLinearReduction) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi01_01_01_04Rule034TwoSqrtsOfLinearOverTwoSqrtsOfLinearReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat,
    pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF hN ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
      env "g" = g, env "h" = h₀ at *
  obtain ⟨H1, H2, H3, H4⟩ := hc
  obtain ⟨⟨H5, H6⟩, ⟨H7, H8⟩, H9⟩ := hF
  have hn1 : f ^ 2 - 4 * e * 0 ≠ 0 := by
    rw [show f ^ 2 - 4 * e * 0 = f ^ 2 by ring]
    exact pow_ne_zero _ H3
  have hn2 : e + f * x ≠ 0 := fun h => E.quadratic e f 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.2.1.1) hn1
          (by linear_combination 1 * h)
  have hn3 : e + f * x ≠ 0 := fun h => hn2 (by linear_combination h)
  have hp1 := L.pow_eq_of_half_integer_exponent (v := e + f * x) (e := 3 * 2⁻¹) (r := I.root (e + f * x) 2 * (e + f
      * x)) 1 (L.root_pow _ _ H7 hn3)
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp1.2]
  have hn4 : b ^ 2 - 4 * a * 0 ≠ 0 := by
    rw [show b ^ 2 - 4 * a * 0 = b ^ 2 by ring]
    exact pow_ne_zero _ H1
  have hn5 : a + b * x ≠ 0 := fun h => E.quadratic a b 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.1) hn4
          (by linear_combination 1 * h)
  have hn6 : a + b * x ≠ 0 := fun h => hn5 (by linear_combination h)
  have hn7 : d ^ 2 - 4 * c * 0 ≠ 0 := by
    rw [show d ^ 2 - 4 * c * 0 = d ^ 2 by ring]
    exact pow_ne_zero _ H2
  have hn8 : c + d * x ≠ 0 := fun h => E.quadratic c d 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.2) hn7
          (by linear_combination 1 * h)
  have hn9 : c + d * x ≠ 0 := fun h => hn8 (by linear_combination h)
  have hn10 : h₀ ^ 2 - 4 * g * 0 ≠ 0 := by
    rw [show h₀ ^ 2 - 4 * g * 0 = h₀ ^ 2 by ring]
    exact pow_ne_zero _ H4
  have hn11 : g + h₀ * x ≠ 0 := fun h => E.quadratic g h₀ 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.2.1.2) hn10
          (by linear_combination 1 * h)
  have hn12 : g + h₀ * x ≠ 0 := fun h => hn11 (by linear_combination h)
  have hn13 : I.root (a + b * x) 2 * I.root (c + d * x) 2 * I.root (e + f * x) 2 * I.root (g + h₀
      * x) 2 ≠ 0 := by
    rw [show I.root (a + b * x) 2 * I.root (c + d * x) 2 * I.root (e + f * x) 2 * I.root (g + h₀
        * x) 2 = I.root (a + b * x) 2 * I.root (c + d * x) 2 * I.root (e + f * x) 2
        * I.root (g + h₀ * x) 2 by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero ((L.root_ne_zero H5 hn6)) ((L.root_ne_zero H6 hn9)))
        ((L.root_ne_zero H7 hn3))) ((L.root_ne_zero H8 hn12))
  have hn14 : I.root (a + b * x) 2 * I.root (c + d * x) 2 * I.root (g + h₀ * x) 2 ≠ 0 := by
    rw [show I.root (a + b * x) 2 * I.root (c + d * x) 2 * I.root (g + h₀ * x) 2 = I.root (a + b
        * x) 2 * I.root (c + d * x) 2 * I.root (g + h₀ * x) 2 by ring]
    exact mul_ne_zero (mul_ne_zero ((L.root_ne_zero H5 hn6)) ((L.root_ne_zero H6 hn9))) ((L.root_ne_zero H8 hn12))
  have hn15 : I.root (c + d * x) 2 * (I.root (e + f * x) 2 * (e + f * x)) * I.root (g + h₀
      * x) 2 ≠ 0 := by
    rw [show I.root (c + d * x) 2 * (I.root (e + f * x) 2 * (e + f * x)) * I.root (g + h₀
        * x) 2 = I.root (c + d * x) 2 * I.root (e + f * x) 2 * I.root (g + h₀ * x) 2 * (e + f
        * x) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero ((L.root_ne_zero H6 hn9)) ((L.root_ne_zero H7 hn3)))
        ((L.root_ne_zero H8 hn12))) (hn2)
  have hn16 : h₀ * I.root (e + f * x) 2 ≠ 0 := by
    rw [show h₀ * I.root (e + f * x) 2 = h₀ * I.root (e + f * x) 2 by ring]
    exact mul_ne_zero (H4) ((L.root_ne_zero H7 hn3))
  refine ⟨⟨⟨⟨⟨⟨H5, H6⟩, H7⟩, H8⟩, hn13⟩, ⟨H7, ⟨⟨H5, H6⟩, H8⟩, hn14⟩, H5, ⟨⟨H6, Or.inr hp1.1⟩, H8⟩,
      hn15⟩, ⟨⟨⟨⟨⟨⟨⟨H5, H6⟩, H8⟩, H7, hn16⟩,
      mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ (H3))) (H4)⟩,
      mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ (H3))) (H4)⟩,
      mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (H4)⟩, ⟨⟨fun _ => hn6, fun _ => hn9⟩,
      fun _ => hn12⟩, fun _ => hn3⟩, ?_⟩
  have hx1 : I.root (a + b * x) 2 ≠ 0 := (L.root_ne_zero H5 hn6)
  have hx2 : I.root (c + d * x) 2 ≠ 0 := (L.root_ne_zero H6 hn9)
  have hx3 : I.root (e + f * x) 2 ≠ 0 := (L.root_ne_zero H7 hn3)
  have hx4 : I.root (g + h₀ * x) 2 ≠ 0 := (L.root_ne_zero H8 hn12)
  have hs1 := L.root_sq _ H7
  have hs2 := L.root_sq _ H5
  have hs3 := L.root_sq _ H6
  have hs4 := L.root_sq _ H8
  generalize I.root (e + f * x) 2 = X1 at *
  generalize I.root (a + b * x) 2 = X2 at *
  generalize I.root (c + d * x) 2 = X3 at *
  generalize I.root (g + h₀ * x) 2 = X4 at *
  obtain rfl : e = -(f * x) + X1 ^ 2 := by linear_combination -hs1
  obtain rfl : a = -(b * x) + X2 ^ 2 := by linear_combination -hs2
  obtain rfl : c = -(d * x) + X3 ^ 2 := by linear_combination -hs3
  obtain rfl : g = -(h₀ * x) + X4 ^ 2 := by linear_combination -hs4
  generalize eD1 : (-(b * x) + X2 ^ 2) + b * x = D1 at *
  generalize eD2 : (-(d * x) + X3 ^ 2) + d * x = D2 at *
  generalize eD3 : (-(h₀ * x) + X4 ^ 2) + h₀ * x = D3 at *
  generalize eD4 : (-(f * x) + X1 ^ 2) + f * x = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  ring

theorem rubi01_01_01_04Rule034TwoSqrtsOfLinearOverTwoSqrtsOfLinearReduction_holds_real : rubi01_01_01_04Rule034TwoSqrtsOfLinearOverTwoSqrtsOfLinearReduction.HoldsForAllExponents .real := rubi01_01_01_04Rule034TwoSqrtsOfLinearOverTwoSqrtsOfLinearReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi01_01_01_04Rule034TwoSqrtsOfLinearOverTwoSqrtsOfLinearReduction_holds_complex : rubi01_01_01_04Rule034TwoSqrtsOfLinearOverTwoSqrtsOfLinearReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_01_04Rule034TwoSqrtsOfLinearOverTwoSqrtsOfLinearReduction_holds_of_laws InterpretationLaws.complex .complex

theorem rubi01_01_01_04Rule035LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) (E : QuadraticRadicandNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_04Rule035LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReduction.conditions rubi01_01_01_04Rule035LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReduction.body rubi01_01_01_04Rule035LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReduction.result rubi01_01_01_04Rule035LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReduction.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi01_01_01_04Rule035LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReduction) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi01_01_01_04Rule035LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF hN ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "e" = e,
      env "f" = f, env "g" = g, env "h" = h₀ at *
  obtain ⟨⟨k1, hi1⟩, Ho1, H1, H2, H3, H4⟩ := hc
  obtain rfl : m = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain ⟨⟨H5, H6⟩, ⟨H7, H8⟩, H9⟩ := hF
  have hp1 := L.shift (v := a + b * x) (e := (k1 : 𝕜) / 2 + -1 * 1) (r := P.pow (a + b
      * x) ((k1 : 𝕜) / 2) * (a + b * x)⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x) (e := (k1 : 𝕜) / 2 + -1 * 1 + -1) (r := P.pow (a + b
      * x) ((k1 : 𝕜) / 2) * ((a + b * x) ^ 2)⁻¹) 1 (-2) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * x) (e := (k1 : 𝕜) / 2 + -1 * 2) (r := P.pow (a + b
      * x) ((k1 : 𝕜) / 2) * ((a + b * x) ^ 2)⁻¹) 1 (-2) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2]
  have hn1 : d ^ 2 - 4 * c * 0 ≠ 0 := by
    rw [show d ^ 2 - 4 * c * 0 = d ^ 2 by ring]
    exact pow_ne_zero _ H2
  have hn2 : c + d * x ≠ 0 := fun h => E.quadratic c d 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.2) hn1
          (by linear_combination 1 * h)
  have hn3 : c + d * x ≠ 0 := fun h => hn2 (by linear_combination h)
  have hn4 : f ^ 2 - 4 * e * 0 ≠ 0 := by
    rw [show f ^ 2 - 4 * e * 0 = f ^ 2 by ring]
    exact pow_ne_zero _ H3
  have hn5 : e + f * x ≠ 0 := fun h => E.quadratic e f 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.2.1.1) hn4
          (by linear_combination 1 * h)
  have hn6 : e + f * x ≠ 0 := fun h => hn5 (by linear_combination h)
  have hn7 : h₀ ^ 2 - 4 * g * 0 ≠ 0 := by
    rw [show h₀ ^ 2 - 4 * g * 0 = h₀ ^ 2 by ring]
    exact pow_ne_zero _ H4
  have hn8 : g + h₀ * x ≠ 0 := fun h => E.quadratic g h₀ 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.2.1.2) hn7
          (by linear_combination 1 * h)
  have hn9 : g + h₀ * x ≠ 0 := fun h => hn8 (by linear_combination h)
  have hn10 : I.root (c + d * x) 2 * I.root (e + f * x) 2 * I.root (g + h₀ * x) 2 ≠ 0 := by
    rw [show I.root (c + d * x) 2 * I.root (e + f * x) 2 * I.root (g + h₀ * x) 2 = I.root (c + d
        * x) 2 * I.root (e + f * x) 2 * I.root (g + h₀ * x) 2 by ring]
    exact mul_ne_zero (mul_ne_zero ((L.root_ne_zero H6 hn3)) ((L.root_ne_zero H7 hn6))) ((L.root_ne_zero H8 hn9))
  have hn11 : (k1 : 𝕜) + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 1 3 (by decide) Ho1 Ho1
      (by push_cast; linear_combination h)
  have hn12 : f * h₀ * (2 * ((k1 : 𝕜) / 2) + 1) ≠ 0 := by
    rw [show f * h₀ * (2 * ((k1 : 𝕜) / 2) + 1) = f * h₀ * ((k1 : 𝕜) + 1) by (field_simp)]
    exact mul_ne_zero (mul_ne_zero (H3) (H4)) (hn11)
  refine ⟨⟨hp3.1, ⟨⟨H6, H7⟩, H8⟩, hn10⟩, ⟨⟨⟨⟨⟨⟨hp1.1, H6⟩, H7⟩, H8⟩, hn12⟩, hn12⟩, ⟨fun _ => hn3,
      fun _ => hn6⟩, fun _ => hn9⟩, ?_⟩
  have hx1 : I.root (c + d * x) 2 ≠ 0 := (L.root_ne_zero H6 hn3)
  have hx2 : I.root (e + f * x) 2 ≠ 0 := (L.root_ne_zero H7 hn6)
  have hx3 : I.root (g + h₀ * x) 2 ≠ 0 := (L.root_ne_zero H8 hn9)
  have hx4 : a + b * x ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hn13 : 2 * ((k1 : 𝕜) / 2) + 1 ≠ 0 := fun h => hn11 (by linear_combination h)
  have hs1 := L.root_sq _ H6
  have hs2 := L.root_sq _ H7
  have hs3 := L.root_sq _ H8
  generalize P.pow (a + b * x) ((k1 : 𝕜) / 2) = X1 at *
  generalize I.root (c + d * x) 2 = X2 at *
  generalize I.root (e + f * x) 2 = X3 at *
  generalize I.root (g + h₀ * x) 2 = X4 at *
  obtain rfl : c = -(d * x) + X2 ^ 2 := by linear_combination -hs1
  obtain rfl : e = -(f * x) + X3 ^ 2 := by linear_combination -hs2
  obtain rfl : g = -(h₀ * x) + X4 ^ 2 := by linear_combination -hs3
  generalize eD1 : a + b * x = D1 at *
  generalize eD2 : (-(d * x) + X2 ^ 2) + d * x = D2 at *
  generalize eD3 : (-(f * x) + X3 ^ 2) + f * x = D3 at *
  generalize eD4 : (-(h₀ * x) + X4 ^ 2) + h₀ * x = D4 at *
  generalize eD5 : 2 * ((k1 : 𝕜) / 2) + 1 = D5 at *
  field_simp
  subst eD1 eD2 eD3 eD4 eD5
  field_simp
  ring

theorem rubi01_01_01_04Rule035LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReduction_holds_real : rubi01_01_01_04Rule035LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReduction.HoldsForAllExponents .real := rubi01_01_01_04Rule035LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReduction_holds_of_laws InterpretationLaws.real .real .real

theorem rubi01_01_01_04Rule035LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReduction_holds_complex : rubi01_01_01_04Rule035LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi01_01_01_04Rule035LinearPowerTimesSqrtLinearOverTwoSqrtsOfLinearReduction_holds_of_laws InterpretationLaws.complex .complex .complex

/-- `rubi01_01_01_04Version4_16Rule002TwoLinearPowersTimesTwoLinearsReduction` where the denominators of the result are not zero. -/
def rubi01_01_01_04Version4_16Rule002TwoLinearPowersTimesTwoLinearsReductionNondegenerate : CalculusRule := {rubi01_01_01_04Version4_16Rule002TwoLinearPowersTimesTwoLinearsReduction with
  id := rubi01_01_01_04Version4_16Rule002TwoLinearPowersTimesTwoLinearsReduction.id ++ "Nondegenerate"
  conditions := rubi01_01_01_04Version4_16Rule002TwoLinearPowersTimesTwoLinearsReduction.conditions ++ [.ne (.app2 .add (.app2 .mul (.var "a") (.var "d"))
      (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c"))) (.int 0)]}

theorem rubi01_01_01_04Version4_16Rule002TwoLinearPowersTimesTwoLinearsReductionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_04Version4_16Rule002TwoLinearPowersTimesTwoLinearsReductionNondegenerate.conditions rubi01_01_01_04Version4_16Rule002TwoLinearPowersTimesTwoLinearsReductionNondegenerate.body
        rubi01_01_01_04Version4_16Rule002TwoLinearPowersTimesTwoLinearsReductionNondegenerate.result rubi01_01_01_04Version4_16Rule002TwoLinearPowersTimesTwoLinearsReductionNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_01_04Version4_16Rule002TwoLinearPowersTimesTwoLinearsReductionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_04Version4_16Rule002TwoLinearPowersTimesTwoLinearsReductionNondegenerate, rubi01_01_01_04Version4_16Rule002TwoLinearPowersTimesTwoLinearsReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds,
    AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n,
      env "e" = e, env "f" = f, env "g" = g, env "h" = h₀ at *
  obtain ⟨hq1, H1, H2, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain rfl : m = -n - 2 := by linear_combination hq1
  obtain ⟨H10, H11⟩ := hF
  have hp1 := L.shift (v := a + b * x) (e := (-n - 2) + 1) (r := P.pow (a + b * x) (-n - 2)
      * (a + b * x)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := c + d * x) (e := n + 1) (r := P.pow (c + d * x) n * (c + d
      * x)) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * x) (e := (-n - 2) + 1 + -1) (r := P.pow (a + b
      * x) (-n - 2)) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := c + d * x) (e := n + 1 + -1) (r := P.pow (c + d * x) n) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn1 : n + 1 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination -1 * h)
  have hn2 : a * d - b * c ≠ 0 := fun h => H9 (by linear_combination h)
  have hn3 : b ^ 2 * d * (b * c + -1 * a * d) * ((-n - 2) + 1) ≠ 0 := by
    rw [show b ^ 2 * d * (b * c + -1 * a * d) * ((-n - 2) + 1) = (n + 1) * d * b ^ 2 * (a * d - b
        * c) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hn1) (H4)) (pow_ne_zero _ H2)) (hn2)
  refine ⟨⟨hp1.1, H11⟩, ⟨⟨⟨hp1.1, hp2.1⟩, hn3⟩, mul_ne_zero (pow_ne_zero _ (H2)) (H4)⟩, ?_⟩
  have hn4 : b * c + -1 * a * d ≠ 0 := fun h => hn2 (by linear_combination -h)
  have hn5 : (-n - 2) + 1 ≠ 0 := fun h => hn1 (by linear_combination -h)
  generalize P.pow (c + d * x) n = X1 at *
  generalize P.pow (a + b * x) (-n - 2) = X2 at *
  generalize eD1 : b * c + -1 * a * d = D1 at *
  generalize eD2 : (-n - 2) + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_01_04Version4_16Rule002TwoLinearPowersTimesTwoLinearsReductionNondegenerate_holds_real : rubi01_01_01_04Version4_16Rule002TwoLinearPowersTimesTwoLinearsReductionNondegenerate.HoldsForAllExponents .real :=
    rubi01_01_01_04Version4_16Rule002TwoLinearPowersTimesTwoLinearsReductionNondegenerate_holds_of_laws InterpretationLaws.real

theorem rubi01_01_01_04Version4_16Rule002TwoLinearPowersTimesTwoLinearsReductionNondegenerate_holds_complex : rubi01_01_01_04Version4_16Rule002TwoLinearPowersTimesTwoLinearsReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi01_01_01_04Version4_16Rule002TwoLinearPowersTimesTwoLinearsReductionNondegenerate_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
