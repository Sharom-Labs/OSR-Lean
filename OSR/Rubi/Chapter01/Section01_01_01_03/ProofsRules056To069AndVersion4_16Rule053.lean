module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_03.ProofsVersion4_16Rules049To069
public import OSR.Rubi.Chapter01.Section01_01_01_03.StatedRules025To056WithPowersOfLinear
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.FractionalPower.WithExt
import OSR.Toolkit.EllipticPiComplex
import OSR.Toolkit.ExponentialRules
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.LocalSubstitution
import OSR.Toolkit.LogarithmSlopes
import OSR.Toolkit.OppositeArguments
import OSR.Toolkit.RealPowerValues
import OSR.Toolkit.RealRule
import OSR.Toolkit.SampleValues
import OSR.Toolkit.SquareRootRatio
import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.1.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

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

/-- 1.1.1.3 #56 fails over `ℝ` at `m = -3`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi01_01_01_03Rule056LinearPowerOverTwoCubeRootsOfLinearReduction_not_holds_real : ¬rubi01_01_01_03Rule056LinearPowerOverTwoCubeRootsOfLinearReduction.HoldsForAllExponents .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := RealCounterexample.exists_result_defined_at_one rubi01_01_01_03Rule056LinearPowerOverTwoCubeRootsOfLinearReduction h
    (by simp [rubi01_01_01_03Rule056LinearPowerOverTwoCubeRootsOfLinearReduction, List.lookup])
    (fun s => if s = "m" then -3 else 1)
    (by real_defined [rubi01_01_01_03Rule056LinearPowerOverTwoCubeRootsOfLinearReduction, Toolkit.real_toInt_odd_halves_ne_some, Toolkit.sample_exponents_are_rational, Toolkit.real_toInt_thirds_and_quarters_ne_some, Toolkit.real_inverse_hyperbolic_defined_iff, Toolkit.real_inverse_hyperbolic_sample_values])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rubi01_01_01_03Rule056LinearPowerOverTwoCubeRootsOfLinearReduction, h0, h0.ne', pow_pos h0 2, Toolkit.real_toInt_odd_halves_ne_some, Toolkit.sample_exponents_are_rational, Toolkit.real_toInt_thirds_and_quarters_ne_some,
        Toolkit.real_inverse_hyperbolic_defined_iff, Toolkit.real_inverse_hyperbolic_sample_values])
  real_defined [rubi01_01_01_03Rule056LinearPowerOverTwoCubeRootsOfLinearReduction, substitutedValueAtWithPowers, List.lookup, Toolkit.real_root_one_and_four, Toolkit.real_toInt_odd_halves_ne_some, Toolkit.sample_exponents_are_rational,
    Toolkit.real_toInt_thirds_and_quarters_ne_some, Toolkit.real_inverse_hyperbolic_defined_iff, Toolkit.real_inverse_hyperbolic_sample_values] at hΦ

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.1.3 #60: rewriting as the same integral. -/
theorem rubi01_01_01_03Rule060ThreeLinearPowersUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Rule060ThreeLinearPowersUnevaluated.conditions
      rubi01_01_01_03Rule060ThreeLinearPowersUnevaluated.body rubi01_01_01_03Rule060ThreeLinearPowersUnevaluated.result
      rubi01_01_01_03Rule060ThreeLinearPowersUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi01_01_01_03Rule060ThreeLinearPowersUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi01_01_01_03Rule060ThreeLinearPowersUnevaluated_holds_real : rubi01_01_01_03Rule060ThreeLinearPowersUnevaluated.HoldsForAllExponents .real :=
  rubi01_01_01_03Rule060ThreeLinearPowersUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_01_03Rule060ThreeLinearPowersUnevaluated_holds_complex : rubi01_01_01_03Rule060ThreeLinearPowersUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_01_03Rule060ThreeLinearPowersUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus

/-- `r1113c61` with the condition `f ≠ 0`. -/
def rubi01_01_01_03Rule061TwoLinearPowersOverLinearSquaredExpansionNondegenerate : CalculusRule :=
  { rubi01_01_01_03Rule061TwoLinearPowersOverLinearSquaredExpansion with
    id := rubi01_01_01_03Rule061TwoLinearPowersOverLinearSquaredExpansion.id ++ "Nondegenerate"
    conditions := [.int (.app2 .add (.var "m") (.var "n")),
    .gt (.app2 .add (.var "m") (.var "n")) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "d")) (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))))) (.int 0)] ++ [.ne (.var "f") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.1.3 #61: splitting into two integrals. -/
theorem rubi01_01_01_03Rule061TwoLinearPowersOverLinearSquaredExpansionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Rule061TwoLinearPowersOverLinearSquaredExpansionNondegenerate.conditions
      rubi01_01_01_03Rule061TwoLinearPowersOverLinearSquaredExpansionNondegenerate.body
        rubi01_01_01_03Rule061TwoLinearPowersOverLinearSquaredExpansionNondegenerate.result
      rubi01_01_01_03Rule061TwoLinearPowersOverLinearSquaredExpansionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_01_03Rule061TwoLinearPowersOverLinearSquaredExpansionNondegenerate, rubi01_01_01_03Rule061TwoLinearPowersOverLinearSquaredExpansion, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hi1, ho1, he1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (n + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hg1 : ¬f ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t) (m + (-1)) = P.pow (a + b * t) m / (a + b * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp2 : P.pow (c + d * t) (n + (-1)) = P.pow (c + d * t) n / (c + d * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (a + b * t) (m + (-1)) = W1 at *
  generalize P.pow (c + d * t) (n + (-1)) = W2 at *
  generalize P.pow (a + b * t) m = W3 at *
  generalize P.pow (c + d * t) n = W4 at *
  generalize hz1 : a + b * t = z1 at *
  generalize hz2 : c + d * t = z2 at *
  generalize hz3 : (e + f * t) ^ 2 = z3 at *
  field_simp
  subst hz1 hz2 hz3
  grind

theorem rubi01_01_01_03Rule061TwoLinearPowersOverLinearSquaredExpansionNondegenerate_holds_real : rubi01_01_01_03Rule061TwoLinearPowersOverLinearSquaredExpansionNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_01_03Rule061TwoLinearPowersOverLinearSquaredExpansionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real StrictOrderLaws.real

theorem rubi01_01_01_03Rule061TwoLinearPowersOverLinearSquaredExpansionNondegenerate_holds_off_all_cuts : rubi01_01_01_03Rule061TwoLinearPowersOverLinearSquaredExpansionNondegenerate.HoldsOffAllCuts .complex
  :=
  rubi01_01_01_03Rule061TwoLinearPowersOverLinearSquaredExpansionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex StrictOrderLaws.complex

theorem rubi01_01_01_03Rule061TwoLinearPowersOverLinearSquaredExpansionNondegenerate_holds_complex : rubi01_01_01_03Rule061TwoLinearPowersOverLinearSquaredExpansionNondegenerate.HoldsForAllExponents .complex
  := .of_off_all_cuts (by decide) rubi01_01_01_03Rule061TwoLinearPowersOverLinearSquaredExpansionNondegenerate_holds_off_all_cuts

end

/-! Substitutions with a factor that is constant over ℝ -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi01_01_01_03Rule069ThreeLinearPowersSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi01_01_01_03Rule069ThreeLinearPowersSubstitution .real :=
  substitutionHoldsForAllExponents_of_constant_factor (by decide) fun env H₀ => by
    have hb : env "b" ≠ 0 := evalWithPowers_ne_zero_of_condition (e := .var "b") (H₀ _ (List.mem_of_getElem? (i := 2)
      rfl))
    have hd : env "d" ≠ 0 := evalWithPowers_ne_zero_of_condition (e := .var "d") (H₀ _ (List.mem_of_getElem? (i := 4)
      rfl))
    have hf : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (e := .var "f") (H₀ _ (List.mem_of_getElem? (i := 6)
      rfl))
    have hp : env "p" = env "n" := by simpa [ConditionHoldsWithPowers, evalWithPowers, DefinedWithPowers] using (H₀ _
      (List.mem_of_getElem? (i := 0) rfl))
    have hq : env "b" * env "d" * env "e" + env "b" * env "c" * env "f" + -2 * env "a" * env "d" *
      env "f" = 0 := by
      simpa [ConditionHoldsWithPowers, evalWithPowers, DefinedWithPowers] using (H₀ _ (List.mem_of_getElem? (i := 1) rfl))
    refine ⟨(env "b")⁻¹, fun v => env "a" + env "b" * v, fun v hF => ?_⟩
    dsimp only [rubi01_01_01_03Rule069ThreeLinearPowersSubstitution] at hF ⊢
    simp (disch := first | decide | rfl) only [RealRule.definedWithPowers_real_var_iff, RealRule.definedWithPowers_real_int_iff, RealRule.definedWithPowers_real_binary_iff,
      RealRule.definedWithPowers_real_inv_iff, RealRule.definedWithPowers_real_sq_iff, RealRule.definedWithPowers_real_nat_pow_iff, RealRule.definedWithPowers_real_quarter_pow_iff, RealRule.definedWithPowers_real_sqrt_iff,
      RealRule.definedWithPowers_real_unary_iff, RealRule.definedWithPowers_real_pow_iff, evalWithPowers, RealRule.small_int_casts_real, RealRule.real_extension_pow_eq_rpow, RealRule.real_interpretation_function_values,
      Function.update_self, Function.update_of_ne, true_and, and_true, one_mul, mul_one, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true] at hF ⊢
    rw [hp] at hF
    obtain ⟨⟨k₁, k₂⟩, k₃⟩ := hF
    obtain ⟨k₄, e⟩ := RealRule.mul_rpow k₂ k₃
    have e₁ : env "c" * env "e" + (env "d" * env "e" + env "c" * env "f") * v + env "d" * env "f" *
      v ^ 2 =
        (env "c" + env "d" * v) * (env "e" + env "f" * v) := by ring
    have ha : env "a" = env "b" * (env "d" * env "e" + env "c" * env "f") / (2 * env "d" * env "f")
      := by
      field_simp
      linarith
    have e₂ : env "c" * env "e" + -1 * (env "d" * env "e" + env "c" * env "f") ^ 2 * (4 * env "d" *
      env "f")⁻¹ +
        env "d" * env "f" * (env "a" + env "b" * v) ^ 2 * (env "b" ^ 2)⁻¹ = (env "c" + env "d" * v)
          * (env "e" + env "f" * v) := by
      rw [ha]
      field_simp
      ring
    rw [e₂]
    have q := PowerAlgebraLaws.real.ne_zero _ _ k₂
    have r := PowerAlgebraLaws.real.ne_zero _ _ k₃
    simp only [RealRule.real_extension_pow_eq_rpow] at q r
    refine ⟨fun E hE hx => ?_, ⟨k₁, ⟨by simp [hd, hf], pow_ne_zero 2 hb⟩, k₄⟩, env "b",
      by simpa using ((hasStrictDerivAt_id v).const_mul (env "b")).const_add (env "a"), hb, ?_⟩
    · rw [hx, hE "b" (by decide) (by decide), hE "c" (by decide) (by decide), hE "d" (by decide) (by
      decide), hE "e" (by decide) (by decide), hE "f" (by decide) (by decide), hE "p" (by decide)
      (by decide), hE "n" (by decide) (by decide), hp, e₁, e]
      exact ⟨⟨⟨k₂, k₃⟩, k₄, mul_ne_zero hb (mul_ne_zero q r)⟩, by
        generalize (env "c" + env "d" * v) ^ env "n" = Q at q ⊢
        generalize (env "e" + env "f" * v) ^ env "n" = R at r ⊢
        field_simp⟩
    · rw [hp, e]
      generalize (env "c" + env "d" * v) ^ env "n" = Q
      generalize (env "e" + env "f" * v) ^ env "n" = R
      field_simp

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_01_01_03Rule058TwoLinearPowersTimesXPowerRewriting_holds_complex_integer_exponents : rubi01_01_01_03Rule058TwoLinearPowersTimesXPowerRewriting.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_01_01_03Version4_16Rule050TwoLinearPowersTimesXPowerRewriting) rfl []
    (by simp [rubi01_01_01_03Rule058TwoLinearPowersTimesXPowerRewriting, rubi01_01_01_03Version4_16Rule050TwoLinearPowersTimesXPowerRewriting]) (by simp)
    rubi01_01_01_03Version4_16Rule050TwoLinearPowersTimesXPowerRewriting_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_01_01_03Rule058TwoLinearPowersTimesXPowerRewriting_holds_real_integer_exponents : rubi01_01_01_03Rule058TwoLinearPowersTimesXPowerRewriting.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_01_01_03Version4_16Rule050TwoLinearPowersTimesXPowerRewriting) rfl []
    (by simp [rubi01_01_01_03Rule058TwoLinearPowersTimesXPowerRewriting, rubi01_01_01_03Version4_16Rule050TwoLinearPowersTimesXPowerRewriting]) (by simp)
    rubi01_01_01_03Version4_16Rule050TwoLinearPowersTimesXPowerRewriting_holds_real_integer_exponents

theorem OSR.Rubi.rubi01_01_01_03Rule061TwoLinearPowersOverLinearSquaredExpansion_holds_complex : rubi01_01_01_03Rule061TwoLinearPowersOverLinearSquaredExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_01_01_03Rule061TwoLinearPowersOverLinearSquaredExpansionNondegenerate) rfl []
    (by simp [rubi01_01_01_03Rule061TwoLinearPowersOverLinearSquaredExpansion, rubi01_01_01_03Rule061TwoLinearPowersOverLinearSquaredExpansionNondegenerate]) (by simp)
    rubi01_01_01_03Rule061TwoLinearPowersOverLinearSquaredExpansionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_01_01_03Rule061TwoLinearPowersOverLinearSquaredExpansion_holds_real : rubi01_01_01_03Rule061TwoLinearPowersOverLinearSquaredExpansion.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_01_01_03Rule061TwoLinearPowersOverLinearSquaredExpansionNondegenerate) rfl []
    (by simp [rubi01_01_01_03Rule061TwoLinearPowersOverLinearSquaredExpansion, rubi01_01_01_03Rule061TwoLinearPowersOverLinearSquaredExpansionNondegenerate]) (by simp)
    rubi01_01_01_03Rule061TwoLinearPowersOverLinearSquaredExpansionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_01_01_03Version4_16Rule053TwoLinearPowersOverLinearSquaredExpansion_holds_complex : rubi01_01_01_03Version4_16Rule053TwoLinearPowersOverLinearSquaredExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_01_01_03Rule061TwoLinearPowersOverLinearSquaredExpansionNondegenerate) rfl []
    (by simp [rubi01_01_01_03Version4_16Rule053TwoLinearPowersOverLinearSquaredExpansion, rubi01_01_01_03Rule061TwoLinearPowersOverLinearSquaredExpansionNondegenerate, rubi01_01_01_03Rule061TwoLinearPowersOverLinearSquaredExpansion]) (by simp)
    rubi01_01_01_03Rule061TwoLinearPowersOverLinearSquaredExpansionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_01_01_03Version4_16Rule053TwoLinearPowersOverLinearSquaredExpansion_holds_real : rubi01_01_01_03Version4_16Rule053TwoLinearPowersOverLinearSquaredExpansion.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_01_01_03Rule061TwoLinearPowersOverLinearSquaredExpansionNondegenerate) rfl []
    (by simp [rubi01_01_01_03Version4_16Rule053TwoLinearPowersOverLinearSquaredExpansion, rubi01_01_01_03Rule061TwoLinearPowersOverLinearSquaredExpansionNondegenerate, rubi01_01_01_03Rule061TwoLinearPowersOverLinearSquaredExpansion]) (by simp)
    rubi01_01_01_03Rule061TwoLinearPowersOverLinearSquaredExpansionNondegenerate_holds_real.off_all_cuts_real

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_01_03Rule062ThreeLinearPowersExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Rule062ThreeLinearPowersExpansion.conditions rubi01_01_01_03Rule062ThreeLinearPowersExpansion.body rubi01_01_01_03Rule062ThreeLinearPowersExpansion.result rubi01_01_01_03Rule062ThreeLinearPowersExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_03Rule062ThreeLinearPowersExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n,
      env "e" = e, env "f" = f, env "p" = p at *
  obtain ⟨hq1, ⟨k1, rfl⟩, -, H1, H2, H3, H4, H5⟩ := hc
  obtain rfl : m = -n - (k1 : 𝕜) := by linear_combination hq1
  obtain ⟨⟨H6, H7⟩, H8⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := e + f * x) (e := (k1 : 𝕜)) (r := (e + f
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H8)
      (by ring) (rfl)
  have hz1 : f ^ (k1 - 1) = f ^ k1
      * f⁻¹ := zpow_eq_of_exponent_shift (n := k1) H5 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := f) (e := (k1 : 𝕜) + -1 * 1) (r := f ^ k1 * f⁻¹) (k1 - 1) (H5)
      (by push_cast; ring) (hz1)
  have hp3 := L.pow_eq_of_zpow_eq (v := d) (e := (k1 : 𝕜)) (r := d ^ k1) k1 (H3)
      (by ring) (rfl)
  have hz2 : (c + d * x) ^ (1 - k1) = ((c + d * x) ^ k1)⁻¹ * (c + d
      * x) := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H7) (-1) 1 (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hb1 : (c + d * x) ^ (1 - k1) = ((c + d * x) ^ k1)⁻¹ * (c + d * x) := hz2
  have hp4 := L.shift (v := c + d * x) (e := (-n - (k1 : 𝕜)) + 1) (r := (P.pow (c + d * x) n)⁻¹
      * (((c + d * x) ^ k1)⁻¹ * (c + d * x))) (-1) (1 - k1) H7 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hz3 : f ^ (1 - k1) = (f ^ k1)⁻¹
      * f := zpow_eq_of_exponent_shift (n := k1) H5 (-1) 1 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := f) (e := -1 * (k1 : 𝕜) + 1) (r := (f ^ k1)⁻¹ * f) (1 - k1) (H5)
      (by push_cast; ring) (hz3)
  have hp6 := L.pow_eq_of_zpow_eq (v := c + d * x) (e := -1 * (k1 : 𝕜) + 1) (r := ((c + d * x) ^ k1)⁻¹
      * (c + d * x)) (1 - k1) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (hz2)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  refine ⟨⟨⟨H6, hp4.1, mul_ne_zero (inv_ne_zero ((L.pow_ne H7))) (mul_ne_zero (inv_ne_zero ((zpow_ne_zero k1 (L.pow.ne_zero _ _ H7)))) ((L.pow.ne_zero _ _ H7)))⟩, ⟨⟨H6, hp1.1⟩, hp4.1, mul_ne_zero (inv_ne_zero ((L.pow_ne H7))) (mul_ne_zero (inv_ne_zero ((zpow_ne_zero k1 (L.pow.ne_zero _ _ H7)))) ((L.pow.ne_zero _ _ H7)))⟩, ⟨hp5.1, hp6.1⟩, ⟨hp3.1, hp1.1⟩, mul_ne_zero ((zpow_ne_zero k1 H3)) ((zpow_ne_zero k1 (L.pow.ne_zero _ _ H8)))⟩, ⟨⟨hp2.1, hp3.1, (zpow_ne_zero k1 H3)⟩, hp2.1⟩, ?_⟩
  have hx1 : P.pow (c + d * x) n ≠ 0 := (L.pow_ne H7)
  have hx2 : (c + d * x) ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H7))
  have hx3 : d ^ k1 ≠ 0 := (zpow_ne_zero k1 H3)
  have hx4 : (e + f * x) ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H8))
  have hx5 : f ^ k1 ≠ 0 := (zpow_ne_zero k1 H5)
  have hx6 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H7)
  generalize P.pow (c + d * x) n = X1 at *
  generalize P.pow (a + b * x) (-n - (k1 : 𝕜)) = X2 at *
  generalize (e + f * x) ^ k1 = X3 at *
  generalize f ^ k1 = X4 at *
  generalize d ^ k1 = X5 at *
  generalize (c + d * x) ^ k1 = X6 at *
  generalize eD1 : c + d * x = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_01_01_03Rule062ThreeLinearPowersExpansion_holds_real : rubi01_01_01_03Rule062ThreeLinearPowersExpansion.HoldsForAllExponents .real := rubi01_01_01_03Rule062ThreeLinearPowersExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_01_01_03Rule062ThreeLinearPowersExpansion_holds_complex : rubi01_01_01_03Rule062ThreeLinearPowersExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_01_03Rule062ThreeLinearPowersExpansion_holds_of_laws InterpretationLaws.complex

theorem rubi01_01_01_03Rule063ThreeLinearPowersExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Rule063ThreeLinearPowersExpansion.conditions rubi01_01_01_03Rule063ThreeLinearPowersExpansion.body rubi01_01_01_03Rule063ThreeLinearPowersExpansion.result rubi01_01_01_03Rule063ThreeLinearPowersExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_03Rule063ThreeLinearPowersExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n,
      env "e" = e, env "f" = f, env "p" = p at *
  obtain ⟨hq1, ⟨k1, rfl⟩, -, H1, H2, H3, H4, H5⟩ := hc
  obtain rfl : m = -n - (k1 : 𝕜) - 1 := by linear_combination hq1
  obtain ⟨⟨H6, H7⟩, H8⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := e + f * x) (e := (k1 : 𝕜)) (r := (e + f
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H8)
      (by ring) (rfl)
  have hz1 : d ^ (-k1 - 1) = (d ^ k1)⁻¹
      * d⁻¹ := zpow_eq_of_exponent_shift (n := k1) H3 (-1) (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := d) (e := (-n - (k1 : 𝕜) - 1) + n) (r := (d ^ k1)⁻¹
      * d⁻¹) (-k1 - 1) (H3)
      (by push_cast; ring) (hz1)
  have hp3 := L.pow_eq_of_zpow_eq (v := f) (e := (k1 : 𝕜)) (r := f ^ k1) k1 (H5)
      (by ring) (rfl)
  have hp4 := L.shift (v := a + b * x) (e := (-n - (k1 : 𝕜) - 1) + -1 * 1) (r := P.pow (a + b
      * x) (-n - (k1 : 𝕜) - 1) * (a + b * x)⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hz2 : (c + d * x) ^ (-k1 - 1) = ((c + d * x) ^ k1)⁻¹ * (c + d
      * x)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H7) (-1) (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb1 : (c + d * x) ^ (-k1 - 1) = ((c + d * x) ^ k1)⁻¹ * (c + d * x)⁻¹ := hz2
  have hp5 := L.shift (v := c + d * x) (e := -n - (k1 : 𝕜) - 1) (r := (P.pow (c + d * x) n)⁻¹
      * (((c + d * x) ^ k1)⁻¹ * (c + d * x)⁻¹)) (-1) (-k1 - 1) H7 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.pow_eq_of_zpow_eq (v := c + d * x) (e := -1 * (k1 : 𝕜) + -1 * 1) (r := ((c + d * x) ^ k1)⁻¹
      * (c + d * x)⁻¹) (-k1 - 1) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (hz2)
  have hp7 := L.pow_eq_of_zpow_eq (v := d) (e := -1 * (k1 : 𝕜) + -1 * 1) (r := (d ^ k1)⁻¹
      * d⁻¹) (-k1 - 1) (H3)
      (by push_cast; ring) (hz1)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2]
  refine ⟨⟨⟨hp4.1, hp5.1,
      mul_ne_zero (inv_ne_zero ((L.pow_ne H7))) (mul_ne_zero (inv_ne_zero ((zpow_ne_zero k1 (L.pow.ne_zero _ _ H7)))) (inv_ne_zero ((L.pow.ne_zero _ _ H7))))⟩, ⟨⟨hp4.1, hp1.1⟩, hp5.1, mul_ne_zero (inv_ne_zero ((L.pow_ne H7))) (mul_ne_zero (inv_ne_zero ((zpow_ne_zero k1 (L.pow.ne_zero _ _ H7)))) (inv_ne_zero ((L.pow.ne_zero _ _ H7))))⟩, hp6.1, ⟨hp7.1, hp3.1⟩, hp1.1, (zpow_ne_zero k1 (L.pow.ne_zero _ _ H8))⟩, ⟨hp2.1, hp3.1⟩, ?_⟩
  have hx1 : P.pow (c + d * x) n ≠ 0 := (L.pow_ne H7)
  have hx2 : (c + d * x) ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H7))
  have hx3 : d ^ k1 ≠ 0 := (zpow_ne_zero k1 H3)
  have hx4 : (e + f * x) ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H8))
  have hx5 : a + b * x ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hx6 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H7)
  generalize P.pow (c + d * x) n = X1 at *
  generalize P.pow (a + b * x) (-n - (k1 : 𝕜) - 1) = X2 at *
  generalize (e + f * x) ^ k1 = X3 at *
  generalize d ^ k1 = X4 at *
  generalize f ^ k1 = X5 at *
  generalize (c + d * x) ^ k1 = X6 at *
  generalize eD1 : a + b * x = D1 at *
  generalize eD2 : c + d * x = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_01_03Rule063ThreeLinearPowersExpansion_holds_real : rubi01_01_01_03Rule063ThreeLinearPowersExpansion.HoldsForAllExponents .real := rubi01_01_01_03Rule063ThreeLinearPowersExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_01_01_03Rule063ThreeLinearPowersExpansion_holds_complex : rubi01_01_01_03Rule063ThreeLinearPowersExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_01_03Rule063ThreeLinearPowersExpansion_holds_of_laws InterpretationLaws.complex

/-- Rubi 4.17.3.0 1.1.1.3 #66, with c f - d e ≠ 0. -/
def rubi01_01_01_03Rule066TwoLinearPowersOverLinearExpansionNondegenerate : CalculusRule where
  id := "integration.rubi01_01_01_03Rule066TwoLinearPowersOverLinearExpansionNondegenerate"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m:66"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "c") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "e"))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1))) (.pow (.pow (.var "f") (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.int 1) (.pow (.pow (.var "f") (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .add (.app2 .mul (.pow (.var "f") (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)))) (.app2 .mul (.int (-1)) (.pow (.app2 .add (.app2 .mul (.var "c") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "e"))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1))))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int (-1))))))]
  independent := ["a", "b", "m", "c", "d", "n", "e", "f"]
  conditions := [.int (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)),
    .gt (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)) (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "c") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "e"))) (.int 0)]
  priority := 200169
  description := "Rubi 4.17.3.0 1.1.1.3 #66"
  provenance := releaseProvenance "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m#66"

theorem rubi01_01_01_03Rule066TwoLinearPowersOverLinearExpansionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Rule066TwoLinearPowersOverLinearExpansionNondegenerate.conditions rubi01_01_01_03Rule066TwoLinearPowersOverLinearExpansionNondegenerate.body rubi01_01_01_03Rule066TwoLinearPowersOverLinearExpansionNondegenerate.result rubi01_01_01_03Rule066TwoLinearPowersOverLinearExpansionNondegenerate.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_03Rule066TwoLinearPowersOverLinearExpansionNondegenerate, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n,
      env "e" = e, env "f" = f at *
  obtain ⟨⟨k1, hi1⟩, Hg1, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : m = -n + (k1 : 𝕜) - 1 := by linear_combination hi1
  obtain ⟨⟨H7, H8⟩, H9⟩ := hF
  have hn1 : c * f - d * e ≠ 0 := fun h => H6 (by linear_combination h)
  have hp1 := L.pow_eq_of_zpow_eq (v := c * f + -1 * d * e) (e := -n + (k1 : 𝕜) - 1 + n + 1) (r := (c
      * f - d * e) ^ k1) k1 (H6)
      (by ring) (by
      rw [show c * f + -1 * d * e = (c * f - d * e) by ring, ])
  have hp2 := L.pow_eq_of_zpow_eq (v := f) (e := -n + (k1 : 𝕜) - 1 + n + 1) (r := f ^ k1) k1 (H5)
      (by ring) (rfl)
  have hb1 : (c + d * x) ^ k1 = (c + d * x) ^ k1 := rfl
  have hp3 := L.shift (v := c + d * x) (e := -n + (k1 : 𝕜) - 1 + 1) (r := (P.pow (c + d * x) n)⁻¹
      * (c + d * x) ^ k1) (-1) k1 H8 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := c + d * x) (e := -n + (k1 : 𝕜) - 1 + n + 1) (r := (c + d
      * x) ^ k1) k1 ((L.pow.ne_zero _ _ H8))
      (by ring) (rfl)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  refine ⟨⟨⟨H7, hp3.1, mul_ne_zero (mul_ne_zero (inv_ne_zero ((L.pow_ne H8))) ((zpow_ne_zero k1 (L.pow.ne_zero _ _ H8)))) (H9)⟩, ⟨H7, hp3.1, mul_ne_zero (inv_ne_zero ((L.pow_ne H8))) ((zpow_ne_zero k1 (L.pow.ne_zero _ _ H8)))⟩, ⟨⟨hp2.1, hp4.1⟩, hp1.1⟩, H9⟩, ⟨⟨hp1.1, hp2.1, (zpow_ne_zero k1 H5)⟩, hp2.1, (zpow_ne_zero k1 H5)⟩, ?_⟩
  have hx1 : P.pow (c + d * x) n ≠ 0 := (L.pow_ne H8)
  have hx2 : (c + d * x) ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H8))
  have hx3 : f ^ k1 ≠ 0 := (zpow_ne_zero k1 H5)
  generalize P.pow (c + d * x) n = X1 at *
  generalize P.pow (a + b * x) (-n + (k1 : 𝕜) - 1) = X2 at *
  generalize (c * f - d * e) ^ k1 = X3 at *
  generalize f ^ k1 = X4 at *
  generalize (c + d * x) ^ k1 = X5 at *
  generalize eD1 : e + f * x = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_01_01_03Rule066TwoLinearPowersOverLinearExpansionNondegenerate_holds_real : rubi01_01_01_03Rule066TwoLinearPowersOverLinearExpansionNondegenerate.HoldsForAllExponents .real := rubi01_01_01_03Rule066TwoLinearPowersOverLinearExpansionNondegenerate_holds_of_laws InterpretationLaws.real

theorem rubi01_01_01_03Rule066TwoLinearPowersOverLinearExpansionNondegenerate_holds_complex : rubi01_01_01_03Rule066TwoLinearPowersOverLinearExpansionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_01_03Rule066TwoLinearPowersOverLinearExpansionNondegenerate_holds_of_laws InterpretationLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `rubi01_01_01_03Rule067ThreeLinearPowersReduction` where the denominators of the result are not zero. -/
def rubi01_01_01_03Rule067ThreeLinearPowersReductionNondegenerate : CalculusRule := {rubi01_01_01_03Rule067ThreeLinearPowersReduction with
  id := rubi01_01_01_03Rule067ThreeLinearPowersReduction.id ++ "Nondegenerate"
  conditions := rubi01_01_01_03Rule067ThreeLinearPowersReduction.conditions ++ [.ne (.app2 .add (.app2 .mul (.var "a") (.var "d"))
      (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c"))) (.int 0), .ne (.app2 .add
      (.app2 .mul (.var "a") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b"))
      (.var "e"))) (.int 0)]}

theorem rubi01_01_01_03Rule067ThreeLinearPowersReductionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Rule067ThreeLinearPowersReductionNondegenerate.conditions rubi01_01_01_03Rule067ThreeLinearPowersReductionNondegenerate.body
        rubi01_01_01_03Rule067ThreeLinearPowersReductionNondegenerate.result rubi01_01_01_03Rule067ThreeLinearPowersReductionNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_01_03Rule067ThreeLinearPowersReductionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_03Rule067ThreeLinearPowersReductionNondegenerate, rubi01_01_01_03Rule067ThreeLinearPowersReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
    TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n,
      env "e" = e, env "f" = f, env "p" = p at *
  obtain ⟨H1, ⟨k1, hi1⟩, Ho1, H2, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain rfl : m = -n - p + (k1 : 𝕜) - 2 := by linear_combination hi1
  obtain ⟨⟨H10, H11⟩, H12⟩ := hF
  have hp1 := L.shift (v := a + b * x) (e := -n - p + (k1 : 𝕜) - 2 + 1) (r := P.pow (a + b
      * x) (-n - p + (k1 : 𝕜) - 2) * (a + b * x)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := c + d * x) (e := n + 1) (r := P.pow (c + d * x) n * (c + d
      * x)) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := e + f * x) (e := p + 1) (r := P.pow (e + f * x) p * (e + f
      * x)) 1 1 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.shift (v := a + b * x) (e := -n - p + (k1 : 𝕜) - 2 + 1 + -1) (r := P.pow (a + b
      * x) (-n - p + (k1 : 𝕜) - 2)) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.shift (v := c + d * x) (e := n + 1 + -1) (r := P.pow (c + d * x) n) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.shift (v := e + f * x) (e := p + 1 + -1) (r := P.pow (e + f * x) p) 1 0 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hn1 : a * d - b * c ≠ 0 := fun h => H8 (by linear_combination h)
  have hn2 : a * f - b * e ≠ 0 := fun h => H9 (by linear_combination h)
  have hn3 : n + p - (k1 : 𝕜) + 1 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination -1 * h)
  have hn4 : (-n - p + (k1 : 𝕜) - 2 + 1) * (b * c + -1 * a * d) * (b * e + -1 * a * f) ≠ 0 := by
    rw [show (-n - p + (k1 : 𝕜) - 2 + 1) * (b * c + -1 * a * d) * (b * e + -1 * a * f) = (-1)
        * (a * d - b * c) * (a * f - b * e) * (n + p - (k1 : 𝕜) + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)) (hn3)
  refine ⟨⟨⟨hp1.1, H11⟩, H12⟩, ⟨⟨⟨⟨hp1.1, hp2.1⟩, hp3.1⟩, hn4⟩, hn4⟩, ?_⟩
  have hn5 : -n - p + (k1 : 𝕜) - 2 + 1 ≠ 0 := fun h => hn3 (by linear_combination -h)
  have hn6 : b * c + -1 * a * d ≠ 0 := fun h => hn1 (by linear_combination -h)
  have hn7 : b * e + -1 * a * f ≠ 0 := fun h => hn2 (by linear_combination -h)
  generalize P.pow (c + d * x) n = X1 at *
  generalize P.pow (e + f * x) p = X2 at *
  generalize P.pow (a + b * x) (-n - p + (k1 : 𝕜) - 2) = X3 at *
  generalize eD1 : -n - p + (k1 : 𝕜) - 2 + 1 = D1 at *
  generalize eD2 : b * c + -1 * a * d = D2 at *
  generalize eD3 : b * e + -1 * a * f = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi01_01_01_03Rule067ThreeLinearPowersReductionNondegenerate_holds_real : rubi01_01_01_03Rule067ThreeLinearPowersReductionNondegenerate.HoldsForAllExponents .real :=
    rubi01_01_01_03Rule067ThreeLinearPowersReductionNondegenerate_holds_of_laws InterpretationLaws.real

theorem rubi01_01_01_03Rule067ThreeLinearPowersReductionNondegenerate_holds_complex : rubi01_01_01_03Rule067ThreeLinearPowersReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi01_01_01_03Rule067ThreeLinearPowersReductionNondegenerate_holds_of_laws InterpretationLaws.complex

end


section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private theorem power_of_product_of_integer_exponent {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {u v p : 𝕜} {k : ℤ} (hp : p = k) (hu : u ≠ 0) (hv : v ≠ 0) :
    P.powDefined (u * v) p ∧ P.pow (u * v) p = P.pow u p * P.pow v p := by
  subst hp
  exact ⟨L.pow.int_defined _ k (mul_ne_zero hu hv), by simp only [L.pow.pow_int, mul_zpow]⟩


/-- Substitute `y = a + b*x`. An instance over both fields is `a = 0`, `b = c = d = e = 1`,
`f = -1`, and `m = n = p = 1`, near `x = 1/2`. -/
theorem rubi01_01_01_03Rule068ThreeLinearPowersSubstitution_holds_real : rubi01_01_01_03Rule068ThreeLinearPowersSubstitution.HoldsForAllExponents .real := by
  refine InterpretationLaws.real.substitution_holds_with_locally_constant_factor (fun _ => True) (by decide) (fun ρ h => ⟨(InterpretationLaws.real.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩)
    (fun ρ => (InterpretationLaws.real.evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc t hF => ?_
  have L := InterpretationLaws.real
  simp only [rubi01_01_01_03Rule068ThreeLinearPowersSubstitution] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n, env "p" = p at hc hF ⊢
  obtain ⟨hp, ha, -, -, -, b0, -, d0, -, f0, -⟩ := hc
  subst hp
  refine ⟨b⁻¹, fun _ => b, ?_⟩
  filter_upwards [hF] with v h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have key : c * e + -1 * (d * e + c * f) ^ 2 * (4 * d * f)⁻¹ + d * f * (a + b * v) ^ 2 * (b ^ 2)⁻¹ = (c + d * v) * (e + f * v) := by
    have ha' : a = b * (d * e + c * f) / (2 * d * f) := by field_simp; linear_combination (-1) * ha
    rw [ha']; field_simp; ring
  have hm : PowerExtension.real.powDefined ((c + d * v) * (e + f * v)) p ∧ PowerExtension.real.pow ((c + d * v) * (e + f * v)) p =
      PowerExtension.real.pow (c + d * v) p * PowerExtension.real.pow (e + f * v) p := by
    rcases h2 with h2 | ⟨h2, k, hk⟩
    · rcases h3 with h3 | ⟨h3, k, hk⟩
      · exact ⟨.inl (mul_pos h2 h3), Real.mul_rpow h2.le h3.le⟩
      · exact power_of_product_of_integer_exponent L hk h2.ne' h3
    · exact power_of_product_of_integer_exponent L hk h2 (L.pow.ne_zero _ _ h3)
  have db : HasStrictDerivAt (fun v => a + b * v) b v := (((hasStrictDerivAt_id v).const_mul b).const_add a).congr_deriv (by simp)
  rw [key, hm.2]
  exact ⟨⟨db, b0⟩, ⟨b0, one_mul _⟩, ⟨h1, ⟨mul_ne_zero (mul_ne_zero (by norm_num) d0) f0, pow_ne_zero 2 b0⟩, hm.1⟩, by field_simp⟩

private theorem mul_mem_slitPlane_of_im_neg_slope {u v : ℂ} {r : ℝ} (hu : u ∈ Complex.slitPlane) (hv : v ∈ Complex.slitPlane) (hr : r < 0) (h : v.im = r * u.im) :
    u * v ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff] at hu hv ⊢
  rw [Complex.mul_re, Complex.mul_im, h]
  rw [h] at hv
  rcases eq_or_ne u.im 0 with i | i
  · rw [i] at hv ⊢
    simp only [i, mul_zero, ne_eq, not_true, or_false] at hu hv
    left; simpa using mul_pos hu hv
  · by_cases k : u.re * (r * u.im) + u.im * v.re = 0
    · left
      have k2 : v.re = -r * u.re := by
        have : u.im * (v.re + r * u.re) = 0 := by linarith
        linarith [(mul_eq_zero.1 this).resolve_left i]
      rw [k2]
      nlinarith [mul_self_nonneg u.re, mul_self_pos.2 i, mul_pos (neg_pos.2 hr) (mul_self_pos.2 i), mul_nonneg (neg_pos.2 hr).le (mul_self_nonneg u.re)]
    · exact .inr k


/-- The existing coefficient conditions give `f/d = -e/c < 0`, so the imaginary parts of
the two factors have opposite signs. This keeps the product power on the prescribed branch. -/
theorem rubi01_01_01_03Rule068ThreeLinearPowersSubstitution_holds_complex : rubi01_01_01_03Rule068ThreeLinearPowersSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| by
  refine InterpretationLaws.complex.substitution_holds_with_locally_constant_factor (fun _ => True) (by decide) (fun ρ h => ⟨(InterpretationLaws.complex.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩)
    (fun ρ => (InterpretationLaws.complex.evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc t hF => ?_
  have L := InterpretationLaws.complex
  simp only [rubi01_01_01_03Rule068ThreeLinearPowersSubstitution] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n, env "p" = p at hc hF ⊢
  obtain ⟨hp, ha, hde, hc, he, b0, -, d0, -, f0, -⟩ := hc
  subst hp
  refine ⟨b⁻¹, fun _ => b, ?_⟩
  filter_upwards [hF] with v h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have key : c * e + -1 * (d * e + c * f) ^ 2 * (4 * d * f)⁻¹ + d * f * (a + b * v) ^ 2 * (b ^ 2)⁻¹ = (c + d * v) * (e + f * v) := by
    have ha' : a = b * (d * e + c * f) / (2 * d * f) := by field_simp; linear_combination (-1) * ha
    rw [ha']; field_simp; ring
  have hm : PowerExtension.complex.powDefined ((c + d * v) * (e + f * v)) p ∧ PowerExtension.complex.pow ((c + d * v) * (e + f * v)) p =
      PowerExtension.complex.pow (c + d * v) p * PowerExtension.complex.pow (e + f * v) p := by
    by_cases hi : ∃ k : ℤ, p = k
    · obtain ⟨k, hk⟩ := hi
      exact power_of_product_of_integer_exponent L hk (L.pow.ne_zero _ _ h2) (L.pow.ne_zero _ _ h3)
    replace h2 := h2.resolve_right fun h => hi h.2
    replace h3 := h3.resolve_right fun h => hi h.2
    have hcR : (c.re : ℂ) = c := Complex.ext (by simp) (by simpa using hc.2.1.symm)
    have heR : (e.re : ℂ) = e := Complex.ext (by simp) (by simpa using he.2.1.symm)
    have c0 : c ≠ 0 := by
      rw [← hcR]; exact Complex.ofReal_ne_zero.mpr hc.2.2.ne'
    have hr : f * d⁻¹ = ((-e.re / c.re : ℝ) : ℂ) := by
      rw [Complex.ofReal_div, Complex.ofReal_neg, heR, hcR]
      field_simp
      linear_combination hde
    have k3 : -e.re / c.re < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr he.2.2) hc.2.2
    have e1 : e + f * v = 2 * e + f * d⁻¹ * (c + d * v) := by
      field_simp
      linear_combination -hde
    have im1 : (e + f * v).im = (-e.re / c.re) * (c + d * v).im := by
      rw [e1, hr]
      simp [Complex.add_im, Complex.mul_im, he.2.1]
    have hh : 0 ≤ (c + d * v).im ∧ (e + f * v).im ≤ 0 ∨ (c + d * v).im ≤ 0 ∧ 0 ≤ (e + f * v).im := by
      rw [im1]
      rcases le_total 0 (c + d * v).im with h | h
      · exact .inl ⟨h, mul_nonpos_of_nonpos_of_nonneg k3.le h⟩
      · exact .inr ⟨h, mul_nonneg_of_nonpos_of_nonpos k3.le h⟩
    exact ⟨.inl (mul_mem_slitPlane_of_im_neg_slope h2 h3 k3 im1), mul_cpow_of_im_opposite_signs p h2 h3 hh⟩
  have db : HasStrictDerivAt (fun v => a + b * v) b v := (((hasStrictDerivAt_id v).const_mul b).const_add a).congr_deriv (by simp)
  rw [key, hm.2]
  exact ⟨⟨db, b0⟩, ⟨b0, one_mul _⟩, ⟨h1, ⟨mul_ne_zero (mul_ne_zero (by norm_num) d0) f0, pow_ne_zero 2 b0⟩, hm.1⟩, by field_simp⟩

end

/-! ### Substitution with a factor that is locally constant over ℂ -/

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- 1.1.1.3 #69 fails over ℂ at `a = c = e = i`, `b = d = f = 1`, `m = n = p = 1/2`: the integrand is defined near `x = 0`,
and there the base of the residual integrand has the value `(c + d x) (e + f x) = -1`, on the cut of the square root. -/
theorem rubi01_01_01_03Rule069ThreeLinearPowersSubstitution_not_holds_complex : ¬rubi01_01_01_03Rule069ThreeLinearPowersSubstitution.HoldsForAllExponents .complex := OSR.Calculus.CalculusRule.HoldsForAllExponents.not_of_off_all_cuts (by decide) <| by
  intro h
  change SubstitutionHoldsForAllExponents FieldInterpretation.complex PowerExtension.complex "x" _ _ _ _ _ at h
  have K := PowerDerivativeLaws.complex
  let env : String → ℂ := fun s => if s = "a" ∨ s = "c" ∨ s = "e" then Complex.I else if s = "m" ∨ s = "n" ∨ s = "p" then 2⁻¹ else 1
  have near : ∀ᶠ v in 𝓝 (0 : ℂ), Complex.I + v ∈ Complex.slitPlane :=
    (continuousAt_const.add continuousAt_id : ContinuousAt (fun v : ℂ => Complex.I + v) 0)
      (Complex.isOpen_slitPlane.mem_nhds (.inr (by simp)))
  have half : ¬∃ k : ℤ, (2⁻¹ : ℂ) = k := fun ⟨k, hk⟩ => by
    have h2 : (1 : ℂ) = 2 * (k : ℂ) := by rw [← hk]; norm_num
    have h3 : (1 : ℤ) = 2 * k := by exact_mod_cast h2
    omega
  have bad := ((h env ?_ 0 ?_).1 _ (List.mem_singleton_self _)).2.self_of_nhds
  · have at0 : substitutedValueAtWithPowers FieldInterpretation.complex PowerExtension.complex env
        rubi01_01_01_03Rule069ThreeLinearPowersSubstitution.substs "x" "I1" 0 = Complex.I := by
      simp [substitutedValueAtWithPowers, rubi01_01_01_03Rule069ThreeLinearPowersSubstitution, evalWithPowers, env]
    change DefinedWithPowers _ _ (Function.update env "x" (substitutedValueAtWithPowers _ _ env
      rubi01_01_01_03Rule069ThreeLinearPowersSubstitution.substs "x" "I1" 0)) _ at bad
    rw [at0] at bad
    read_rule at bad
    simp only [K.pow_neg_one, K.pow_two] at bad
    have base : env "c" * env "e" + -1 * (env "d" * env "e" + env "c" * env "f") ^ 2 * (4 * env "d" * env "f")⁻¹ +
        env "d" * env "f" * Complex.I ^ 2 * (env "b" ^ 2)⁻¹ = -1 := by
      norm_num [env]
      linear_combination -Complex.I_sq
    have bad := bad.2.2
    rw [base] at bad
    rcases bad with bad | ⟨-, bad⟩
    · norm_num [Complex.mem_slitPlane_iff] at bad
    · exact half bad
  · norm_num [rubi01_01_01_03Rule069ThreeLinearPowersSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, env]
    ring
  · filter_upwards [near] with v hv
    dsimp only [rubi01_01_01_03Rule069ThreeLinearPowersSubstitution]
    read_rule
    simpa [env] using .inl hv

/-- Leave out the cut of the power of the expanded product `(c + d x) (e + f x)`. -/
def rubi01_01_01_03Rule069ThreeLinearPowersSubstitutionAwayFromBranchCutsNondegenerate : CalculusRule := { rubi01_01_01_03Rule069ThreeLinearPowersSubstitution with
  id := rubi01_01_01_03Rule069ThreeLinearPowersSubstitution.id ++ "AwayFromBranchCutsNondegenerate"
  offCutComplex := [.app2 .add (.app2 .add (.app2 .mul (.var "c") (.var "e")) (.app2 .mul (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.var "c") (.var "f"))) (.var "x"))) (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.pow (.var "x") (.int 2)))]
  description := "Substitution for a product of three linear powers, off the cut of the expanded product" }

def rubi01_01_01_03Rule069ThreeLinearPowersSubstitutionAwayFromBranchCutsNondegenerate.heads : List HeadSemantics := []

/-- Instance: `a = b = c = d = e = f = 1`, `m = n = p = 1/2`, at `x = 0`. -/
theorem rubi01_01_01_03Rule069ThreeLinearPowersSubstitutionAwayFromBranchCutsNondegenerate_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule069ThreeLinearPowersSubstitutionAwayFromBranchCutsNondegenerate.heads rubi01_01_01_03Rule069ThreeLinearPowersSubstitutionAwayFromBranchCutsNondegenerate .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_03Rule069ThreeLinearPowersSubstitutionAwayFromBranchCutsNondegenerate.heads], fun E _ => ⟨?_, ?_⟩⟩
  · refine branchCutsAreThin_of_hasNonzeroDerivativeNear_or_mem_slitPlane fun env hc t _ e he => ?_
    simp only [rubi01_01_01_03Rule069ThreeLinearPowersSubstitutionAwayFromBranchCutsNondegenerate, rubi01_01_01_03Rule069ThreeLinearPowersSubstitution, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hc he
    subst he
    read_rule at hc
    have K := PowerDerivativeLaws.complexWithHeads E
    refine ⟨.of_forall fun v => ?_, .inl ?_⟩
    · read_rule
      exact .inl ⟨2, by norm_num, by omega⟩
    · refine hasNonzeroDerivativeNear_of_quadratic (a := env "c" * env "e") (b := env "d" * env "e" + env "c" * env "f")
        (mul_ne_zero hc.2.2.2.2.1 hc.2.2.2.2.2.2.1) fun v => ?_
      change env "c" * env "e" + (env "d" * env "e" + env "c" * env "f") * v +
        env "d" * env "f" * (PowerExtension.complexWithHeads E).pow v (2 : ℤ) = _
      rw [Int.cast_ofNat, K.pow_two]
  · change SubstitutionHoldsForAllExponents _ _ "x" rubi01_01_01_03Rule069ThreeLinearPowersSubstitutionAwayFromBranchCutsNondegenerate.conditions
      (undefinedOnBranchCutsOf rubi01_01_01_03Rule069ThreeLinearPowersSubstitutionAwayFromBranchCutsNondegenerate.body rubi01_01_01_03Rule069ThreeLinearPowersSubstitutionAwayFromBranchCutsNondegenerate.offCutComplex)
      rubi01_01_01_03Rule069ThreeLinearPowersSubstitutionAwayFromBranchCutsNondegenerate.result _ _
    refine Toolkit.substitutionHoldsForAllExponents_of_locally_constant_factor (by decide) fun env hc t hF => ?_
    have hF := hF.mono fun v hv => (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 hv
    rw [evalWithPowers_undefinedOnBranchCutsOf]
    have L := InterpretationLaws.complexWithHeads E
    simp only [rubi01_01_01_03Rule069ThreeLinearPowersSubstitutionAwayFromBranchCutsNondegenerate, rubi01_01_01_03Rule069ThreeLinearPowersSubstitution, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hc hF ⊢
    read_rule at hc hF ⊢
    simp only [L.pow.pow_two, L.pow.pow_neg_one] at *
    have two : (FieldInterpretation.complex.withHeadInterpretation E).toInt? 2 = some 2 := intValue_complex_two
    have neg : (FieldInterpretation.complex.withHeadInterpretation E).toInt? (-1) = some (-1) := intValue_complex_neg_one
    simp only [two, neg, Option.some.injEq, exists_eq_left', Int.reduceNeg, Int.reduceLT, false_implies, true_implies, true_or, true_and]
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "n" = n, env "m" = m, env "p" = p at *
    obtain ⟨rfl, hrel, b0, -, d0, -, f0, -⟩ := hc
    have eQ (v : ℂ) : c * e + (d * e + c * f) * v + d * f * v ^ 2 = (c + d * v) * (e + f * v) := by ring
    have eH (v : ℂ) : c * e + -1 * (d * e + c * f) ^ 2 * (4 * d * f)⁻¹ + d * f * (a + b * v) ^ 2 * (b ^ 2)⁻¹ =
        (c + d * v) * (e + f * v) := by
      obtain rfl : a = b * (d * e + c * f) * (2 * d * f)⁻¹ := by field_simp; linear_combination -hrel
      field_simp
      ring
    have hd : ∀ᶠ v in 𝓝 t, (PowerExtension.complexWithHeads E).powDefined ((c + d * v) * (e + f * v)) p :=
      hF.mono fun v hv => .inl (eQ v ▸ hv.2.2)
    obtain ⟨⟨⟨-, dV⟩, dW⟩, -⟩ := hF.self_of_nhds
    have sV := hasLogarithmicDerivativeAt_linear (L.pow.ne_zero _ _ dV)
    have sW := hasLogarithmicDerivativeAt_linear (L.pow.ne_zero _ _ dW)
    refine ⟨fun v => (PowerExtension.complexWithHeads E).pow (c + d * v) p * (PowerExtension.complexWithHeads E).pow (e + f * v) p *
      (b * (PowerExtension.complexWithHeads E).pow ((c + d * v) * (e + f * v)) p)⁻¹, fun v => a + b * v, b,
      by simpa using ((hasStrictDerivAt_id t).const_mul b).const_add a, b0, ?_, ?_, ?_⟩
    · exact (((sV.pow L dV).mul (sW.pow L dW)).mul (((HasLogarithmicDerivativeAt.const b0 t).mul
        ((sV.mul sW).pow L hd.self_of_nhds)).inv)).hasDerivAt_zero (by ring)
    · have h0 := L.alg.ne_zero _ _ hd.self_of_nhds
      dsimp only
      rw [eH]
      generalize (PowerExtension.complexWithHeads E).pow ((c + d * t) * (e + f * t)) p = Z at *
      field_simp
    · filter_upwards [hF, hd] with v ⟨⟨⟨h1, h2⟩, h3⟩, _⟩ h4
      rw [eH, eQ]
      exact ⟨rfl, ⟨h1, ⟨.inl (mul_ne_zero (mul_ne_zero (show (4 : ℂ) ≠ 0 by norm_num) d0) f0), .inl (pow_ne_zero 2 b0)⟩, h4⟩,
        ⟨⟨h2, h3⟩, h4, .inl (mul_ne_zero b0 (L.alg.ne_zero _ _ h4))⟩, rfl⟩
end

/-! ### The copy of rule 72, over ℂ -/

section
open OSR OSR.Calculus

/-- 1.1.1.3 #55 has the statement of 1.1.1.3 #72, which fails over ℝ. -/
theorem rubi01_01_01_03Rule055OneOverProductOfLinearAndTwoCubeRootsOfLinearClosedForm_not_holds_real : ¬rubi01_01_01_03Rule055OneOverProductOfLinearAndTwoCubeRootsOfLinearClosedForm.HoldsForAllExponents .real :=
  rubi01_01_01_03UnreleasedRule072OneOverProductOfLinearAndTwoCubeRootsOfLinearClosedForm_not_holds_real

/-- 1.1.1.3 #55 has the statement of 1.1.1.3 #72, which fails over ℂ. -/
theorem rubi01_01_01_03Rule055OneOverProductOfLinearAndTwoCubeRootsOfLinearClosedForm_not_holds_off_all_cuts : ¬rubi01_01_01_03Rule055OneOverProductOfLinearAndTwoCubeRootsOfLinearClosedForm.HoldsOffAllCuts .complex :=
  rubi01_01_01_03UnreleasedRule072OneOverProductOfLinearAndTwoCubeRootsOfLinearClosedForm_not_holds_off_all_cuts

/-- Rule 72 of the list has the same integrand, conditions and antiderivative. -/
def rubi01_01_01_03Rule055OneOverProductOfLinearAndTwoCubeRootsOfLinearClosedFormAwayFromBranchCutsNondegenerate : CalculusRule := { rubi01_01_01_03Rule055OneOverProductOfLinearAndTwoCubeRootsOfLinearClosedForm with
  id := rubi01_01_01_03Rule055OneOverProductOfLinearAndTwoCubeRootsOfLinearClosedForm.id ++ "AwayFromBranchCutsNondegenerate"
  conditions := rubi01_01_01_03UnreleasedRule072OneOverProductOfLinearAndTwoCubeRootsOfLinearClosedFormAwayFromBranchCutsNondegenerate.conditions
  offCutComplex := rubi01_01_01_03UnreleasedRule072OneOverProductOfLinearAndTwoCubeRootsOfLinearClosedFormAwayFromBranchCutsNondegenerate.offCutComplex
  description := rubi01_01_01_03UnreleasedRule072OneOverProductOfLinearAndTwoCubeRootsOfLinearClosedFormAwayFromBranchCutsNondegenerate.description }

def rubi01_01_01_03Rule055OneOverProductOfLinearAndTwoCubeRootsOfLinearClosedFormAwayFromBranchCutsNondegenerate.heads : List HeadSemantics := []

/-- Instance: `a = 0`, `b = d = e = f = 1`, `c = 2`, at `x = 1`. -/
theorem rubi01_01_01_03Rule055OneOverProductOfLinearAndTwoCubeRootsOfLinearClosedFormAwayFromBranchCutsNondegenerate_holds_off_all_cuts : rubi01_01_01_03Rule055OneOverProductOfLinearAndTwoCubeRootsOfLinearClosedFormAwayFromBranchCutsNondegenerate.HoldsOffAllCutsWithHeads rubi01_01_01_03Rule055OneOverProductOfLinearAndTwoCubeRootsOfLinearClosedFormAwayFromBranchCutsNondegenerate.heads .complex :=
  rubi01_01_01_03UnreleasedRule072OneOverProductOfLinearAndTwoCubeRootsOfLinearClosedFormAwayFromBranchCutsNondegenerate_holds_off_all_cuts

end

end OSR.Rubi
