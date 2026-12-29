module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_03.StatedVersion4_16Rules006To021WithPowersOfLinear
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import OSR.Decide
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.IntegrationFindings
import OSR.Rubi.Chapter01.Section01_01_01_03.ProofsExpansionsRefutedAtProportionalFactors -- shake: keep (export discovers the refutations here)
import OSR.Rubi.Chapter01.Section01_01_01_03.StatedVersion4_16Rules022To029OfThreeLinearPowers
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.SampleValues

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.1.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReduction with NeQ[Multiply[Add[p, 1], Add[Multiply[b, e], Multiply[-1, a, f]], Add[Multiply[d, e], Multiply[-1, c, f]]], 0]; NeQ[Multiply[Add[Multiply[b, e], Multiply[-1, a, f]], Add[Multiply[d, e], Multiply[-1, c, f]]], 0] (numerically checked) -/
def rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReductionNondegenerate : CalculusRule where
  id := "integration.rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReductionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:14"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p")) (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "f") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .add (.var "p") (.int 1)) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f")))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f")))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "f"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")) (.var "f"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "f")) (.var "x"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "p"]
  conditions := [.gt (.int (-1)) (.var "p"),
    .ne (.app2 .mul (.app2 .mul (.app2 .add (.var "p") (.int 1)) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f")))) (.int 0),
    .ne (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f")))) (.int 0)]
  priority := 9091
  description := "rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReduction with NeQ[Multiply[Add[p, 1], Add[Multiply[b, e], Multiply[-1, a, f]], Add[Multiply[d, e], Multiply[-1, c, f]]], 0]; NeQ[Multiply[Add[Multiply[b, e], Multiply[-1, a, f]], Add[Multiply[d, e], Multiply[-1, c, f]]], 0] (numerically checked)"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:14" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m#14"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **1.1.1.3 #14** with `(p + 1) (b e - a f) (d e - c f) ≠ 0` and `p < -1`: `f² (a + b x) (c + d x) + R(x) (e + f x) = (b e - a f) (d e - c f)`. -/
theorem rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReductionNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    ReductionHolds I "x" rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReductionNondegenerate.conditions rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReductionNondegenerate.body rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReductionNondegenerate.result rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReductionNondegenerate.integrals := by
  intro env hc t hF
  have hW1 : ((env "p" + 1) * (env "b" * env "e" + -1 * env "a" * env "f") * (env "d" * env "e" + -1 * env "c" * env "f")) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.app2 .add (.var "p") (.int 1)) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f")))) (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hW2 : ((env "b" * env "e" + -1 * env "a" * env "f") * (env "d" * env "e" + -1 * env "c" * env "f")) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f")))) (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hg := hc (.gt (.int (-1)) (.var "p")) (by simp [rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReductionNondegenerate])
  rcases hkp : I.toInt? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReductionNondegenerate, Defined, eval, hkp] at h
  have hp : env "p" = (k : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hk : k < -1 := by
    simp only [Condition.Holds, Defined, eval, true_and] at hg
    rw [hp] at hg
    have h' : I.lt ((k : ℚ) : 𝕜) ((((-1 : ℤ)) : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; simpa using hg
    exact_mod_cast (hlt _ _).1 h'
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReductionNondegenerate.body →
      (k < 0 → (env "e" + env "f" * w) ≠ 0) ∧ (env "a" + env "b" * w) ≠ 0 ∧ (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    simp [rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReductionNondegenerate, Defined, eval, hkp, Toolkit.toInt_neg_one] at h
    refine ⟨?_, ?_, ?_⟩ <;> tauto
  have ht := hD t hF.self_of_nhds
  have e1 : I.toInt? (env "p" + 1) = some (k + 1) := (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨h1', h2', h3'⟩ := hD w hw
    simp [Defined, eval, e1, Toolkit.toInt_neg_one, h2', h3']
    first | done | exact fun h => h1' (by omega) | exact ⟨fun h => h1' (by omega), by simpa using hbe, by simpa using hde⟩ | tauto
  · filter_upwards [hF] with w hw
    obtain ⟨h1', h2', h3'⟩ := hD w hw
    have hW1' := hW1
    simp only [ne_eq, mul_eq_zero, not_or] at hW1'
    obtain ⟨⟨hp1, hbe⟩, hde⟩ := hW1'
    simp [rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, e1, Toolkit.toInt_neg_one, hp1, hbe, hde]
    first | done | exact fun h => h1' (by omega) | exact ⟨fun h => h1' (by omega), by simpa using hbe, by simpa using hde⟩ | tauto
  · simp only [rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "b" * env "d" * env "e" + -1 * env "b" * env "c" * env "f" + -1 * env "a" * env "d" * env "f" + -1 * env "b" * env "d" * env "f" * t) * (env "e" + env "f" * t) ^ (k + 1) * ((env "a" + env "b" * t) * (env "c" + env "d" * t))⁻¹) t := by
      convert hΦ using 1
      simp [eval, e1, Toolkit.toInt_neg_one]
      try ring
    have hEF : eval I (Function.update env "x" t) rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReductionNondegenerate.body = (env "e" + env "f" * t) ^ k * ((env "a" + env "b" * t) * (env "c" + env "d" * t))⁻¹ := by
      simp [rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReductionNondegenerate, eval, hkp, Toolkit.toInt_neg_one]
    set u1 := ((env "p" + 1) * (env "b" * env "e" + -1 * env "a" * env "f") * (env "d" * env "e" + -1 * env "c" * env "f"))⁻¹ with hu1_def
    set u2 := ((env "b" * env "e" + -1 * env "a" * env "f") * (env "d" * env "e" + -1 * env "c" * env "f"))⁻¹ with hu2_def
    have hU1 : ((env "p" + 1) * (env "b" * env "e" + -1 * env "a" * env "f") * (env "d" * env "e" + -1 * env "c" * env "f")) * u1 = 1 := by rw [hu1_def]; exact mul_inv_cancel₀ hW1
    have hU2 : ((env "b" * env "e" + -1 * env "a" * env "f") * (env "d" * env "e" + -1 * env "c" * env "f")) * u2 = 1 := by rw [hu2_def]; exact mul_inv_cancel₀ hW2
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReductionNondegenerate.integrals.map (·.1)) Φ "x" w) rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReductionNondegenerate.result) =
        fun w => env "f" * (env "e" + env "f" * w) ^ (k + 1) * u1 + u2 * Φ "I1" w := by
      funext w
      simp [rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReductionNondegenerate, eval, assignmentWithIntegralValues, e1, Toolkit.toInt_neg_one, hu1_def, hu2_def]
      try first | ring1 | simp | tauto
    rw [hfun, hEF]
    have hlin : HasDerivAt (fun w => (env "e" + env "f" * w)) (env "f") t := by
      have := ((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e")
      convert this using 1 <;> first | ring | (funext w; simp only [id])
    have hE0 : (env "e" + env "f" * t) ≠ 0 := ht.1 (by omega)
    refine ((((HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ (Or.inl hE0)) hlin).const_mul (env "f")).mul_const u1).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    rw [Toolkit.zpow_add_one_of _ _ (Or.inl hE0)]
    have hP : ((env "a" + env "b" * t) * (env "c" + env "d" * t)) * ((env "a" + env "b" * t) * (env "c" + env "d" * t))⁻¹ = 1 := mul_inv_cancel₀ (mul_ne_zero ht.2.1 ht.2.2)
    generalize (env "e" + env "f" * t) ^ k = Y
    generalize ((env "a" + env "b" * t) * (env "c" + env "d" * t))⁻¹ = Pi at hP ⊢
    clear_value u1 u2
    simp only [hp] at hU1 ⊢
    push_cast
    linear_combination Y * ((-(env "f" ^ 2 * ((k : 𝕜) + 1) * u1)) * hP +
      (Pi * env "f" ^ 2 * ((env "a" + env "b" * t) * (env "c" + env "d" * t)) * u2) * hU1 +
      (Pi - Pi * env "f" ^ 2 * ((env "a" + env "b" * t) * (env "c" + env "d" * t)) * ((k : 𝕜) + 1) * u1) * hU2)

theorem rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReductionNondegenerate_holds_real_integer_exponents : rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReductionNondegenerate.Holds .real :=
  rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real FieldInterpretation.real_lt_ratCast_iff

theorem rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReductionNondegenerate_holds_complex_integer_exponents : rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReductionNondegenerate.Holds .complex :=
  rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex FieldInterpretation.complex_lt_ratCast_iff

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

/-- 1.1.1.3 #15 fails over `ℝ` at `p = 1 / 2`, with `1` for every other parameter: the integrand
is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi01_01_01_03Version4_16Rule015LinearPowerOverTwoLinearsExpansion_not_holds_real : ¬rubi01_01_01_03Version4_16Rule015LinearPowerOverTwoLinearsExpansion.HoldsForAllExponents .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := RealCounterexample.exists_result_defined_at_one
    rubi01_01_01_03Version4_16Rule015LinearPowerOverTwoLinearsExpansion h (by simp [rubi01_01_01_03Version4_16Rule015LinearPowerOverTwoLinearsExpansion, List.lookup])
    (fun s => if s = "p" then 1 / 2 else 1)
    (by real_defined [rubi01_01_01_03Version4_16Rule015LinearPowerOverTwoLinearsExpansion, Toolkit.real_toInt_odd_halves_ne_some, Toolkit.sample_exponents_are_rational])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rubi01_01_01_03Version4_16Rule015LinearPowerOverTwoLinearsExpansion, h0, h0.ne', pow_pos h0 2, Toolkit.real_toInt_odd_halves_ne_some, Toolkit.sample_exponents_are_rational])
  real_defined [rubi01_01_01_03Version4_16Rule015LinearPowerOverTwoLinearsExpansion, Toolkit.real_toInt_odd_halves_ne_some, Toolkit.sample_exponents_are_rational] at hΦ

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.1.3 #17: rewriting as the same integral. -/
theorem rubi01_01_01_03Version4_16Rule017ThreeLinearPowersUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Version4_16Rule017ThreeLinearPowersUnevaluated.conditions
      rubi01_01_01_03Version4_16Rule017ThreeLinearPowersUnevaluated.body rubi01_01_01_03Version4_16Rule017ThreeLinearPowersUnevaluated.result
      rubi01_01_01_03Version4_16Rule017ThreeLinearPowersUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi01_01_01_03Version4_16Rule017ThreeLinearPowersUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi01_01_01_03Version4_16Rule017ThreeLinearPowersUnevaluated_holds_real : rubi01_01_01_03Version4_16Rule017ThreeLinearPowersUnevaluated.HoldsForAllExponents .real :=
  rubi01_01_01_03Version4_16Rule017ThreeLinearPowersUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_01_03Version4_16Rule017ThreeLinearPowersUnevaluated_holds_complex : rubi01_01_01_03Version4_16Rule017ThreeLinearPowersUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_01_03Version4_16Rule017ThreeLinearPowersUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus

/-- `rubi1113r15` with the condition `b c - a d ≠ 0`. -/
def rubi01_01_01_03Version4_16Rule015LinearPowerOverTwoLinearsExpansionNondegenerate : CalculusRule :=
  { rubi01_01_01_03Version4_16Rule015LinearPowerOverTwoLinearsExpansion with
    id := rubi01_01_01_03Version4_16Rule015LinearPowerOverTwoLinearsExpansion.id ++ "Nondegenerate"
    conditions := [.nint (.var "p")] ++ [.ne (.app2 .add (.app2 .mul (.var
      "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "d")))) (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.1.3 #15: splitting into two integrals. -/
theorem rubi01_01_01_03Version4_16Rule015LinearPowerOverTwoLinearsExpansionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Version4_16Rule015LinearPowerOverTwoLinearsExpansionNondegenerate.conditions
      rubi01_01_01_03Version4_16Rule015LinearPowerOverTwoLinearsExpansionNondegenerate.body
        rubi01_01_01_03Version4_16Rule015LinearPowerOverTwoLinearsExpansionNondegenerate.result
      rubi01_01_01_03Version4_16Rule015LinearPowerOverTwoLinearsExpansionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_01_03Version4_16Rule015LinearPowerOverTwoLinearsExpansionNondegenerate, rubi01_01_01_03Version4_16Rule015LinearPowerOverTwoLinearsExpansion, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨-, hn1⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  obtain ⟨hbba0, hbbb0⟩ :=
    hbb.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬a + b * x = 0 ∨ P.powDefined (a + b * x) (-1) := by
    filter_upwards [hba, hbb] with x hba hbb
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := hbb.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    exact Or.inl (by grind)
  have hdi2 : ∀ᶠ x in 𝓝 t, ¬c + d * x = 0 ∨ P.powDefined (c + d * x) (-1) := by
    filter_upwards [hba, hbb] with x hba hbb
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := hbb.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  clear hba hbb h1 h2
  generalize P.pow (e + f * t) p = W1 at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz3 : a + b * t = z3 at *
  generalize hz4 : c + d * t = z4 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  field_simp
  subst hw1 hz1 hz3 hz4
  grind

theorem rubi01_01_01_03Version4_16Rule015LinearPowerOverTwoLinearsExpansionNondegenerate_holds_real : rubi01_01_01_03Version4_16Rule015LinearPowerOverTwoLinearsExpansionNondegenerate.HoldsForAllExponents .real
  :=
  rubi01_01_01_03Version4_16Rule015LinearPowerOverTwoLinearsExpansionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_01_03Version4_16Rule015LinearPowerOverTwoLinearsExpansionNondegenerate_holds_complex : rubi01_01_01_03Version4_16Rule015LinearPowerOverTwoLinearsExpansionNondegenerate.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_01_03Version4_16Rule015LinearPowerOverTwoLinearsExpansionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Toolkit.quotientOfVariables _root_.OSR.Toolkit.linearRemainderAfterDivision _root_.OSR.Toolkit.linearRemainderCombinationOfIntegrals
  _root_.OSR.Toolkit.exponentPlusOne _root_.OSR.Toolkit.exponentMinusOne _root_.OSR.Toolkit.linearExpression _root_.OSR.Toolkit.powerMPlusOneOfLinearAB
  _root_.OSR.Toolkit.productOfLinearPowersNAndP _root_.OSR.Toolkit.reciprocalOfBTimesMPlusOne _root_.OSR.Toolkit.threeLinearPowersByPartsBoundaryTerm _root_.OSR.Toolkit.derivativeOfLinearPower
  _root_.OSR.Toolkit.threeLinearPowersByPartsRemainingIntegrand _root_.OSR.Toolkit.negativeReciprocalOfBTimesMPlusOne _root_.OSR.Rubi.rubi01_01_01_03Version4_16Rule030ThreeLinearPowersReductionByPartsForm _root_.OSR.Toolkit.productOfLinearPowersMNMinusOneP
  _root_.OSR.Toolkit.cTimesFirstPlusDTimesSecondIntegral _root_.OSR.Toolkit.integrandsOfLinearFactorSplit _root_.OSR.Toolkit.productOfThreeLinearPowers _root_.OSR.Toolkit.integrandsWithMiddleLinearPowerLowered
  _root_.OSR.Rubi.Section01_01_01_03.integrandsLoweringFirstExponent _root_.OSR.Toolkit.linearABTimesLinearPowersKAndP
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- #14: one division step, raising the exponent of `e + f x`. -/
theorem rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReductionNondegenerate.conditions
      rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReductionNondegenerate.body
      rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReductionNondegenerate.result rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨-, ⟨⟨hp, hr⟩, hs⟩, -⟩ := hcs
  obtain ⟨hE, hD⟩ := hF
  have hE0 := K.ne_zero _ _ hE.self_of_nhds
  have hAC : a + b * t ≠ 0 ∧ c + d * t ≠ 0 :=
    hD.self_of_nhds.elim id fun h => mul_ne_zero_iff.1 (K.ne_zero _ _ h)
  obtain ⟨hA0, hC0⟩ := hAC
  have hEi := hE.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hEi
  refine ⟨by tauto, fun Φ h1 => ⟨by simp_all, ?_⟩⟩
  have h := ((K.hasDerivAt_affine_pow_div hEi.self_of_nhds).const_mul
    (f * ((p + 1) * (b * e + -(a * f)) * (d * e + -(c * f)))⁻¹)).add
    (h1.const_mul (((b * e + -(a * f)) * (d * e + -(c * f)))⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply]; ring
  rw [K.pow_eq_pow_mul_zpow (1) hE0 (show p + 1 = p + ((1 : ℤ) : 𝕜) by push_cast; ring)]
  generalize P.pow (e + f * t) p = U
  simp only [zpow_ofNat]
  generalize hzA : a + b * t = Az at hA0 ⊢
  generalize hzC : c + d * t = Cz at hC0 ⊢
  generalize hzE : e + f * t = Ez at hE0 ⊢
  generalize hr' : b * e + -(a * f) = r at hr ⊢
  generalize hs' : d * e + -(c * f) = s at hs ⊢
  field_simp
  rw [← hzA, ← hzC, ← hzE, ← hr', ← hs']
  ring

theorem rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReductionNondegenerate_holds_real : rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReductionNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReductionNondegenerate_holds_complex : rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_01_03Version4_16Rule014LinearPowerOverTwoLinearsReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

/-! Rules that only undo a linear substitution. -/

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `rubi01_01_01_03Version4_16Rule018LinearSquaredTimesTwoLinearPowersReduction` where the denominators of the result are not zero. -/
def rubi01_01_01_03Version4_16Rule018LinearSquaredTimesTwoLinearPowersReductionNondegenerate : CalculusRule := {rubi01_01_01_03Version4_16Rule018LinearSquaredTimesTwoLinearPowersReduction with
  id := rubi01_01_01_03Version4_16Rule018LinearSquaredTimesTwoLinearPowersReduction.id ++ "Nondegenerate"
  conditions := rubi01_01_01_03Version4_16Rule018LinearSquaredTimesTwoLinearPowersReduction.conditions ++ [.ne (.app2 .add (.app2 .mul (.var "c") (.var "f"))
      (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "e"))) (.int 0)]}

theorem rubi01_01_01_03Version4_16Rule018LinearSquaredTimesTwoLinearPowersReductionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Version4_16Rule018LinearSquaredTimesTwoLinearPowersReductionNondegenerate.conditions rubi01_01_01_03Version4_16Rule018LinearSquaredTimesTwoLinearPowersReductionNondegenerate.body
        rubi01_01_01_03Version4_16Rule018LinearSquaredTimesTwoLinearPowersReductionNondegenerate.result rubi01_01_01_03Version4_16Rule018LinearSquaredTimesTwoLinearPowersReductionNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_01_03Version4_16Rule018LinearSquaredTimesTwoLinearPowersReductionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_03Version4_16Rule018LinearSquaredTimesTwoLinearPowersReductionNondegenerate, rubi01_01_01_03Version4_16Rule018LinearSquaredTimesTwoLinearPowersReduction, List.cons_append, List.nil_append, AllConditionsHold,
    ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "e" = e,
      env "f" = f, env "p" = p at *
  obtain ⟨-, Ho1, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨H7, H8⟩ := hF
  have hp1 := L.shift (v := c + d * x) (e := n + 1) (r := P.pow (c + d * x) n * (c + d
      * x)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := e + f * x) (e := p + 1) (r := P.pow (e + f * x) p * (e + f
      * x)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := c + d * x) (e := n + 1 + -1) (r := P.pow (c + d * x) n) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := e + f * x) (e := p + 1 + -1) (r := P.pow (e + f * x) p) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn1 : n + 1 ≠ 0 := fun h0 => Ho1.elim (fun Ho1' => O.combination _ _ _ _ 1 0 0
      (by decide) Ho1' Ho1' (by push_cast; linear_combination (-1) * h0)) (fun Ho1' => Ho1'
      (by linear_combination 1 * h0))
  have hn2 : c * f - d * e ≠ 0 := fun h => H6 (by linear_combination h)
  have hn3 : d ^ 2 * (d * e + -1 * c * f) * (n + 1) ≠ 0 := by
    rw [show d ^ 2 * (d * e + -1 * c * f) * (n + 1) = (-1) * (n + 1) * d ^ 2 * (c * f - d
        * e) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (pow_ne_zero _ H2)) (hn2)
  refine ⟨⟨hp1.1, H8⟩, ⟨⟨⟨hp1.1, hp2.1⟩, hn3⟩, hn3⟩, ?_⟩
  have hn4 : d * e + -1 * c * f ≠ 0 := fun h => hn2 (by linear_combination -h)
  have hn5 : n + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (c + d * x) n = X1 at *
  generalize P.pow (e + f * x) p = X2 at *
  generalize eD1 : d * e + -1 * c * f = D1 at *
  generalize eD2 : n + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_01_03Version4_16Rule018LinearSquaredTimesTwoLinearPowersReductionNondegenerate_holds_real : rubi01_01_01_03Version4_16Rule018LinearSquaredTimesTwoLinearPowersReductionNondegenerate.HoldsForAllExponents .real :=
    rubi01_01_01_03Version4_16Rule018LinearSquaredTimesTwoLinearPowersReductionNondegenerate_holds_of_laws InterpretationLaws.real .real

theorem rubi01_01_01_03Version4_16Rule018LinearSquaredTimesTwoLinearPowersReductionNondegenerate_holds_complex : rubi01_01_01_03Version4_16Rule018LinearSquaredTimesTwoLinearPowersReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi01_01_01_03Version4_16Rule018LinearSquaredTimesTwoLinearPowersReductionNondegenerate_holds_of_laws InterpretationLaws.complex .complex

end

end OSR.Rubi
