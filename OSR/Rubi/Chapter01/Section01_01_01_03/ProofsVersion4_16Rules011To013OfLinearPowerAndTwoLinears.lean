module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter01.Section01_01_01_03.StatedVersion4_16Rules006To021WithPowersOfLinear
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.Decide
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.IntegrationFindings
import OSR.Rubi.Chapter01.Section01_01_01_03.ProofsExpansionsRefutedAtProportionalFactors -- shake: keep (export discovers the refutations here)
import OSR.Rubi.Chapter01.Section01_01_01_03.ProofsRules001To025
import OSR.Rubi.Chapter01.Section01_01_01_03.StatedVersion4_16Rules022To029OfThreeLinearPowers
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.1.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReduction with NeQ[Multiply[b, d, Add[p, Multiply[-1, 1]]], 0]; NeQ[Multiply[b, d], 0] (numerically checked) -/
def rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReductionNondegenerate : CalculusRule where
  id := "integration.rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReductionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:13"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p")) (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "f") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "b") (.var "d")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.pow (.var "e") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.pow (.var "f") (.int 2)))) (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "d")) (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "f"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")) (.var "f")))) (.var "x"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 2))))) (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "p"]
  conditions := [.gt (.var "p") (.int 1),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.int 0),
    .ne (.app2 .mul (.var "b") (.var "d")) (.int 0)]
  priority := 9078
  description := "rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReduction with NeQ[Multiply[b, d, Add[p, Multiply[-1, 1]]], 0]; NeQ[Multiply[b, d], 0] (numerically checked)"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:13" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m#13"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **1.1.1.3 #13** with `b d (p - 1) ≠ 0` and `p > 1`: `f² (a + b x) (c + d x) + R(x) = b d (e + f x)²`. -/
theorem rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReductionNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    ReductionHolds I "x" rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReductionNondegenerate.conditions rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReductionNondegenerate.body rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReductionNondegenerate.result rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReductionNondegenerate.integrals := by
  intro env hc t hF
  have hW1 : (env "b" * env "d" * (env "p" + -1)) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hW2 : (env "b" * env "d") ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "b") (.var "d")) (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hg := hc (.gt (.var "p") (.int 1)) (by simp [rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReductionNondegenerate])
  rcases hkp : I.toInt? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReductionNondegenerate, Defined, eval, hkp] at h
  have hp : env "p" = (k : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hk : 1 < k := by
    simp only [Condition.Holds, Defined, eval, true_and] at hg
    rw [hp] at hg
    have h' : I.lt ((((1 : ℤ)) : ℚ) : 𝕜) ((k : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; simpa using hg
    exact_mod_cast (hlt _ _).1 h'
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReductionNondegenerate.body →
      (k < 0 → (env "e" + env "f" * w) ≠ 0) ∧ (env "a" + env "b" * w) ≠ 0 ∧ (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    simp [rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReductionNondegenerate, Defined, eval, hkp, Toolkit.toInt_neg_one] at h
    refine ⟨?_, ?_, ?_⟩ <;> tauto
  have ht := hD t hF.self_of_nhds
  have e1 : I.toInt? (env "p" + -1 * 1) = some (k - 1) := (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have e1' : I.toInt? (env "p" + -1) = some (k - 1) := (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have e2 : I.toInt? (env "p" + -1 * 2) = some (k - 2) := (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have e2' : I.toInt? (env "p" + -2) = some (k - 2) := (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨h1', h2', h3'⟩ := hD w hw
    simp [Defined, eval, e2, e2', Toolkit.toInt_neg_one, Toolkit.toInt_two, h2', h3']
    first | done | omega | (intro h; omega) | tauto
  · exact Eventually.of_forall fun w => by
      have hW1' := hW1
      simp only [ne_eq, mul_eq_zero, not_or] at hW1'
      obtain ⟨⟨hb, hd⟩, hp1⟩ := hW1'
      simp [rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, e1, e1', Toolkit.toInt_neg_one, hb, hd, hp1]
      first | done | exact fun h => absurd h (by omega) | (intro h; omega) | tauto
  · simp only [rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "b" * env "d" * env "e" ^ 2 + -1 * env "a" * env "c" * env "f" ^ 2 + env "f" * (2 * env "b" * env "d" * env "e" + -1 * env "b" * env "c" * env "f" + -1 * env "a" * env "d" * env "f") * t) * (env "e" + env "f" * t) ^ (k - 2) * ((env "a" + env "b" * t) * (env "c" + env "d" * t))⁻¹) t := by
      convert hΦ using 1
      simp [eval, e2, e2', Toolkit.toInt_neg_one, Toolkit.toInt_two]
      try ring
    have hEF : eval I (Function.update env "x" t) rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReductionNondegenerate.body = (env "e" + env "f" * t) ^ k * ((env "a" + env "b" * t) * (env "c" + env "d" * t))⁻¹ := by
      simp [rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReductionNondegenerate, eval, hkp, Toolkit.toInt_neg_one]
    set u1 := (env "b" * env "d" * (env "p" + -1))⁻¹ with hu1_def
    set u2 := (env "b" * env "d")⁻¹ with hu2_def
    have hU1 : (env "b" * env "d" * (env "p" + -1)) * u1 = 1 := by rw [hu1_def]; exact mul_inv_cancel₀ hW1
    have hU2 : (env "b" * env "d") * u2 = 1 := by rw [hu2_def]; exact mul_inv_cancel₀ hW2
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReductionNondegenerate.integrals.map (·.1)) Φ "x" w) rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReductionNondegenerate.result) =
        fun w => env "f" * (env "e" + env "f" * w) ^ (k - 1) * u1 + u2 * Φ "I1" w := by
      funext w
      simp [rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReductionNondegenerate, eval, assignmentWithIntegralValues, e1, e1', Toolkit.toInt_neg_one, hu1_def, hu2_def]
      try first | ring1 | simp | tauto
    rw [hfun, hEF]
    have hlin : HasDerivAt (fun w => (env "e" + env "f" * w)) (env "f") t := by
      have := ((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e")
      convert this using 1 <;> first | ring | (funext w; simp only [id])
    refine ((((HasDerivAt.comp t (hasDerivAt_zpow (k - 1) _ (Or.inr (by omega))) hlin).const_mul (env "f")).mul_const u1).add (hΦ'.const_mul _)).congr_deriv ?_
    try simp only [Function.comp_def]
    rw [show k - 1 - 1 = k - 2 by ring]
    have hE2 : (env "e" + env "f" * t) ^ k = (env "e" + env "f" * t) ^ (k - 2) * (env "e" + env "f" * t) ^ 2 := by
      rw [← zpow_natCast, ← zpow_add' (Or.inr (Or.inl (by omega)))]
      congr 1; push_cast; ring
    rw [hE2]
    have hP : ((env "a" + env "b" * t) * (env "c" + env "d" * t)) * ((env "a" + env "b" * t) * (env "c" + env "d" * t))⁻¹ = 1 := mul_inv_cancel₀ (mul_ne_zero ht.2.1 ht.2.2)
    generalize (env "e" + env "f" * t) ^ (k - 2) = Z
    generalize ((env "a" + env "b" * t) * (env "c" + env "d" * t))⁻¹ = Pi at hP ⊢
    clear_value u1 u2
    simp only [hp] at hU1 ⊢
    push_cast
    linear_combination Z * ((-(env "f" ^ 2 * ((k : 𝕜) - 1) * u1)) * hP +
      (Pi * env "f" ^ 2 * ((env "a" + env "b" * t) * (env "c" + env "d" * t)) * u2) * hU1 +
      (Pi * (env "e" + env "f" * t) ^ 2 - Pi * env "f" ^ 2 * ((env "a" + env "b" * t) * (env "c" + env "d" * t)) * ((k : 𝕜) - 1) * u1) * hU2)

theorem rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReductionNondegenerate_holds_real_integer_exponents : rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReductionNondegenerate.Holds .real :=
  rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real FieldInterpretation.real_lt_ratCast_iff

theorem rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReductionNondegenerate_holds_complex_integer_exponents : rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReductionNondegenerate.Holds .complex :=
  rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex FieldInterpretation.complex_lt_ratCast_iff

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

/-- 1.1.1.3 #12 fails over `ℝ` at `p = 1 / 2`, with `1` for every other parameter: the integrand
is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansion_not_holds_real : ¬rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansion.HoldsForAllExponents .real := OSR.Calculus.CalculusRule.HoldsForAllExponents.not_of_off_all_cuts_real <| by
  show ¬rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansion.HoldsOffAllCuts .real
  intro h
  obtain ⟨Φ, hΦ⟩ := RealCounterexample.exists_result_defined_at_one
    rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansion h (by simp [rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansion, List.lookup])
    (fun s => if s = "p" then 1 / 2 else 1)
    (by real_defined [rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansion])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansion, h0, h0.ne', pow_pos h0 2])
  real_defined [rubi01_01_01_03Version4_16Rule012LinearPowerOverTwoLinearsExpansion] at hΦ

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.1.3 #11: rewriting as the same integral. -/
theorem rubi01_01_01_03Version4_16Rule011LinearPowerOverTwoLinearsUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Version4_16Rule011LinearPowerOverTwoLinearsUnevaluated.conditions
      rubi01_01_01_03Version4_16Rule011LinearPowerOverTwoLinearsUnevaluated.body rubi01_01_01_03Version4_16Rule011LinearPowerOverTwoLinearsUnevaluated.result
      rubi01_01_01_03Version4_16Rule011LinearPowerOverTwoLinearsUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi01_01_01_03Version4_16Rule011LinearPowerOverTwoLinearsUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi01_01_01_03Version4_16Rule011LinearPowerOverTwoLinearsUnevaluated_holds_real : rubi01_01_01_03Version4_16Rule011LinearPowerOverTwoLinearsUnevaluated.HoldsForAllExponents .real :=
  rubi01_01_01_03Version4_16Rule011LinearPowerOverTwoLinearsUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_01_03Version4_16Rule011LinearPowerOverTwoLinearsUnevaluated_holds_complex : rubi01_01_01_03Version4_16Rule011LinearPowerOverTwoLinearsUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_01_03Version4_16Rule011LinearPowerOverTwoLinearsUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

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

/-- #13: one division step, lowering the exponent of `e + f x`. -/
theorem rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReductionNondegenerate.conditions
      rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReductionNondegenerate.body
      rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReductionNondegenerate.result rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, ⟨⟨hb, hd⟩, hp⟩, -⟩ := hcs
  obtain ⟨hE, hD⟩ := hF
  have hE0 := K.ne_zero _ _ hE.self_of_nhds
  have hAC : a + b * t ≠ 0 ∧ c + d * t ≠ 0 :=
    hD.self_of_nhds.elim id fun h => mul_ne_zero_iff.1 (K.ne_zero _ _ h)
  obtain ⟨hA0, hC0⟩ := hAC
  have hEi := hE.mono fun x hx => K.defined_add_int (-1) hx
  push_cast at hEi
  have hEj := hE.mono fun x hx => K.defined_add_int (-2) hx
  push_cast at hEj
  refine ⟨by tauto, fun Φ h1 => ⟨by simp_all, ?_⟩⟩
  have h := ((K.hasDerivAt_affine_pow_div hEi.self_of_nhds).const_mul (f * (b * d * (p + -1))⁻¹)).add
    (h1.const_mul ((b * d)⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply]; ring
  rw [K.pow_eq_pow_mul_zpow (-1) hE0 (show p + -1 = p + ((-1 : ℤ) : 𝕜) by push_cast; ring), K.pow_eq_pow_mul_zpow (-2) hE0
    (show p + -2 = p + ((-2 : ℤ) : 𝕜) by push_cast; ring)]
  generalize P.pow (e + f * t) p = U
  simp only [zpow_neg, zpow_ofNat]
  generalize hzA : a + b * t = Az at hA0 ⊢
  generalize hzC : c + d * t = Cz at hC0 ⊢
  generalize hzE : e + f * t = Ez at hE0 ⊢
  field_simp
  rw [← hzA, ← hzC, ← hzE]
  ring

theorem rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReductionNondegenerate_holds_real : rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReductionNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReductionNondegenerate_holds_complex : rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

/-! Rules that only undo a linear substitution. -/

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReduction_holds_complex_integer_exponents : rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReduction.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.int 0)), (.ne (.app2 .mul (.var "b") (.var "d")) (.int 0))]
    (by simp [rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReduction, rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "p") (.int 1)) (by simp [rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReduction])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReduction])
      have h2 := h (.ne (.var "d") (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReductionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReduction_holds_complex : rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_01_01_03Rule014LinearPowerOverTwoLinearsReductionNondegenerate) rfl []
    (by simp [rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReduction, rubi01_01_01_03Rule014LinearPowerOverTwoLinearsReductionNondegenerate, rubi01_01_01_03Rule014LinearPowerOverTwoLinearsReduction]) (by simp)
    rubi01_01_01_03Rule014LinearPowerOverTwoLinearsReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReduction_holds_real : rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_01_01_03Rule014LinearPowerOverTwoLinearsReductionNondegenerate) rfl []
    (by simp [rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReduction, rubi01_01_01_03Rule014LinearPowerOverTwoLinearsReductionNondegenerate, rubi01_01_01_03Rule014LinearPowerOverTwoLinearsReduction]) (by simp)
    rubi01_01_01_03Rule014LinearPowerOverTwoLinearsReductionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReduction_holds_real_integer_exponents : rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.int 0)), (.ne (.app2 .mul (.var "b") (.var "d")) (.int 0))]
    (by simp [rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReduction, rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "p") (.int 1)) (by simp [rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReduction])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReduction])
      have h2 := h (.ne (.var "d") (.int 0)) (by simp [rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_01_03Version4_16Rule013LinearPowerOverTwoLinearsReductionNondegenerate_holds_real_integer_exponents
