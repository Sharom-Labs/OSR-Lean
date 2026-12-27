module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_01_01.StatedRules001To036
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.PolynomialDerivatives
import OSR.Toolkit.Sine
import OSR.Toolkit.Trigonometric
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.1.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_complex_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false

theorem rubi04_01_01_01Rule010SinPowerRewriting_holds_real_integer_exponents : rubi04_01_01_01Rule010SinPowerRewriting.Holds .real := by
  show rubi04_01_01_01Rule010SinPowerRewritingCopy.Holds .real
  intro env gs t source
  rcases hn : intValue? (env "n") with _ | n
  · have hs := source.self_of_nhds
    simp [show rubi04_01_01_01Rule010SinPowerRewritingCopy.x="x" by rfl,rubi04_01_01_01Rule010SinPowerRewritingCopy,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn] at hs
  have en := (intValue?_eq_some_iff _ _).1 hn
  have low := gs _ (show rubi04_01_01_01Rule010SinPowerRewritingCopy.conditions[0]! ∈ rubi04_01_01_01Rule010SinPowerRewritingCopy.conditions by simp [rubi04_01_01_01Rule010SinPowerRewritingCopy])
  have high := gs _ (show rubi04_01_01_01Rule010SinPowerRewritingCopy.conditions[1]! ∈ rubi04_01_01_01Rule010SinPowerRewritingCopy.conditions by simp [rubi04_01_01_01Rule010SinPowerRewritingCopy])
  norm_num [rubi04_01_01_01Rule010SinPowerRewritingCopy,Condition.Holds,Defined,eval,FieldInterpretation.real] at low high
  rw [en] at low high
  have n0 : n=0 := by
    have l : (-1:ℤ)<n := by exact_mod_cast low
    have h : n<(1:ℤ) := by exact_mod_cast high
    omega
  subst n
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rubi04_01_01_01Rule010SinPowerRewritingCopy,List.mem_singleton] at hj
    subst j
    filter_upwards with v
    change Defined .real (Function.update env "x" v) _
    norm_num [show rubi04_01_01_01Rule010SinPowerRewritingCopy.x="x" by rfl,rubi04_01_01_01Rule010SinPowerRewritingCopy,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,RealFunctions.sec,RealFunctions.csc]
  · filter_upwards with v
    norm_num [show rubi04_01_01_01Rule010SinPowerRewritingCopy.x="x" by rfl,rubi04_01_01_01Rule010SinPowerRewritingCopy,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,RealFunctions.sec,RealFunctions.csc]
  · have slope := slopes _ (show rubi04_01_01_01Rule010SinPowerRewritingCopy.integrals[0]! ∈ rubi04_01_01_01Rule010SinPowerRewritingCopy.integrals by simp [rubi04_01_01_01Rule010SinPowerRewritingCopy])
    simpa [show rubi04_01_01_01Rule010SinPowerRewritingCopy.x="x" by rfl,rubi04_01_01_01Rule010SinPowerRewritingCopy,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,RealFunctions.sec,RealFunctions.csc] using slope

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_01_01_01Rule013SquareOfLinearInSinClosedForm with non-degeneracy conditions (numerically checked) -/
def rubi04_01_01_01Rule013SquareOfLinearInSinClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi04_01_01_01Rule013SquareOfLinearInSinClosedFormNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n:11"
  shape := .antideriv; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int 2))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.int 2) (.pow (.var "a") (.int 2))) (.pow (.var "b") (.int 2))) (.var "x")) (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "b")) (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.var "d") (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app2 .mul (.int 2) (.var "d")) (.int (-1)))))
  independent := ["a", "b", "c", "d"]
  conditions := [.ne (.var "d") (.int 0)]
  priority := 12806
  description := "RUBI 4.1.1.1 #11"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n:11" "4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n.m#11"

/-- integration.rubi04_01_01_01Rule006SinClosedForm with non-degeneracy conditions (numerically checked) -/
def rubi04_01_01_01Rule006SinClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi04_01_01_01Rule006SinClosedFormNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n:6"
  shape := .antideriv; x := "x"
  body := (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.var "d") (.int (-1))))
  independent := ["c", "d"]
  conditions := [.ne (.var "d") (.int 0)]
  priority := 12896
  description := "RUBI 4.1.1.1 #6"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n:6" "4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n.m#6"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi04_01_01_01Rule006SinClosedFormNondegenerate_holds_real_integer_exponents : rubi04_01_01_01Rule006SinClosedFormNondegenerate.Holds .real := by
  show AntiderivativeHoldsUnderConditions FieldInterpretation.real "x" rubi04_01_01_01Rule006SinClosedFormNondegenerate.conditions rubi04_01_01_01Rule006SinClosedFormNondegenerate.body
    rubi04_01_01_01Rule006SinClosedFormNondegenerate.result
  intro env hc t _
  have hd : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rubi04_01_01_01Rule006SinClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  refine ⟨?_, ?_⟩
  · filter_upwards with w
    simp [rubi04_01_01_01Rule006SinClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hd]
  · have hfun : (fun w => eval FieldInterpretation.real (Function.update env "x" w) rubi04_01_01_01Rule006SinClosedFormNondegenerate.result) =
        fun w => -Real.cos (env "c" + env "d" * w) * (env "d")⁻¹ := by
      funext w; simp [rubi04_01_01_01Rule006SinClosedFormNondegenerate, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one]
    rw [hfun]
    refine (((Real.hasDerivAt_cos _).comp t (hasDerivAt_const_add_mul_variable _ _ t)).neg.mul_const _).congr_deriv ?_
    simp [rubi04_01_01_01Rule006SinClosedFormNondegenerate, eval, FieldInterpretation.real]
    field_simp

theorem rubi04_01_01_01Rule006SinClosedFormNondegenerate_holds_complex_integer_exponents : rubi04_01_01_01Rule006SinClosedFormNondegenerate.Holds .complex := by
  show AntiderivativeHoldsUnderConditions FieldInterpretation.complex "x" rubi04_01_01_01Rule006SinClosedFormNondegenerate.conditions rubi04_01_01_01Rule006SinClosedFormNondegenerate.body
    rubi04_01_01_01Rule006SinClosedFormNondegenerate.result
  intro env hc t _
  have hd : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rubi04_01_01_01Rule006SinClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  refine ⟨?_, ?_⟩
  · filter_upwards with w
    simp [rubi04_01_01_01Rule006SinClosedFormNondegenerate, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, hd]
  · have hfun : (fun w => eval FieldInterpretation.complex (Function.update env "x" w)
        rubi04_01_01_01Rule006SinClosedFormNondegenerate.result) =
        fun w => -Complex.cos (env "c" + env "d" * w) * (env "d")⁻¹ := by
      funext w; simp [rubi04_01_01_01Rule006SinClosedFormNondegenerate, eval, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one]
    rw [hfun]
    refine (((Complex.hasDerivAt_cos _).comp t (hasDerivAt_const_add_mul_variable _ _ t)).neg.mul_const _).congr_deriv ?_
    simp [rubi04_01_01_01Rule006SinClosedFormNondegenerate, eval, FieldInterpretation.complex]
    field_simp

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi04_01_01_01Rule013SquareOfLinearInSinClosedFormNondegenerate_holds_real_integer_exponents : rubi04_01_01_01Rule013SquareOfLinearInSinClosedFormNondegenerate.Holds .real := by
  show AntiderivativeHoldsUnderConditions FieldInterpretation.real "x" rubi04_01_01_01Rule013SquareOfLinearInSinClosedFormNondegenerate.conditions rubi04_01_01_01Rule013SquareOfLinearInSinClosedFormNondegenerate.body
    rubi04_01_01_01Rule013SquareOfLinearInSinClosedFormNondegenerate.result
  intro env hc t _
  have hd : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rubi04_01_01_01Rule013SquareOfLinearInSinClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  refine ⟨?_, ?_⟩
  · filter_upwards with w
    simp [rubi04_01_01_01Rule013SquareOfLinearInSinClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hd]
  · have hfun : (fun w => eval FieldInterpretation.real (Function.update env "x" w) rubi04_01_01_01Rule013SquareOfLinearInSinClosedFormNondegenerate.result) =
        fun w => (2 * env "a" ^ 2 + env "b" ^ 2) * w * 2⁻¹ +
          (-2 * env "a" * env "b") * Real.cos (env "c" + env "d" * w) * (env "d")⁻¹ +
          (-env "b" ^ 2) * Real.cos (env "c" + env "d" * w) * Real.sin (env "c" + env "d" * w) *
            (2 * env "d")⁻¹ := by
      funext w; simp [rubi04_01_01_01Rule013SquareOfLinearInSinClosedFormNondegenerate, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two]
    have hE : eval FieldInterpretation.real (Function.update env "x" t) rubi04_01_01_01Rule013SquareOfLinearInSinClosedFormNondegenerate.body =
        (env "a" + env "b" * Real.sin (env "c" + env "d" * t)) ^ 2 := by
      simp [rubi04_01_01_01Rule013SquareOfLinearInSinClosedFormNondegenerate, eval, FieldInterpretation.real, Toolkit.intValue_real_two]
    rw [hfun, hE]
    have hl := hasDerivAt_const_add_mul_variable (env "c") (env "d") t
    refine ((((hasDerivAt_id t).const_mul _).mul_const _).add
      ((((Real.hasDerivAt_cos _).comp t hl).const_mul _).mul_const _) |>.add
      (((((Real.hasDerivAt_cos _).comp t hl).const_mul _).mul
        ((Real.hasDerivAt_sin _).comp t hl)).mul_const _)).congr_deriv ?_
    have hSC := Real.sin_sq_add_cos_sq (env "c" + env "d" * t)
    simp only [Function.comp_apply]
    generalize Real.sin (env "c" + env "d" * t) = S at hSC ⊢
    generalize Real.cos (env "c" + env "d" * t) = C at hSC ⊢
    field_simp
    linear_combination (-(env "b" ^ 2)) * hSC

theorem rubi04_01_01_01Rule013SquareOfLinearInSinClosedFormNondegenerate_holds_complex_integer_exponents : rubi04_01_01_01Rule013SquareOfLinearInSinClosedFormNondegenerate.Holds .complex := by
  show AntiderivativeHoldsUnderConditions FieldInterpretation.complex "x" rubi04_01_01_01Rule013SquareOfLinearInSinClosedFormNondegenerate.conditions rubi04_01_01_01Rule013SquareOfLinearInSinClosedFormNondegenerate.body
    rubi04_01_01_01Rule013SquareOfLinearInSinClosedFormNondegenerate.result
  intro env hc t _
  have hd : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rubi04_01_01_01Rule013SquareOfLinearInSinClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  refine ⟨?_, ?_⟩
  · filter_upwards with w
    simp [rubi04_01_01_01Rule013SquareOfLinearInSinClosedFormNondegenerate, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, hd]
  · have hfun : (fun w => eval FieldInterpretation.complex (Function.update env "x" w)
        rubi04_01_01_01Rule013SquareOfLinearInSinClosedFormNondegenerate.result) =
        fun w => (2 * env "a" ^ 2 + env "b" ^ 2) * w * 2⁻¹ +
          (-2 * env "a" * env "b") * Complex.cos (env "c" + env "d" * w) * (env "d")⁻¹ +
          (-env "b" ^ 2) * Complex.cos (env "c" + env "d" * w) *
            Complex.sin (env "c" + env "d" * w) * (2 * env "d")⁻¹ := by
      funext w; simp [rubi04_01_01_01Rule013SquareOfLinearInSinClosedFormNondegenerate, eval, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two]
    have hE : eval FieldInterpretation.complex (Function.update env "x" t) rubi04_01_01_01Rule013SquareOfLinearInSinClosedFormNondegenerate.body =
        (env "a" + env "b" * Complex.sin (env "c" + env "d" * t)) ^ 2 := by
      simp [rubi04_01_01_01Rule013SquareOfLinearInSinClosedFormNondegenerate, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two]
    rw [hfun, hE]
    have hl := hasDerivAt_const_add_mul_variable (env "c") (env "d") t
    refine ((((hasDerivAt_id t).const_mul _).mul_const _).add
      ((((Complex.hasDerivAt_cos _).comp t hl).const_mul _).mul_const _) |>.add
      (((((Complex.hasDerivAt_cos _).comp t hl).const_mul _).mul
        ((Complex.hasDerivAt_sin _).comp t hl)).mul_const _)).congr_deriv ?_
    have hSC := Complex.sin_sq_add_cos_sq (env "c" + env "d" * t)
    simp only [Function.comp_apply]
    generalize Complex.sin (env "c" + env "d" * t) = S at hSC ⊢
    generalize Complex.cos (env "c" + env "d" * t) = C at hSC ⊢
    field_simp
    linear_combination (-(env "b" ^ 2)) * hSC

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp]
  _root_.OSR.Rubi.rubi04_01_01_01Rule019PowerOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_01_01Rule026PowerOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_01_01Rule003SinPowerReduction
  _root_.OSR.Rubi.rubi04_01_01_01Rule004SinPowerReduction
  _root_.OSR.Rubi.rubi04_01_01_01Rule034PowerOfLinearInSinReduction
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- #10: at `b = c = -1`, `d = 0`, `n = 1/2` the integrand is `sqrt (sin 1)`, but the integral
  contains the
square root of the negative number `sin (-1)`. -/
theorem rubi04_01_01_01Rule010SinPowerRewriting_not_holds_real : ¬rubi04_01_01_01Rule010SinPowerRewriting.HoldsForAllExponents .real := OSR.Calculus.CalculusRule.HoldsForAllExponents.not_of_off_all_cuts_real <| by
  show ¬rubi04_01_01_01Rule010SinPowerRewritingCopy.HoldsOffAllCuts .real
  intro h
  let env : String → ℝ := fun s => if s = "b" ∨ s = "c" then -1 else if s = "n" then 2⁻¹ else 0
  have hs1 : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
  have hc1 : 0 < Real.cos 1 := Real.cos_one_pos
  have hcs : ∀ c ∈ rubi04_01_01_01Rule010SinPowerRewritingCopy.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real env c := by
    simp [rubi04_01_01_01Rule010SinPowerRewritingCopy, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real, FieldInterpretation.real, env]
    refine ⟨by norm_num, by norm_num, 1, (intValue?_eq_some_iff _ _).2 (by norm_num)⟩
  have hF : ∀ᶠ v in 𝓝 (0 : ℝ), DefinedWithPowers FieldInterpretation.real PowerExtension.real
      (Function.update env "x" v) rubi04_01_01_01Rule010SinPowerRewritingCopy.body := by
    simp [rubi04_01_01_01Rule010SinPowerRewritingCopy, DefinedWithPowers, evalWithPowers, PowerExtension.real, FieldInterpretation.real, env,
      Function.update]
    exact Or.inl hs1
  have hI := ((h env hcs 0 hF).1 _ List.mem_cons_self).self_of_nhds
  simp [rubi04_01_01_01Rule010SinPowerRewritingCopy, DefinedWithPowers, evalWithPowers, PowerExtension.real, FieldInterpretation.real, env, Function.update]
    at hI
  rcases hI with h | ⟨-, k, hk⟩
  · linarith
  · exact Toolkit.real_half_ne_intCast k hk

/-- The same constants over `ℂ`. -/
theorem rubi04_01_01_01Rule010SinPowerRewriting_not_holds_complex : ¬rubi04_01_01_01Rule010SinPowerRewriting.HoldsForAllExponents .complex := OSR.Calculus.CalculusRule.HoldsForAllExponents.not_of_off_all_cuts (by decide) <| by
  show ¬rubi04_01_01_01Rule010SinPowerRewritingCopy.HoldsOffAllCuts .complex
  intro h
  let env : String → ℂ := fun s => if s = "b" ∨ s = "c" then -1 else if s = "n" then 2⁻¹ else 0
  have hs1 : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
  have hc1 : 0 < Real.cos 1 := Real.cos_one_pos
  have hcs : ∀ c ∈ rubi04_01_01_01Rule010SinPowerRewritingCopy.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c := by
    simp [rubi04_01_01_01Rule010SinPowerRewritingCopy, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.complex, FieldInterpretation.complex, env]
    refine ⟨by norm_num, by norm_num, 1, (intValue?_eq_some_iff _ _).2 (by norm_num)⟩
  have hF : ∀ᶠ v in 𝓝 (0 : ℂ), DefinedWithPowers FieldInterpretation.complex PowerExtension.complex
      (Function.update env "x" v) rubi04_01_01_01Rule010SinPowerRewritingCopy.body := by
    simp [rubi04_01_01_01Rule010SinPowerRewritingCopy, DefinedWithPowers, evalWithPowers, PowerExtension.complex, FieldInterpretation.complex, env,
      Function.update]
    exact Or.inl (by rw [← Complex.ofReal_one, ← Complex.ofReal_sin]; exact
      Complex.ofReal_mem_slitPlane.2 hs1)
  have hI := ((h env hcs 0 hF).1 _ List.mem_cons_self).self_of_nhds
  simp [rubi04_01_01_01Rule010SinPowerRewritingCopy, DefinedWithPowers, evalWithPowers, PowerExtension.complex, FieldInterpretation.complex, env,
    Function.update] at hI
  rcases hI with h | ⟨-, k, hk⟩
  · have e : -Complex.sin 1 = ((-Real.sin 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [e] at h
    linarith [Complex.ofReal_mem_slitPlane.1 h]
  · exact Toolkit.complex_half_ne_intCast k hk

end

/-! Integrands that are monomials in two functions of the argument. -/

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_01_01_01Rule013SquareOfLinearInSinClosedForm_holds_complex_integer_exponents : rubi04_01_01_01Rule013SquareOfLinearInSinClosedForm.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_01_01Rule013SquareOfLinearInSinClosedFormNondegenerate) rfl []
    (by simp [rubi04_01_01_01Rule013SquareOfLinearInSinClosedForm, rubi04_01_01_01Rule013SquareOfLinearInSinClosedFormNondegenerate]) (by simp)
    rubi04_01_01_01Rule013SquareOfLinearInSinClosedFormNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_01_01Rule013SquareOfLinearInSinClosedForm_holds_real_integer_exponents : rubi04_01_01_01Rule013SquareOfLinearInSinClosedForm.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_01_01Rule013SquareOfLinearInSinClosedFormNondegenerate) rfl []
    (by simp [rubi04_01_01_01Rule013SquareOfLinearInSinClosedForm, rubi04_01_01_01Rule013SquareOfLinearInSinClosedFormNondegenerate]) (by simp)
    rubi04_01_01_01Rule013SquareOfLinearInSinClosedFormNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_01_01_01Rule006SinClosedForm_holds_complex_integer_exponents : rubi04_01_01_01Rule006SinClosedForm.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_01_01Rule006SinClosedFormNondegenerate) rfl []
    (by simp [rubi04_01_01_01Rule006SinClosedForm, rubi04_01_01_01Rule006SinClosedFormNondegenerate]) (by simp)
    rubi04_01_01_01Rule006SinClosedFormNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_01_01Rule006SinClosedForm_holds_real_integer_exponents : rubi04_01_01_01Rule006SinClosedForm.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_01_01Rule006SinClosedFormNondegenerate) rfl []
    (by simp [rubi04_01_01_01Rule006SinClosedForm, rubi04_01_01_01Rule006SinClosedFormNondegenerate]) (by simp)
    rubi04_01_01_01Rule006SinClosedFormNondegenerate_holds_real_integer_exponents
