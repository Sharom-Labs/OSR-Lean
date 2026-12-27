module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter05.Section05_03_01.StatedRules001To010
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.SymbolicDerivative.IntervalBounds
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.InverseTangent
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 5.3.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus Filter Topology
variable {K:Type} [NontriviallyNormedField K] (I:FieldInterpretation K) (E:String → K)

theorem rubi05_03_01Rule006PowerOfLinearInArccotOfXPowerRewriting_holds_of_laws_integer_exponents (I:FieldInterpretation K) : ReductionHolds I "x" rubi05_03_01Rule006PowerOfLinearInArccotOfXPowerRewriting.conditions rubi05_03_01Rule006PowerOfLinearInArccotOfXPowerRewriting.body rubi05_03_01Rule006PowerOfLinearInArccotOfXPowerRewriting.result rubi05_03_01Rule006PowerOfLinearInArccotOfXPowerRewriting.integrals := by
  apply Toolkit.rewriting_holds_of_equal_values
  intro env _ w
  exact Toolkit.equalValuesWhereDefined_powerExpression I _ _ (Toolkit.equalValuesWhereDefined_sumExpression I _ _ (Toolkit.equalValuesWhereDefined_productExpression I _ _ (Toolkit.equalValuesWhereDefined_arctan_reciprocal I _)))

theorem rubi05_03_01Rule006PowerOfLinearInArccotOfXPowerRewriting_holds_real_integer_exponents : rubi05_03_01Rule006PowerOfLinearInArccotOfXPowerRewriting.Holds .real := rubi05_03_01Rule006PowerOfLinearInArccotOfXPowerRewriting_holds_of_laws_integer_exponents _

theorem rubi05_03_01Rule006PowerOfLinearInArccotOfXPowerRewriting_holds_complex_integer_exponents : rubi05_03_01Rule006PowerOfLinearInArccotOfXPowerRewriting.Holds .complex := rubi05_03_01Rule006PowerOfLinearInArccotOfXPowerRewriting_holds_of_laws_integer_exponents _

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi05_03_01Rule005PowerOfLinearInArctanOfXPowerRewriting with non-degeneracy conditions (numerically checked) -/
def rubi05_03_01Rule005PowerOfLinearInArctanOfXPowerRewritingNondegenerate : CalculusRule where
  id := "integration.rubi05_03_01Rule005PowerOfLinearInArctanOfXPowerRewritingNondegenerate"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.1 (a+b arctan(c x^n))^p:5"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))
  result := (.var "I1")
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "n"))) (.pow (.var "c") (.int (-1)))) (.int (-1)))))) (.var "p")))]
  independent := ["a", "b", "c", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 1),
    .int (.var "n"),
    .gt (.int 0) (.var "n"),
    .ne (.var "c") (.int 0)]
  priority := 15627
  description := "RUBI 5.3.1 #5"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.1 (a+b arctan(c x^n))^p:5" "5 Inverse trig functions/5.3 Inverse tangent/5.3.1 (a+b arctan(c x^n))^p.m#5"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi05_03_01Rule005PowerOfLinearInArctanOfXPowerRewritingNondegenerate_holds_real_integer_exponents : rubi05_03_01Rule005PowerOfLinearInArctanOfXPowerRewritingNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi05_03_01Rule005PowerOfLinearInArctanOfXPowerRewritingNondegenerate.conditions rubi05_03_01Rule005PowerOfLinearInArctanOfXPowerRewritingNondegenerate.body
    rubi05_03_01Rule005PowerOfLinearInArctanOfXPowerRewritingNondegenerate.result rubi05_03_01Rule005PowerOfLinearInArctanOfXPowerRewritingNondegenerate.integrals
  intro env hc t hF
  have hcz : env "c" ≠ 0 := by
    have h := hc (.ne (.var "c") (.int 0)) (by simp [rubi05_03_01Rule005PowerOfLinearInArctanOfXPowerRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hneg : env "n" < 0 := by
    have h := hc (.gt (.int 0) (.var "n")) (by simp [rubi05_03_01Rule005PowerOfLinearInArctanOfXPowerRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
  have hpos : 1 < env "p" := by
    have h := hc (.gt (.var "p") (.int 1)) (by simp [rubi05_03_01Rule005PowerOfLinearInArctanOfXPowerRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
  rcases hkp : intValue? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi05_03_01Rule005PowerOfLinearInArctanOfXPowerRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkp] at h
  rcases hkn : intValue? (env "n") with _ | n
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi05_03_01Rule005PowerOfLinearInArctanOfXPowerRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkp, hkn] at h
  have hp : env "p" = (k : ℝ) := (intValue?_eq_some_iff _ _).1 hkp
  have hn : env "n" = (n : ℝ) := (intValue?_eq_some_iff _ _).1 hkn
  have hk1 : 1 < k := by
    have : (1 : ℝ) < k := hp ▸ hpos
    exact_mod_cast this
  have hn0 : n < 0 := by rw [hn] at hneg; exact_mod_cast hneg
  have hk0 : ¬ k < 0 := by omega
  have ivn : intValue? (-env "n") = some (-n) := (intValue?_eq_some_iff _ _).2 (by rw [hn]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi05_03_01Rule005PowerOfLinearInArctanOfXPowerRewritingNondegenerate.body → w ≠ 0 := by
    intro w h
    simp [rubi05_03_01Rule005PowerOfLinearInArctanOfXPowerRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkp, hkn, hk0, hn0] at h
    tauto
  have hEq : ∀ w, eval FieldInterpretation.real (Function.update env "x" w) rubi05_03_01Rule005PowerOfLinearInArctanOfXPowerRewritingNondegenerate.body =
      eval FieldInterpretation.real (Function.update env "x" w) (rubi05_03_01Rule005PowerOfLinearInArctanOfXPowerRewritingNondegenerate.integrals.head!.2) := by
    intro w
    simp [rubi05_03_01Rule005PowerOfLinearInArctanOfXPowerRewritingNondegenerate, eval, FieldInterpretation.real, hkp, hkn, ivn, Toolkit.intValue_real_neg_one]
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi05_03_01Rule005PowerOfLinearInArctanOfXPowerRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have hw0 := hD w hw
    simp [rubi05_03_01Rule005PowerOfLinearInArctanOfXPowerRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkp, hkn, hk0, hn0] at hw
    simp [Defined, eval, FieldInterpretation.real, hkp, ivn, Toolkit.intValue_real_neg_one, hk0, hw0, hcz, zpow_ne_zero n hw0]
  · filter_upwards with w
    simp [rubi05_03_01Rule005PowerOfLinearInArctanOfXPowerRewritingNondegenerate, Defined]
  · simp only [rubi05_03_01Rule005PowerOfLinearInArctanOfXPowerRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi05_03_01Rule005PowerOfLinearInArctanOfXPowerRewritingNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi05_03_01Rule005PowerOfLinearInArctanOfXPowerRewritingNondegenerate.result) = Φ "I1" := by
      funext w
      simp [rubi05_03_01Rule005PowerOfLinearInArctanOfXPowerRewritingNondegenerate, eval, assignmentWithIntegralValues]
    rw [hfun]
    convert hΦ using 1
    simpa [rubi05_03_01Rule005PowerOfLinearInArctanOfXPowerRewritingNondegenerate] using hEq t

theorem rubi05_03_01Rule005PowerOfLinearInArctanOfXPowerRewritingNondegenerate_holds_complex_integer_exponents : rubi05_03_01Rule005PowerOfLinearInArctanOfXPowerRewritingNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi05_03_01Rule005PowerOfLinearInArctanOfXPowerRewritingNondegenerate.conditions rubi05_03_01Rule005PowerOfLinearInArctanOfXPowerRewritingNondegenerate.body
    rubi05_03_01Rule005PowerOfLinearInArctanOfXPowerRewritingNondegenerate.result rubi05_03_01Rule005PowerOfLinearInArctanOfXPowerRewritingNondegenerate.integrals
  intro env hc t hF
  have hcz : env "c" ≠ 0 := by
    have h := hc (.ne (.var "c") (.int 0)) (by simp [rubi05_03_01Rule005PowerOfLinearInArctanOfXPowerRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hneg : (env "n").re < 0 := by
    have h := hc (.gt (.int 0) (.var "n")) (by simp [rubi05_03_01Rule005PowerOfLinearInArctanOfXPowerRewritingNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex] at h
    exact h.2
  have hpos : 1 < (env "p").re := by
    have h := hc (.gt (.var "p") (.int 1)) (by simp [rubi05_03_01Rule005PowerOfLinearInArctanOfXPowerRewritingNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex] at h
    exact h.2
  rcases hkp : intValue? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi05_03_01Rule005PowerOfLinearInArctanOfXPowerRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkp] at h
  rcases hkn : intValue? (env "n") with _ | n
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi05_03_01Rule005PowerOfLinearInArctanOfXPowerRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkp, hkn] at h
  have hp : env "p" = (k : ℂ) := (intValue?_eq_some_iff _ _).1 hkp
  have hn : env "n" = (n : ℂ) := (intValue?_eq_some_iff _ _).1 hkn
  have hk1 : 1 < k := by
    rw [hp] at hpos
    have : (1 : ℝ) < k := by simpa using hpos
    exact_mod_cast this
  have hn0 : n < 0 := by
    rw [hn] at hneg
    have : (n : ℝ) < 0 := by simpa using hneg
    exact_mod_cast this
  have hk0 : ¬ k < 0 := by omega
  have ivn : intValue? (-env "n") = some (-n) := (intValue?_eq_some_iff _ _).2 (by rw [hn]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi05_03_01Rule005PowerOfLinearInArctanOfXPowerRewritingNondegenerate.body → w ≠ 0 :=
      by
    intro w h
    simp [rubi05_03_01Rule005PowerOfLinearInArctanOfXPowerRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkp, hkn, hk0, hn0] at h
    tauto
  have hEq : ∀ w, eval FieldInterpretation.complex (Function.update env "x" w) rubi05_03_01Rule005PowerOfLinearInArctanOfXPowerRewritingNondegenerate.body =
      eval FieldInterpretation.complex (Function.update env "x" w) (rubi05_03_01Rule005PowerOfLinearInArctanOfXPowerRewritingNondegenerate.integrals.head!.2) := by
    intro w
    simp [rubi05_03_01Rule005PowerOfLinearInArctanOfXPowerRewritingNondegenerate, eval, FieldInterpretation.complex, hkp, hkn, ivn, Toolkit.intValue_complex_neg_one]
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi05_03_01Rule005PowerOfLinearInArctanOfXPowerRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have hw0 := hD w hw
    simp [rubi05_03_01Rule005PowerOfLinearInArctanOfXPowerRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkp, hkn, hk0, hn0] at hw
    simp [Defined, eval, FieldInterpretation.complex, hkp, ivn, Toolkit.intValue_complex_neg_one, hk0, hw0, hcz, zpow_ne_zero n hw0]
    exact hw.2
  · filter_upwards with w
    simp [rubi05_03_01Rule005PowerOfLinearInArctanOfXPowerRewritingNondegenerate, Defined]
  · simp only [rubi05_03_01Rule005PowerOfLinearInArctanOfXPowerRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi05_03_01Rule005PowerOfLinearInArctanOfXPowerRewritingNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi05_03_01Rule005PowerOfLinearInArctanOfXPowerRewritingNondegenerate.result) = Φ "I1" := by
      funext w
      simp [rubi05_03_01Rule005PowerOfLinearInArctanOfXPowerRewritingNondegenerate, eval, assignmentWithIntegralValues]
    rw [hfun]
    convert hΦ using 1
    simpa [rubi05_03_01Rule005PowerOfLinearInArctanOfXPowerRewritingNondegenerate] using hEq t

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 5.3.1 #7: rewriting as the same integral. -/
theorem rubi05_03_01Rule009PowerOfLinearInArctanOfXPowerUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_01Rule009PowerOfLinearInArctanOfXPowerUnevaluated.conditions
      rubi05_03_01Rule009PowerOfLinearInArctanOfXPowerUnevaluated.body rubi05_03_01Rule009PowerOfLinearInArctanOfXPowerUnevaluated.result
      rubi05_03_01Rule009PowerOfLinearInArctanOfXPowerUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi05_03_01Rule009PowerOfLinearInArctanOfXPowerUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi05_03_01Rule009PowerOfLinearInArctanOfXPowerUnevaluated_holds_real : rubi05_03_01Rule009PowerOfLinearInArctanOfXPowerUnevaluated.HoldsForAllExponents .real :=
  rubi05_03_01Rule009PowerOfLinearInArctanOfXPowerUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi05_03_01Rule009PowerOfLinearInArctanOfXPowerUnevaluated_holds_complex : rubi05_03_01Rule009PowerOfLinearInArctanOfXPowerUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi05_03_01Rule009PowerOfLinearInArctanOfXPowerUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 5.3.1 #8: rewriting as the same integral. -/
theorem rubi05_03_01Rule010PowerOfLinearInArccotOfXPowerUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_01Rule010PowerOfLinearInArccotOfXPowerUnevaluated.conditions
      rubi05_03_01Rule010PowerOfLinearInArccotOfXPowerUnevaluated.body rubi05_03_01Rule010PowerOfLinearInArccotOfXPowerUnevaluated.result
      rubi05_03_01Rule010PowerOfLinearInArccotOfXPowerUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi05_03_01Rule010PowerOfLinearInArccotOfXPowerUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  tauto

theorem rubi05_03_01Rule010PowerOfLinearInArccotOfXPowerUnevaluated_holds_real : rubi05_03_01Rule010PowerOfLinearInArccotOfXPowerUnevaluated.HoldsForAllExponents .real :=
  rubi05_03_01Rule010PowerOfLinearInArccotOfXPowerUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi05_03_01Rule010PowerOfLinearInArccotOfXPowerUnevaluated_holds_complex : rubi05_03_01Rule010PowerOfLinearInArccotOfXPowerUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi05_03_01Rule010PowerOfLinearInArccotOfXPowerUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi05_03_01Rule005PowerOfLinearInArctanOfXPowerRewriting_holds_complex_integer_exponents : rubi05_03_01Rule005PowerOfLinearInArctanOfXPowerRewriting.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi05_03_01Rule005PowerOfLinearInArctanOfXPowerRewritingNondegenerate) rfl []
    (by simp [rubi05_03_01Rule005PowerOfLinearInArctanOfXPowerRewriting, rubi05_03_01Rule005PowerOfLinearInArctanOfXPowerRewritingNondegenerate]) (by simp)
    rubi05_03_01Rule005PowerOfLinearInArctanOfXPowerRewritingNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi05_03_01Rule005PowerOfLinearInArctanOfXPowerRewriting_holds_real_integer_exponents : rubi05_03_01Rule005PowerOfLinearInArctanOfXPowerRewriting.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi05_03_01Rule005PowerOfLinearInArctanOfXPowerRewritingNondegenerate) rfl []
    (by simp [rubi05_03_01Rule005PowerOfLinearInArctanOfXPowerRewriting, rubi05_03_01Rule005PowerOfLinearInArctanOfXPowerRewritingNondegenerate]) (by simp)
    rubi05_03_01Rule005PowerOfLinearInArctanOfXPowerRewritingNondegenerate_holds_real_integer_exponents
