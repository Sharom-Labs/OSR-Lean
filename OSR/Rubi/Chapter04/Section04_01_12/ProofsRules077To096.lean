module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_12.StatedRules055To094OfPowerTimesPowersOfSinOrCosOfBinomial
public import OSR.Toolkit.Sine
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.IntegrationFindings
import OSR.Rubi.Stated.Common
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.LinearSubstitution
import OSR.Toolkit.SubstitutionRule
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.12: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_neg_two _root_.OSR.Toolkit.intValue_neg_one _root_.OSR.Toolkit.intValue_three _root_.OSR.Toolkit.intValue_two _root_.OSR.Toolkit.intValue_one _root_.OSR.Toolkit.intValue_zero
open OSR OSR.Calculus Filter Topology

/-- Linear residual primitives realize the requested slopes at the witness point. -/
theorem Section04_01_12.not_reductionHolds_of_undefined_result {K : Type} [NontriviallyNormedField K] (I : FieldInterpretation K)
    (r : CalculusRule) (env : String → K) (t : K)
    (lookup : ∀ i ∈ r.integrals, r.integrals.lookup i.1 = some i.2)
    (guards : ∀ c ∈ r.conditions, c.Holds I env)
    (source : ∀ᶠ w in 𝓝 t, Defined I (Function.update env r.x w) r.body)
    (bad : ∀ Φ, ¬ Defined I (assignmentWithIntegralValues env (r.integrals.map Prod.fst) Φ r.x t) r.result) :
    ¬ ReductionHolds I r.x r.conditions r.body r.result r.integrals := by
  let slope (h : String) := ((r.integrals.lookup h).map (eval I (Function.update env r.x t))).getD 0
  let Φ (h : String) (w : K) := w * slope h
  apply not_reductionHolds_of_result_undefined env t guards source Φ _ (bad Φ)
  intro i hi
  have eqSlope : slope i.1 = eval I (Function.update env r.x t) i.2 := by simp [slope, lookup i hi]
  rw [← eqSlope]
  simpa only [one_mul] using (hasDerivAt_id' t).mul_const (slope i.1)

def Section04_01_12.sampleWithMNOne {K : Type} [Zero K] [One K] (s : String) : K :=
  if s = "m" ∨ s = "n" then 1 else 0

end

section
open Calculus

def rubi04_01_12Rule095XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialReduction : CalculusRule := { rubi04_01_12Rule095XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialReductionCopySecond with
  conditions := [(.gt (Toolkit.variableExpression "n") (Toolkit.integerExpression 0)), (.gt (Toolkit.sumExpression (Toolkit.variableExpression "m") (Toolkit.integerExpression 1)) (Toolkit.variableExpression "n")), (.ne (Toolkit.variableExpression "p") (Toolkit.integerExpression (-1))),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)] }

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_neg_two _root_.OSR.Toolkit.intValue_neg_one _root_.OSR.Toolkit.intValue_three _root_.OSR.Toolkit.intValue_two _root_.OSR.Toolkit.intValue_one _root_.OSR.Toolkit.intValue_zero
open OSR OSR.Calculus Filter Topology
local macro "defined_at" r:ident base:ident env:ident interp:ident : tactic =>
  `(tactic| norm_num [$r:ident, $base:ident, $env:ident, $interp:ident, _root_.OSR.Condition.Holds, _root_.OSR.Defined, _root_.OSR.eval,
    assignmentWithIntegralValues, Real.sin_pi_div_two, Real.sqrt_pos])

end

section
open Calculus

def rubi04_01_12Rule096XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialReduction : CalculusRule := { rubi04_01_12Rule096XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialReductionCopy with
  conditions := [(.gt (Toolkit.variableExpression "n") (Toolkit.integerExpression 0)), (.gt (Toolkit.sumExpression (Toolkit.variableExpression "m") (Toolkit.integerExpression 1)) (Toolkit.variableExpression "n")), (.ne (Toolkit.variableExpression "p") (Toolkit.integerExpression (-1))),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)] }

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_neg_two _root_.OSR.Toolkit.intValue_neg_one _root_.OSR.Toolkit.intValue_three _root_.OSR.Toolkit.intValue_two _root_.OSR.Toolkit.intValue_one _root_.OSR.Toolkit.intValue_zero
open OSR OSR.Calculus Filter Topology
local macro "defined_at" r:ident base:ident env:ident interp:ident : tactic =>
  `(tactic| norm_num [$r:ident, $base:ident, $env:ident, $interp:ident, _root_.OSR.Condition.Holds, _root_.OSR.Defined, _root_.OSR.eval,
    assignmentWithIntegralValues, Real.sin_pi_div_two, Real.sqrt_pos])

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_01_12Rule087LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi04_01_12Rule087LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi04_01_12Rule087LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:75"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "n"))))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "f") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.var "h") (.var "x")) (.pow (.var "f") (.int (-1)))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p"))))]
  substs := [("I1", (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "h", "m", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "f") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "h"))) (.int 0),
    .ne (.var "f") (.int 0)]
  priority := 19680
  description := "RUBI 4.1.12 #75"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:75" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#75"

/-- integration.rubi04_01_12Rule088LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi04_01_12Rule088LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi04_01_12Rule088LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:76"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "n"))))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "f") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.var "h") (.var "x")) (.pow (.var "f") (.int (-1)))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p"))))]
  substs := [("I1", (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "h", "m", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "f") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "h"))) (.int 0),
    .ne (.var "f") (.int 0)]
  priority := 19615
  description := "RUBI 4.1.12 #76"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:76" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#76"

end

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
open OSR OSR.Calculus OSR.Toolkit

/-- RUBI rubi04_01_12Rule087LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate: `x ↦ e + f x`, up to identities on 1 subterm. -/
theorem rubi04_01_12Rule087LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate_holds_of_laws_integer_exponents {𝕜 : Type} [NontriviallyNormedField 𝕜] (I : FieldInterpretation 𝕜) :
    SubstitutionHolds I "x" rubi04_01_12Rule087LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate.conditions rubi04_01_12Rule087LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate.body rubi04_01_12Rule087LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate.result rubi04_01_12Rule087LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate.integrals
      rubi04_01_12Rule087LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate.substs := by
  have hm1 : I.toInt? (-1 : 𝕜) = some (-1) := by simpa using FieldInterpretation.toInt?_cast I (-1)
  have hd0 : ∀ env : String → 𝕜, (∀ k ∈ rubi04_01_12Rule087LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate.conditions, k.Holds I env) → env "f" ≠ 0 :=
    fun env hcs => by simpa [Condition.Holds, Defined, eval] using hcs (.ne (.var "f") (.int 0)) (by simp [rubi04_01_12Rule087LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate])
  exact substitutionHolds_cPlusDTimesX_of_equal_values (I := I) rubi04_01_12Rule087LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate.body (rubi04_01_12Rule087LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate.integrals.head!.2) (c := "e") (d := "f")
    (by decide) (by decide) (by decide) hd0 (fun env hcs w => by
      have hd := hd0 env hcs
      have hr0 := hcs (.eq (.app2 .add (.app2 .mul (.var "f") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "h"))) (.int 0)) (by simp [rubi04_01_12Rule087LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate])
      simp [Condition.Holds, Defined, eval] at hr0
      have e1 : rubi04_01_12Rule087LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate.body = Expr.subst [("y1", (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))))] ((.app2 .mul (.pow (.var "y1") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "n"))))))) (.var "p")))) := by rfl
      have e2 : Expr.subst [("x", cPlusDTimesX "e" "f")] (rubi04_01_12Rule087LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate.integrals.head!.2) =
          Expr.subst [("y1", (.app2 .mul (.app2 .mul (.var "h") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.var "f") (.int (-1)))))] ((.app2 .mul (.pow (.var "y1") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "n"))))))) (.var "p")))) := by rfl
      rw [e1, e2]
      apply defined_and_eval_subst_congr
      · refine (List.Forall₂.cons ⟨rfl, ?_⟩ List.Forall₂.nil)
        · simp [eval, Function.update, hm1]
          field_simp
          linear_combination (1) * hr0
      · intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl
        simp [Defined, eval, hm1, hd])

theorem rubi04_01_12Rule087LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate_holds_real_integer_exponents : rubi04_01_12Rule087LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate.Holds .real := rubi04_01_12Rule087LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi04_01_12Rule087LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate_holds_complex_integer_exponents : rubi04_01_12Rule087LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate.Holds .complex := rubi04_01_12Rule087LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

/-- RUBI rubi04_01_12Rule088LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate: `x ↦ e + f x`, up to identities on 1 subterm. -/
theorem rubi04_01_12Rule088LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate_holds_of_laws_integer_exponents {𝕜 : Type} [NontriviallyNormedField 𝕜] (I : FieldInterpretation 𝕜) :
    SubstitutionHolds I "x" rubi04_01_12Rule088LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate.conditions rubi04_01_12Rule088LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate.body rubi04_01_12Rule088LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate.result rubi04_01_12Rule088LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate.integrals
      rubi04_01_12Rule088LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate.substs := by
  have hm1 : I.toInt? (-1 : 𝕜) = some (-1) := by simpa using FieldInterpretation.toInt?_cast I (-1)
  have hd0 : ∀ env : String → 𝕜, (∀ k ∈ rubi04_01_12Rule088LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate.conditions, k.Holds I env) → env "f" ≠ 0 :=
    fun env hcs => by simpa [Condition.Holds, Defined, eval] using hcs (.ne (.var "f") (.int 0)) (by simp [rubi04_01_12Rule088LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate])
  exact substitutionHolds_cPlusDTimesX_of_equal_values (I := I) rubi04_01_12Rule088LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate.body (rubi04_01_12Rule088LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate.integrals.head!.2) (c := "e") (d := "f")
    (by decide) (by decide) (by decide) hd0 (fun env hcs w => by
      have hd := hd0 env hcs
      have hr0 := hcs (.eq (.app2 .add (.app2 .mul (.var "f") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "h"))) (.int 0)) (by simp [rubi04_01_12Rule088LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate])
      simp [Condition.Holds, Defined, eval] at hr0
      have e1 : rubi04_01_12Rule088LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate.body = Expr.subst [("y1", (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))))] ((.app2 .mul (.pow (.var "y1") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "n"))))))) (.var "p")))) := by rfl
      have e2 : Expr.subst [("x", cPlusDTimesX "e" "f")] (rubi04_01_12Rule088LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate.integrals.head!.2) =
          Expr.subst [("y1", (.app2 .mul (.app2 .mul (.var "h") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.pow (.var "f") (.int (-1)))))] ((.app2 .mul (.pow (.var "y1") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "n"))))))) (.var "p")))) := by rfl
      rw [e1, e2]
      apply defined_and_eval_subst_congr
      · refine (List.Forall₂.cons ⟨rfl, ?_⟩ List.Forall₂.nil)
        · simp [eval, Function.update, hm1]
          field_simp
          linear_combination (1) * hr0
      · intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl
        simp [Defined, eval, hm1, hd])

theorem rubi04_01_12Rule088LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate_holds_real_integer_exponents : rubi04_01_12Rule088LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate.Holds .real := rubi04_01_12Rule088LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi04_01_12Rule088LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate_holds_complex_integer_exponents : rubi04_01_12Rule088LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate.Holds .complex := rubi04_01_12Rule088LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 4.1.12 #81 when b n (p + 1) ≠ 0 -/
def rubi04_01_12Rule093XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi04_01_12Rule093XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialClosedFormNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:81"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p"))) (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))))
  result := (.app2 .mul (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1))))
  independent := ["a", "b", "m", "n", "p"]
  conditions := [.eq (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))),
    .ne (.var "p") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 7160
  description := "RUBI 4.1.12 #81 when b n (p + 1) ≠ 0"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:81" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#81"

/-- RUBI 4.1.12 #82 when b n (p + 1) ≠ 0 -/
def rubi04_01_12Rule094XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi04_01_12Rule094XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialClosedFormNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:82"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p"))) (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1))))
  independent := ["a", "b", "m", "n", "p"]
  conditions := [.eq (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))),
    .ne (.var "p") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 7170
  description := "RUBI 4.1.12 #82 when b n (p + 1) ≠ 0"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:82" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#82"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **4.1.12 #81** with `b n (p + 1) ≠ 0`. -/
theorem rubi04_01_12Rule093XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialClosedFormNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) (hs : ∀ u : 𝕜, HasDerivAt I.sin (I.cos u) u) :
    AntiderivativeHoldsUnderConditions I "x" rubi04_01_12Rule093XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialClosedFormNondegenerate.conditions rubi04_01_12Rule093XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialClosedFormNondegenerate.body rubi04_01_12Rule093XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialClosedFormNondegenerate.result := by
  intro env hc t hF
  have hbn : env "b" * env "n" * (env "p" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0)) (by simp [rubi04_01_12Rule093XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hmn : env "m" = env "n" + -1 * 1 := by
    have h := hc (.eq (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (by simp [rubi04_01_12Rule093XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkm : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_12Rule093XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialClosedFormNondegenerate, Defined, eval, hkm] at h
  rcases hkp : I.toInt? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_12Rule093XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialClosedFormNondegenerate, Defined, eval, hkp] at h
  have hmk : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hkm
  have hpq : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hkn : I.toInt? (env "n") = some (k + 1) :=
    (I.toInt?_eq _ _).2 (by rw [show env "n" = env "m" + 1 by rw [hmn]; ring, hmk]; push_cast; ring)
  have hkp1 : I.toInt? (env "p" + 1) = some (q + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hpq]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi04_01_12Rule093XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialClosedFormNondegenerate.body →
      (k < 0 → w ≠ 0) ∧ (q < 0 → I.sin (env "a" + env "b" * w ^ (k + 1)) ≠ 0) := by
    intro w h
    simp [rubi04_01_12Rule093XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialClosedFormNondegenerate, Defined, eval, hkm, hkp, hkn] at h
    tauto
  have hDG : ∀ w, (k < 0 → w ≠ 0) → (q < 0 → I.sin (env "a" + env "b" * w ^ (k + 1)) ≠ 0) →
      Defined I (Function.update env "x" w) rubi04_01_12Rule093XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialClosedFormNondegenerate.result := by
    intro w h1 h2
    simp [rubi04_01_12Rule093XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialClosedFormNondegenerate, Defined, eval, hkn, hkp1, Toolkit.toInt_neg_one, hbn]
    exact ⟨fun h => h1 (by omega), fun h => h2 (by omega)⟩
  have ht := hD t hF.self_of_nhds
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    exact hDG w (hD w hw).1 (hD w hw).2
  · have hE : ∀ w, eval I (Function.update env "x" w) rubi04_01_12Rule093XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialClosedFormNondegenerate.result =
        I.sin (env "a" + env "b" * w ^ (k + 1)) ^ (q + 1) * (env "b" * env "n" * (env "p" + 1))⁻¹ := by
      intro w
      simp [rubi04_01_12Rule093XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialClosedFormNondegenerate, eval, hkn, hkp1, Toolkit.toInt_neg_one]
    have hEF : eval I (Function.update env "x" t) rubi04_01_12Rule093XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialClosedFormNondegenerate.body =
        t ^ k * I.sin (env "a" + env "b" * t ^ (k + 1)) ^ q * I.cos (env "a" + env "b" * t ^ (k + 1)) := by
      simp [rubi04_01_12Rule093XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialClosedFormNondegenerate, eval, hkm, hkp, hkn]
    rw [hEF, show (fun w => eval I (Function.update env "x" w) rubi04_01_12Rule093XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialClosedFormNondegenerate.result) =
        fun w => I.sin (env "a" + env "b" * w ^ (k + 1)) ^ (q + 1) * (env "b" * env "n" * (env "p" + 1))⁻¹ from funext hE]
    have hx : t ≠ 0 ∨ 0 ≤ k + 1 := by
      by_cases h : k + 1 < 0
      · exact Or.inl (ht.1 (by omega))
      · exact Or.inr (by omega)
    have hu : I.sin (env "a" + env "b" * t ^ (k + 1)) ≠ 0 ∨ 0 ≤ q + 1 := by
      by_cases h : q + 1 < 0
      · exact Or.inl (ht.2 (by omega))
      · exact Or.inr (by omega)
    have hin : HasDerivAt (fun w => env "a" + env "b" * w ^ (k + 1))
        (env "b" * (((k + 1 : ℤ) : 𝕜) * t ^ (k + 1 - 1))) t :=
      ((hasDerivAt_zpow (k + 1) t hx).const_mul (env "b")).const_add (env "a")
    refine (((HasDerivAt.comp t (hasDerivAt_zpow (q + 1) _ hu)
      (HasDerivAt.comp t (hs _) hin))).mul_const _).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    have hn : env "n" = (k : 𝕜) + 1 := by
      rw [show env "n" = env "m" + 1 by rw [hmn]; ring, hmk]
    rw [hn, hpq] at hbn ⊢
    generalize t ^ k = X
    generalize I.sin (env "a" + env "b" * t ^ (k + 1)) ^ q = V
    push_cast
    rw [mul_inv_eq_iff_eq_mul₀ hbn]
    ring

theorem rubi04_01_12Rule093XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialClosedFormNondegenerate_holds_real_integer_exponents : rubi04_01_12Rule093XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialClosedFormNondegenerate.Holds .real :=
  rubi04_01_12Rule093XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialClosedFormNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real Real.hasDerivAt_sin

theorem rubi04_01_12Rule093XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialClosedFormNondegenerate_holds_complex_integer_exponents : rubi04_01_12Rule093XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialClosedFormNondegenerate.Holds .complex :=
  rubi04_01_12Rule093XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialClosedFormNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex Complex.hasDerivAt_sin

/-- **4.1.12 #82** with `b n (p + 1) ≠ 0`. -/
theorem rubi04_01_12Rule094XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialClosedFormNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) (hcd : ∀ u : 𝕜, HasDerivAt I.cos (-I.sin u) u) :
    AntiderivativeHoldsUnderConditions I "x" rubi04_01_12Rule094XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialClosedFormNondegenerate.conditions rubi04_01_12Rule094XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialClosedFormNondegenerate.body rubi04_01_12Rule094XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialClosedFormNondegenerate.result := by
  intro env hc t hF
  have hbn : env "b" * env "n" * (env "p" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0)) (by simp [rubi04_01_12Rule094XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hmn : env "m" = env "n" + -1 * 1 := by
    have h := hc (.eq (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (by simp [rubi04_01_12Rule094XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkm : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_12Rule094XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialClosedFormNondegenerate, Defined, eval, hkm] at h
  rcases hkp : I.toInt? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_12Rule094XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialClosedFormNondegenerate, Defined, eval, hkp] at h
  have hmk : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hkm
  have hpq : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hkn : I.toInt? (env "n") = some (k + 1) :=
    (I.toInt?_eq _ _).2 (by rw [show env "n" = env "m" + 1 by rw [hmn]; ring, hmk]; push_cast; ring)
  have hkp1 : I.toInt? (env "p" + 1) = some (q + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hpq]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi04_01_12Rule094XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialClosedFormNondegenerate.body →
      (k < 0 → w ≠ 0) ∧ (q < 0 → I.cos (env "a" + env "b" * w ^ (k + 1)) ≠ 0) := by
    intro w h
    simp [rubi04_01_12Rule094XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialClosedFormNondegenerate, Defined, eval, hkm, hkp, hkn] at h
    tauto
  have hDG : ∀ w, (k < 0 → w ≠ 0) → (q < 0 → I.cos (env "a" + env "b" * w ^ (k + 1)) ≠ 0) →
      Defined I (Function.update env "x" w) rubi04_01_12Rule094XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialClosedFormNondegenerate.result := by
    intro w h1 h2
    simp [rubi04_01_12Rule094XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialClosedFormNondegenerate, Defined, eval, hkn, hkp1, Toolkit.toInt_neg_one, hbn]
    exact ⟨fun h => h1 (by omega), fun h => h2 (by omega)⟩
  have ht := hD t hF.self_of_nhds
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    exact hDG w (hD w hw).1 (hD w hw).2
  · have hE : ∀ w, eval I (Function.update env "x" w) rubi04_01_12Rule094XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialClosedFormNondegenerate.result =
        -1 * I.cos (env "a" + env "b" * w ^ (k + 1)) ^ (q + 1) * (env "b" * env "n" * (env "p" + 1))⁻¹ := by
      intro w
      simp [rubi04_01_12Rule094XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialClosedFormNondegenerate, eval, hkn, hkp1, Toolkit.toInt_neg_one]
    have hEF : eval I (Function.update env "x" t) rubi04_01_12Rule094XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialClosedFormNondegenerate.body =
        t ^ k * I.cos (env "a" + env "b" * t ^ (k + 1)) ^ q * I.sin (env "a" + env "b" * t ^ (k + 1)) := by
      simp [rubi04_01_12Rule094XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialClosedFormNondegenerate, eval, hkm, hkp, hkn]
    rw [hEF, show (fun w => eval I (Function.update env "x" w) rubi04_01_12Rule094XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialClosedFormNondegenerate.result) =
        fun w => -1 * I.cos (env "a" + env "b" * w ^ (k + 1)) ^ (q + 1) * (env "b" * env "n" * (env "p" + 1))⁻¹ from funext hE]
    have hx : t ≠ 0 ∨ 0 ≤ k + 1 := by
      by_cases h : k + 1 < 0
      · exact Or.inl (ht.1 (by omega))
      · exact Or.inr (by omega)
    have hu : I.cos (env "a" + env "b" * t ^ (k + 1)) ≠ 0 ∨ 0 ≤ q + 1 := by
      by_cases h : q + 1 < 0
      · exact Or.inl (ht.2 (by omega))
      · exact Or.inr (by omega)
    have hin : HasDerivAt (fun w => env "a" + env "b" * w ^ (k + 1))
        (env "b" * (((k + 1 : ℤ) : 𝕜) * t ^ (k + 1 - 1))) t :=
      ((hasDerivAt_zpow (k + 1) t hx).const_mul (env "b")).const_add (env "a")
    refine (((HasDerivAt.comp t (hasDerivAt_zpow (q + 1) _ hu)
      (HasDerivAt.comp t (hcd _) hin)).const_mul (-1)).mul_const _).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    have hn : env "n" = (k : 𝕜) + 1 := by
      rw [show env "n" = env "m" + 1 by rw [hmn]; ring, hmk]
    rw [hn, hpq] at hbn ⊢
    generalize t ^ k = X
    generalize I.cos (env "a" + env "b" * t ^ (k + 1)) ^ q = V
    push_cast
    rw [mul_inv_eq_iff_eq_mul₀ hbn]
    ring

theorem rubi04_01_12Rule094XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialClosedFormNondegenerate_holds_real_integer_exponents : rubi04_01_12Rule094XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialClosedFormNondegenerate.Holds .real :=
  rubi04_01_12Rule094XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialClosedFormNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real Real.hasDerivAt_cos

theorem rubi04_01_12Rule094XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialClosedFormNondegenerate_holds_complex_integer_exponents : rubi04_01_12Rule094XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialClosedFormNondegenerate.Holds .complex :=
  rubi04_01_12Rule094XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialClosedFormNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex Complex.hasDerivAt_cos

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.1.12 #69: rewriting as the same integral. -/
theorem rubi04_01_12Rule077XPowerTimesPowerOfLinearInSinOfBinomialUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_12Rule077XPowerTimesPowerOfLinearInSinOfBinomialUnevaluated.conditions
      rubi04_01_12Rule077XPowerTimesPowerOfLinearInSinOfBinomialUnevaluated.body rubi04_01_12Rule077XPowerTimesPowerOfLinearInSinOfBinomialUnevaluated.result
      rubi04_01_12Rule077XPowerTimesPowerOfLinearInSinOfBinomialUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi04_01_12Rule077XPowerTimesPowerOfLinearInSinOfBinomialUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi04_01_12Rule077XPowerTimesPowerOfLinearInSinOfBinomialUnevaluated_holds_real : rubi04_01_12Rule077XPowerTimesPowerOfLinearInSinOfBinomialUnevaluated.HoldsForAllExponents .real :=
  rubi04_01_12Rule077XPowerTimesPowerOfLinearInSinOfBinomialUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi04_01_12Rule077XPowerTimesPowerOfLinearInSinOfBinomialUnevaluated_holds_complex : rubi04_01_12Rule077XPowerTimesPowerOfLinearInSinOfBinomialUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_12Rule077XPowerTimesPowerOfLinearInSinOfBinomialUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 4.1.12 #70: rewriting as the same integral. -/
theorem rubi04_01_12Rule078XPowerTimesPowerOfLinearInCosOfBinomialUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_12Rule078XPowerTimesPowerOfLinearInCosOfBinomialUnevaluated.conditions
      rubi04_01_12Rule078XPowerTimesPowerOfLinearInCosOfBinomialUnevaluated.body rubi04_01_12Rule078XPowerTimesPowerOfLinearInCosOfBinomialUnevaluated.result
      rubi04_01_12Rule078XPowerTimesPowerOfLinearInCosOfBinomialUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi04_01_12Rule078XPowerTimesPowerOfLinearInCosOfBinomialUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi04_01_12Rule078XPowerTimesPowerOfLinearInCosOfBinomialUnevaluated_holds_real : rubi04_01_12Rule078XPowerTimesPowerOfLinearInCosOfBinomialUnevaluated.HoldsForAllExponents .real :=
  rubi04_01_12Rule078XPowerTimesPowerOfLinearInCosOfBinomialUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi04_01_12Rule078XPowerTimesPowerOfLinearInCosOfBinomialUnevaluated_holds_complex : rubi04_01_12Rule078XPowerTimesPowerOfLinearInCosOfBinomialUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_12Rule078XPowerTimesPowerOfLinearInCosOfBinomialUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 4.1.12 #77: rewriting as the same integral. -/
theorem rubi04_01_12Rule089LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_12Rule089LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearUnevaluated.conditions
      rubi04_01_12Rule089LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearUnevaluated.body rubi04_01_12Rule089LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearUnevaluated.result
      rubi04_01_12Rule089LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi04_01_12Rule089LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "m" = m, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi04_01_12Rule089LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearUnevaluated_holds_real : rubi04_01_12Rule089LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearUnevaluated.HoldsForAllExponents .real :=
  rubi04_01_12Rule089LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi04_01_12Rule089LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearUnevaluated_holds_complex : rubi04_01_12Rule089LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_12Rule089LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 4.1.12 #78: rewriting as the same integral. -/
theorem rubi04_01_12Rule090LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_12Rule090LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearUnevaluated.conditions
      rubi04_01_12Rule090LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearUnevaluated.body rubi04_01_12Rule090LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearUnevaluated.result
      rubi04_01_12Rule090LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi04_01_12Rule090LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "m" = m, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi04_01_12Rule090LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearUnevaluated_holds_real : rubi04_01_12Rule090LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearUnevaluated.HoldsForAllExponents .real :=
  rubi04_01_12Rule090LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi04_01_12Rule090LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearUnevaluated_holds_complex : rubi04_01_12Rule090LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_12Rule090LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.1.12 #81: closed form. -/
theorem rubi04_01_12Rule093XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialClosedFormNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    AntiderivativeHoldsForAllExponents I P "x" rubi04_01_12Rule093XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialClosedFormNondegenerate.conditions
      rubi04_01_12Rule093XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialClosedFormNondegenerate.body rubi04_01_12Rule093XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialClosedFormNondegenerate.result := by
  intro env hcs t hF
  simp [rubi04_01_12Rule093XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2, hb3⟩, hb4⟩ := hF
  obtain ⟨he1, hn1, ⟨hn2, hn3⟩, hn4⟩ := hcs
  subst he1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.sin (a + b * P.pow x n)) (p + 1) :=
    hb3.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, ?_⟩
  refine ((K.hasDerivAt_comp_div (f := fun v => I.sin (a + b * P.pow v n)) hd1.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => a + b * P.pow v n) (fc.sin _)
    (((K.hasDerivAt_comp_div (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _))).mul_const _).congr_deriv ?_
  have hp1 : P.pow (I.sin (a + b * P.pow t n)) (p + 1) = P.pow (I.sin (a + b * P.pow t n)) p *
    (I.sin (a + b * P.pow t n)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb30 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow t (n + (-1)) = P.pow t n / t ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb20 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb20)).symm
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hb4 hd1 hp1 hp2
  generalize P.pow (I.sin (a + b * P.pow t n)) (p + 1) = W1 at *
  generalize P.pow (I.sin (a + b * P.pow t n)) p = W2 at *
  have hsc2 := fc.sq (a + b * P.pow t n)
  generalize I.sin (a + b * P.pow t n) = sn1 at *
  generalize I.cos (a + b * P.pow t n) = cs1 at *
  generalize P.pow t (n + (-1)) = W3 at *
  generalize P.pow t n = W4 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp

theorem rubi04_01_12Rule093XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialClosedFormNondegenerate_holds_real : rubi04_01_12Rule093XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialClosedFormNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_12Rule093XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialClosedFormNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_01_12Rule093XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialClosedFormNondegenerate_holds_off_all_cuts : rubi04_01_12Rule093XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialClosedFormNondegenerate.HoldsOffAllCuts .complex :=
  rubi04_01_12Rule093XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialClosedFormNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

theorem rubi04_01_12Rule093XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialClosedFormNondegenerate_holds_complex : rubi04_01_12Rule093XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialClosedFormNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_01_12Rule093XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialClosedFormNondegenerate_holds_off_all_cuts

omit [CharZero 𝕜] in
/-- 4.1.12 #82: closed form. -/
theorem rubi04_01_12Rule094XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialClosedFormNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    AntiderivativeHoldsForAllExponents I P "x" rubi04_01_12Rule094XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialClosedFormNondegenerate.conditions
      rubi04_01_12Rule094XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialClosedFormNondegenerate.body rubi04_01_12Rule094XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialClosedFormNondegenerate.result := by
  intro env hcs t hF
  simp [rubi04_01_12Rule094XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2, hb3⟩, hb4⟩ := hF
  obtain ⟨he1, hn1, ⟨hn2, hn3⟩, hn4⟩ := hcs
  subst he1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.cos (a + b * P.pow x n)) (p + 1) :=
    hb3.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, ?_⟩
  refine (((K.hasDerivAt_comp_div (f := fun v => I.cos (a + b * P.pow v n)) hd1.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => a + b * P.pow v n) (fc.cos _)
    (((K.hasDerivAt_comp_div (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _))).mul_const _).fun_neg).congr_deriv ?_
  have hp1 : P.pow (I.cos (a + b * P.pow t n)) (p + 1) = P.pow (I.cos (a + b * P.pow t n)) p *
    (I.cos (a + b * P.pow t n)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb30 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow t (n + (-1)) = P.pow t n / t ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb20 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb20)).symm
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hb4 hd1 hp1 hp2
  generalize P.pow (I.cos (a + b * P.pow t n)) (p + 1) = W1 at *
  generalize P.pow (I.cos (a + b * P.pow t n)) p = W2 at *
  have hsc2 := fc.sq (a + b * P.pow t n)
  generalize I.sin (a + b * P.pow t n) = sn1 at *
  generalize I.cos (a + b * P.pow t n) = cs1 at *
  generalize P.pow t (n + (-1)) = W3 at *
  generalize P.pow t n = W4 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp

theorem rubi04_01_12Rule094XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialClosedFormNondegenerate_holds_real : rubi04_01_12Rule094XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialClosedFormNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_12Rule094XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialClosedFormNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_01_12Rule094XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialClosedFormNondegenerate_holds_off_all_cuts : rubi04_01_12Rule094XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialClosedFormNondegenerate.HoldsOffAllCuts .complex :=
  rubi04_01_12Rule094XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialClosedFormNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

theorem rubi04_01_12Rule094XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialClosedFormNondegenerate_holds_complex : rubi04_01_12Rule094XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialClosedFormNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_01_12Rule094XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialClosedFormNondegenerate_holds_off_all_cuts

/-- 4.1.12 #75: rewriting as another integral. -/
theorem rubi04_01_12Rule087LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (oc : StrictOrderLaws I) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_01_12Rule087LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate.conditions
      rubi04_01_12Rule087LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate.body rubi04_01_12Rule087LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate.result
      rubi04_01_12Rule087LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate.integrals rubi04_01_12Rule087LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate.substs := by
  intro env hcs t hF
  simp [rubi04_01_12Rule087LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hb1, hb2, hb3⟩ := hF
  obtain ⟨hi1, ho1, he1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (e + f * t), P.powDefined (h * x * f⁻¹) m :=
    (((hasDerivAt_id' (e + f * t)).const_mul _).mul_const _).continuousAt.eventually
      (K.defined_nhds _ _ (by
      show P.powDefined (h * (e + f * t) * f⁻¹) m
      have hw := hb1.self_of_nhds
      rw [show g + h * t = h * (e + f * t) * f⁻¹ by field_simp; grind] at hw
      exact K.defined_of_eq_add_int (0) hw (by push_cast; ring)))
  have hu2 : ∀ᶠ x in 𝓝 (e + f * t), P.powDefined x n :=
    K.defined_nhds _ _ hb2.self_of_nhds
  have hu3 : ∀ᶠ x in 𝓝 (e + f * t), P.powDefined (a + b * I.sin (c + d * P.pow x n)) p :=
    (((hasDerivAt_fun_comp (f := fun x => c + d * P.pow x n) (fc.sin _)
      (((K.hasDerivAt_comp_div (f := fun x => x) hb2.self_of_nhds
      (hasDerivAt_id' (e + f * t))).const_mul _).const_add _)).const_mul _).const_add
      _).continuousAt.eventually
      (K.defined_nhds _ _ hb3.self_of_nhds)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((hasDerivAt_fun_comp (f := fun v => e + f * v) h1 (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).congr_deriv ?_
  have ha1 : h * (e + f * t) * f⁻¹ = g + h * t := by
    field_simp
    grind
  simp only [ha1]
  clear hu1 hu2 hu3 hb1 hb2 hb3 h1
  generalize P.pow (a + b * I.sin (c + d * P.pow (e + f * t) n)) p = W1 at *
  have hsc1 := fc.sq (c + d * P.pow (e + f * t) n)
  generalize I.sin (c + d * P.pow (e + f * t) n) = sn1 at *
  generalize I.cos (c + d * P.pow (e + f * t) n) = cs1 at *
  generalize P.pow (g + h * t) m = W2 at *
  generalize P.pow (e + f * t) n = W3 at *
  generalize hz1 : g + h * t = z1 at *
  generalize hz2 : e + f * t = z2 at *
  generalize hz3 : a + b * sn1 = z3 at *
  field_simp

theorem rubi04_01_12Rule087LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate_holds_real : rubi04_01_12Rule087LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_12Rule087LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real StrictOrderLaws.real

theorem rubi04_01_12Rule087LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate_holds_off_all_cuts : rubi04_01_12Rule087LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate.HoldsOffAllCuts .complex :=
  rubi04_01_12Rule087LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    StrictOrderLaws.complex

theorem rubi04_01_12Rule087LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate_holds_complex : rubi04_01_12Rule087LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_01_12Rule087LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate_holds_off_all_cuts

/-- 4.1.12 #76: rewriting as another integral. -/
theorem rubi04_01_12Rule088LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (oc : StrictOrderLaws I) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_01_12Rule088LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate.conditions
      rubi04_01_12Rule088LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate.body rubi04_01_12Rule088LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate.result
      rubi04_01_12Rule088LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate.integrals rubi04_01_12Rule088LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate.substs := by
  intro env hcs t hF
  simp [rubi04_01_12Rule088LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hb1, hb2, hb3⟩ := hF
  obtain ⟨hi1, ho1, he1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (e + f * t), P.powDefined (h * x * f⁻¹) m :=
    (((hasDerivAt_id' (e + f * t)).const_mul _).mul_const _).continuousAt.eventually
      (K.defined_nhds _ _ (by
      show P.powDefined (h * (e + f * t) * f⁻¹) m
      have hw := hb1.self_of_nhds
      rw [show g + h * t = h * (e + f * t) * f⁻¹ by field_simp; grind] at hw
      exact K.defined_of_eq_add_int (0) hw (by push_cast; ring)))
  have hu2 : ∀ᶠ x in 𝓝 (e + f * t), P.powDefined x n :=
    K.defined_nhds _ _ hb2.self_of_nhds
  have hu3 : ∀ᶠ x in 𝓝 (e + f * t), P.powDefined (a + b * I.cos (c + d * P.pow x n)) p :=
    (((hasDerivAt_fun_comp (f := fun x => c + d * P.pow x n) (fc.cos _)
      (((K.hasDerivAt_comp_div (f := fun x => x) hb2.self_of_nhds
      (hasDerivAt_id' (e + f * t))).const_mul _).const_add _)).const_mul _).const_add
      _).continuousAt.eventually
      (K.defined_nhds _ _ hb3.self_of_nhds)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((hasDerivAt_fun_comp (f := fun v => e + f * v) h1 (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).congr_deriv ?_
  have ha1 : h * (e + f * t) * f⁻¹ = g + h * t := by
    field_simp
    grind
  simp only [ha1]
  clear hu1 hu2 hu3 hb1 hb2 hb3 h1
  generalize P.pow (a + b * I.cos (c + d * P.pow (e + f * t) n)) p = W1 at *
  have hsc1 := fc.sq (c + d * P.pow (e + f * t) n)
  generalize I.sin (c + d * P.pow (e + f * t) n) = sn1 at *
  generalize I.cos (c + d * P.pow (e + f * t) n) = cs1 at *
  generalize P.pow (g + h * t) m = W2 at *
  generalize P.pow (e + f * t) n = W3 at *
  generalize hz1 : g + h * t = z1 at *
  generalize hz2 : e + f * t = z2 at *
  generalize hz3 : a + b * cs1 = z3 at *
  field_simp

theorem rubi04_01_12Rule088LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate_holds_real : rubi04_01_12Rule088LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_12Rule088LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real StrictOrderLaws.real

theorem rubi04_01_12Rule088LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate_holds_off_all_cuts : rubi04_01_12Rule088LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate.HoldsOffAllCuts .complex :=
  rubi04_01_12Rule088LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    StrictOrderLaws.complex

theorem rubi04_01_12Rule088LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate_holds_complex : rubi04_01_12Rule088LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_01_12Rule088LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate_holds_off_all_cuts

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rubi04_01_12Rule091LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearUnevaluated_holds_real : rubi04_01_12Rule091LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearUnevaluated.HoldsForAllExponents .real :=
  reductionHoldsForAllExponents_self (by decide)

theorem rubi04_01_12Rule091LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearUnevaluated_holds_complex : rubi04_01_12Rule091LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  reductionHoldsForAllExponents_self (by decide)

theorem rubi04_01_12Rule092LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearUnevaluated_holds_real : rubi04_01_12Rule092LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearUnevaluated.HoldsForAllExponents .real :=
  reductionHoldsForAllExponents_self (by decide)

theorem rubi04_01_12Rule092LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearUnevaluated_holds_complex : rubi04_01_12Rule092LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  reductionHoldsForAllExponents_self (by decide)

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_01_12Rule087LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearSubstitution_holds_complex_integer_exponents : rubi04_01_12Rule087LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearSubstitution.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_12Rule087LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate) rfl []
    (by simp [rubi04_01_12Rule087LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearSubstitution, rubi04_01_12Rule087LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate]) (by simp)
    rubi04_01_12Rule087LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_12Rule087LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearSubstitution_holds_complex : rubi04_01_12Rule087LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_01_12Rule087LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate) rfl []
    (by simp [rubi04_01_12Rule087LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearSubstitution, rubi04_01_12Rule087LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate]) (by simp)
    rubi04_01_12Rule087LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_01_12Rule087LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearSubstitution_holds_real : rubi04_01_12Rule087LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearSubstitution.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_01_12Rule087LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate) rfl []
    (by simp [rubi04_01_12Rule087LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearSubstitution, rubi04_01_12Rule087LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate]) (by simp)
    rubi04_01_12Rule087LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_01_12Rule087LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearSubstitution_holds_real_integer_exponents : rubi04_01_12Rule087LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearSubstitution.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_12Rule087LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate) rfl []
    (by simp [rubi04_01_12Rule087LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearSubstitution, rubi04_01_12Rule087LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate]) (by simp)
    rubi04_01_12Rule087LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_01_12Rule088LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearSubstitution_holds_complex_integer_exponents : rubi04_01_12Rule088LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearSubstitution.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_12Rule088LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate) rfl []
    (by simp [rubi04_01_12Rule088LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearSubstitution, rubi04_01_12Rule088LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate]) (by simp)
    rubi04_01_12Rule088LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_12Rule088LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearSubstitution_holds_complex : rubi04_01_12Rule088LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_01_12Rule088LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate) rfl []
    (by simp [rubi04_01_12Rule088LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearSubstitution, rubi04_01_12Rule088LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate]) (by simp)
    rubi04_01_12Rule088LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_01_12Rule088LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearSubstitution_holds_real : rubi04_01_12Rule088LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearSubstitution.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_01_12Rule088LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate) rfl []
    (by simp [rubi04_01_12Rule088LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearSubstitution, rubi04_01_12Rule088LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate]) (by simp)
    rubi04_01_12Rule088LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_01_12Rule088LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearSubstitution_holds_real_integer_exponents : rubi04_01_12Rule088LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearSubstitution.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_12Rule088LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate) rfl []
    (by simp [rubi04_01_12Rule088LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearSubstitution, rubi04_01_12Rule088LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate]) (by simp)
    rubi04_01_12Rule088LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_01_12Rule093XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialClosedForm_holds_complex_integer_exponents : rubi04_01_12Rule093XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialClosedForm.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_12Rule093XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi04_01_12Rule093XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialClosedForm, rubi04_01_12Rule093XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (by simp [rubi04_01_12Rule093XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialClosedForm])
      have h1 := h (.ne (.var "p") (.int (-1))) (by simp [rubi04_01_12Rule093XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialClosedForm])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_12Rule093XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialClosedForm])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_01_12Rule093XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialClosedForm])
      have h4 := h (.ne (.var "p") (.int 0)) (by simp [rubi04_01_12Rule093XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialClosedForm])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_12Rule093XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialClosedFormNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_12Rule093XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialClosedForm_holds_complex : rubi04_01_12Rule093XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialClosedForm.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_01_12Rule093XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi04_01_12Rule093XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialClosedForm, rubi04_01_12Rule093XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (by simp [rubi04_01_12Rule093XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialClosedForm])
      have h1 := h (.ne (.var "p") (.int (-1))) (by simp [rubi04_01_12Rule093XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialClosedForm])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_12Rule093XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialClosedForm])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_01_12Rule093XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialClosedForm])
      have h4 := h (.ne (.var "p") (.int 0)) (by simp [rubi04_01_12Rule093XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialClosedForm])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_12Rule093XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialClosedFormNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_01_12Rule093XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialClosedForm_holds_real : rubi04_01_12Rule093XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialClosedForm.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_01_12Rule093XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi04_01_12Rule093XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialClosedForm, rubi04_01_12Rule093XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (by simp [rubi04_01_12Rule093XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialClosedForm])
      have h1 := h (.ne (.var "p") (.int (-1))) (by simp [rubi04_01_12Rule093XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialClosedForm])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_12Rule093XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialClosedForm])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_01_12Rule093XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialClosedForm])
      have h4 := h (.ne (.var "p") (.int 0)) (by simp [rubi04_01_12Rule093XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialClosedForm])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_12Rule093XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialClosedFormNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_01_12Rule093XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialClosedForm_holds_real_integer_exponents : rubi04_01_12Rule093XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialClosedForm.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_12Rule093XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi04_01_12Rule093XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialClosedForm, rubi04_01_12Rule093XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (by simp [rubi04_01_12Rule093XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialClosedForm])
      have h1 := h (.ne (.var "p") (.int (-1))) (by simp [rubi04_01_12Rule093XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialClosedForm])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_12Rule093XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialClosedForm])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_01_12Rule093XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialClosedForm])
      have h4 := h (.ne (.var "p") (.int 0)) (by simp [rubi04_01_12Rule093XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialClosedForm])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_12Rule093XPowerTimesPowerOfSinOfBinomialTimesCosOfBinomialClosedFormNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_01_12Rule094XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialClosedForm_holds_complex_integer_exponents : rubi04_01_12Rule094XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialClosedForm.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_12Rule094XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi04_01_12Rule094XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialClosedForm, rubi04_01_12Rule094XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (by simp [rubi04_01_12Rule094XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialClosedForm])
      have h1 := h (.ne (.var "p") (.int (-1))) (by simp [rubi04_01_12Rule094XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialClosedForm])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_12Rule094XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialClosedForm])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_01_12Rule094XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialClosedForm])
      have h4 := h (.ne (.var "p") (.int 0)) (by simp [rubi04_01_12Rule094XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialClosedForm])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_12Rule094XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialClosedFormNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_12Rule094XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialClosedForm_holds_complex : rubi04_01_12Rule094XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialClosedForm.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_01_12Rule094XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi04_01_12Rule094XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialClosedForm, rubi04_01_12Rule094XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (by simp [rubi04_01_12Rule094XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialClosedForm])
      have h1 := h (.ne (.var "p") (.int (-1))) (by simp [rubi04_01_12Rule094XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialClosedForm])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_12Rule094XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialClosedForm])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_01_12Rule094XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialClosedForm])
      have h4 := h (.ne (.var "p") (.int 0)) (by simp [rubi04_01_12Rule094XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialClosedForm])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_12Rule094XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialClosedFormNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_01_12Rule094XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialClosedForm_holds_real : rubi04_01_12Rule094XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialClosedForm.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_01_12Rule094XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi04_01_12Rule094XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialClosedForm, rubi04_01_12Rule094XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (by simp [rubi04_01_12Rule094XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialClosedForm])
      have h1 := h (.ne (.var "p") (.int (-1))) (by simp [rubi04_01_12Rule094XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialClosedForm])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_12Rule094XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialClosedForm])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_01_12Rule094XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialClosedForm])
      have h4 := h (.ne (.var "p") (.int 0)) (by simp [rubi04_01_12Rule094XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialClosedForm])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_12Rule094XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialClosedFormNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_01_12Rule094XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialClosedForm_holds_real_integer_exponents : rubi04_01_12Rule094XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialClosedForm.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_12Rule094XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi04_01_12Rule094XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialClosedForm, rubi04_01_12Rule094XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (by simp [rubi04_01_12Rule094XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialClosedForm])
      have h1 := h (.ne (.var "p") (.int (-1))) (by simp [rubi04_01_12Rule094XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialClosedForm])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_12Rule094XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialClosedForm])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_01_12Rule094XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialClosedForm])
      have h4 := h (.ne (.var "p") (.int 0)) (by simp [rubi04_01_12Rule094XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialClosedForm])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_12Rule094XPowerTimesPowerOfCosOfBinomialTimesSinOfBinomialClosedFormNondegenerate_holds_real_integer_exponents
