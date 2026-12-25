module

public import OSR.FractionalPower.InverseFunctions
public import OSR.Rubi.Chapter05.Section05_01_06.StatedRules001To037
public import OSR.SymDeriv
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.IntegrationFindings
import OSR.Toolkit.AffineSubstitution
import OSR.Toolkit.General
import OSR.Toolkit.ReductionScale
import OSR.Toolkit.SubstitutionRule
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 5.1.6: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜}

theorem rubi05_01_06Rule003LinearPowerTimesPowerOfLinearInArcsinOfLinearSubstitutionConstantCase_holds_of_laws_integer_exponents (C : DerivativeLaws I) : rubi05_01_06Rule003LinearPowerTimesPowerOfLinearInArcsinOfLinearSubstitutionConstantCase.HoldsIn I := by
  refine Toolkit.reduction_holds_of_constant_right_factor C rubi05_01_06Rule003LinearPowerTimesPowerOfLinearInArcsinOfLinearSubstitutionConstantCase.conditions Toolkit.powerMOfLinearEF (Toolkit.powerOfAPlusBTimesFunction .arcsin "n" (Toolkit.linearExpression "c" "d"))
    (Toolkit.powerOfAPlusBTimesFunction .arcsin "n" (.var "c")) (by decide) (by simp [Toolkit.powerMOfLinearEF, Toolkit.linearExpression, Defined, IsDifferentiable, Expr.varList, imp_iff_not_or, or_comm]) ?_
  intro env hc t
  have hd := hc (.eq (.var "d") (.int 0)) (by simp [rubi05_01_06Rule003LinearPowerTimesPowerOfLinearInArcsinOfLinearSubstitutionConstantCase])
  norm_num [Condition.Holds, Defined, eval] at hd
  simp [Toolkit.powerOfAPlusBTimesFunction, Toolkit.linearExpression, Defined, eval, hd]

theorem rubi05_01_06Rule003LinearPowerTimesPowerOfLinearInArcsinOfLinearSubstitutionConstantCase_holds_real_integer_exponents : rubi05_01_06Rule003LinearPowerTimesPowerOfLinearInArcsinOfLinearSubstitutionConstantCase.Holds .real :=
  rubi05_01_06Rule003LinearPowerTimesPowerOfLinearInArcsinOfLinearSubstitutionConstantCase_holds_of_laws_integer_exponents DerivativeLaws.real

theorem rubi05_01_06Rule003LinearPowerTimesPowerOfLinearInArcsinOfLinearSubstitutionConstantCase_holds_complex_integer_exponents : rubi05_01_06Rule003LinearPowerTimesPowerOfLinearInArcsinOfLinearSubstitutionConstantCase.Holds .complex :=
  rubi05_01_06Rule003LinearPowerTimesPowerOfLinearInArcsinOfLinearSubstitutionConstantCase_holds_of_laws_integer_exponents DerivativeLaws.complex

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi05_01_06Rule001PowerOfLinearInArcsinOfLinearSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi05_01_06Rule001PowerOfLinearInArcsinOfLinearSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi05_01_06Rule001PowerOfLinearInArcsinOfLinearSubstitutionNondegenerate"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:1"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n"))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.var "x")))) (.var "n")))]
  substs := [("I1", (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))]
  independent := ["a", "b", "c", "d", "n"]
  conditions := [.ne (.var "d") (.int 0)]
  priority := 19658
  description := "RUBI 5.1.6 #1"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:1" "5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine.m#1"

/-- integration.rubi05_01_06Rule002PowerOfLinearInArccosOfLinearSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi05_01_06Rule002PowerOfLinearInArccosOfLinearSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi05_01_06Rule002PowerOfLinearInArccosOfLinearSubstitutionNondegenerate"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:2"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n"))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.var "x")))) (.var "n")))]
  substs := [("I1", (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))]
  independent := ["a", "b", "c", "d", "n"]
  conditions := [.ne (.var "d") (.int 0)]
  priority := 19405
  description := "RUBI 5.1.6 #2"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:2" "5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine.m#2"

/-- integration.rubi05_01_06Rule003LinearPowerTimesPowerOfLinearInArcsinOfLinearSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi05_01_06Rule003LinearPowerTimesPowerOfLinearInArcsinOfLinearSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi05_01_06Rule003LinearPowerTimesPowerOfLinearInArcsinOfLinearSubstitutionNondegenerate"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:3"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "f") (.var "x")) (.pow (.var "d") (.int (-1))))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.var "x")))) (.var "n"))))]
  substs := [("I1", (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n"]
  conditions := [.ne (.var "d") (.int 0)]
  priority := 19338
  description := "RUBI 5.1.6 #3"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:3" "5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine.m#3"

/-- integration.rubi05_01_06Rule004LinearPowerTimesPowerOfLinearInArccosOfLinearSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi05_01_06Rule004LinearPowerTimesPowerOfLinearInArccosOfLinearSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi05_01_06Rule004LinearPowerTimesPowerOfLinearInArccosOfLinearSubstitutionNondegenerate"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:4"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "f") (.var "x")) (.pow (.var "d") (.int (-1))))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.var "x")))) (.var "n"))))]
  substs := [("I1", (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n"]
  conditions := [.ne (.var "d") (.int 0)]
  priority := 19085
  description := "RUBI 5.1.6 #4"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:4" "5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine.m#4"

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
open OSR OSR.Calculus OSR.Toolkit Filter Topology

/-- RUBI 5.1.6 #1: `x ↦ c + d x`. -/
theorem rubi05_01_06Rule001PowerOfLinearInArcsinOfLinearSubstitutionNondegenerate_holds_of_laws_integer_exponents {𝕜 : Type} [NontriviallyNormedField 𝕜] (I : FieldInterpretation 𝕜) :
    SubstitutionHolds I "x" rubi05_01_06Rule001PowerOfLinearInArcsinOfLinearSubstitutionNondegenerate.conditions rubi05_01_06Rule001PowerOfLinearInArcsinOfLinearSubstitutionNondegenerate.body rubi05_01_06Rule001PowerOfLinearInArcsinOfLinearSubstitutionNondegenerate.result rubi05_01_06Rule001PowerOfLinearInArcsinOfLinearSubstitutionNondegenerate.integrals
      rubi05_01_06Rule001PowerOfLinearInArcsinOfLinearSubstitutionNondegenerate.substs :=
  substitutionHolds_cPlusDTimesX (I := I) (rubi05_01_06Rule001PowerOfLinearInArcsinOfLinearSubstitutionNondegenerate.integrals.head!.2) (c := "c") (d := "d")
    (by decide) (by decide) (by decide) (fun env hcs => by
      simpa [Condition.Holds, Defined, eval] using hcs (.ne (.var "d") (.int 0)) (by simp [rubi05_01_06Rule001PowerOfLinearInArcsinOfLinearSubstitutionNondegenerate]))

theorem rubi05_01_06Rule001PowerOfLinearInArcsinOfLinearSubstitutionNondegenerate_holds_real_integer_exponents : rubi05_01_06Rule001PowerOfLinearInArcsinOfLinearSubstitutionNondegenerate.Holds .real := rubi05_01_06Rule001PowerOfLinearInArcsinOfLinearSubstitutionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi05_01_06Rule001PowerOfLinearInArcsinOfLinearSubstitutionNondegenerate_holds_complex_integer_exponents : rubi05_01_06Rule001PowerOfLinearInArcsinOfLinearSubstitutionNondegenerate.Holds .complex := rubi05_01_06Rule001PowerOfLinearInArcsinOfLinearSubstitutionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

/-- RUBI 5.1.6 #2: `x ↦ c + d x`. -/
theorem rubi05_01_06Rule002PowerOfLinearInArccosOfLinearSubstitutionNondegenerate_holds_of_laws_integer_exponents {𝕜 : Type} [NontriviallyNormedField 𝕜] (I : FieldInterpretation 𝕜) :
    SubstitutionHolds I "x" rubi05_01_06Rule002PowerOfLinearInArccosOfLinearSubstitutionNondegenerate.conditions rubi05_01_06Rule002PowerOfLinearInArccosOfLinearSubstitutionNondegenerate.body rubi05_01_06Rule002PowerOfLinearInArccosOfLinearSubstitutionNondegenerate.result rubi05_01_06Rule002PowerOfLinearInArccosOfLinearSubstitutionNondegenerate.integrals
      rubi05_01_06Rule002PowerOfLinearInArccosOfLinearSubstitutionNondegenerate.substs :=
  substitutionHolds_cPlusDTimesX (I := I) (rubi05_01_06Rule002PowerOfLinearInArccosOfLinearSubstitutionNondegenerate.integrals.head!.2) (c := "c") (d := "d")
    (by decide) (by decide) (by decide) (fun env hcs => by
      simpa [Condition.Holds, Defined, eval] using hcs (.ne (.var "d") (.int 0)) (by simp [rubi05_01_06Rule002PowerOfLinearInArccosOfLinearSubstitutionNondegenerate]))

theorem rubi05_01_06Rule002PowerOfLinearInArccosOfLinearSubstitutionNondegenerate_holds_real_integer_exponents : rubi05_01_06Rule002PowerOfLinearInArccosOfLinearSubstitutionNondegenerate.Holds .real := rubi05_01_06Rule002PowerOfLinearInArccosOfLinearSubstitutionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi05_01_06Rule002PowerOfLinearInArccosOfLinearSubstitutionNondegenerate_holds_complex_integer_exponents : rubi05_01_06Rule002PowerOfLinearInArccosOfLinearSubstitutionNondegenerate.Holds .complex := rubi05_01_06Rule002PowerOfLinearInArccosOfLinearSubstitutionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
open OSR OSR.Calculus OSR.Toolkit

/-- RUBI rubi05_01_06Rule003LinearPowerTimesPowerOfLinearInArcsinOfLinearSubstitutionNondegenerate: `x ↦ c + d x`, up to identities on 1 subterm. -/
theorem rubi05_01_06Rule003LinearPowerTimesPowerOfLinearInArcsinOfLinearSubstitutionNondegenerate_holds_of_laws_integer_exponents {𝕜 : Type} [NontriviallyNormedField 𝕜] (I : FieldInterpretation 𝕜) :
    SubstitutionHolds I "x" rubi05_01_06Rule003LinearPowerTimesPowerOfLinearInArcsinOfLinearSubstitutionNondegenerate.conditions rubi05_01_06Rule003LinearPowerTimesPowerOfLinearInArcsinOfLinearSubstitutionNondegenerate.body rubi05_01_06Rule003LinearPowerTimesPowerOfLinearInArcsinOfLinearSubstitutionNondegenerate.result rubi05_01_06Rule003LinearPowerTimesPowerOfLinearInArcsinOfLinearSubstitutionNondegenerate.integrals
      rubi05_01_06Rule003LinearPowerTimesPowerOfLinearInArcsinOfLinearSubstitutionNondegenerate.substs := by
  have hm1 : I.toInt? (-1 : 𝕜) = some (-1) := by simpa using FieldInterpretation.toInt?_cast I (-1)
  have hd0 : ∀ env : String → 𝕜, (∀ k ∈ rubi05_01_06Rule003LinearPowerTimesPowerOfLinearInArcsinOfLinearSubstitutionNondegenerate.conditions, k.Holds I env) → env "d" ≠ 0 :=
    fun env hcs => by simpa [Condition.Holds, Defined, eval] using hcs (.ne (.var "d") (.int 0)) (by simp [rubi05_01_06Rule003LinearPowerTimesPowerOfLinearInArcsinOfLinearSubstitutionNondegenerate])
  exact substitutionHolds_cPlusDTimesX_of_equal_values (I := I) rubi05_01_06Rule003LinearPowerTimesPowerOfLinearInArcsinOfLinearSubstitutionNondegenerate.body (rubi05_01_06Rule003LinearPowerTimesPowerOfLinearInArcsinOfLinearSubstitutionNondegenerate.integrals.head!.2) (c := "c") (d := "d")
    (by decide) (by decide) (by decide) hd0 (fun env hcs w => by
      have hd := hd0 env hcs
      have e1 : rubi05_01_06Rule003LinearPowerTimesPowerOfLinearInArcsinOfLinearSubstitutionNondegenerate.body = Expr.subst [("y1", (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))] ((.app2 .mul (.pow (.var "y1") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n")))) := by rfl
      have e2 : Expr.subst [("x", cPlusDTimesX "c" "d")] (rubi05_01_06Rule003LinearPowerTimesPowerOfLinearInArcsinOfLinearSubstitutionNondegenerate.integrals.head!.2) =
          Expr.subst [("y1", (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.pow (.var "d") (.int (-1))))))] ((.app2 .mul (.pow (.var "y1") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n")))) := by rfl
      rw [e1, e2]
      apply defined_and_eval_subst_congr
      · refine (List.Forall₂.cons ⟨rfl, ?_⟩ List.Forall₂.nil)
        · simp [eval, Function.update, hm1]
          field_simp
          first
          | ring
      · intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl
        simp [Defined, eval, hm1, hd])

theorem rubi05_01_06Rule003LinearPowerTimesPowerOfLinearInArcsinOfLinearSubstitutionNondegenerate_holds_real_integer_exponents : rubi05_01_06Rule003LinearPowerTimesPowerOfLinearInArcsinOfLinearSubstitutionNondegenerate.Holds .real := rubi05_01_06Rule003LinearPowerTimesPowerOfLinearInArcsinOfLinearSubstitutionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi05_01_06Rule003LinearPowerTimesPowerOfLinearInArcsinOfLinearSubstitutionNondegenerate_holds_complex_integer_exponents : rubi05_01_06Rule003LinearPowerTimesPowerOfLinearInArcsinOfLinearSubstitutionNondegenerate.Holds .complex := rubi05_01_06Rule003LinearPowerTimesPowerOfLinearInArcsinOfLinearSubstitutionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

/-- RUBI rubi05_01_06Rule004LinearPowerTimesPowerOfLinearInArccosOfLinearSubstitutionNondegenerate: `x ↦ c + d x`, up to identities on 1 subterm. -/
theorem rubi05_01_06Rule004LinearPowerTimesPowerOfLinearInArccosOfLinearSubstitutionNondegenerate_holds_of_laws_integer_exponents {𝕜 : Type} [NontriviallyNormedField 𝕜] (I : FieldInterpretation 𝕜) :
    SubstitutionHolds I "x" rubi05_01_06Rule004LinearPowerTimesPowerOfLinearInArccosOfLinearSubstitutionNondegenerate.conditions rubi05_01_06Rule004LinearPowerTimesPowerOfLinearInArccosOfLinearSubstitutionNondegenerate.body rubi05_01_06Rule004LinearPowerTimesPowerOfLinearInArccosOfLinearSubstitutionNondegenerate.result rubi05_01_06Rule004LinearPowerTimesPowerOfLinearInArccosOfLinearSubstitutionNondegenerate.integrals
      rubi05_01_06Rule004LinearPowerTimesPowerOfLinearInArccosOfLinearSubstitutionNondegenerate.substs := by
  have hm1 : I.toInt? (-1 : 𝕜) = some (-1) := by simpa using FieldInterpretation.toInt?_cast I (-1)
  have hd0 : ∀ env : String → 𝕜, (∀ k ∈ rubi05_01_06Rule004LinearPowerTimesPowerOfLinearInArccosOfLinearSubstitutionNondegenerate.conditions, k.Holds I env) → env "d" ≠ 0 :=
    fun env hcs => by simpa [Condition.Holds, Defined, eval] using hcs (.ne (.var "d") (.int 0)) (by simp [rubi05_01_06Rule004LinearPowerTimesPowerOfLinearInArccosOfLinearSubstitutionNondegenerate])
  exact substitutionHolds_cPlusDTimesX_of_equal_values (I := I) rubi05_01_06Rule004LinearPowerTimesPowerOfLinearInArccosOfLinearSubstitutionNondegenerate.body (rubi05_01_06Rule004LinearPowerTimesPowerOfLinearInArccosOfLinearSubstitutionNondegenerate.integrals.head!.2) (c := "c") (d := "d")
    (by decide) (by decide) (by decide) hd0 (fun env hcs w => by
      have hd := hd0 env hcs
      have e1 : rubi05_01_06Rule004LinearPowerTimesPowerOfLinearInArccosOfLinearSubstitutionNondegenerate.body = Expr.subst [("y1", (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))] ((.app2 .mul (.pow (.var "y1") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n")))) := by rfl
      have e2 : Expr.subst [("x", cPlusDTimesX "c" "d")] (rubi05_01_06Rule004LinearPowerTimesPowerOfLinearInArccosOfLinearSubstitutionNondegenerate.integrals.head!.2) =
          Expr.subst [("y1", (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.pow (.var "d") (.int (-1))))))] ((.app2 .mul (.pow (.var "y1") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n")))) := by rfl
      rw [e1, e2]
      apply defined_and_eval_subst_congr
      · refine (List.Forall₂.cons ⟨rfl, ?_⟩ List.Forall₂.nil)
        · simp [eval, Function.update, hm1]
          field_simp
          first
          | ring
      · intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl
        simp [Defined, eval, hm1, hd])

theorem rubi05_01_06Rule004LinearPowerTimesPowerOfLinearInArccosOfLinearSubstitutionNondegenerate_holds_real_integer_exponents : rubi05_01_06Rule004LinearPowerTimesPowerOfLinearInArccosOfLinearSubstitutionNondegenerate.Holds .real := rubi05_01_06Rule004LinearPowerTimesPowerOfLinearInArccosOfLinearSubstitutionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi05_01_06Rule004LinearPowerTimesPowerOfLinearInArccosOfLinearSubstitutionNondegenerate_holds_complex_integer_exponents : rubi05_01_06Rule004LinearPowerTimesPowerOfLinearInArccosOfLinearSubstitutionNondegenerate.Holds .complex := rubi05_01_06Rule004LinearPowerTimesPowerOfLinearInArccosOfLinearSubstitutionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 5.1.6 #1: rewriting as another integral. -/
theorem rubi05_01_06Rule001PowerOfLinearInArcsinOfLinearSubstitutionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) :
    SubstitutionHoldsForAllExponents I P "x" rubi05_01_06Rule001PowerOfLinearInArcsinOfLinearSubstitutionNondegenerate.conditions
      rubi05_01_06Rule001PowerOfLinearInArcsinOfLinearSubstitutionNondegenerate.body rubi05_01_06Rule001PowerOfLinearInArcsinOfLinearSubstitutionNondegenerate.result
      rubi05_01_06Rule001PowerOfLinearInArcsinOfLinearSubstitutionNondegenerate.integrals rubi05_01_06Rule001PowerOfLinearInArcsinOfLinearSubstitutionNondegenerate.substs := by
  intro env hcs t hF
  simp [rubi05_01_06Rule001PowerOfLinearInArcsinOfLinearSubstitutionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  have hn1 := hcs
  have hban := ic.eventually_root_defined_and_ne_zero_of_arcsin_affine (r := fun x => 1 + (-(c + d * x) ^ 2)) hba (Or.inr (by tauto))
    (fun x => by ring)
  have hbar2 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + (-(c + d * x) ^ 2)) 2 := hban.1
  have hbas2 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + (-(c + d * x) ^ 2)) 2 = 0 ∨ P.powDefined
    (I.root (1 + (-(c + d * x) ^ 2)) 2) (-1) :=
    hban.2.mono fun _ h => Or.inl h
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbar22 := ic.root_sq _ hbar2.self_of_nhds
  have hbas2u0 := ic.radicand_ne_zero_of_root_ne_zero hbar2.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbas2.self_of_nhds)
  have hbas20 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbas2.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (c + d * t), I.fnDefined UnaryOperation.arcsin x :=
    ic.arcsin_nhds _ hba.self_of_nhds (by convert hbas2u0 using 1; ring)
  have hu2 : ∀ᶠ x in 𝓝 (c + d * t), P.powDefined (a + b * I.fn UnaryOperation.arcsin x) n :=
    (((hasDerivAt_fun_comp (f := fun x => x) (ic.hasDerivAt_arcsin (r := 1 + (-(c + d * t) ^ 2)) hba.self_of_nhds hbas20
      (by ring)) (hasDerivAt_id' (c + d * t))).const_mul _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ hbb.self_of_nhds)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((hasDerivAt_fun_comp (f := fun v => c + d * v) h1 (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).congr_deriv ?_
  clear hu1 hu2 hba hbb hbar2 hbas2 h1
  generalize P.pow (a + b * I.fn UnaryOperation.arcsin (c + d * t)) n = W1 at *
  generalize I.root (1 + (-(c + d * t) ^ 2)) 2 = z1 at *
  generalize I.fn UnaryOperation.arcsin (c + d * t) = z2 at *
  generalize hz2 : a + b * z2 = z2 at *
  field_simp

theorem rubi05_01_06Rule001PowerOfLinearInArcsinOfLinearSubstitutionNondegenerate_holds_real : rubi05_01_06Rule001PowerOfLinearInArcsinOfLinearSubstitutionNondegenerate.HoldsForAllExponents .real :=
  rubi05_01_06Rule001PowerOfLinearInArcsinOfLinearSubstitutionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi05_01_06Rule001PowerOfLinearInArcsinOfLinearSubstitutionNondegenerate_holds_complex : rubi05_01_06Rule001PowerOfLinearInArcsinOfLinearSubstitutionNondegenerate.HoldsForAllExponents .complex :=
  rubi05_01_06Rule001PowerOfLinearInArcsinOfLinearSubstitutionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 5.1.6 #2: rewriting as another integral. -/
theorem rubi05_01_06Rule002PowerOfLinearInArccosOfLinearSubstitutionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) :
    SubstitutionHoldsForAllExponents I P "x" rubi05_01_06Rule002PowerOfLinearInArccosOfLinearSubstitutionNondegenerate.conditions
      rubi05_01_06Rule002PowerOfLinearInArccosOfLinearSubstitutionNondegenerate.body rubi05_01_06Rule002PowerOfLinearInArccosOfLinearSubstitutionNondegenerate.result
      rubi05_01_06Rule002PowerOfLinearInArccosOfLinearSubstitutionNondegenerate.integrals rubi05_01_06Rule002PowerOfLinearInArccosOfLinearSubstitutionNondegenerate.substs := by
  intro env hcs t hF
  simp [rubi05_01_06Rule002PowerOfLinearInArccosOfLinearSubstitutionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  have hn1 := hcs
  have hban := ic.eventually_root_defined_and_ne_zero_of_arcsin_affine (r := fun x => 1 + (-(c + d * x) ^ 2))
    (hba.mono fun x h => (ic.arccos_iff _).1 h) (Or.inr (by tauto)) (fun x => by ring)
  have hbar2 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + (-(c + d * x) ^ 2)) 2 := hban.1
  have hbas2 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + (-(c + d * x) ^ 2)) 2 = 0 ∨ P.powDefined
    (I.root (1 + (-(c + d * x) ^ 2)) 2) (-1) :=
    hban.2.mono fun _ h => Or.inl h
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbar22 := ic.root_sq _ hbar2.self_of_nhds
  have hbas2u0 := ic.radicand_ne_zero_of_root_ne_zero hbar2.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbas2.self_of_nhds)
  have hbas20 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbas2.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (c + d * t), I.fnDefined UnaryOperation.arccos x :=
    (ic.arcsin_nhds _ ((ic.arccos_iff _).1 hba.self_of_nhds)
      (by convert hbas2u0 using 1; ring)).mono fun _ h => (ic.arccos_iff _).2 h
  have hu2 : ∀ᶠ x in 𝓝 (c + d * t), P.powDefined (a + b * I.fn UnaryOperation.arccos x) n :=
    (((hasDerivAt_fun_comp (f := fun x => x) (ic.hasDerivAt_arccos (r := 1 + (-(c + d * t) ^ 2)) hba.self_of_nhds hbas20
      (by ring)) (hasDerivAt_id' (c + d * t))).const_mul _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ hbb.self_of_nhds)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((hasDerivAt_fun_comp (f := fun v => c + d * v) h1 (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).congr_deriv ?_
  clear hu1 hu2 hba hbb hbar2 hbas2 h1
  generalize P.pow (a + b * I.fn UnaryOperation.arccos (c + d * t)) n = W1 at *
  generalize I.root (1 + (-(c + d * t) ^ 2)) 2 = z1 at *
  generalize I.fn UnaryOperation.arccos (c + d * t) = z2 at *
  generalize hz2 : a + b * z2 = z2 at *
  field_simp

theorem rubi05_01_06Rule002PowerOfLinearInArccosOfLinearSubstitutionNondegenerate_holds_real : rubi05_01_06Rule002PowerOfLinearInArccosOfLinearSubstitutionNondegenerate.HoldsForAllExponents .real :=
  rubi05_01_06Rule002PowerOfLinearInArccosOfLinearSubstitutionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi05_01_06Rule002PowerOfLinearInArccosOfLinearSubstitutionNondegenerate_holds_complex : rubi05_01_06Rule002PowerOfLinearInArccosOfLinearSubstitutionNondegenerate.HoldsForAllExponents .complex :=
  rubi05_01_06Rule002PowerOfLinearInArccosOfLinearSubstitutionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 5.1.6 #3: rewriting as another integral. -/
theorem rubi05_01_06Rule003LinearPowerTimesPowerOfLinearInArcsinOfLinearSubstitutionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) :
    SubstitutionHoldsForAllExponents I P "x" rubi05_01_06Rule003LinearPowerTimesPowerOfLinearInArcsinOfLinearSubstitutionNondegenerate.conditions
      rubi05_01_06Rule003LinearPowerTimesPowerOfLinearInArcsinOfLinearSubstitutionNondegenerate.body rubi05_01_06Rule003LinearPowerTimesPowerOfLinearInArcsinOfLinearSubstitutionNondegenerate.result
      rubi05_01_06Rule003LinearPowerTimesPowerOfLinearInArcsinOfLinearSubstitutionNondegenerate.integrals rubi05_01_06Rule003LinearPowerTimesPowerOfLinearInArcsinOfLinearSubstitutionNondegenerate.substs := by
  intro env hcs t hF
  simp [rubi05_01_06Rule003LinearPowerTimesPowerOfLinearInArcsinOfLinearSubstitutionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  have hn1 := hcs
  have hbbn := ic.eventually_root_defined_and_ne_zero_of_arcsin_affine (r := fun x => 1 + (-(c + d * x) ^ 2)) hbb (Or.inr (by tauto))
    (fun x => by ring)
  have hbbr3 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + (-(c + d * x) ^ 2)) 2 := hbbn.1
  have hbbs3 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + (-(c + d * x) ^ 2)) 2 = 0 ∨ P.powDefined
    (I.root (1 + (-(c + d * x) ^ 2)) 2) (-1) :=
    hbbn.2.mono fun _ h => Or.inl h
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbr32 := ic.root_sq _ hbbr3.self_of_nhds
  have hbbs3u0 := ic.radicand_ne_zero_of_root_ne_zero hbbr3.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs3.self_of_nhds)
  have hbbs30 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs3.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (c + d * t), P.powDefined ((d * e + (-(c * f))) * d⁻¹ + f * x * d⁻¹) m :=
    ((((hasDerivAt_id' (c + d * t)).const_mul _).mul_const _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ (by
      show P.powDefined ((d * e + (-(c * f))) * d⁻¹ + f * (c + d * t) * d⁻¹) m
      have hw := hba.self_of_nhds
      rw [show e + f * t = (d * e + (-(c * f))) * d⁻¹ + f * (c + d * t) * d⁻¹ by field_simp; grind]
        at hw
      exact K.defined_of_eq_add_int (0) hw (by push_cast; ring)))
  have hu2 : ∀ᶠ x in 𝓝 (c + d * t), I.fnDefined UnaryOperation.arcsin x :=
    ic.arcsin_nhds _ hbb.self_of_nhds (by convert hbbs3u0 using 1; ring)
  have hu3 : ∀ᶠ x in 𝓝 (c + d * t), P.powDefined (a + b * I.fn UnaryOperation.arcsin x) n :=
    (((hasDerivAt_fun_comp (f := fun x => x) (ic.hasDerivAt_arcsin (r := 1 + (-(c + d * t) ^ 2)) hbb.self_of_nhds hbbs30
      (by ring)) (hasDerivAt_id' (c + d * t))).const_mul _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ hbc.self_of_nhds)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((hasDerivAt_fun_comp (f := fun v => c + d * v) h1 (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).congr_deriv ?_
  have ha1 : (d * e + (-(c * f))) * d⁻¹ + f * (c + d * t) * d⁻¹ = e + f * t := by
    field_simp
    grind
  simp only [ha1]
  clear hu1 hu2 hu3 hba hbb hbc hbbr3 hbbs3 h1
  generalize P.pow (a + b * I.fn UnaryOperation.arcsin (c + d * t)) n = W1 at *
  generalize I.root (1 + (-(c + d * t) ^ 2)) 2 = z1 at *
  generalize I.fn UnaryOperation.arcsin (c + d * t) = z2 at *
  generalize P.pow (e + f * t) m = W2 at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz3 : a + b * z2 = z3 at *
  field_simp

theorem rubi05_01_06Rule003LinearPowerTimesPowerOfLinearInArcsinOfLinearSubstitutionNondegenerate_holds_real : rubi05_01_06Rule003LinearPowerTimesPowerOfLinearInArcsinOfLinearSubstitutionNondegenerate.HoldsForAllExponents .real :=
  rubi05_01_06Rule003LinearPowerTimesPowerOfLinearInArcsinOfLinearSubstitutionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi05_01_06Rule003LinearPowerTimesPowerOfLinearInArcsinOfLinearSubstitutionNondegenerate_holds_complex : rubi05_01_06Rule003LinearPowerTimesPowerOfLinearInArcsinOfLinearSubstitutionNondegenerate.HoldsForAllExponents .complex :=
  rubi05_01_06Rule003LinearPowerTimesPowerOfLinearInArcsinOfLinearSubstitutionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 5.1.6 #4: rewriting as another integral. -/
theorem rubi05_01_06Rule004LinearPowerTimesPowerOfLinearInArccosOfLinearSubstitutionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) :
    SubstitutionHoldsForAllExponents I P "x" rubi05_01_06Rule004LinearPowerTimesPowerOfLinearInArccosOfLinearSubstitutionNondegenerate.conditions
      rubi05_01_06Rule004LinearPowerTimesPowerOfLinearInArccosOfLinearSubstitutionNondegenerate.body rubi05_01_06Rule004LinearPowerTimesPowerOfLinearInArccosOfLinearSubstitutionNondegenerate.result
      rubi05_01_06Rule004LinearPowerTimesPowerOfLinearInArccosOfLinearSubstitutionNondegenerate.integrals rubi05_01_06Rule004LinearPowerTimesPowerOfLinearInArccosOfLinearSubstitutionNondegenerate.substs := by
  intro env hcs t hF
  simp [rubi05_01_06Rule004LinearPowerTimesPowerOfLinearInArccosOfLinearSubstitutionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  have hn1 := hcs
  have hbbn := ic.eventually_root_defined_and_ne_zero_of_arcsin_affine (r := fun x => 1 + (-(c + d * x) ^ 2))
    (hbb.mono fun x h => (ic.arccos_iff _).1 h) (Or.inr (by tauto)) (fun x => by ring)
  have hbbr3 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + (-(c + d * x) ^ 2)) 2 := hbbn.1
  have hbbs3 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + (-(c + d * x) ^ 2)) 2 = 0 ∨ P.powDefined
    (I.root (1 + (-(c + d * x) ^ 2)) 2) (-1) :=
    hbbn.2.mono fun _ h => Or.inl h
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbr32 := ic.root_sq _ hbbr3.self_of_nhds
  have hbbs3u0 := ic.radicand_ne_zero_of_root_ne_zero hbbr3.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs3.self_of_nhds)
  have hbbs30 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs3.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (c + d * t), P.powDefined ((d * e + (-(c * f))) * d⁻¹ + f * x * d⁻¹) m :=
    ((((hasDerivAt_id' (c + d * t)).const_mul _).mul_const _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ (by
      show P.powDefined ((d * e + (-(c * f))) * d⁻¹ + f * (c + d * t) * d⁻¹) m
      have hw := hba.self_of_nhds
      rw [show e + f * t = (d * e + (-(c * f))) * d⁻¹ + f * (c + d * t) * d⁻¹ by field_simp; grind]
        at hw
      exact K.defined_of_eq_add_int (0) hw (by push_cast; ring)))
  have hu2 : ∀ᶠ x in 𝓝 (c + d * t), I.fnDefined UnaryOperation.arccos x :=
    (ic.arcsin_nhds _ ((ic.arccos_iff _).1 hbb.self_of_nhds)
      (by convert hbbs3u0 using 1; ring)).mono fun _ h => (ic.arccos_iff _).2 h
  have hu3 : ∀ᶠ x in 𝓝 (c + d * t), P.powDefined (a + b * I.fn UnaryOperation.arccos x) n :=
    (((hasDerivAt_fun_comp (f := fun x => x) (ic.hasDerivAt_arccos (r := 1 + (-(c + d * t) ^ 2)) hbb.self_of_nhds hbbs30
      (by ring)) (hasDerivAt_id' (c + d * t))).const_mul _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ hbc.self_of_nhds)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((hasDerivAt_fun_comp (f := fun v => c + d * v) h1 (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).congr_deriv ?_
  have ha1 : (d * e + (-(c * f))) * d⁻¹ + f * (c + d * t) * d⁻¹ = e + f * t := by
    field_simp
    grind
  simp only [ha1]
  clear hu1 hu2 hu3 hba hbb hbc hbbr3 hbbs3 h1
  generalize P.pow (a + b * I.fn UnaryOperation.arccos (c + d * t)) n = W1 at *
  generalize I.root (1 + (-(c + d * t) ^ 2)) 2 = z1 at *
  generalize I.fn UnaryOperation.arccos (c + d * t) = z2 at *
  generalize P.pow (e + f * t) m = W2 at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz3 : a + b * z2 = z3 at *
  field_simp

theorem rubi05_01_06Rule004LinearPowerTimesPowerOfLinearInArccosOfLinearSubstitutionNondegenerate_holds_real : rubi05_01_06Rule004LinearPowerTimesPowerOfLinearInArccosOfLinearSubstitutionNondegenerate.HoldsForAllExponents .real :=
  rubi05_01_06Rule004LinearPowerTimesPowerOfLinearInArccosOfLinearSubstitutionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi05_01_06Rule004LinearPowerTimesPowerOfLinearInArccosOfLinearSubstitutionNondegenerate_holds_complex : rubi05_01_06Rule004LinearPowerTimesPowerOfLinearInArccosOfLinearSubstitutionNondegenerate.HoldsForAllExponents .complex :=
  rubi05_01_06Rule004LinearPowerTimesPowerOfLinearInArccosOfLinearSubstitutionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 5.1.6 #3: rewriting as another integral. -/
theorem rubi05_01_06Rule003LinearPowerTimesPowerOfLinearInArcsinOfLinearSubstitutionConstantCase_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_06Rule003LinearPowerTimesPowerOfLinearInArcsinOfLinearSubstitutionConstantCase.conditions
      rubi05_01_06Rule003LinearPowerTimesPowerOfLinearInArcsinOfLinearSubstitutionConstantCase.body rubi05_01_06Rule003LinearPowerTimesPowerOfLinearInArcsinOfLinearSubstitutionConstantCase.result
      rubi05_01_06Rule003LinearPowerTimesPowerOfLinearInArcsinOfLinearSubstitutionConstantCase.integrals := by
  intro env hcs t hF
  simp [rubi05_01_06Rule003LinearPowerTimesPowerOfLinearInArcsinOfLinearSubstitutionConstantCase, Toolkit.powerOfAPlusBTimesFunction, Toolkit.powerMOfLinearEF, Toolkit.linearExpression,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  have hd00 : d = 0 := by tauto
  simp only [hd00, zero_mul, add_zero] at hF ⊢
  obtain ⟨hba, hbb, hbc⟩ := hF
  have he1 := hcs
  subst he1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbc := hbb.self_of_nhds
  have hbcc := hbc.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (h1.const_mul _).congr_deriv ?_
  clear hba hbb hbc h1
  generalize P.pow (a + b * I.fn UnaryOperation.arcsin c) n = W1 at *
  generalize P.pow (e + f * t) m = W2 at *
  generalize I.fn UnaryOperation.arcsin c = z1 at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz3 : a + b * z1 = z3 at *
  field_simp

theorem rubi05_01_06Rule003LinearPowerTimesPowerOfLinearInArcsinOfLinearSubstitutionConstantCase_holds_real : rubi05_01_06Rule003LinearPowerTimesPowerOfLinearInArcsinOfLinearSubstitutionConstantCase.HoldsForAllExponents .real :=
  rubi05_01_06Rule003LinearPowerTimesPowerOfLinearInArcsinOfLinearSubstitutionConstantCase_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi05_01_06Rule003LinearPowerTimesPowerOfLinearInArcsinOfLinearSubstitutionConstantCase_holds_complex : rubi05_01_06Rule003LinearPowerTimesPowerOfLinearInArcsinOfLinearSubstitutionConstantCase.HoldsForAllExponents .complex :=
  rubi05_01_06Rule003LinearPowerTimesPowerOfLinearInArcsinOfLinearSubstitutionConstantCase_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

/-! Rules whose substitution is `y = a + b x`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi05_01_06Rule005QuadraticPowerTimesPowerOfLinearInArcsinOfLinearSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi05_01_06Rule005QuadraticPowerTimesPowerOfLinearInArcsinOfLinearSubstitution.x rubi05_01_06Rule005QuadraticPowerTimesPowerOfLinearInArcsinOfLinearSubstitution.conditions rubi05_01_06Rule005QuadraticPowerTimesPowerOfLinearInArcsinOfLinearSubstitution.body rubi05_01_06Rule005QuadraticPowerTimesPowerOfLinearInArcsinOfLinearSubstitution.result
      rubi05_01_06Rule005QuadraticPowerTimesPowerOfLinearInArcsinOfLinearSubstitution.integrals rubi05_01_06Rule005QuadraticPowerTimesPowerOfLinearInArcsinOfLinearSubstitution.substs :=
  substitutionHoldsForAllExponents_affine K "c" "d" (fun _ hc => env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i
  := 7) rfl)))
    fun env hc hb v => .app2 _ (.pow (.quadratic_of_affine_substitution K hb (by simp [DefinedWithPowers]) (by
        have h := (hc _ (List.mem_of_getElem? (i := 1) rfl)).2.2
        simp only [evalWithPowers, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, K.pow_ofNat]
          at h
        linear_combination h)
    (by
        have h₁ := (hc _ (List.mem_of_getElem? (i := 0) rfl)).2.2
        have h₂ := (hc _ (List.mem_of_getElem? (i := 1) rfl)).2.2
        simp only [evalWithPowers, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, K.pow_ofNat]
          at h₁ h₂
        refine mul_left_cancel₀ (env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl))) ?_
        simp [evalWithPowers, show rubi05_01_06Rule005QuadraticPowerTimesPowerOfLinearInArcsinOfLinearSubstitution.x = "x" from rfl, -mul_eq_mul_left_iff]
        linear_combination -env "C" * h₁ + (env "A" * env "d" - env "B" * env "c") * h₂))
    (.var rfl) (by decide)) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _ .of_linear_substitution)))
    (.var rfl) (by decide))

theorem rubi05_01_06Rule005QuadraticPowerTimesPowerOfLinearInArcsinOfLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi05_01_06Rule005QuadraticPowerTimesPowerOfLinearInArcsinOfLinearSubstitution .real :=
  rubi05_01_06Rule005QuadraticPowerTimesPowerOfLinearInArcsinOfLinearSubstitution_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi05_01_06Rule005QuadraticPowerTimesPowerOfLinearInArcsinOfLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi05_01_06Rule005QuadraticPowerTimesPowerOfLinearInArcsinOfLinearSubstitution .complex :=
  rubi05_01_06Rule005QuadraticPowerTimesPowerOfLinearInArcsinOfLinearSubstitution_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex

theorem rubi05_01_06Rule006QuadraticPowerTimesPowerOfLinearInArccosOfLinearSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi05_01_06Rule006QuadraticPowerTimesPowerOfLinearInArccosOfLinearSubstitution.x rubi05_01_06Rule006QuadraticPowerTimesPowerOfLinearInArccosOfLinearSubstitution.conditions rubi05_01_06Rule006QuadraticPowerTimesPowerOfLinearInArccosOfLinearSubstitution.body rubi05_01_06Rule006QuadraticPowerTimesPowerOfLinearInArccosOfLinearSubstitution.result
      rubi05_01_06Rule006QuadraticPowerTimesPowerOfLinearInArccosOfLinearSubstitution.integrals rubi05_01_06Rule006QuadraticPowerTimesPowerOfLinearInArccosOfLinearSubstitution.substs :=
  substitutionHoldsForAllExponents_affine K "c" "d" (fun _ hc => env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i
  := 7) rfl)))
    fun env hc hb v => .app2 _ (.pow (.quadratic_of_affine_substitution K hb (by simp [DefinedWithPowers]) (by
        have h := (hc _ (List.mem_of_getElem? (i := 1) rfl)).2.2
        simp only [evalWithPowers, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, K.pow_ofNat]
          at h
        linear_combination h)
    (by
        have h₁ := (hc _ (List.mem_of_getElem? (i := 0) rfl)).2.2
        have h₂ := (hc _ (List.mem_of_getElem? (i := 1) rfl)).2.2
        simp only [evalWithPowers, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, K.pow_ofNat]
          at h₁ h₂
        refine mul_left_cancel₀ (env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl))) ?_
        simp [evalWithPowers, show rubi05_01_06Rule006QuadraticPowerTimesPowerOfLinearInArccosOfLinearSubstitution.x = "x" from rfl, -mul_eq_mul_left_iff]
        linear_combination -env "C" * h₁ + (env "A" * env "d" - env "B" * env "c") * h₂))
    (.var rfl) (by decide)) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _ .of_linear_substitution)))
    (.var rfl) (by decide))

theorem rubi05_01_06Rule006QuadraticPowerTimesPowerOfLinearInArccosOfLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi05_01_06Rule006QuadraticPowerTimesPowerOfLinearInArccosOfLinearSubstitution .real :=
  rubi05_01_06Rule006QuadraticPowerTimesPowerOfLinearInArccosOfLinearSubstitution_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi05_01_06Rule006QuadraticPowerTimesPowerOfLinearInArccosOfLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi05_01_06Rule006QuadraticPowerTimesPowerOfLinearInArccosOfLinearSubstitution .complex :=
  rubi05_01_06Rule006QuadraticPowerTimesPowerOfLinearInArccosOfLinearSubstitution_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex

theorem rubi05_01_06Rule007LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArcsinOfLinearSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi05_01_06Rule007LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArcsinOfLinearSubstitution.x rubi05_01_06Rule007LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArcsinOfLinearSubstitution.conditions rubi05_01_06Rule007LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArcsinOfLinearSubstitution.body rubi05_01_06Rule007LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArcsinOfLinearSubstitution.result
      rubi05_01_06Rule007LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArcsinOfLinearSubstitution.integrals rubi05_01_06Rule007LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArcsinOfLinearSubstitution.substs :=
  substitutionHoldsForAllExponents_affine K "c" "d" (fun _ hc => env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i
  := 9) rfl)))
    fun env hc hb v => .app2 _ (.app2 _ (.pow (.linear_of_affine_substitution K hb) (.var rfl) (by decide)) (.pow
    (.quadratic_of_affine_substitution K hb (by simp [DefinedWithPowers]) (by
        have h := (hc _ (List.mem_of_getElem? (i := 1) rfl)).2.2
        simp only [evalWithPowers, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, K.pow_ofNat]
          at h
        linear_combination h)
    (by
        have h₁ := (hc _ (List.mem_of_getElem? (i := 0) rfl)).2.2
        have h₂ := (hc _ (List.mem_of_getElem? (i := 1) rfl)).2.2
        simp only [evalWithPowers, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, K.pow_ofNat]
          at h₁ h₂
        refine mul_left_cancel₀ (env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 4) rfl))) ?_
        simp [evalWithPowers, show rubi05_01_06Rule007LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArcsinOfLinearSubstitution.x = "x" from rfl, -mul_eq_mul_left_iff]
        linear_combination -env "C" * h₁ + (env "A" * env "d" - env "B" * env "c") * h₂))
    (.var rfl) (by decide))) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _ .of_linear_substitution)))
    (.var rfl) (by decide))

theorem rubi05_01_06Rule007LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArcsinOfLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi05_01_06Rule007LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArcsinOfLinearSubstitution .real :=
  rubi05_01_06Rule007LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArcsinOfLinearSubstitution_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi05_01_06Rule007LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArcsinOfLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi05_01_06Rule007LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArcsinOfLinearSubstitution .complex :=
  rubi05_01_06Rule007LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArcsinOfLinearSubstitution_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex

theorem rubi05_01_06Rule008LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArccosOfLinearSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi05_01_06Rule008LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArccosOfLinearSubstitution.x rubi05_01_06Rule008LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArccosOfLinearSubstitution.conditions rubi05_01_06Rule008LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArccosOfLinearSubstitution.body rubi05_01_06Rule008LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArccosOfLinearSubstitution.result
      rubi05_01_06Rule008LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArccosOfLinearSubstitution.integrals rubi05_01_06Rule008LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArccosOfLinearSubstitution.substs :=
  substitutionHoldsForAllExponents_affine K "c" "d" (fun _ hc => env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i
  := 9) rfl)))
    fun env hc hb v => .app2 _ (.app2 _ (.pow (.linear_of_affine_substitution K hb) (.var rfl) (by decide)) (.pow
    (.quadratic_of_affine_substitution K hb (by simp [DefinedWithPowers]) (by
        have h := (hc _ (List.mem_of_getElem? (i := 1) rfl)).2.2
        simp only [evalWithPowers, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, K.pow_ofNat]
          at h
        linear_combination h)
    (by
        have h₁ := (hc _ (List.mem_of_getElem? (i := 0) rfl)).2.2
        have h₂ := (hc _ (List.mem_of_getElem? (i := 1) rfl)).2.2
        simp only [evalWithPowers, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, K.pow_ofNat]
          at h₁ h₂
        refine mul_left_cancel₀ (env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 4) rfl))) ?_
        simp [evalWithPowers, show rubi05_01_06Rule008LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArccosOfLinearSubstitution.x = "x" from rfl, -mul_eq_mul_left_iff]
        linear_combination -env "C" * h₁ + (env "A" * env "d" - env "B" * env "c") * h₂))
    (.var rfl) (by decide))) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _ .of_linear_substitution)))
    (.var rfl) (by decide))

theorem rubi05_01_06Rule008LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArccosOfLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi05_01_06Rule008LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArccosOfLinearSubstitution .real :=
  rubi05_01_06Rule008LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArccosOfLinearSubstitution_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi05_01_06Rule008LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArccosOfLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi05_01_06Rule008LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArccosOfLinearSubstitution .complex :=
  rubi05_01_06Rule008LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArccosOfLinearSubstitution_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi05_01_06Rule012PowerOfLinearInArcsinOfQuadraticBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_06Rule012PowerOfLinearInArcsinOfQuadraticBinomialReduction.conditions (undefinedAtZerosOf rubi05_01_06Rule012PowerOfLinearInArcsinOfQuadraticBinomialReduction.body rubi05_01_06Rule012PowerOfLinearInArcsinOfQuadraticBinomialReduction.excluded) rubi05_01_06Rule012PowerOfLinearInArcsinOfQuadraticBinomialReduction.result
        rubi05_01_06Rule012PowerOfLinearInArcsinOfQuadraticBinomialReduction.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi05_01_06Rule012PowerOfLinearInArcsinOfQuadraticBinomialReduction) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi05_01_06Rule012PowerOfLinearInArcsinOfQuadraticBinomialReduction, undefinedAtZerosOf, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, zero_div, add_zero,
    IsDifferentiableTerm] at hc hF hN ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨hq1, Ho1, H1, H2, H3⟩ := hc
  obtain ⟨⟨H5, H6⟩, H4⟩ := hF
  have hp1 := L.shift (v := a + b * I.fn .arcsin (c + d * x ^ 2)) (e := n + -1
      * 1) (r := P.pow (a + b * I.fn .arcsin (c + d * x ^ 2)) n * (a + b * I.fn .arcsin (c + d
      * x ^ 2))⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * I.fn .arcsin (c + d
      * x ^ 2)) (e := n + -1) (r := P.pow (a + b * I.fn .arcsin (c + d * x ^ 2)) n * (a + b
      * I.fn .arcsin (c + d * x ^ 2))⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * I.fn .arcsin (c + d * x ^ 2)) (e := n + -1
      * 1 + -1) (r := P.pow (a + b * I.fn .arcsin (c + d * x ^ 2)) n * ((a + b
      * I.fn .arcsin (c + d * x ^ 2)) ^ 2)⁻¹) 1 (-2) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := a + b * I.fn .arcsin (c + d * x ^ 2)) (e := n + -1
      * 2) (r := P.pow (a + b * I.fn .arcsin (c + d * x ^ 2)) n * ((a + b * I.fn .arcsin (c + d
      * x ^ 2)) ^ 2)⁻¹) 1 (-2) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn1 : 1 - (c + d * x ^ 2) ^ 2 ≠ 0 := one_sub_sq_ne_zero_of_arcsin_quadratic ic (a := c) (b := d) (x := x)
      (hN.mono fun v hv => Eq.mp (congrArg (I.fnDefined .arcsin) (by ring)) hv.1.1) H3 H4 (by ring)
  have hn2 : (-1) * 2 * c * d * x ^ 2 - d ^ 2
      * x ^ 4 ≠ 0 := fun h => hn1 (by linear_combination h + (-1) * hq1)
  have hn3 : 2 * c + d * x ^ 2 ≠ 0 := fun h => hn2 (by linear_combination -(d * x ^ 2) * h)
  have hn4 : -2 * c * d * x ^ 2 + -1 * d ^ 2 * x ^ 4 ≠ 0 := by
    rw [show -2 * c * d * x ^ 2 + -1 * d ^ 2 * x ^ 4 = (-1) * d * x ^ 2 * (2 * c + d
        * x ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (pow_ne_zero _ H4)) (hn3)
  refine ⟨⟨H5, hp4.1⟩, ⟨⟨⟨H5, H6⟩, ⟨(Eq.mp (congrArg (I.rootDefined · 2)
      (by linear_combination (-1) * hq1)) (ic.arcsin_root _ H5)), H5, hp1.1⟩, mul_ne_zero (H3)
      (H4)⟩, fun _ => FunctionHasDerivativeAt.arcsin ic H5 hn1 rfl, fun _ => hn4,
      fun _ => FunctionHasDerivativeAt.arcsin ic H5 hn1 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((2 * P.pow (a + b * I.fn .arcsin (c + d * x ^ 2)) n * b * n * (a
      * I.root (1 + -(c + d * x ^ 2) ^ 2) 2 + I.fn .arcsin (c + d * x ^ 2) * b
      * I.root (1 + -(c + d * x ^ 2) ^ 2) 2 + 4 * b * c * n - 4 * b * c + 2 * b * d * n
      * x ^ 2 - 2 * b * d * x ^ 2)) / (I.root (1 + -(c + d * x ^ 2) ^ 2) 2
      * (a + I.fn .arcsin (c + d * x ^ 2) * b) ^ 2 * (2 * c + d * x ^ 2))) (show I.root (-2 * c
      * d * x ^ 2 + -1 * d ^ 2 * x ^ 4) 2 = I.root (1 + -(c + d
      * x ^ 2) ^ 2) 2 from congrArg (I.root · 2) (by linear_combination (1) * hq1)) ?_
  have hs1 := L.root_sq (1 + -(c + d
      * x ^ 2) ^ 2) ((Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (ic.arcsin_root _ H5)))
  refine eq_of_eq_add_mul_sub ((2 * P.pow (a + b * I.fn .arcsin (c + d * x ^ 2)) n * b
      * n) / (I.root (1 + -(c + d * x ^ 2) ^ 2) 2 * (a + I.fn .arcsin (c + d * x ^ 2) * b) * (2
      * c + d * x ^ 2))) hs1 ?_
  refine eq_of_eq_add_mul_sub (((-1) * 2 * P.pow (a + b * I.fn .arcsin (c + d * x ^ 2)) n * b
      * n) / (I.root (1 + -(c + d * x ^ 2) ^ 2) 2 * (a + I.fn .arcsin (c + d * x ^ 2) * b) * (2
      * c + d * x ^ 2))) hq1 ?_
  have hn5 : c + d * x ^ 2 - 1 ≠ 0 := fun h => hn1 (by linear_combination (-c - d * x ^ 2 - 1) * h)
  have hn6 : c + d * x ^ 2 + 1 ≠ 0 := fun h => hn1 (by linear_combination (-c - d * x ^ 2 + 1) * h)
  have hn7 : 1 + -(c + d * x ^ 2) ^ 2 ≠ 0 := by
    rw [show 1 + -(c + d * x ^ 2) ^ 2 = (-1) * (c + d * x ^ 2 - 1) * (c + d * x ^ 2 + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn5)) (hn6)
  have hx1 : I.root (1 + -(c + d
      * x ^ 2) ^ 2) 2 ≠ 0 := (L.root_ne_zero (Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (ic.arcsin_root _ H5)) hn7)
  have hx2 : a + b * I.fn .arcsin (c + d * x ^ 2) ≠ 0 := (L.pow.ne_zero _ _ H6)
  rw [show a + I.fn .arcsin (c + d * x ^ 2) * b = a + b * I.fn .arcsin (c + d * x ^ 2) by ring]
  have hn8 : 2 * c + d * x ^ 2 ≠ 0 := fun h => hn3 (by linear_combination h)
  generalize I.fn .arcsin (c + d * x ^ 2) = X1 at *
  generalize P.pow (a + b * X1) n = X2 at *
  generalize I.root (1 + -(c + d * x ^ 2) ^ 2) 2 = X3 at *
  generalize I.root (-2 * c * d * x ^ 2 + -1 * d ^ 2 * x ^ 4) 2 = X4 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : -2 * c * d * x ^ 2 + -1 * d ^ 2 * x ^ 4 = D2 at *
  generalize eD3 : 2 * c + d * x ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi05_01_06Rule012PowerOfLinearInArcsinOfQuadraticBinomialReduction_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_06Rule012PowerOfLinearInArcsinOfQuadraticBinomialReduction.heads rubi05_01_06Rule012PowerOfLinearInArcsinOfQuadraticBinomialReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_06Rule012PowerOfLinearInArcsinOfQuadraticBinomialReduction.heads], fun E _ =>
    ⟨excludedPointsAreIsolated_x _ _, rubi05_01_06Rule012PowerOfLinearInArcsinOfQuadraticBinomialReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩⟩

theorem rubi05_01_06Rule012PowerOfLinearInArcsinOfQuadraticBinomialReduction_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_06Rule012PowerOfLinearInArcsinOfQuadraticBinomialReduction.heads rubi05_01_06Rule012PowerOfLinearInArcsinOfQuadraticBinomialReduction .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_06Rule012PowerOfLinearInArcsinOfQuadraticBinomialReduction.heads], fun E _ =>
    ⟨excludedPointsAreIsolated_x _ _, rubi05_01_06Rule012PowerOfLinearInArcsinOfQuadraticBinomialReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E)⟩⟩

theorem rubi05_01_06Rule012PowerOfLinearInArcsinOfQuadraticBinomialReductionListCopy_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_06Rule012PowerOfLinearInArcsinOfQuadraticBinomialReductionListCopy.conditions (undefinedAtZerosOf rubi05_01_06Rule012PowerOfLinearInArcsinOfQuadraticBinomialReductionListCopy.body
        rubi05_01_06Rule012PowerOfLinearInArcsinOfQuadraticBinomialReductionListCopy.excluded) rubi05_01_06Rule012PowerOfLinearInArcsinOfQuadraticBinomialReductionListCopy.result rubi05_01_06Rule012PowerOfLinearInArcsinOfQuadraticBinomialReductionListCopy.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi05_01_06Rule012PowerOfLinearInArcsinOfQuadraticBinomialReductionListCopy) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi05_01_06Rule012PowerOfLinearInArcsinOfQuadraticBinomialReductionListCopy, undefinedAtZerosOf, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
    Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, zero_div, add_zero, IsDifferentiableTerm] at hc hF hN ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨hq1, Ho1, H1, H2, H3⟩ := hc
  obtain ⟨⟨H5, H6⟩, H4⟩ := hF
  have hp1 := L.shift (v := a + b * I.fn .arcsin (c + d * x ^ 2)) (e := n + -1
      * 1) (r := P.pow (a + b * I.fn .arcsin (c + d * x ^ 2)) n * (a + b * I.fn .arcsin (c + d
      * x ^ 2))⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * I.fn .arcsin (c + d
      * x ^ 2)) (e := n + -1) (r := P.pow (a + b * I.fn .arcsin (c + d * x ^ 2)) n * (a + b
      * I.fn .arcsin (c + d * x ^ 2))⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * I.fn .arcsin (c + d * x ^ 2)) (e := n + -1
      * 1 + -1) (r := P.pow (a + b * I.fn .arcsin (c + d * x ^ 2)) n * ((a + b
      * I.fn .arcsin (c + d * x ^ 2)) ^ 2)⁻¹) 1 (-2) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := a + b * I.fn .arcsin (c + d * x ^ 2)) (e := n + -1
      * 2) (r := P.pow (a + b * I.fn .arcsin (c + d * x ^ 2)) n * ((a + b * I.fn .arcsin (c + d
      * x ^ 2)) ^ 2)⁻¹) 1 (-2) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn1 : 1 - (c + d * x ^ 2) ^ 2 ≠ 0 := one_sub_sq_ne_zero_of_arcsin_quadratic ic (a := c) (b := d) (x := x)
      (hN.mono fun v hv => Eq.mp (congrArg (I.fnDefined .arcsin) (by ring)) hv.1.1) H3 H4 (by ring)
  have hn2 : (-1) * 2 * c * d * x ^ 2 - d ^ 2
      * x ^ 4 ≠ 0 := fun h => hn1 (by linear_combination h + (-1) * hq1)
  have hn3 : 2 * c + d * x ^ 2 ≠ 0 := fun h => hn2 (by linear_combination -(d * x ^ 2) * h)
  have hn4 : -2 * c * d * x ^ 2 + -1 * d ^ 2 * x ^ 4 ≠ 0 := by
    rw [show -2 * c * d * x ^ 2 + -1 * d ^ 2 * x ^ 4 = (-1) * d * x ^ 2 * (2 * c + d
        * x ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (pow_ne_zero _ H4)) (hn3)
  refine ⟨⟨H5, hp4.1⟩, ⟨⟨⟨H5, H6⟩, ⟨(Eq.mp (congrArg (I.rootDefined · 2)
      (by linear_combination (-1) * hq1)) (ic.arcsin_root _ H5)), H5, hp1.1⟩, mul_ne_zero (H3)
      (H4)⟩, fun _ => FunctionHasDerivativeAt.arcsin ic H5 hn1 rfl, fun _ => hn4,
      fun _ => FunctionHasDerivativeAt.arcsin ic H5 hn1 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((2 * P.pow (a + b * I.fn .arcsin (c + d * x ^ 2)) n * b * n * (a
      * I.root (1 + -(c + d * x ^ 2) ^ 2) 2 + I.fn .arcsin (c + d * x ^ 2) * b
      * I.root (1 + -(c + d * x ^ 2) ^ 2) 2 + 4 * b * c * n - 4 * b * c + 2 * b * d * n
      * x ^ 2 - 2 * b * d * x ^ 2)) / (I.root (1 + -(c + d * x ^ 2) ^ 2) 2
      * (a + I.fn .arcsin (c + d * x ^ 2) * b) ^ 2 * (2 * c + d * x ^ 2))) (show I.root (-2 * c
      * d * x ^ 2 + -1 * d ^ 2 * x ^ 4) 2 = I.root (1 + -(c + d
      * x ^ 2) ^ 2) 2 from congrArg (I.root · 2) (by linear_combination (1) * hq1)) ?_
  have hs1 := L.root_sq (1 + -(c + d
      * x ^ 2) ^ 2) ((Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (ic.arcsin_root _ H5)))
  refine eq_of_eq_add_mul_sub ((2 * P.pow (a + b * I.fn .arcsin (c + d * x ^ 2)) n * b
      * n) / (I.root (1 + -(c + d * x ^ 2) ^ 2) 2 * (a + I.fn .arcsin (c + d * x ^ 2) * b) * (2
      * c + d * x ^ 2))) hs1 ?_
  refine eq_of_eq_add_mul_sub (((-1) * 2 * P.pow (a + b * I.fn .arcsin (c + d * x ^ 2)) n * b
      * n) / (I.root (1 + -(c + d * x ^ 2) ^ 2) 2 * (a + I.fn .arcsin (c + d * x ^ 2) * b) * (2
      * c + d * x ^ 2))) hq1 ?_
  have hn5 : c + d * x ^ 2 - 1 ≠ 0 := fun h => hn1 (by linear_combination (-c - d * x ^ 2 - 1) * h)
  have hn6 : c + d * x ^ 2 + 1 ≠ 0 := fun h => hn1 (by linear_combination (-c - d * x ^ 2 + 1) * h)
  have hn7 : 1 + -(c + d * x ^ 2) ^ 2 ≠ 0 := by
    rw [show 1 + -(c + d * x ^ 2) ^ 2 = (-1) * (c + d * x ^ 2 - 1) * (c + d * x ^ 2 + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn5)) (hn6)
  have hx1 : I.root (1 + -(c + d
      * x ^ 2) ^ 2) 2 ≠ 0 := (L.root_ne_zero (Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (ic.arcsin_root _ H5)) hn7)
  have hx2 : a + b * I.fn .arcsin (c + d * x ^ 2) ≠ 0 := (L.pow.ne_zero _ _ H6)
  rw [show a + I.fn .arcsin (c + d * x ^ 2) * b = a + b * I.fn .arcsin (c + d * x ^ 2) by ring]
  have hn8 : 2 * c + d * x ^ 2 ≠ 0 := fun h => hn3 (by linear_combination h)
  generalize I.fn .arcsin (c + d * x ^ 2) = X1 at *
  generalize P.pow (a + b * X1) n = X2 at *
  generalize I.root (1 + -(c + d * x ^ 2) ^ 2) 2 = X3 at *
  generalize I.root (-2 * c * d * x ^ 2 + -1 * d ^ 2 * x ^ 4) 2 = X4 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : -2 * c * d * x ^ 2 + -1 * d ^ 2 * x ^ 4 = D2 at *
  generalize eD3 : 2 * c + d * x ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi05_01_06Rule012PowerOfLinearInArcsinOfQuadraticBinomialReductionListCopy_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_06Rule012PowerOfLinearInArcsinOfQuadraticBinomialReductionListCopy.heads rubi05_01_06Rule012PowerOfLinearInArcsinOfQuadraticBinomialReductionListCopy .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_06Rule012PowerOfLinearInArcsinOfQuadraticBinomialReductionListCopy.heads], fun E _ =>
    ⟨excludedPointsAreIsolated_x _ _, rubi05_01_06Rule012PowerOfLinearInArcsinOfQuadraticBinomialReductionListCopy_holds_of_laws (InterpretationLaws.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩⟩

theorem rubi05_01_06Rule012PowerOfLinearInArcsinOfQuadraticBinomialReductionListCopy_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_06Rule012PowerOfLinearInArcsinOfQuadraticBinomialReductionListCopy.heads rubi05_01_06Rule012PowerOfLinearInArcsinOfQuadraticBinomialReductionListCopy .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_06Rule012PowerOfLinearInArcsinOfQuadraticBinomialReductionListCopy.heads], fun E _ =>
    ⟨excludedPointsAreIsolated_x _ _,
        rubi05_01_06Rule012PowerOfLinearInArcsinOfQuadraticBinomialReductionListCopy_holds_of_laws (InterpretationLaws.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E)⟩⟩

theorem rubi05_01_06Rule013PowerOfLinearInArccosOfQuadraticBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_06Rule013PowerOfLinearInArccosOfQuadraticBinomialReduction.conditions (undefinedAtZerosOf rubi05_01_06Rule013PowerOfLinearInArccosOfQuadraticBinomialReduction.body rubi05_01_06Rule013PowerOfLinearInArccosOfQuadraticBinomialReduction.excluded) rubi05_01_06Rule013PowerOfLinearInArccosOfQuadraticBinomialReduction.result
        rubi05_01_06Rule013PowerOfLinearInArccosOfQuadraticBinomialReduction.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi05_01_06Rule013PowerOfLinearInArccosOfQuadraticBinomialReduction) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi05_01_06Rule013PowerOfLinearInArccosOfQuadraticBinomialReduction, undefinedAtZerosOf, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, zero_div, add_zero,
    IsDifferentiableTerm] at hc hF hN ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨hq1, Ho1, H1, H2, H3⟩ := hc
  obtain ⟨⟨H5, H6⟩, H4⟩ := hF
  have hp1 := L.shift (v := a + b * I.fn .arccos (c + d * x ^ 2)) (e := n + -1
      * 1) (r := P.pow (a + b * I.fn .arccos (c + d * x ^ 2)) n * (a + b * I.fn .arccos (c + d
      * x ^ 2))⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * I.fn .arccos (c + d
      * x ^ 2)) (e := n + -1) (r := P.pow (a + b * I.fn .arccos (c + d * x ^ 2)) n * (a + b
      * I.fn .arccos (c + d * x ^ 2))⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * I.fn .arccos (c + d * x ^ 2)) (e := n + -1
      * 1 + -1) (r := P.pow (a + b * I.fn .arccos (c + d * x ^ 2)) n * ((a + b
      * I.fn .arccos (c + d * x ^ 2)) ^ 2)⁻¹) 1 (-2) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := a + b * I.fn .arccos (c + d * x ^ 2)) (e := n + -1
      * 2) (r := P.pow (a + b * I.fn .arccos (c + d * x ^ 2)) n * ((a + b * I.fn .arccos (c + d
      * x ^ 2)) ^ 2)⁻¹) 1 (-2) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn1 : 1 - (c + d * x ^ 2) ^ 2 ≠ 0 := one_sub_sq_ne_zero_of_arccos_quadratic ic (a := c) (b := d) (x := x)
      (hN.mono fun v hv => Eq.mp (congrArg (I.fnDefined .arccos) (by ring)) hv.1.1) H3 H4 (by ring)
  have hn2 : (-1) * 2 * c * d * x ^ 2 - d ^ 2
      * x ^ 4 ≠ 0 := fun h => hn1 (by linear_combination h + (-1) * hq1)
  have hn3 : 2 * c + d * x ^ 2 ≠ 0 := fun h => hn2 (by linear_combination -(d * x ^ 2) * h)
  have hn4 : -2 * c * d * x ^ 2 + -1 * d ^ 2 * x ^ 4 ≠ 0 := by
    rw [show -2 * c * d * x ^ 2 + -1 * d ^ 2 * x ^ 4 = (-1) * d * x ^ 2 * (2 * c + d
        * x ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (pow_ne_zero _ H4)) (hn3)
  refine ⟨⟨H5, hp4.1⟩, ⟨⟨⟨H5, H6⟩, ⟨(Eq.mp (congrArg (I.rootDefined · 2)
      (by linear_combination (-1) * hq1)) (ic.arcsin_root _ ((ic.arccos_iff _).1 H5))), H5, hp1.1⟩,
      mul_ne_zero (H3) (H4)⟩, fun _ => FunctionHasDerivativeAt.arccos ic H5 hn1 rfl, fun _ => hn4,
      fun _ => FunctionHasDerivativeAt.arccos ic H5 hn1 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((2 * P.pow (a + b * I.fn .arccos (c + d * x ^ 2)) n * b * n * (-(a
      * I.root (1 + -(c + d * x ^ 2) ^ 2) 2) - I.fn .arccos (c + d * x ^ 2) * b
      * I.root (1 + -(c + d * x ^ 2) ^ 2) 2 + 4 * b * c * n - 4 * b * c + 2 * b * d * n
      * x ^ 2 - 2 * b * d * x ^ 2)) / (I.root (1 + -(c + d * x ^ 2) ^ 2) 2
      * (a + I.fn .arccos (c + d * x ^ 2) * b) ^ 2 * (2 * c + d * x ^ 2))) (show I.root (-2 * c
      * d * x ^ 2 + -1 * d ^ 2 * x ^ 4) 2 = I.root (1 + -(c + d
      * x ^ 2) ^ 2) 2 from congrArg (I.root · 2) (by linear_combination (1) * hq1)) ?_
  have hs1 := L.root_sq (1 + -(c + d
      * x ^ 2) ^ 2) ((Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (ic.arcsin_root _
          ((ic.arccos_iff _).1 H5))))
  refine eq_of_eq_add_mul_sub (((-1) * 2 * P.pow (a + b * I.fn .arccos (c + d * x ^ 2)) n * b
      * n) / (I.root (1 + -(c + d * x ^ 2) ^ 2) 2 * (a + I.fn .arccos (c + d * x ^ 2) * b) * (2
      * c + d * x ^ 2))) hs1 ?_
  refine eq_of_eq_add_mul_sub ((2 * P.pow (a + b * I.fn .arccos (c + d * x ^ 2)) n * b
      * n) / (I.root (1 + -(c + d * x ^ 2) ^ 2) 2 * (a + I.fn .arccos (c + d * x ^ 2) * b) * (2
      * c + d * x ^ 2))) hq1 ?_
  have hn5 : c + d * x ^ 2 - 1 ≠ 0 := fun h => hn1 (by linear_combination (-c - d * x ^ 2 - 1) * h)
  have hn6 : c + d * x ^ 2 + 1 ≠ 0 := fun h => hn1 (by linear_combination (-c - d * x ^ 2 + 1) * h)
  have hn7 : 1 + -(c + d * x ^ 2) ^ 2 ≠ 0 := by
    rw [show 1 + -(c + d * x ^ 2) ^ 2 = (-1) * (c + d * x ^ 2 - 1) * (c + d * x ^ 2 + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn5)) (hn6)
  have hx1 : I.root (1 + -(c + d
      * x ^ 2) ^ 2) 2 ≠ 0 := (L.root_ne_zero (Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (ic.arcsin_root _ ((ic.arccos_iff _).1 H5))) hn7)
  have hx2 : a + b * I.fn .arccos (c + d * x ^ 2) ≠ 0 := (L.pow.ne_zero _ _ H6)
  rw [show a + I.fn .arccos (c + d * x ^ 2) * b = a + b * I.fn .arccos (c + d * x ^ 2) by ring]
  have hn8 : 2 * c + d * x ^ 2 ≠ 0 := fun h => hn3 (by linear_combination h)
  generalize I.fn .arccos (c + d * x ^ 2) = X1 at *
  generalize P.pow (a + b * X1) n = X2 at *
  generalize I.root (1 + -(c + d * x ^ 2) ^ 2) 2 = X3 at *
  generalize I.root (-2 * c * d * x ^ 2 + -1 * d ^ 2 * x ^ 4) 2 = X4 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : -2 * c * d * x ^ 2 + -1 * d ^ 2 * x ^ 4 = D2 at *
  generalize eD3 : 2 * c + d * x ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi05_01_06Rule013PowerOfLinearInArccosOfQuadraticBinomialReduction_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_06Rule013PowerOfLinearInArccosOfQuadraticBinomialReduction.heads rubi05_01_06Rule013PowerOfLinearInArccosOfQuadraticBinomialReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_06Rule013PowerOfLinearInArccosOfQuadraticBinomialReduction.heads], fun E _ =>
    ⟨excludedPointsAreIsolated_x _ _, rubi05_01_06Rule013PowerOfLinearInArccosOfQuadraticBinomialReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩⟩

theorem rubi05_01_06Rule013PowerOfLinearInArccosOfQuadraticBinomialReduction_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_06Rule013PowerOfLinearInArccosOfQuadraticBinomialReduction.heads rubi05_01_06Rule013PowerOfLinearInArccosOfQuadraticBinomialReduction .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_06Rule013PowerOfLinearInArccosOfQuadraticBinomialReduction.heads], fun E _ =>
    ⟨excludedPointsAreIsolated_x _ _, rubi05_01_06Rule013PowerOfLinearInArccosOfQuadraticBinomialReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E)⟩⟩

theorem rubi05_01_06Rule013PowerOfLinearInArccosOfQuadraticBinomialReductionListCopy_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_06Rule013PowerOfLinearInArccosOfQuadraticBinomialReductionListCopy.conditions (undefinedAtZerosOf rubi05_01_06Rule013PowerOfLinearInArccosOfQuadraticBinomialReductionListCopy.body
        rubi05_01_06Rule013PowerOfLinearInArccosOfQuadraticBinomialReductionListCopy.excluded) rubi05_01_06Rule013PowerOfLinearInArccosOfQuadraticBinomialReductionListCopy.result rubi05_01_06Rule013PowerOfLinearInArccosOfQuadraticBinomialReductionListCopy.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi05_01_06Rule013PowerOfLinearInArccosOfQuadraticBinomialReductionListCopy) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi05_01_06Rule013PowerOfLinearInArccosOfQuadraticBinomialReductionListCopy, undefinedAtZerosOf, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
    Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, zero_div, add_zero, IsDifferentiableTerm] at hc hF hN ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨hq1, Ho1, H1, H2, H3⟩ := hc
  obtain ⟨⟨H5, H6⟩, H4⟩ := hF
  have hp1 := L.shift (v := a + b * I.fn .arccos (c + d * x ^ 2)) (e := n + -1
      * 1) (r := P.pow (a + b * I.fn .arccos (c + d * x ^ 2)) n * (a + b * I.fn .arccos (c + d
      * x ^ 2))⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * I.fn .arccos (c + d
      * x ^ 2)) (e := n + -1) (r := P.pow (a + b * I.fn .arccos (c + d * x ^ 2)) n * (a + b
      * I.fn .arccos (c + d * x ^ 2))⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * I.fn .arccos (c + d * x ^ 2)) (e := n + -1
      * 1 + -1) (r := P.pow (a + b * I.fn .arccos (c + d * x ^ 2)) n * ((a + b
      * I.fn .arccos (c + d * x ^ 2)) ^ 2)⁻¹) 1 (-2) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := a + b * I.fn .arccos (c + d * x ^ 2)) (e := n + -1
      * 2) (r := P.pow (a + b * I.fn .arccos (c + d * x ^ 2)) n * ((a + b * I.fn .arccos (c + d
      * x ^ 2)) ^ 2)⁻¹) 1 (-2) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn1 : 1 - (c + d * x ^ 2) ^ 2 ≠ 0 := one_sub_sq_ne_zero_of_arccos_quadratic ic (a := c) (b := d) (x := x)
      (hN.mono fun v hv => Eq.mp (congrArg (I.fnDefined .arccos) (by ring)) hv.1.1) H3 H4 (by ring)
  have hn2 : (-1) * 2 * c * d * x ^ 2 - d ^ 2
      * x ^ 4 ≠ 0 := fun h => hn1 (by linear_combination h + (-1) * hq1)
  have hn3 : 2 * c + d * x ^ 2 ≠ 0 := fun h => hn2 (by linear_combination -(d * x ^ 2) * h)
  have hn4 : -2 * c * d * x ^ 2 + -1 * d ^ 2 * x ^ 4 ≠ 0 := by
    rw [show -2 * c * d * x ^ 2 + -1 * d ^ 2 * x ^ 4 = (-1) * d * x ^ 2 * (2 * c + d
        * x ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (pow_ne_zero _ H4)) (hn3)
  refine ⟨⟨H5, hp4.1⟩, ⟨⟨⟨H5, H6⟩, ⟨(Eq.mp (congrArg (I.rootDefined · 2)
      (by linear_combination (-1) * hq1)) (ic.arcsin_root _ ((ic.arccos_iff _).1 H5))), H5, hp1.1⟩,
      mul_ne_zero (H3) (H4)⟩, fun _ => FunctionHasDerivativeAt.arccos ic H5 hn1 rfl, fun _ => hn4,
      fun _ => FunctionHasDerivativeAt.arccos ic H5 hn1 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((2 * P.pow (a + b * I.fn .arccos (c + d * x ^ 2)) n * b * n * (-(a
      * I.root (1 + -(c + d * x ^ 2) ^ 2) 2) - I.fn .arccos (c + d * x ^ 2) * b
      * I.root (1 + -(c + d * x ^ 2) ^ 2) 2 + 4 * b * c * n - 4 * b * c + 2 * b * d * n
      * x ^ 2 - 2 * b * d * x ^ 2)) / (I.root (1 + -(c + d * x ^ 2) ^ 2) 2
      * (a + I.fn .arccos (c + d * x ^ 2) * b) ^ 2 * (2 * c + d * x ^ 2))) (show I.root (-2 * c
      * d * x ^ 2 + -1 * d ^ 2 * x ^ 4) 2 = I.root (1 + -(c + d
      * x ^ 2) ^ 2) 2 from congrArg (I.root · 2) (by linear_combination (1) * hq1)) ?_
  have hs1 := L.root_sq (1 + -(c + d
      * x ^ 2) ^ 2) ((Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (ic.arcsin_root _
          ((ic.arccos_iff _).1 H5))))
  refine eq_of_eq_add_mul_sub (((-1) * 2 * P.pow (a + b * I.fn .arccos (c + d * x ^ 2)) n * b
      * n) / (I.root (1 + -(c + d * x ^ 2) ^ 2) 2 * (a + I.fn .arccos (c + d * x ^ 2) * b) * (2
      * c + d * x ^ 2))) hs1 ?_
  refine eq_of_eq_add_mul_sub ((2 * P.pow (a + b * I.fn .arccos (c + d * x ^ 2)) n * b
      * n) / (I.root (1 + -(c + d * x ^ 2) ^ 2) 2 * (a + I.fn .arccos (c + d * x ^ 2) * b) * (2
      * c + d * x ^ 2))) hq1 ?_
  have hn5 : c + d * x ^ 2 - 1 ≠ 0 := fun h => hn1 (by linear_combination (-c - d * x ^ 2 - 1) * h)
  have hn6 : c + d * x ^ 2 + 1 ≠ 0 := fun h => hn1 (by linear_combination (-c - d * x ^ 2 + 1) * h)
  have hn7 : 1 + -(c + d * x ^ 2) ^ 2 ≠ 0 := by
    rw [show 1 + -(c + d * x ^ 2) ^ 2 = (-1) * (c + d * x ^ 2 - 1) * (c + d * x ^ 2 + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn5)) (hn6)
  have hx1 : I.root (1 + -(c + d
      * x ^ 2) ^ 2) 2 ≠ 0 := (L.root_ne_zero (Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (ic.arcsin_root _ ((ic.arccos_iff _).1 H5))) hn7)
  have hx2 : a + b * I.fn .arccos (c + d * x ^ 2) ≠ 0 := (L.pow.ne_zero _ _ H6)
  rw [show a + I.fn .arccos (c + d * x ^ 2) * b = a + b * I.fn .arccos (c + d * x ^ 2) by ring]
  have hn8 : 2 * c + d * x ^ 2 ≠ 0 := fun h => hn3 (by linear_combination h)
  generalize I.fn .arccos (c + d * x ^ 2) = X1 at *
  generalize P.pow (a + b * X1) n = X2 at *
  generalize I.root (1 + -(c + d * x ^ 2) ^ 2) 2 = X3 at *
  generalize I.root (-2 * c * d * x ^ 2 + -1 * d ^ 2 * x ^ 4) 2 = X4 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : -2 * c * d * x ^ 2 + -1 * d ^ 2 * x ^ 4 = D2 at *
  generalize eD3 : 2 * c + d * x ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi05_01_06Rule013PowerOfLinearInArccosOfQuadraticBinomialReductionListCopy_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_06Rule013PowerOfLinearInArccosOfQuadraticBinomialReductionListCopy.heads rubi05_01_06Rule013PowerOfLinearInArccosOfQuadraticBinomialReductionListCopy .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_06Rule013PowerOfLinearInArccosOfQuadraticBinomialReductionListCopy.heads], fun E _ =>
    ⟨excludedPointsAreIsolated_x _ _, rubi05_01_06Rule013PowerOfLinearInArccosOfQuadraticBinomialReductionListCopy_holds_of_laws (InterpretationLaws.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩⟩

theorem rubi05_01_06Rule013PowerOfLinearInArccosOfQuadraticBinomialReductionListCopy_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_06Rule013PowerOfLinearInArccosOfQuadraticBinomialReductionListCopy.heads rubi05_01_06Rule013PowerOfLinearInArccosOfQuadraticBinomialReductionListCopy .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_06Rule013PowerOfLinearInArccosOfQuadraticBinomialReductionListCopy.heads], fun E _ =>
    ⟨excludedPointsAreIsolated_x _ _,
        rubi05_01_06Rule013PowerOfLinearInArccosOfQuadraticBinomialReductionListCopy_holds_of_laws (InterpretationLaws.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E)⟩⟩

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi05_01_06Rule001PowerOfLinearInArcsinOfLinearSubstitution_holds_complex_integer_exponents : rubi05_01_06Rule001PowerOfLinearInArcsinOfLinearSubstitution.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi05_01_06Rule001PowerOfLinearInArcsinOfLinearSubstitutionNondegenerate) rfl []
    (by simp [rubi05_01_06Rule001PowerOfLinearInArcsinOfLinearSubstitution, rubi05_01_06Rule001PowerOfLinearInArcsinOfLinearSubstitutionNondegenerate]) (by simp)
    rubi05_01_06Rule001PowerOfLinearInArcsinOfLinearSubstitutionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi05_01_06Rule001PowerOfLinearInArcsinOfLinearSubstitution_holds_complex : rubi05_01_06Rule001PowerOfLinearInArcsinOfLinearSubstitution.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi05_01_06Rule001PowerOfLinearInArcsinOfLinearSubstitutionNondegenerate) rfl []
    (by simp [rubi05_01_06Rule001PowerOfLinearInArcsinOfLinearSubstitution, rubi05_01_06Rule001PowerOfLinearInArcsinOfLinearSubstitutionNondegenerate]) (by simp)
    rubi05_01_06Rule001PowerOfLinearInArcsinOfLinearSubstitutionNondegenerate_holds_complex

theorem OSR.Rubi.rubi05_01_06Rule001PowerOfLinearInArcsinOfLinearSubstitution_holds_real : rubi05_01_06Rule001PowerOfLinearInArcsinOfLinearSubstitution.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi05_01_06Rule001PowerOfLinearInArcsinOfLinearSubstitutionNondegenerate) rfl []
    (by simp [rubi05_01_06Rule001PowerOfLinearInArcsinOfLinearSubstitution, rubi05_01_06Rule001PowerOfLinearInArcsinOfLinearSubstitutionNondegenerate]) (by simp)
    rubi05_01_06Rule001PowerOfLinearInArcsinOfLinearSubstitutionNondegenerate_holds_real

theorem OSR.Rubi.rubi05_01_06Rule001PowerOfLinearInArcsinOfLinearSubstitution_holds_real_integer_exponents : rubi05_01_06Rule001PowerOfLinearInArcsinOfLinearSubstitution.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi05_01_06Rule001PowerOfLinearInArcsinOfLinearSubstitutionNondegenerate) rfl []
    (by simp [rubi05_01_06Rule001PowerOfLinearInArcsinOfLinearSubstitution, rubi05_01_06Rule001PowerOfLinearInArcsinOfLinearSubstitutionNondegenerate]) (by simp)
    rubi05_01_06Rule001PowerOfLinearInArcsinOfLinearSubstitutionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi05_01_06Rule002PowerOfLinearInArccosOfLinearSubstitution_holds_complex_integer_exponents : rubi05_01_06Rule002PowerOfLinearInArccosOfLinearSubstitution.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi05_01_06Rule002PowerOfLinearInArccosOfLinearSubstitutionNondegenerate) rfl []
    (by simp [rubi05_01_06Rule002PowerOfLinearInArccosOfLinearSubstitution, rubi05_01_06Rule002PowerOfLinearInArccosOfLinearSubstitutionNondegenerate]) (by simp)
    rubi05_01_06Rule002PowerOfLinearInArccosOfLinearSubstitutionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi05_01_06Rule002PowerOfLinearInArccosOfLinearSubstitution_holds_complex : rubi05_01_06Rule002PowerOfLinearInArccosOfLinearSubstitution.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi05_01_06Rule002PowerOfLinearInArccosOfLinearSubstitutionNondegenerate) rfl []
    (by simp [rubi05_01_06Rule002PowerOfLinearInArccosOfLinearSubstitution, rubi05_01_06Rule002PowerOfLinearInArccosOfLinearSubstitutionNondegenerate]) (by simp)
    rubi05_01_06Rule002PowerOfLinearInArccosOfLinearSubstitutionNondegenerate_holds_complex

theorem OSR.Rubi.rubi05_01_06Rule002PowerOfLinearInArccosOfLinearSubstitution_holds_real : rubi05_01_06Rule002PowerOfLinearInArccosOfLinearSubstitution.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi05_01_06Rule002PowerOfLinearInArccosOfLinearSubstitutionNondegenerate) rfl []
    (by simp [rubi05_01_06Rule002PowerOfLinearInArccosOfLinearSubstitution, rubi05_01_06Rule002PowerOfLinearInArccosOfLinearSubstitutionNondegenerate]) (by simp)
    rubi05_01_06Rule002PowerOfLinearInArccosOfLinearSubstitutionNondegenerate_holds_real

theorem OSR.Rubi.rubi05_01_06Rule002PowerOfLinearInArccosOfLinearSubstitution_holds_real_integer_exponents : rubi05_01_06Rule002PowerOfLinearInArccosOfLinearSubstitution.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi05_01_06Rule002PowerOfLinearInArccosOfLinearSubstitutionNondegenerate) rfl []
    (by simp [rubi05_01_06Rule002PowerOfLinearInArccosOfLinearSubstitution, rubi05_01_06Rule002PowerOfLinearInArccosOfLinearSubstitutionNondegenerate]) (by simp)
    rubi05_01_06Rule002PowerOfLinearInArccosOfLinearSubstitutionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi05_01_06Rule003LinearPowerTimesPowerOfLinearInArcsinOfLinearSubstitution_holds_complex_integer_exponents : rubi05_01_06Rule003LinearPowerTimesPowerOfLinearInArcsinOfLinearSubstitution.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi05_01_06Rule003LinearPowerTimesPowerOfLinearInArcsinOfLinearSubstitutionNondegenerate) rfl []
    (by simp [rubi05_01_06Rule003LinearPowerTimesPowerOfLinearInArcsinOfLinearSubstitution, rubi05_01_06Rule003LinearPowerTimesPowerOfLinearInArcsinOfLinearSubstitutionNondegenerate]) (by simp)
    rubi05_01_06Rule003LinearPowerTimesPowerOfLinearInArcsinOfLinearSubstitutionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi05_01_06Rule003LinearPowerTimesPowerOfLinearInArcsinOfLinearSubstitution_holds_complex : rubi05_01_06Rule003LinearPowerTimesPowerOfLinearInArcsinOfLinearSubstitution.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi05_01_06Rule003LinearPowerTimesPowerOfLinearInArcsinOfLinearSubstitutionNondegenerate) rfl []
    (by simp [rubi05_01_06Rule003LinearPowerTimesPowerOfLinearInArcsinOfLinearSubstitution, rubi05_01_06Rule003LinearPowerTimesPowerOfLinearInArcsinOfLinearSubstitutionNondegenerate]) (by simp)
    rubi05_01_06Rule003LinearPowerTimesPowerOfLinearInArcsinOfLinearSubstitutionNondegenerate_holds_complex

theorem OSR.Rubi.rubi05_01_06Rule003LinearPowerTimesPowerOfLinearInArcsinOfLinearSubstitution_holds_real : rubi05_01_06Rule003LinearPowerTimesPowerOfLinearInArcsinOfLinearSubstitution.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi05_01_06Rule003LinearPowerTimesPowerOfLinearInArcsinOfLinearSubstitutionNondegenerate) rfl []
    (by simp [rubi05_01_06Rule003LinearPowerTimesPowerOfLinearInArcsinOfLinearSubstitution, rubi05_01_06Rule003LinearPowerTimesPowerOfLinearInArcsinOfLinearSubstitutionNondegenerate]) (by simp)
    rubi05_01_06Rule003LinearPowerTimesPowerOfLinearInArcsinOfLinearSubstitutionNondegenerate_holds_real

theorem OSR.Rubi.rubi05_01_06Rule003LinearPowerTimesPowerOfLinearInArcsinOfLinearSubstitution_holds_real_integer_exponents : rubi05_01_06Rule003LinearPowerTimesPowerOfLinearInArcsinOfLinearSubstitution.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi05_01_06Rule003LinearPowerTimesPowerOfLinearInArcsinOfLinearSubstitutionNondegenerate) rfl []
    (by simp [rubi05_01_06Rule003LinearPowerTimesPowerOfLinearInArcsinOfLinearSubstitution, rubi05_01_06Rule003LinearPowerTimesPowerOfLinearInArcsinOfLinearSubstitutionNondegenerate]) (by simp)
    rubi05_01_06Rule003LinearPowerTimesPowerOfLinearInArcsinOfLinearSubstitutionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi05_01_06Rule004LinearPowerTimesPowerOfLinearInArccosOfLinearSubstitution_holds_complex_integer_exponents : rubi05_01_06Rule004LinearPowerTimesPowerOfLinearInArccosOfLinearSubstitution.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi05_01_06Rule004LinearPowerTimesPowerOfLinearInArccosOfLinearSubstitutionNondegenerate) rfl []
    (by simp [rubi05_01_06Rule004LinearPowerTimesPowerOfLinearInArccosOfLinearSubstitution, rubi05_01_06Rule004LinearPowerTimesPowerOfLinearInArccosOfLinearSubstitutionNondegenerate]) (by simp)
    rubi05_01_06Rule004LinearPowerTimesPowerOfLinearInArccosOfLinearSubstitutionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi05_01_06Rule004LinearPowerTimesPowerOfLinearInArccosOfLinearSubstitution_holds_complex : rubi05_01_06Rule004LinearPowerTimesPowerOfLinearInArccosOfLinearSubstitution.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi05_01_06Rule004LinearPowerTimesPowerOfLinearInArccosOfLinearSubstitutionNondegenerate) rfl []
    (by simp [rubi05_01_06Rule004LinearPowerTimesPowerOfLinearInArccosOfLinearSubstitution, rubi05_01_06Rule004LinearPowerTimesPowerOfLinearInArccosOfLinearSubstitutionNondegenerate]) (by simp)
    rubi05_01_06Rule004LinearPowerTimesPowerOfLinearInArccosOfLinearSubstitutionNondegenerate_holds_complex

theorem OSR.Rubi.rubi05_01_06Rule004LinearPowerTimesPowerOfLinearInArccosOfLinearSubstitution_holds_real : rubi05_01_06Rule004LinearPowerTimesPowerOfLinearInArccosOfLinearSubstitution.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi05_01_06Rule004LinearPowerTimesPowerOfLinearInArccosOfLinearSubstitutionNondegenerate) rfl []
    (by simp [rubi05_01_06Rule004LinearPowerTimesPowerOfLinearInArccosOfLinearSubstitution, rubi05_01_06Rule004LinearPowerTimesPowerOfLinearInArccosOfLinearSubstitutionNondegenerate]) (by simp)
    rubi05_01_06Rule004LinearPowerTimesPowerOfLinearInArccosOfLinearSubstitutionNondegenerate_holds_real

theorem OSR.Rubi.rubi05_01_06Rule004LinearPowerTimesPowerOfLinearInArccosOfLinearSubstitution_holds_real_integer_exponents : rubi05_01_06Rule004LinearPowerTimesPowerOfLinearInArccosOfLinearSubstitution.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi05_01_06Rule004LinearPowerTimesPowerOfLinearInArccosOfLinearSubstitutionNondegenerate) rfl []
    (by simp [rubi05_01_06Rule004LinearPowerTimesPowerOfLinearInArccosOfLinearSubstitution, rubi05_01_06Rule004LinearPowerTimesPowerOfLinearInArccosOfLinearSubstitutionNondegenerate]) (by simp)
    rubi05_01_06Rule004LinearPowerTimesPowerOfLinearInArccosOfLinearSubstitutionNondegenerate_holds_real_integer_exponents
