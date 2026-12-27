module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter05.Section05_03_05.StatedRules001To020
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Toolkit.LinearSubstitution
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 5.3.5: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi05_03_05Rule001PowerOfLinearInArctanOfLinearSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi05_03_05Rule001PowerOfLinearInArctanOfLinearSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi05_03_05Rule001PowerOfLinearInArctanOfLinearSubstitutionNondegenerate"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.5 u (a+b arctan(c+d x))^p:1"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.var "x")))) (.var "p")))]
  substs := [("I1", (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))]
  independent := ["a", "b", "c", "d", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 19026
  description := "RUBI 5.3.5 #1"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.5 u (a+b arctan(c+d x))^p:1" "5 Inverse trig functions/5.3 Inverse tangent/5.3.5 u (a+b arctan(c+d x))^p.m#1"

/-- integration.rubi05_03_05Rule002PowerOfLinearInArccotOfLinearSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi05_03_05Rule002PowerOfLinearInArccotOfLinearSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi05_03_05Rule002PowerOfLinearInArccotOfLinearSubstitutionNondegenerate"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.5 u (a+b arctan(c+d x))^p:2"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.var "x") (.int (-1)))))) (.var "p")))]
  substs := [("I1", (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))]
  independent := ["a", "b", "c", "d", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 19666
  description := "RUBI 5.3.5 #2"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.5 u (a+b arctan(c+d x))^p:2" "5 Inverse trig functions/5.3 Inverse tangent/5.3.5 u (a+b arctan(c+d x))^p.m#2"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

/-- RUBI 5.3.5 #1: `x ↦ c + d x`. -/
theorem rubi05_03_05Rule001PowerOfLinearInArctanOfLinearSubstitutionNondegenerate_holds_of_laws_integer_exponents {𝕜 : Type} [NontriviallyNormedField 𝕜] (I : FieldInterpretation 𝕜) :
    SubstitutionHolds I "x" rubi05_03_05Rule001PowerOfLinearInArctanOfLinearSubstitutionNondegenerate.conditions rubi05_03_05Rule001PowerOfLinearInArctanOfLinearSubstitutionNondegenerate.body rubi05_03_05Rule001PowerOfLinearInArctanOfLinearSubstitutionNondegenerate.result rubi05_03_05Rule001PowerOfLinearInArctanOfLinearSubstitutionNondegenerate.integrals
      rubi05_03_05Rule001PowerOfLinearInArctanOfLinearSubstitutionNondegenerate.substs :=
  substitutionHolds_cPlusDTimesX (I := I) (rubi05_03_05Rule001PowerOfLinearInArctanOfLinearSubstitutionNondegenerate.integrals.head!.2) (c := "c") (d := "d")
    (by decide) (by decide) (by decide) (fun env hcs => by
      simpa [Condition.Holds, Defined, eval] using hcs (.ne (.var "d") (.int 0)) (by simp [rubi05_03_05Rule001PowerOfLinearInArctanOfLinearSubstitutionNondegenerate]))

theorem rubi05_03_05Rule001PowerOfLinearInArctanOfLinearSubstitutionNondegenerate_holds_real_integer_exponents : rubi05_03_05Rule001PowerOfLinearInArctanOfLinearSubstitutionNondegenerate.Holds .real := rubi05_03_05Rule001PowerOfLinearInArctanOfLinearSubstitutionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi05_03_05Rule001PowerOfLinearInArctanOfLinearSubstitutionNondegenerate_holds_complex_integer_exponents : rubi05_03_05Rule001PowerOfLinearInArctanOfLinearSubstitutionNondegenerate.Holds .complex := rubi05_03_05Rule001PowerOfLinearInArctanOfLinearSubstitutionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

/-- RUBI 5.3.5 #2: `x ↦ c + d x`. -/
theorem rubi05_03_05Rule002PowerOfLinearInArccotOfLinearSubstitutionNondegenerate_holds_of_laws_integer_exponents {𝕜 : Type} [NontriviallyNormedField 𝕜] (I : FieldInterpretation 𝕜) :
    SubstitutionHolds I "x" rubi05_03_05Rule002PowerOfLinearInArccotOfLinearSubstitutionNondegenerate.conditions rubi05_03_05Rule002PowerOfLinearInArccotOfLinearSubstitutionNondegenerate.body rubi05_03_05Rule002PowerOfLinearInArccotOfLinearSubstitutionNondegenerate.result rubi05_03_05Rule002PowerOfLinearInArccotOfLinearSubstitutionNondegenerate.integrals
      rubi05_03_05Rule002PowerOfLinearInArccotOfLinearSubstitutionNondegenerate.substs :=
  substitutionHolds_cPlusDTimesX (I := I) (rubi05_03_05Rule002PowerOfLinearInArccotOfLinearSubstitutionNondegenerate.integrals.head!.2) (c := "c") (d := "d")
    (by decide) (by decide) (by decide) (fun env hcs => by
      simpa [Condition.Holds, Defined, eval] using hcs (.ne (.var "d") (.int 0)) (by simp [rubi05_03_05Rule002PowerOfLinearInArccotOfLinearSubstitutionNondegenerate]))

theorem rubi05_03_05Rule002PowerOfLinearInArccotOfLinearSubstitutionNondegenerate_holds_real_integer_exponents : rubi05_03_05Rule002PowerOfLinearInArccotOfLinearSubstitutionNondegenerate.Holds .real := rubi05_03_05Rule002PowerOfLinearInArccotOfLinearSubstitutionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi05_03_05Rule002PowerOfLinearInArccotOfLinearSubstitutionNondegenerate_holds_complex_integer_exponents : rubi05_03_05Rule002PowerOfLinearInArccotOfLinearSubstitutionNondegenerate.Holds .complex := rubi05_03_05Rule002PowerOfLinearInArccotOfLinearSubstitutionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 5.3.5 #3: rewriting as the same integral. -/
theorem rubi05_03_05Rule003PowerOfLinearInArctanOfLinearUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_05Rule003PowerOfLinearInArctanOfLinearUnevaluated.conditions
      rubi05_03_05Rule003PowerOfLinearInArctanOfLinearUnevaluated.body rubi05_03_05Rule003PowerOfLinearInArctanOfLinearUnevaluated.result
      rubi05_03_05Rule003PowerOfLinearInArctanOfLinearUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi05_03_05Rule003PowerOfLinearInArctanOfLinearUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi05_03_05Rule003PowerOfLinearInArctanOfLinearUnevaluated_holds_real : rubi05_03_05Rule003PowerOfLinearInArctanOfLinearUnevaluated.HoldsForAllExponents .real :=
  rubi05_03_05Rule003PowerOfLinearInArctanOfLinearUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi05_03_05Rule003PowerOfLinearInArctanOfLinearUnevaluated_holds_complex : rubi05_03_05Rule003PowerOfLinearInArctanOfLinearUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi05_03_05Rule003PowerOfLinearInArctanOfLinearUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- 5.3.5 #4: rewriting as the same integral. -/
theorem rubi05_03_05Rule004PowerOfLinearInArccotOfLinearUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_05Rule004PowerOfLinearInArccotOfLinearUnevaluated.conditions
      rubi05_03_05Rule004PowerOfLinearInArccotOfLinearUnevaluated.body rubi05_03_05Rule004PowerOfLinearInArccotOfLinearUnevaluated.result
      rubi05_03_05Rule004PowerOfLinearInArccotOfLinearUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi05_03_05Rule004PowerOfLinearInArccotOfLinearUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "p" = p at *
  simp only [K.pow_neg_one] at *
  tauto

theorem rubi05_03_05Rule004PowerOfLinearInArccotOfLinearUnevaluated_holds_real : rubi05_03_05Rule004PowerOfLinearInArccotOfLinearUnevaluated.HoldsForAllExponents .real :=
  rubi05_03_05Rule004PowerOfLinearInArccotOfLinearUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi05_03_05Rule004PowerOfLinearInArccotOfLinearUnevaluated_holds_complex : rubi05_03_05Rule004PowerOfLinearInArccotOfLinearUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi05_03_05Rule004PowerOfLinearInArccotOfLinearUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

/-! Rules whose substitution is `y = a + b x`. -/

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi05_03_05Rule001PowerOfLinearInArctanOfLinearSubstitution_holds_complex_integer_exponents : rubi05_03_05Rule001PowerOfLinearInArctanOfLinearSubstitution.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi05_03_05Rule001PowerOfLinearInArctanOfLinearSubstitutionNondegenerate) rfl []
    (by simp [rubi05_03_05Rule001PowerOfLinearInArctanOfLinearSubstitution, rubi05_03_05Rule001PowerOfLinearInArctanOfLinearSubstitutionNondegenerate]) (by simp)
    rubi05_03_05Rule001PowerOfLinearInArctanOfLinearSubstitutionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi05_03_05Rule001PowerOfLinearInArctanOfLinearSubstitution_holds_real_integer_exponents : rubi05_03_05Rule001PowerOfLinearInArctanOfLinearSubstitution.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi05_03_05Rule001PowerOfLinearInArctanOfLinearSubstitutionNondegenerate) rfl []
    (by simp [rubi05_03_05Rule001PowerOfLinearInArctanOfLinearSubstitution, rubi05_03_05Rule001PowerOfLinearInArctanOfLinearSubstitutionNondegenerate]) (by simp)
    rubi05_03_05Rule001PowerOfLinearInArctanOfLinearSubstitutionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi05_03_05Rule002PowerOfLinearInArccotOfLinearSubstitution_holds_complex_integer_exponents : rubi05_03_05Rule002PowerOfLinearInArccotOfLinearSubstitution.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi05_03_05Rule002PowerOfLinearInArccotOfLinearSubstitutionNondegenerate) rfl []
    (by simp [rubi05_03_05Rule002PowerOfLinearInArccotOfLinearSubstitution, rubi05_03_05Rule002PowerOfLinearInArccotOfLinearSubstitutionNondegenerate]) (by simp)
    rubi05_03_05Rule002PowerOfLinearInArccotOfLinearSubstitutionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi05_03_05Rule002PowerOfLinearInArccotOfLinearSubstitution_holds_real_integer_exponents : rubi05_03_05Rule002PowerOfLinearInArccotOfLinearSubstitution.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi05_03_05Rule002PowerOfLinearInArccotOfLinearSubstitutionNondegenerate) rfl []
    (by simp [rubi05_03_05Rule002PowerOfLinearInArccotOfLinearSubstitution, rubi05_03_05Rule002PowerOfLinearInArccotOfLinearSubstitutionNondegenerate]) (by simp)
    rubi05_03_05Rule002PowerOfLinearInArccotOfLinearSubstitutionNondegenerate_holds_real_integer_exponents
