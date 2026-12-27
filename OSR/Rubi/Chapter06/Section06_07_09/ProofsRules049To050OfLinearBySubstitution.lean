module

public import OSR.Calculus
public import OSR.Rubi.Chapter06.Section06_07_09.StatedRules029To050WithProductsOfHyperbolicFunctions
public import OSR.SymbolicDerivative.Laws
import Mathlib.Data.String.Basic
import OSR.IntegrationFindings
import OSR.SymbolicDerivative.ComplexLaws
import OSR.SymbolicDerivative.RealLaws
import OSR.SymbolicDerivative.Substitution
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 6.7.9: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi06_07_09Rule049PowerOfSinhOfOneOverLinearSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi06_07_09Rule049PowerOfSinhOfOneOverLinearSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi06_07_09Rule049PowerOfSinhOfOneOverLinearSubstitutionNondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:49"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app1 .sinh (.app2 .mul (.var "a") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))) (.var "n"))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app1 .sinh (.app2 .mul (.var "a") (.var "x"))) (.var "n")) (.pow (.pow (.var "x") (.int 2)) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))]
  independent := ["a", "c", "d", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 19305
  description := "RUBI 6.7.9 #49"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:49" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#49"

/-- integration.rubi06_07_09Rule050PowerOfCoshOfOneOverLinearSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi06_07_09Rule050PowerOfCoshOfOneOverLinearSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi06_07_09Rule050PowerOfCoshOfOneOverLinearSubstitutionNondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:50"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app1 .cosh (.app2 .mul (.var "a") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))) (.var "n"))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app1 .cosh (.app2 .mul (.var "a") (.var "x"))) (.var "n")) (.pow (.pow (.var "x") (.int 2)) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))]
  independent := ["a", "c", "d", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 19050
  description := "RUBI 6.7.9 #50"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions:50" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.9 Active hyperbolic functions.m#50"

end

section
open OSR OSR.Calculus OSR.Toolkit OSR.SymbolicDerivative Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]

/-- RUBI rubi06_07_09Rule049PowerOfSinhOfOneOverLinearSubstitutionNondegenerate: `u = g(x)`. -/
theorem rubi06_07_09Rule049PowerOfSinhOfOneOverLinearSubstitutionNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) (C : DerivativeLaws I) :
    SubstitutionHolds I "x" rubi06_07_09Rule049PowerOfSinhOfOneOverLinearSubstitutionNondegenerate.conditions rubi06_07_09Rule049PowerOfSinhOfOneOverLinearSubstitutionNondegenerate.body rubi06_07_09Rule049PowerOfSinhOfOneOverLinearSubstitutionNondegenerate.result rubi06_07_09Rule049PowerOfSinhOfOneOverLinearSubstitutionNondegenerate.integrals
      rubi06_07_09Rule049PowerOfSinhOfOneOverLinearSubstitutionNondegenerate.substs := by
  have hm1 : I.toInt? (-1 : 𝕜) = some (-1) := by simpa using FieldInterpretation.toInt?_cast I (-1)
  have hm2 : I.toInt? (-2 : 𝕜) = some (-2) := by simpa using FieldInterpretation.toInt?_cast I (-2)
  have h2 : I.toInt? (2 : 𝕜) = some 2 := by simpa using FieldInterpretation.toInt?_cast I 2
  have hm11 : I.toInt? (-1 + -1 : 𝕜) = some (-2) := by
    rw [show (-1 + -1 : 𝕜) = -2 by norm_num]; exact hm2
  refine substitutionHolds_of_chain_rule C _ (rubi06_07_09Rule049PowerOfSinhOfOneOverLinearSubstitutionNondegenerate.integrals.head!.2) (rubi06_07_09Rule049PowerOfSinhOfOneOverLinearSubstitutionNondegenerate.substs.head!.2) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int (-1))))
    (by decide) (by decide) ?_
  intro env hcs t hF
  have hc2 := hcs (.ne (.var "d") (.int 0)) (by simp [rubi06_07_09Rule049PowerOfSinhOfOneOverLinearSubstitutionNondegenerate])
  simp [Condition.Holds, Defined, eval] at hc2
  rcases hkn : I.toInt? (env "n") with _ | kn
  · exfalso
    have h0 := hF.self_of_nhds
    simp [rubi06_07_09Rule049PowerOfSinhOfOneOverLinearSubstitutionNondegenerate, Defined, eval, hkn, hm1] at h0
  have hknp1 : I.toInt? (env "n" + 1) = some (kn + 1) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkn]; push_cast; ring)
  have hknp2 : I.toInt? (env "n" + 2) = some (kn + 2) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkn]; push_cast; ring)
  have hknm1 : I.toInt? (env "n" + -1) = some (kn + -1) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkn]; push_cast; ring)
  have hknm2 : I.toInt? (env "n" + -2) = some (kn + -2) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkn]; push_cast; ring)
  have h0 := hF.self_of_nhds
  simp [rubi06_07_09Rule049PowerOfSinhOfOneOverLinearSubstitutionNondegenerate, Defined, eval, hm1, hkn] at h0
  casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [Defined, eval, hm1, hc2]
  · simp [rubi06_07_09Rule049PowerOfSinhOfOneOverLinearSubstitutionNondegenerate, eval, IsDifferentiable, Expr.varList, hm1]
    try tauto
  · simp [rubi06_07_09Rule049PowerOfSinhOfOneOverLinearSubstitutionNondegenerate, eval, derivativeExpr, hm1, hm11, hc2]
    try tauto
  · filter_upwards [hF] with v hv
    simp [rubi06_07_09Rule049PowerOfSinhOfOneOverLinearSubstitutionNondegenerate, Defined, eval, hm1, h2, hkn] at hv ⊢
    try tauto
  · simp [rubi06_07_09Rule049PowerOfSinhOfOneOverLinearSubstitutionNondegenerate, eval, derivativeExpr, hm1, h2, hm11, hkn]
    try field_simp

theorem rubi06_07_09Rule049PowerOfSinhOfOneOverLinearSubstitutionNondegenerate_holds_real_integer_exponents : rubi06_07_09Rule049PowerOfSinhOfOneOverLinearSubstitutionNondegenerate.Holds .real := rubi06_07_09Rule049PowerOfSinhOfOneOverLinearSubstitutionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real DerivativeLaws.real

theorem rubi06_07_09Rule049PowerOfSinhOfOneOverLinearSubstitutionNondegenerate_holds_complex_integer_exponents : rubi06_07_09Rule049PowerOfSinhOfOneOverLinearSubstitutionNondegenerate.Holds .complex := rubi06_07_09Rule049PowerOfSinhOfOneOverLinearSubstitutionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex DerivativeLaws.complex

/-- RUBI rubi06_07_09Rule050PowerOfCoshOfOneOverLinearSubstitutionNondegenerate: `u = g(x)`. -/
theorem rubi06_07_09Rule050PowerOfCoshOfOneOverLinearSubstitutionNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) (C : DerivativeLaws I) :
    SubstitutionHolds I "x" rubi06_07_09Rule050PowerOfCoshOfOneOverLinearSubstitutionNondegenerate.conditions rubi06_07_09Rule050PowerOfCoshOfOneOverLinearSubstitutionNondegenerate.body rubi06_07_09Rule050PowerOfCoshOfOneOverLinearSubstitutionNondegenerate.result rubi06_07_09Rule050PowerOfCoshOfOneOverLinearSubstitutionNondegenerate.integrals
      rubi06_07_09Rule050PowerOfCoshOfOneOverLinearSubstitutionNondegenerate.substs := by
  have hm1 : I.toInt? (-1 : 𝕜) = some (-1) := by simpa using FieldInterpretation.toInt?_cast I (-1)
  have hm2 : I.toInt? (-2 : 𝕜) = some (-2) := by simpa using FieldInterpretation.toInt?_cast I (-2)
  have h2 : I.toInt? (2 : 𝕜) = some 2 := by simpa using FieldInterpretation.toInt?_cast I 2
  have hm11 : I.toInt? (-1 + -1 : 𝕜) = some (-2) := by
    rw [show (-1 + -1 : 𝕜) = -2 by norm_num]; exact hm2
  refine substitutionHolds_of_chain_rule C _ (rubi06_07_09Rule050PowerOfCoshOfOneOverLinearSubstitutionNondegenerate.integrals.head!.2) (rubi06_07_09Rule050PowerOfCoshOfOneOverLinearSubstitutionNondegenerate.substs.head!.2) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int (-1))))
    (by decide) (by decide) ?_
  intro env hcs t hF
  have hc2 := hcs (.ne (.var "d") (.int 0)) (by simp [rubi06_07_09Rule050PowerOfCoshOfOneOverLinearSubstitutionNondegenerate])
  simp [Condition.Holds, Defined, eval] at hc2
  rcases hkn : I.toInt? (env "n") with _ | kn
  · exfalso
    have h0 := hF.self_of_nhds
    simp [rubi06_07_09Rule050PowerOfCoshOfOneOverLinearSubstitutionNondegenerate, Defined, eval, hkn, hm1] at h0
  have hknp1 : I.toInt? (env "n" + 1) = some (kn + 1) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkn]; push_cast; ring)
  have hknp2 : I.toInt? (env "n" + 2) = some (kn + 2) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkn]; push_cast; ring)
  have hknm1 : I.toInt? (env "n" + -1) = some (kn + -1) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkn]; push_cast; ring)
  have hknm2 : I.toInt? (env "n" + -2) = some (kn + -2) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkn]; push_cast; ring)
  have h0 := hF.self_of_nhds
  simp [rubi06_07_09Rule050PowerOfCoshOfOneOverLinearSubstitutionNondegenerate, Defined, eval, hm1, hkn] at h0
  casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [Defined, eval, hm1, hc2]
  · simp [rubi06_07_09Rule050PowerOfCoshOfOneOverLinearSubstitutionNondegenerate, eval, IsDifferentiable, Expr.varList, hm1]
    try tauto
  · simp [rubi06_07_09Rule050PowerOfCoshOfOneOverLinearSubstitutionNondegenerate, eval, derivativeExpr, hm1, hm11, hc2]
    try tauto
  · filter_upwards [hF] with v hv
    simp [rubi06_07_09Rule050PowerOfCoshOfOneOverLinearSubstitutionNondegenerate, Defined, eval, hm1, h2, hkn] at hv ⊢
    try tauto
  · simp [rubi06_07_09Rule050PowerOfCoshOfOneOverLinearSubstitutionNondegenerate, eval, derivativeExpr, hm1, h2, hm11, hkn]
    try field_simp

theorem rubi06_07_09Rule050PowerOfCoshOfOneOverLinearSubstitutionNondegenerate_holds_real_integer_exponents : rubi06_07_09Rule050PowerOfCoshOfOneOverLinearSubstitutionNondegenerate.Holds .real := rubi06_07_09Rule050PowerOfCoshOfOneOverLinearSubstitutionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real DerivativeLaws.real

theorem rubi06_07_09Rule050PowerOfCoshOfOneOverLinearSubstitutionNondegenerate_holds_complex_integer_exponents : rubi06_07_09Rule050PowerOfCoshOfOneOverLinearSubstitutionNondegenerate.Holds .complex := rubi06_07_09Rule050PowerOfCoshOfOneOverLinearSubstitutionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex DerivativeLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi06_07_09Rule049PowerOfSinhOfOneOverLinearSubstitution_holds_complex_integer_exponents : rubi06_07_09Rule049PowerOfSinhOfOneOverLinearSubstitution.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi06_07_09Rule049PowerOfSinhOfOneOverLinearSubstitutionNondegenerate) rfl []
    (by simp [rubi06_07_09Rule049PowerOfSinhOfOneOverLinearSubstitution, rubi06_07_09Rule049PowerOfSinhOfOneOverLinearSubstitutionNondegenerate]) (by simp)
    rubi06_07_09Rule049PowerOfSinhOfOneOverLinearSubstitutionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi06_07_09Rule049PowerOfSinhOfOneOverLinearSubstitution_holds_real_integer_exponents : rubi06_07_09Rule049PowerOfSinhOfOneOverLinearSubstitution.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi06_07_09Rule049PowerOfSinhOfOneOverLinearSubstitutionNondegenerate) rfl []
    (by simp [rubi06_07_09Rule049PowerOfSinhOfOneOverLinearSubstitution, rubi06_07_09Rule049PowerOfSinhOfOneOverLinearSubstitutionNondegenerate]) (by simp)
    rubi06_07_09Rule049PowerOfSinhOfOneOverLinearSubstitutionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi06_07_09Rule050PowerOfCoshOfOneOverLinearSubstitution_holds_complex_integer_exponents : rubi06_07_09Rule050PowerOfCoshOfOneOverLinearSubstitution.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi06_07_09Rule050PowerOfCoshOfOneOverLinearSubstitutionNondegenerate) rfl []
    (by simp [rubi06_07_09Rule050PowerOfCoshOfOneOverLinearSubstitution, rubi06_07_09Rule050PowerOfCoshOfOneOverLinearSubstitutionNondegenerate]) (by simp)
    rubi06_07_09Rule050PowerOfCoshOfOneOverLinearSubstitutionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi06_07_09Rule050PowerOfCoshOfOneOverLinearSubstitution_holds_real_integer_exponents : rubi06_07_09Rule050PowerOfCoshOfOneOverLinearSubstitution.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi06_07_09Rule050PowerOfCoshOfOneOverLinearSubstitutionNondegenerate) rfl []
    (by simp [rubi06_07_09Rule050PowerOfCoshOfOneOverLinearSubstitution, rubi06_07_09Rule050PowerOfCoshOfOneOverLinearSubstitutionNondegenerate]) (by simp)
    rubi06_07_09Rule050PowerOfCoshOfOneOverLinearSubstitutionNondegenerate_holds_real_integer_exponents
