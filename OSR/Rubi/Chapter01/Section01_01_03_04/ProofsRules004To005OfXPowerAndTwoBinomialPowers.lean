module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_04.StatedRules001To079AndVersion4_16Rules029To051
public import OSR.SymbolicDerivative.Laws
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Rubi.Chapter01.Section01_01_03_04.Lemmas.ReductionConditions
import OSR.Rubi.Chapter01.Section01_01_03_04.ProofsVersion4_16Rules029To051OfXPower
import OSR.SymbolicDerivative.ComplexLaws
import OSR.SymbolicDerivative.RealLaws
import OSR.SymbolicDerivative.Substitution
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitutionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:9"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "q"))))]
  substs := [("I1", (.pow (.var "x") (.var "n")))]
  independent := ["a", "b", "c", "d", "m", "n", "p", "q"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)) (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 19653
  description := "RUBI 1.1.3.4 #9"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:9" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m#9"

end

section
open OSR OSR.Calculus OSR.Toolkit OSR.SymbolicDerivative Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [CharZero 𝕜]

set_option maxHeartbeats 1000000 in
/-- RUBI rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitutionNondegenerate: `u = g(x)`. -/
theorem rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitutionNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) (C : DerivativeLaws I) :
    SubstitutionHolds I "x" rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitutionNondegenerate.conditions rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitutionNondegenerate.body rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitutionNondegenerate.result rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitutionNondegenerate.integrals
      rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitutionNondegenerate.substs := by
  have hm1 : I.toInt? (-1 : 𝕜) = some (-1) := by simpa using FieldInterpretation.toInt?_cast I (-1)
  have hm2 : I.toInt? (-2 : 𝕜) = some (-2) := by simpa using FieldInterpretation.toInt?_cast I (-2)
  have h2 : I.toInt? (2 : 𝕜) = some 2 := by simpa using FieldInterpretation.toInt?_cast I 2
  have hm11 : I.toInt? (-1 + -1 : 𝕜) = some (-2) := by
    rw [show (-1 + -1 : 𝕜) = -2 by norm_num]; exact hm2
  refine substitutionHolds_of_chain_rule_pointwise C _ (rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitutionNondegenerate.integrals.head!.2) (rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitutionNondegenerate.substs.head!.2) (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1))))
    (by decide) (by decide) ?_
  intro env hcs t hF
  have hc0 := hcs (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitutionNondegenerate])
  simp [Condition.Holds, Defined, eval] at hc0
  have hc1 := hcs (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)) (.int 0)) (by simp [rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitutionNondegenerate])
  simp [Condition.Holds, Defined, eval] at hc1
  have hc2 := hcs (.ne (.var "n") (.int 0)) (by simp [rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitutionNondegenerate])
  simp [Condition.Holds, Defined, eval] at hc2
  rcases hkm : I.toInt? (env "m") with _ | km
  · exfalso
    have h0 := hF.self_of_nhds
    simp [rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitutionNondegenerate, Defined, eval, hkm] at h0
  have hem : env "m" = (km : 𝕜) := (I.toInt?_eq _ _).1 hkm
  have hom1 : I.toInt? ((-1 : 𝕜) + (km : 𝕜)) = some (-1 + km) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm1 : I.toInt? ((km : 𝕜) + (-1 : 𝕜)) = some (km + -1) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hom2 : I.toInt? ((1 : 𝕜) + (km : 𝕜)) = some (1 + km) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm2 : I.toInt? ((km : 𝕜) + (1 : 𝕜)) = some (km + 1) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hom3 : I.toInt? ((-2 : 𝕜) + (km : 𝕜)) = some (-2 + km) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm3 : I.toInt? ((km : 𝕜) + (-2 : 𝕜)) = some (km + -2) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hom4 : I.toInt? ((2 : 𝕜) + (km : 𝕜)) = some (2 + km) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm4 : I.toInt? ((km : 𝕜) + (2 : 𝕜)) = some (km + 2) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hsm1 : I.toInt? ((km : 𝕜) - 1) = some (km - 1) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hsm2 : I.toInt? ((km : 𝕜) - 2) = some (km - 2) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hkmp1 : I.toInt? (env "m" + 1) = some (km + 1) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkm]; push_cast; ring)
  have hkmp2 : I.toInt? (env "m" + 2) = some (km + 2) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkm]; push_cast; ring)
  have hkmm1 : I.toInt? (env "m" + -1) = some (km + -1) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkm]; push_cast; ring)
  have hkmm2 : I.toInt? (env "m" + -2) = some (km + -2) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkm]; push_cast; ring)
  rcases hkn : I.toInt? (env "n") with _ | kn
  · exfalso
    have h0 := hF.self_of_nhds
    simp [rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitutionNondegenerate, Defined, eval, hkn] at h0
  have hen : env "n" = (kn : 𝕜) := (I.toInt?_eq _ _).1 hkn
  have hon1 : I.toInt? ((-1 : 𝕜) + (kn : 𝕜)) = some (-1 + kn) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hqn1 : I.toInt? ((kn : 𝕜) + (-1 : 𝕜)) = some (kn + -1) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hon2 : I.toInt? ((1 : 𝕜) + (kn : 𝕜)) = some (1 + kn) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hqn2 : I.toInt? ((kn : 𝕜) + (1 : 𝕜)) = some (kn + 1) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hon3 : I.toInt? ((-2 : 𝕜) + (kn : 𝕜)) = some (-2 + kn) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hqn3 : I.toInt? ((kn : 𝕜) + (-2 : 𝕜)) = some (kn + -2) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hon4 : I.toInt? ((2 : 𝕜) + (kn : 𝕜)) = some (2 + kn) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hqn4 : I.toInt? ((kn : 𝕜) + (2 : 𝕜)) = some (kn + 2) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hsn1 : I.toInt? ((kn : 𝕜) - 1) = some (kn - 1) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hsn2 : I.toInt? ((kn : 𝕜) - 2) = some (kn - 2) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hknp1 : I.toInt? (env "n" + 1) = some (kn + 1) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkn]; push_cast; ring)
  have hknp2 : I.toInt? (env "n" + 2) = some (kn + 2) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkn]; push_cast; ring)
  have hknm1 : I.toInt? (env "n" + -1) = some (kn + -1) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkn]; push_cast; ring)
  have hknm2 : I.toInt? (env "n" + -2) = some (kn + -2) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkn]; push_cast; ring)
  rcases hkp : I.toInt? (env "p") with _ | kp
  · exfalso
    have h0 := hF.self_of_nhds
    simp [rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitutionNondegenerate, Defined, eval, hkp] at h0
  have hep : env "p" = (kp : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hop1 : I.toInt? ((-1 : 𝕜) + (kp : 𝕜)) = some (-1 + kp) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hqp1 : I.toInt? ((kp : 𝕜) + (-1 : 𝕜)) = some (kp + -1) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hop2 : I.toInt? ((1 : 𝕜) + (kp : 𝕜)) = some (1 + kp) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hqp2 : I.toInt? ((kp : 𝕜) + (1 : 𝕜)) = some (kp + 1) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hop3 : I.toInt? ((-2 : 𝕜) + (kp : 𝕜)) = some (-2 + kp) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hqp3 : I.toInt? ((kp : 𝕜) + (-2 : 𝕜)) = some (kp + -2) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hop4 : I.toInt? ((2 : 𝕜) + (kp : 𝕜)) = some (2 + kp) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hqp4 : I.toInt? ((kp : 𝕜) + (2 : 𝕜)) = some (kp + 2) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hsp1 : I.toInt? ((kp : 𝕜) - 1) = some (kp - 1) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hsp2 : I.toInt? ((kp : 𝕜) - 2) = some (kp - 2) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hkpp1 : I.toInt? (env "p" + 1) = some (kp + 1) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkp]; push_cast; ring)
  have hkpp2 : I.toInt? (env "p" + 2) = some (kp + 2) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkp]; push_cast; ring)
  have hkpm1 : I.toInt? (env "p" + -1) = some (kp + -1) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkp]; push_cast; ring)
  have hkpm2 : I.toInt? (env "p" + -2) = some (kp + -2) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkp]; push_cast; ring)
  rcases hkq : I.toInt? (env "q") with _ | kq
  · exfalso
    have h0 := hF.self_of_nhds
    simp [rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitutionNondegenerate, Defined, eval, hkq] at h0
  have heq : env "q" = (kq : 𝕜) := (I.toInt?_eq _ _).1 hkq
  have hoq1 : I.toInt? ((-1 : 𝕜) + (kq : 𝕜)) = some (-1 + kq) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hqq1 : I.toInt? ((kq : 𝕜) + (-1 : 𝕜)) = some (kq + -1) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hoq2 : I.toInt? ((1 : 𝕜) + (kq : 𝕜)) = some (1 + kq) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hqq2 : I.toInt? ((kq : 𝕜) + (1 : 𝕜)) = some (kq + 1) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hoq3 : I.toInt? ((-2 : 𝕜) + (kq : 𝕜)) = some (-2 + kq) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hqq3 : I.toInt? ((kq : 𝕜) + (-2 : 𝕜)) = some (kq + -2) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hoq4 : I.toInt? ((2 : 𝕜) + (kq : 𝕜)) = some (2 + kq) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hqq4 : I.toInt? ((kq : 𝕜) + (2 : 𝕜)) = some (kq + 2) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hsq1 : I.toInt? ((kq : 𝕜) - 1) = some (kq - 1) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hsq2 : I.toInt? ((kq : 𝕜) - 2) = some (kq - 2) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hkqp1 : I.toInt? (env "q" + 1) = some (kq + 1) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkq]; push_cast; ring)
  have hkqp2 : I.toInt? (env "q" + 2) = some (kq + 2) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkq]; push_cast; ring)
  have hkqm1 : I.toInt? (env "q" + -1) = some (kq + -1) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkq]; push_cast; ring)
  have hkqm2 : I.toInt? (env "q" + -2) = some (kq + -2) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkq]; push_cast; ring)
  have hzm : (km : 𝕜) = (kn : 𝕜) - 1 := by
    have h := hcs (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)) (.int 0)) (by simp [rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitutionNondegenerate])
    simp [Condition.Holds, Defined, eval, (I.toInt?_eq _ _).1 hkm, (I.toInt?_eq _ _).1 hkn] at h
    linear_combination h
  have hzim : km = kn - 1 := by exact_mod_cast hzm
  subst hzim
  try simp only [hem, hen, Int.cast_eq_zero] at hc0 hc1 hc2
  have h0 := hF.self_of_nhds
  simp [rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitutionNondegenerate, Defined, eval, hem, hen, hep, heq, FieldInterpretation.toInt?_cast] at h0
  casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Defined, eval, hm1, hc2, hen]
  · simp [rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitutionNondegenerate, eval, IsDifferentiable, Expr.varList, hen, FieldInterpretation.toInt?_cast]
    rcases lt_or_ge kn 0 with hsn | hsn <;> rcases lt_or_ge kp 0 with hsp | hsp <;> rcases lt_or_ge kq 0 with hsq | hsq <;> simp_all
  · simp [rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitutionNondegenerate, Defined, eval, hen, FieldInterpretation.toInt?_cast]
    assumption
  · simp [rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitutionNondegenerate, eval, IsDifferentiable, Expr.varList, hen, hep, heq, FieldInterpretation.toInt?_cast]
    rcases lt_or_ge kn 0 with hsn | hsn <;> rcases lt_or_ge kp 0 with hsp | hsp <;> rcases lt_or_ge kq 0 with hsq | hsq <;> simp_all
  · simp [rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitutionNondegenerate, Defined, eval, hen, hep, heq, FieldInterpretation.toInt?_cast]
    simp_all
  · simp [rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitutionNondegenerate, eval, derivativeExpr, hm1, hem, hen, hsn1, hqn1, hep, heq, FieldInterpretation.toInt?_cast]
    try field_simp
    try ring

theorem rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitutionNondegenerate_holds_real_integer_exponents : rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitutionNondegenerate.Holds .real := rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitutionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real DerivativeLaws.real

theorem rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitutionNondegenerate_holds_complex_integer_exponents : rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitutionNondegenerate.Holds .complex := rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitutionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex DerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- With an integer exponent the power `x^n` moves out of the binomials. -/
theorem rubi01_01_03_04Rule005XPowerTimesTwoBinomialPowersRewriting_holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_04Rule005XPowerTimesTwoBinomialPowersRewriting.conditions rubi01_01_03_04Rule005XPowerTimesTwoBinomialPowersRewriting.body rubi01_01_03_04Rule005XPowerTimesTwoBinomialPowersRewriting.result rubi01_01_03_04Rule005XPowerTimesTwoBinomialPowersRewriting.integrals := by
  intro env hcs t hF
  simp [rubi01_01_03_04Rule005XPowerTimesTwoBinomialPowersRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, I.toInt?_eq] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env "p" = p, env "q" = q at *
  obtain ⟨⟨k, rfl⟩, l, rfl⟩ := hcs
  obtain ⟨⟨hX, hN, hB⟩, -, hD⟩ := hF
  have hn : ∀ x : 𝕜, P.powDefined x n → P.powDefined x (-n) ∧ P.pow x (-n) = (P.pow x n)⁻¹ :=
    fun x h => by simpa using A.mul_int x n (-1) h
  have hf : ∀ (u v x : 𝕜) (j : ℤ), P.powDefined x n → P.powDefined (u + v * P.pow x n) (j : 𝕜) →
      P.powDefined (v + u * P.pow x (-n)) (j : 𝕜) ∧ P.pow (u + v * P.pow x n) (j : 𝕜) =
        P.pow x n ^ j * P.pow (v + u * P.pow x (-n)) (j : 𝕜) := fun u v x j h h' => by
    have h0 := A.ne_zero _ _ h
    have e : u + v * P.pow x n = P.pow x n * (v + u * P.pow x (-n)) := by
      rw [(hn x h).2]
      field_simp
      ring
    have h1 := K.ne_zero _ _ h'
    rw [e] at h1
    exact ⟨K.int_defined _ j (right_ne_zero_of_mul h1), by
      rw [e, K.pow_int, K.pow_int, mul_zpow]⟩
  have he : ∀ x : 𝕜, P.powDefined x m → P.powDefined x n → P.powDefined x (m + n * (k + l)) ∧
      P.pow x (m + n * (k + l)) = P.pow x m * (P.pow x n ^ k * P.pow x n ^ l) := fun x h h' => by
    have := PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K A 1 (k + l) 0 (m + n * (k + l)) h h' (by push_cast; ring)
    rw [zpow_add₀ (A.ne_zero _ _ h')] at this
    simpa using this
  refine ⟨⟨⟨(hX.and hN).mono fun x h => (he x h.1 h.2).1, hN.mono fun x h => (hn x h).1,
    (hN.and hB).mono fun x h => (hf a b x k h.1 h.2).1⟩, hN.mono fun x h => (hn x h).1,
    (hN.and hD).mono fun x h => (hf c d x l h.1 h.2).1⟩, fun Φ hΦ => hΦ.congr_deriv ?_⟩
  have h1 := hN.self_of_nhds
  rw [(he t hX.self_of_nhds h1).2, (hf a b t k h1 hB.self_of_nhds).2,
    (hf c d t l h1 hD.self_of_nhds).2]
  ring

theorem rubi01_01_03_04Rule005XPowerTimesTwoBinomialPowersRewriting_holds_real : rubi01_01_03_04Rule005XPowerTimesTwoBinomialPowersRewriting.HoldsForAllExponents .real :=
  rubi01_01_03_04Rule005XPowerTimesTwoBinomialPowersRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi01_01_03_04Rule005XPowerTimesTwoBinomialPowersRewriting_holds_complex : rubi01_01_03_04Rule005XPowerTimesTwoBinomialPowersRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_03_04Rule005XPowerTimesTwoBinomialPowersRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex PowerAlgebraLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Toolkit.quotientOfVariables _root_.OSR.Toolkit.linearRemainderAfterDivision _root_.OSR.Toolkit.linearRemainderCombinationOfIntegrals _root_.OSR.Toolkit.exponentPlusOne _root_.OSR.Toolkit.xPowerN _root_.OSR.Toolkit.powerOfBinomialInXPowerN _root_.OSR.Toolkit.exPowerMTimesBinomialPower _root_.OSR.Toolkit.exPowerMTimesBinomialPowerPTimesBinomial _root_.OSR.Toolkit.integrandsOfExPowerMTimesBinomialPowersPAndPPlusOne _root_.OSR.Rubi.rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionNondegenerate _root_.OSR.Rubi.Section01_01_03_04.conditionAETimesMPlusOneNonzero _root_.OSR.Rubi.Section01_01_03_04.conditionMPlusNTimesPPlusOnePlusOneIsZero _root_.OSR.Rubi.rubi01_01_03_04Version4_16Rule029XPowerTimesBinomialPowerTimesBinomialSquaredReductionDenominator _root_.OSR.Rubi.rubi01_01_03_04Rule055XFourthPowerOverTwoSqrtsOfQuarticBinomialExpansion
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- #9: the substitution `u = x^n` for `m = n - 1`. -/
theorem rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitutionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitutionNondegenerate.conditions
      rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitutionNondegenerate.body
      rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitutionNondegenerate.result rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitutionNondegenerate.integrals
        rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitutionNondegenerate.substs := by
  intro env hcs t hF
  simp [rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitutionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p, env "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨-, hm, hn0⟩ := hcs
  obtain rfl : m = n + -1 := by linear_combination hm
  obtain ⟨⟨-, hN, hA⟩, -, hC⟩ := hF
  have ht := K.ne_zero _ _ hN.self_of_nhds
  refine ⟨⟨hN, K.defined_affine_nhds hA.self_of_nhds, K.defined_affine_nhds hC.self_of_nhds⟩,
    fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  convert (hΦ.comp t (K.hasDerivAt_pow_div hN.self_of_nhds)).const_mul n⁻¹ using 1
  · rfl
  rw [K.pow_add_neg_one n ht]
  field_simp

theorem rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitutionNondegenerate_holds_real : rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitutionNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitutionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitutionNondegenerate_holds_off_all_cuts : rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitutionNondegenerate.HoldsOffAllCuts .complex :=
  rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitutionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

theorem rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitutionNondegenerate_holds_complex : rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitutionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitutionNondegenerate_holds_off_all_cuts

end

/-! Rules whose substitution is `y = x ^ n`. -/

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitution_holds_complex_integer_exponents : rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitution.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitutionNondegenerate) rfl []
    (by simp [rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitution, rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitutionNondegenerate]) (by simp)
    rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitutionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitution_holds_complex : rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitutionNondegenerate) rfl []
    (by simp [rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitution, rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitutionNondegenerate]) (by simp)
    rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitutionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitution_holds_real : rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitution.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitutionNondegenerate) rfl []
    (by simp [rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitution, rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitutionNondegenerate]) (by simp)
    rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitutionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitution_holds_real_integer_exponents : rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitution.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitutionNondegenerate) rfl []
    (by simp [rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitution, rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitutionNondegenerate]) (by simp)
    rubi01_01_03_04Rule004XPowerTimesTwoBinomialPowersSubstitutionNondegenerate_holds_real_integer_exponents
