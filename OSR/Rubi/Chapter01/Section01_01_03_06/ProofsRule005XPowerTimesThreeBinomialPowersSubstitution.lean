module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter01.Section01_01_03_06.StatedRules001To039
public import OSR.SymbolicDerivative.Laws
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.SymbolicDerivative.ComplexLaws
import OSR.SymbolicDerivative.RealLaws
import OSR.SymbolicDerivative.Substitution
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.6: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitutionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.6 (g x)^m (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:5"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "n")))) (.var "r")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "q"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "r"))))]
  substs := [("I1", (.pow (.var "x") (.var "n")))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n", "p", "q", "r"]
  conditions := [.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)) (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 19076
  description := "RUBI 1.1.3.6 #5"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.6 (g x)^m (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:5" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.6 (g x)^m (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r.m#5"

end

section
open OSR OSR.Calculus OSR.Toolkit OSR.SymbolicDerivative Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [CharZero 𝕜]

set_option maxHeartbeats 1000000 in
/-- RUBI rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitutionNondegenerate: `u = g(x)`. -/
theorem rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitutionNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) (C : DerivativeLaws I) :
    SubstitutionHolds I "x" rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitutionNondegenerate.conditions rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitutionNondegenerate.body rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitutionNondegenerate.result rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitutionNondegenerate.integrals
      rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitutionNondegenerate.substs := by
  have hm1 : I.toInt? (-1 : 𝕜) = some (-1) := by simpa using FieldInterpretation.toInt?_cast I (-1)
  have hm2 : I.toInt? (-2 : 𝕜) = some (-2) := by simpa using FieldInterpretation.toInt?_cast I (-2)
  have h2 : I.toInt? (2 : 𝕜) = some 2 := by simpa using FieldInterpretation.toInt?_cast I 2
  have hm11 : I.toInt? (-1 + -1 : 𝕜) = some (-2) := by
    rw [show (-1 + -1 : 𝕜) = -2 by norm_num]; exact hm2
  refine substitutionHolds_of_chain_rule_pointwise C _ (rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitutionNondegenerate.integrals.head!.2) (rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitutionNondegenerate.substs.head!.2) (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1))))
    (by decide) (by decide) ?_
  intro env hcs t hF
  have hc0 := hcs (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)) (.int 0)) (by simp [rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitutionNondegenerate])
  simp [Condition.Holds, Defined, eval] at hc0
  have hc1 := hcs (.ne (.var "n") (.int 0)) (by simp [rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitutionNondegenerate])
  simp [Condition.Holds, Defined, eval] at hc1
  rcases hkm : I.toInt? (env "m") with _ | km
  · exfalso
    have h0 := hF.self_of_nhds
    simp [rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitutionNondegenerate, Defined, eval, hkm] at h0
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
    simp [rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitutionNondegenerate, Defined, eval, hkn] at h0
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
    simp [rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitutionNondegenerate, Defined, eval, hkp] at h0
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
    simp [rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitutionNondegenerate, Defined, eval, hkq] at h0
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
  rcases hkr : I.toInt? (env "r") with _ | kr
  · exfalso
    have h0 := hF.self_of_nhds
    simp [rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitutionNondegenerate, Defined, eval, hkr] at h0
  have her : env "r" = (kr : 𝕜) := (I.toInt?_eq _ _).1 hkr
  have hor1 : I.toInt? ((-1 : 𝕜) + (kr : 𝕜)) = some (-1 + kr) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hqr1 : I.toInt? ((kr : 𝕜) + (-1 : 𝕜)) = some (kr + -1) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hor2 : I.toInt? ((1 : 𝕜) + (kr : 𝕜)) = some (1 + kr) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hqr2 : I.toInt? ((kr : 𝕜) + (1 : 𝕜)) = some (kr + 1) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hor3 : I.toInt? ((-2 : 𝕜) + (kr : 𝕜)) = some (-2 + kr) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hqr3 : I.toInt? ((kr : 𝕜) + (-2 : 𝕜)) = some (kr + -2) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hor4 : I.toInt? ((2 : 𝕜) + (kr : 𝕜)) = some (2 + kr) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hqr4 : I.toInt? ((kr : 𝕜) + (2 : 𝕜)) = some (kr + 2) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hsr1 : I.toInt? ((kr : 𝕜) - 1) = some (kr - 1) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hsr2 : I.toInt? ((kr : 𝕜) - 2) = some (kr - 2) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hkrp1 : I.toInt? (env "r" + 1) = some (kr + 1) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkr]; push_cast; ring)
  have hkrp2 : I.toInt? (env "r" + 2) = some (kr + 2) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkr]; push_cast; ring)
  have hkrm1 : I.toInt? (env "r" + -1) = some (kr + -1) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkr]; push_cast; ring)
  have hkrm2 : I.toInt? (env "r" + -2) = some (kr + -2) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkr]; push_cast; ring)
  have hzm : (km : 𝕜) = (kn : 𝕜) - 1 := by
    have h := hcs (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)) (.int 0)) (by simp [rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitutionNondegenerate])
    simp [Condition.Holds, Defined, eval, (I.toInt?_eq _ _).1 hkm, (I.toInt?_eq _ _).1 hkn] at h
    linear_combination h
  have hzim : km = kn - 1 := by exact_mod_cast hzm
  subst hzim
  try simp only [hem, hen, Int.cast_eq_zero] at hc0 hc1
  have h0 := hF.self_of_nhds
  simp [rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitutionNondegenerate, Defined, eval, hem, hen, hep, heq, her, FieldInterpretation.toInt?_cast] at h0
  casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Defined, eval, hm1, hc1, hen]
  · simp [rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitutionNondegenerate, eval, IsDifferentiable, Expr.varList, hen, FieldInterpretation.toInt?_cast]
    rcases lt_or_ge kn 0 with hsn | hsn <;> rcases lt_or_ge kp 0 with hsp | hsp <;> rcases lt_or_ge kq 0 with hsq | hsq <;> rcases lt_or_ge kr 0 with hsr | hsr <;> simp_all
  · simp [rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitutionNondegenerate, Defined, eval, hen, FieldInterpretation.toInt?_cast]
    assumption
  · simp [rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitutionNondegenerate, eval, IsDifferentiable, Expr.varList, hen, hep, heq, her, FieldInterpretation.toInt?_cast]
    rcases lt_or_ge kn 0 with hsn | hsn <;> rcases lt_or_ge kp 0 with hsp | hsp <;> rcases lt_or_ge kq 0 with hsq | hsq <;> rcases lt_or_ge kr 0 with hsr | hsr <;> simp_all
  · simp [rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitutionNondegenerate, Defined, eval, hen, hep, heq, her, FieldInterpretation.toInt?_cast]
    simp_all
  · simp [rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitutionNondegenerate, eval, derivativeExpr, hm1, hem, hen, hsn1, hqn1, hep, heq, her, FieldInterpretation.toInt?_cast]
    try field_simp
    try ring

theorem rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitutionNondegenerate_holds_real_integer_exponents : rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitutionNondegenerate.Holds .real := rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitutionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real DerivativeLaws.real

theorem rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitutionNondegenerate_holds_complex_integer_exponents : rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitutionNondegenerate.Holds .complex := rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitutionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex DerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- #5: the substitution `u = x^n` for `m = n - 1`. -/
theorem rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitutionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitutionNondegenerate.conditions
      rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitutionNondegenerate.body
      rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitutionNondegenerate.result rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitutionNondegenerate.integrals
        rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitutionNondegenerate.substs := by
  intro env hcs t hF
  simp [rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitutionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p, env "q" = q, env "r" = r at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hm, hn0⟩ := hcs
  obtain rfl : m = n + -1 := by linear_combination hm
  obtain ⟨⟨⟨-, hN, hA⟩, -, hC⟩, -, hE⟩ := hF
  have ht := K.ne_zero _ _ hN.self_of_nhds
  refine ⟨⟨hN, ⟨K.defined_affine_nhds hA.self_of_nhds, K.defined_affine_nhds hC.self_of_nhds⟩,
    K.defined_affine_nhds hE.self_of_nhds⟩,
    fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  convert (hΦ.comp t (K.hasDerivAt_pow_div hN.self_of_nhds)).const_mul n⁻¹ using 1
  · rfl
  rw [K.pow_add_neg_one n ht]
  field_simp

theorem rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitutionNondegenerate_holds_real : rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitutionNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitutionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitutionNondegenerate_holds_off_all_cuts : rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitutionNondegenerate.HoldsOffAllCuts .complex :=
  rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitutionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

theorem rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitutionNondegenerate_holds_complex : rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitutionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitutionNondegenerate_holds_off_all_cuts

end

/-! Rules whose substitution is `y = 1/x`. -/

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitution_holds_complex_integer_exponents : rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitution.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitutionNondegenerate) rfl []
    (by simp [rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitution, rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitutionNondegenerate]) (by simp)
    rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitutionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitution_holds_complex : rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitutionNondegenerate) rfl []
    (by simp [rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitution, rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitutionNondegenerate]) (by simp)
    rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitutionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitution_holds_real : rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitution.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitutionNondegenerate) rfl []
    (by simp [rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitution, rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitutionNondegenerate]) (by simp)
    rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitutionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitution_holds_real_integer_exponents : rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitution.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitutionNondegenerate) rfl []
    (by simp [rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitution, rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitutionNondegenerate]) (by simp)
    rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitutionNondegenerate_holds_real_integer_exponents
