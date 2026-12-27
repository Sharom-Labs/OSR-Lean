module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter04.Section04_03_04_02.StatedRules001To023
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Toolkit.ConstantFactorSubstitution
import OSR.Toolkit.SummandsAndFactors
import OSR.Toolkit.Tangent
import OSR.Toolkit.Trigonometric
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.3.4.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_03_04_02Rule003TwoPowersOfLinearInTanTimesQuadraticBinomialInTanSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi04_03_04_02Rule003TwoPowersOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi04_03_04_02Rule003TwoPowersOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.4.2 (a+b tan)^m (c+d tan)^n (A+B tan+C tan^2):3"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))) (.app2 .add (.var "A") (.app2 .mul (.var "C") (.pow (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))))
  result := (.app2 .mul (.app2 .mul (.var "A") (.pow (.var "f") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))))]
  substs := [("I1", (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))]
  independent := ["a", "b", "c", "d", "e", "f", "A", "C", "m", "n"]
  conditions := [.eq (.var "A") (.var "C"),
    .ne (.var "f") (.int 0)]
  priority := 19049
  description := "RUBI 4.3.4.2 #3"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.3 Tangent/4.3.4.2 (a+b tan)^m (c+d tan)^n (A+B tan+C tan^2):3" "4 Trig functions/4.3 Tangent/4.3.4.2 (a+b tan)^m (c+d tan)^n (A+B tan+C tan^2).m#3"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rubi04_03_04_02Rule003TwoPowersOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate_holds_of_laws_integer_exponents (R : Type) [NontriviallyNormedField R] [CharZero R] (I : FieldInterpretation R)
    (dt : ∀ z, I.tanDefined z → HasDerivAt I.tan (1+I.tan z^2) z)
    (op : IsOpen {z | I.tanDefined z}) :
    SubstitutionHolds I "x" rubi04_03_04_02Rule003TwoPowersOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate.conditions rubi04_03_04_02Rule003TwoPowersOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate.body rubi04_03_04_02Rule003TwoPowersOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate.result rubi04_03_04_02Rule003TwoPowersOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate.integrals rubi04_03_04_02Rule003TwoPowersOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate.substs := by
  apply substitution_holds_with_constant_factor rubi04_03_04_02Rule003TwoPowersOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate.body (rubi04_03_04_02Rule003TwoPowersOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate.integrals[0]!).2 (rubi04_03_04_02Rule003TwoPowersOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate.substs[0]!).2
    (leftFactorOrSelf rubi04_03_04_02Rule003TwoPowersOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate.result) (by decide) (by decide)
  intro env hc t hF
  have im : I.toInt? (-1:R) = some (-1) := (I.toInt?_eq _ _).2 (by norm_num)
  have i2 : I.toInt? (2:R) = some 2 := (I.toInt?_eq _ _).2 (by norm_num)
  have gac := hc _ (show rubi04_03_04_02Rule003TwoPowersOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate.conditions[0]! ∈ rubi04_03_04_02Rule003TwoPowersOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate.conditions by simp [rubi04_03_04_02Rule003TwoPowersOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate])
  have gf := hc _ (show rubi04_03_04_02Rule003TwoPowersOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate.conditions[1]! ∈ rubi04_03_04_02Rule003TwoPowersOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate.conditions by simp [rubi04_03_04_02Rule003TwoPowersOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate])
  rnorm [rubi04_03_04_02Rule003TwoPowersOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate, Condition.Holds,Defined,eval] at gac gf
  let z := env "e"+env "f"*t
  let u := I.tan z
  have ht := hF.self_of_nhds
  rnorm [rubi04_03_04_02Rule003TwoPowersOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate, Defined, eval, i2] at ht
  obtain ⟨m,hm,dm⟩ := (show ∃ m, I.toInt? (env "m") = some m ∧ (m<0 → env "a"+env "b"*u≠0) by tauto)
  obtain ⟨n,hn,dn⟩ := (show ∃ n, I.toInt? (env "n") = some n ∧ (n<0 → env "c"+env "d"*u≠0) by tauto)
  have tanok : I.tanDefined z := by tauto
  have nearA : m<0 → ∀ᶠ w in 𝓝 u, env "a"+env "b"*w≠0 := fun h => (continuousAt_const.add (continuousAt_const.mul continuousAt_id)).eventually_ne (dm h)
  have nearB : n<0 → ∀ᶠ w in 𝓝 u, env "c"+env "d"*w≠0 := fun h => (continuousAt_const.add (continuousAt_const.mul continuousAt_id)).eventually_ne (dn h)
  have nearPole := (continuousAt_const.add (continuousAt_const.mul continuousAt_id)).tendsto (op.mem_nhds tanok)
  have dz := ((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e")
  have dU := (dt z tanok).comp t dz
  rnorm [rubi04_03_04_02Rule003TwoPowersOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate, leftFactorOrSelf, Defined, eval, im, i2, hm, hn]
  refine ⟨gf, nearPole, ⟨nearA,nearB⟩, _, dU, ?_⟩
  dsimp [z]
  rw [gac]
  generalize I.tan (env "e"+env "f"*t) = T
  generalize (env "a"+env "b"*T)^m = M
  generalize (env "c"+env "d"*T)^n = N
  field_simp [gf]

theorem rubi04_03_04_02Rule003TwoPowersOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate_holds_real_integer_exponents : rubi04_03_04_02Rule003TwoPowersOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate.Holds .real := by
  apply rubi04_03_04_02Rule003TwoPowersOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate_holds_of_laws_integer_exponents ℝ FieldInterpretation.real
  · intro z hz
    apply (Real.hasDerivAt_tan hz).congr_deriv
    change 1/Real.cos z^2 = 1+Real.tan z^2
    rw [Real.tan_eq_sin_div_cos]
    change Real.cos z ≠ 0 at hz
    field_simp [hz]
    linear_combination -Real.sin_sq_add_cos_sq z
  · exact isOpen_ne_fun Real.continuous_cos continuous_const

theorem rubi04_03_04_02Rule003TwoPowersOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate_holds_complex_integer_exponents : rubi04_03_04_02Rule003TwoPowersOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate.Holds .complex := by
  apply rubi04_03_04_02Rule003TwoPowersOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate_holds_of_laws_integer_exponents ℂ FieldInterpretation.complex
  · intro z hz
    apply (Complex.hasDerivAt_tan hz).congr_deriv
    change 1/Complex.cos z^2 = 1+Complex.tan z^2
    rw [Complex.tan_eq_sin_div_cos]
    change Complex.cos z ≠ 0 at hz
    field_simp [hz]
    linear_combination -Complex.sin_sq_add_cos_sq z
  · exact isOpen_ne_fun Complex.continuous_cos continuous_const

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp]
  _root_.OSR.Rubi.rubi04_03_04_02Rule001TwoPowersOfLinearInTanTimesQuadraticInTanRewriting
  _root_.OSR.Rubi.rubi04_03_04_02Rule015TwoPowersOfLinearInTanTimesQuadraticBinomialInTanReductionListCopy
  _root_.OSR.Rubi.rubi04_03_04_02Rule004LinearInTanTimesPowerOfLinearInTanTimesQuadraticInTanReduction
  _root_.OSR.Rubi.rubi04_03_04_02Rule014TwoPowersOfLinearInTanTimesQuadraticInTanReduction
  _root_.OSR.Rubi.rubi04_03_04_02Rule002TwoPowersOfLinearInTanTimesQuadraticBinomialInTanRewriting
  _root_.OSR.Rubi.rubi04_03_04_02Rule007LinearInTanTimesPowerOfLinearInTanTimesQuadraticBinomialInTanReductionListCopy
  _root_.OSR.Rubi.rubi04_03_04_02Rule006LinearInTanTimesPowerOfLinearInTanTimesQuadraticInTanReductionListCopy
  _root_.OSR.Rubi.rubi04_03_04_02Rule003TwoPowersOfLinearInTanTimesQuadraticBinomialInTanSubstitution
  _root_.OSR.Toolkit.conditionBCPlusADNonzero
  _root_.OSR.Rubi.rubi04_03_04_02Rule005LinearInTanTimesPowerOfLinearInTanTimesQuadraticBinomialInTanReduction
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.3.4.2 #3: rewriting as another integral. -/
theorem rubi04_03_04_02Rule003TwoPowersOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (tand : ∀ a b t, I.tanDefined (a + b * t) →
      HasDerivAt (fun v => I.tan (a + b * v)) ((1 + I.tan (a + b * t) ^ 2) * b) t) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_03_04_02Rule003TwoPowersOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate.conditions
      rubi04_03_04_02Rule003TwoPowersOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate.body
      rubi04_03_04_02Rule003TwoPowersOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate.result rubi04_03_04_02Rule003TwoPowersOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate.integrals
        rubi04_03_04_02Rule003TwoPowersOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate.substs := by
  intro env hcs t hF
  simp [rubi04_03_04_02Rule003TwoPowersOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "A" = A, env "C" = C at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨rfl, hf⟩ := hcs
  have hb1 : ∀ᶠ x in 𝓝 t, I.tanDefined (e + f * x) := by tauto
  have hb2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.tan (e + f * x)) m := by tauto
  have hb3 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * I.tan (e + f * x)) n := by tauto
  refine ⟨⟨hb1, K.defined_affine_nhds hb2.self_of_nhds, K.defined_affine_nhds hb3.self_of_nhds⟩,
    fun Φ h1 => ⟨Or.inl hf, ?_⟩⟩
  refine ((h1.comp t (tand e f t hb1.self_of_nhds)).const_mul _).congr_deriv ?_
  field_simp

theorem rubi04_03_04_02Rule003TwoPowersOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate_holds_real : rubi04_03_04_02Rule003TwoPowersOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate.HoldsForAllExponents .real :=
  rubi04_03_04_02Rule003TwoPowersOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.hasDerivAt_real_fieldInterpretation_tan_linear

theorem rubi04_03_04_02Rule003TwoPowersOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate_holds_off_all_cuts : rubi04_03_04_02Rule003TwoPowersOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate.HoldsOffAllCuts .complex :=
  rubi04_03_04_02Rule003TwoPowersOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.hasDerivAt_complex_fieldInterpretation_tan_linear

theorem rubi04_03_04_02Rule003TwoPowersOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate_holds_complex : rubi04_03_04_02Rule003TwoPowersOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_03_04_02Rule003TwoPowersOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_03_04_02Rule003TwoPowersOfLinearInTanTimesQuadraticBinomialInTanSubstitution_holds_complex_integer_exponents : rubi04_03_04_02Rule003TwoPowersOfLinearInTanTimesQuadraticBinomialInTanSubstitution.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_03_04_02Rule003TwoPowersOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate) rfl []
    (by simp [rubi04_03_04_02Rule003TwoPowersOfLinearInTanTimesQuadraticBinomialInTanSubstitution, rubi04_03_04_02Rule003TwoPowersOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate]) (by simp)
    rubi04_03_04_02Rule003TwoPowersOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_03_04_02Rule003TwoPowersOfLinearInTanTimesQuadraticBinomialInTanSubstitution_holds_complex : rubi04_03_04_02Rule003TwoPowersOfLinearInTanTimesQuadraticBinomialInTanSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_03_04_02Rule003TwoPowersOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate) rfl []
    (by simp [rubi04_03_04_02Rule003TwoPowersOfLinearInTanTimesQuadraticBinomialInTanSubstitution, rubi04_03_04_02Rule003TwoPowersOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate]) (by simp)
    rubi04_03_04_02Rule003TwoPowersOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_03_04_02Rule003TwoPowersOfLinearInTanTimesQuadraticBinomialInTanSubstitution_holds_real : rubi04_03_04_02Rule003TwoPowersOfLinearInTanTimesQuadraticBinomialInTanSubstitution.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_03_04_02Rule003TwoPowersOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate) rfl []
    (by simp [rubi04_03_04_02Rule003TwoPowersOfLinearInTanTimesQuadraticBinomialInTanSubstitution, rubi04_03_04_02Rule003TwoPowersOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate]) (by simp)
    rubi04_03_04_02Rule003TwoPowersOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_03_04_02Rule003TwoPowersOfLinearInTanTimesQuadraticBinomialInTanSubstitution_holds_real_integer_exponents : rubi04_03_04_02Rule003TwoPowersOfLinearInTanTimesQuadraticBinomialInTanSubstitution.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_03_04_02Rule003TwoPowersOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate) rfl []
    (by simp [rubi04_03_04_02Rule003TwoPowersOfLinearInTanTimesQuadraticBinomialInTanSubstitution, rubi04_03_04_02Rule003TwoPowersOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate]) (by simp)
    rubi04_03_04_02Rule003TwoPowersOfLinearInTanTimesQuadraticBinomialInTanSubstitutionNondegenerate_holds_real_integer_exponents
