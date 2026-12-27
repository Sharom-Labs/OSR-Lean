module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter05.Section05_01_06.StatedRules001To037
import Mathlib.Data.String.Basic
import OSR.FractionalPower.Functions
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Toolkit.LinearSubstitution
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 5.1.6: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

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

theorem rubi05_01_06Rule001PowerOfLinearInArcsinOfLinearSubstitutionNondegenerate_holds_off_all_cuts : rubi05_01_06Rule001PowerOfLinearInArcsinOfLinearSubstitutionNondegenerate.HoldsOffAllCuts .complex :=
  rubi05_01_06Rule001PowerOfLinearInArcsinOfLinearSubstitutionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

theorem rubi05_01_06Rule001PowerOfLinearInArcsinOfLinearSubstitutionNondegenerate_holds_complex : rubi05_01_06Rule001PowerOfLinearInArcsinOfLinearSubstitutionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi05_01_06Rule001PowerOfLinearInArcsinOfLinearSubstitutionNondegenerate_holds_off_all_cuts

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

theorem rubi05_01_06Rule002PowerOfLinearInArccosOfLinearSubstitutionNondegenerate_holds_off_all_cuts : rubi05_01_06Rule002PowerOfLinearInArccosOfLinearSubstitutionNondegenerate.HoldsOffAllCuts .complex :=
  rubi05_01_06Rule002PowerOfLinearInArccosOfLinearSubstitutionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

theorem rubi05_01_06Rule002PowerOfLinearInArccosOfLinearSubstitutionNondegenerate_holds_complex : rubi05_01_06Rule002PowerOfLinearInArccosOfLinearSubstitutionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi05_01_06Rule002PowerOfLinearInArccosOfLinearSubstitutionNondegenerate_holds_off_all_cuts

end

/-! Rules whose substitution is `y = a + b x`. -/

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi05_01_06Rule001PowerOfLinearInArcsinOfLinearSubstitution_holds_complex_integer_exponents : rubi05_01_06Rule001PowerOfLinearInArcsinOfLinearSubstitution.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi05_01_06Rule001PowerOfLinearInArcsinOfLinearSubstitutionNondegenerate) rfl []
    (by simp [rubi05_01_06Rule001PowerOfLinearInArcsinOfLinearSubstitution, rubi05_01_06Rule001PowerOfLinearInArcsinOfLinearSubstitutionNondegenerate]) (by simp)
    rubi05_01_06Rule001PowerOfLinearInArcsinOfLinearSubstitutionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi05_01_06Rule001PowerOfLinearInArcsinOfLinearSubstitution_holds_complex : rubi05_01_06Rule001PowerOfLinearInArcsinOfLinearSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi05_01_06Rule001PowerOfLinearInArcsinOfLinearSubstitutionNondegenerate) rfl []
    (by simp [rubi05_01_06Rule001PowerOfLinearInArcsinOfLinearSubstitution, rubi05_01_06Rule001PowerOfLinearInArcsinOfLinearSubstitutionNondegenerate]) (by simp)
    rubi05_01_06Rule001PowerOfLinearInArcsinOfLinearSubstitutionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi05_01_06Rule001PowerOfLinearInArcsinOfLinearSubstitution_holds_real : rubi05_01_06Rule001PowerOfLinearInArcsinOfLinearSubstitution.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi05_01_06Rule001PowerOfLinearInArcsinOfLinearSubstitutionNondegenerate) rfl []
    (by simp [rubi05_01_06Rule001PowerOfLinearInArcsinOfLinearSubstitution, rubi05_01_06Rule001PowerOfLinearInArcsinOfLinearSubstitutionNondegenerate]) (by simp)
    rubi05_01_06Rule001PowerOfLinearInArcsinOfLinearSubstitutionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi05_01_06Rule001PowerOfLinearInArcsinOfLinearSubstitution_holds_real_integer_exponents : rubi05_01_06Rule001PowerOfLinearInArcsinOfLinearSubstitution.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi05_01_06Rule001PowerOfLinearInArcsinOfLinearSubstitutionNondegenerate) rfl []
    (by simp [rubi05_01_06Rule001PowerOfLinearInArcsinOfLinearSubstitution, rubi05_01_06Rule001PowerOfLinearInArcsinOfLinearSubstitutionNondegenerate]) (by simp)
    rubi05_01_06Rule001PowerOfLinearInArcsinOfLinearSubstitutionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi05_01_06Rule002PowerOfLinearInArccosOfLinearSubstitution_holds_complex_integer_exponents : rubi05_01_06Rule002PowerOfLinearInArccosOfLinearSubstitution.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi05_01_06Rule002PowerOfLinearInArccosOfLinearSubstitutionNondegenerate) rfl []
    (by simp [rubi05_01_06Rule002PowerOfLinearInArccosOfLinearSubstitution, rubi05_01_06Rule002PowerOfLinearInArccosOfLinearSubstitutionNondegenerate]) (by simp)
    rubi05_01_06Rule002PowerOfLinearInArccosOfLinearSubstitutionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi05_01_06Rule002PowerOfLinearInArccosOfLinearSubstitution_holds_complex : rubi05_01_06Rule002PowerOfLinearInArccosOfLinearSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi05_01_06Rule002PowerOfLinearInArccosOfLinearSubstitutionNondegenerate) rfl []
    (by simp [rubi05_01_06Rule002PowerOfLinearInArccosOfLinearSubstitution, rubi05_01_06Rule002PowerOfLinearInArccosOfLinearSubstitutionNondegenerate]) (by simp)
    rubi05_01_06Rule002PowerOfLinearInArccosOfLinearSubstitutionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi05_01_06Rule002PowerOfLinearInArccosOfLinearSubstitution_holds_real : rubi05_01_06Rule002PowerOfLinearInArccosOfLinearSubstitution.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi05_01_06Rule002PowerOfLinearInArccosOfLinearSubstitutionNondegenerate) rfl []
    (by simp [rubi05_01_06Rule002PowerOfLinearInArccosOfLinearSubstitution, rubi05_01_06Rule002PowerOfLinearInArccosOfLinearSubstitutionNondegenerate]) (by simp)
    rubi05_01_06Rule002PowerOfLinearInArccosOfLinearSubstitutionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi05_01_06Rule002PowerOfLinearInArccosOfLinearSubstitution_holds_real_integer_exponents : rubi05_01_06Rule002PowerOfLinearInArccosOfLinearSubstitution.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi05_01_06Rule002PowerOfLinearInArccosOfLinearSubstitutionNondegenerate) rfl []
    (by simp [rubi05_01_06Rule002PowerOfLinearInArccosOfLinearSubstitution, rubi05_01_06Rule002PowerOfLinearInArccosOfLinearSubstitutionNondegenerate]) (by simp)
    rubi05_01_06Rule002PowerOfLinearInArccosOfLinearSubstitutionNondegenerate_holds_real_integer_exponents
