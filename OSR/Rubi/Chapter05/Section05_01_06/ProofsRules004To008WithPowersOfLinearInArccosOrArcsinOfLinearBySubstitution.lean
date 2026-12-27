module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_01_06.StatedRules001To037
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Toolkit.AffineSubstitution
import OSR.Toolkit.LinearSubstitution
import OSR.Toolkit.SubstitutionRule
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 5.1.6: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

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
open OSR OSR.Calculus OSR.Toolkit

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

theorem rubi05_01_06Rule004LinearPowerTimesPowerOfLinearInArccosOfLinearSubstitutionNondegenerate_holds_off_all_cuts : rubi05_01_06Rule004LinearPowerTimesPowerOfLinearInArccosOfLinearSubstitutionNondegenerate.HoldsOffAllCuts .complex :=
  rubi05_01_06Rule004LinearPowerTimesPowerOfLinearInArccosOfLinearSubstitutionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

theorem rubi05_01_06Rule004LinearPowerTimesPowerOfLinearInArccosOfLinearSubstitutionNondegenerate_holds_complex : rubi05_01_06Rule004LinearPowerTimesPowerOfLinearInArccosOfLinearSubstitutionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi05_01_06Rule004LinearPowerTimesPowerOfLinearInArccosOfLinearSubstitutionNondegenerate_holds_off_all_cuts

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

theorem rubi05_01_06Rule005QuadraticPowerTimesPowerOfLinearInArcsinOfLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi05_01_06Rule005QuadraticPowerTimesPowerOfLinearInArcsinOfLinearSubstitution .complex := .of_off_all_cuts (by decide) <|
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

theorem rubi05_01_06Rule006QuadraticPowerTimesPowerOfLinearInArccosOfLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi05_01_06Rule006QuadraticPowerTimesPowerOfLinearInArccosOfLinearSubstitution .complex := .of_off_all_cuts (by decide) <|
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

theorem rubi05_01_06Rule007LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArcsinOfLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi05_01_06Rule007LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArcsinOfLinearSubstitution .complex := .of_off_all_cuts (by decide) <|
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

theorem rubi05_01_06Rule008LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArccosOfLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi05_01_06Rule008LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArccosOfLinearSubstitution .complex := .of_off_all_cuts (by decide) <|
  rubi05_01_06Rule008LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArccosOfLinearSubstitution_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi05_01_06Rule004LinearPowerTimesPowerOfLinearInArccosOfLinearSubstitution_holds_complex_integer_exponents : rubi05_01_06Rule004LinearPowerTimesPowerOfLinearInArccosOfLinearSubstitution.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi05_01_06Rule004LinearPowerTimesPowerOfLinearInArccosOfLinearSubstitutionNondegenerate) rfl []
    (by simp [rubi05_01_06Rule004LinearPowerTimesPowerOfLinearInArccosOfLinearSubstitution, rubi05_01_06Rule004LinearPowerTimesPowerOfLinearInArccosOfLinearSubstitutionNondegenerate]) (by simp)
    rubi05_01_06Rule004LinearPowerTimesPowerOfLinearInArccosOfLinearSubstitutionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi05_01_06Rule004LinearPowerTimesPowerOfLinearInArccosOfLinearSubstitution_holds_complex : rubi05_01_06Rule004LinearPowerTimesPowerOfLinearInArccosOfLinearSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi05_01_06Rule004LinearPowerTimesPowerOfLinearInArccosOfLinearSubstitutionNondegenerate) rfl []
    (by simp [rubi05_01_06Rule004LinearPowerTimesPowerOfLinearInArccosOfLinearSubstitution, rubi05_01_06Rule004LinearPowerTimesPowerOfLinearInArccosOfLinearSubstitutionNondegenerate]) (by simp)
    rubi05_01_06Rule004LinearPowerTimesPowerOfLinearInArccosOfLinearSubstitutionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi05_01_06Rule004LinearPowerTimesPowerOfLinearInArccosOfLinearSubstitution_holds_real : rubi05_01_06Rule004LinearPowerTimesPowerOfLinearInArccosOfLinearSubstitution.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi05_01_06Rule004LinearPowerTimesPowerOfLinearInArccosOfLinearSubstitutionNondegenerate) rfl []
    (by simp [rubi05_01_06Rule004LinearPowerTimesPowerOfLinearInArccosOfLinearSubstitution, rubi05_01_06Rule004LinearPowerTimesPowerOfLinearInArccosOfLinearSubstitutionNondegenerate]) (by simp)
    rubi05_01_06Rule004LinearPowerTimesPowerOfLinearInArccosOfLinearSubstitutionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi05_01_06Rule004LinearPowerTimesPowerOfLinearInArccosOfLinearSubstitution_holds_real_integer_exponents : rubi05_01_06Rule004LinearPowerTimesPowerOfLinearInArccosOfLinearSubstitution.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi05_01_06Rule004LinearPowerTimesPowerOfLinearInArccosOfLinearSubstitutionNondegenerate) rfl []
    (by simp [rubi05_01_06Rule004LinearPowerTimesPowerOfLinearInArccosOfLinearSubstitution, rubi05_01_06Rule004LinearPowerTimesPowerOfLinearInArccosOfLinearSubstitutionNondegenerate]) (by simp)
    rubi05_01_06Rule004LinearPowerTimesPowerOfLinearInArccosOfLinearSubstitutionNondegenerate_holds_real_integer_exponents
