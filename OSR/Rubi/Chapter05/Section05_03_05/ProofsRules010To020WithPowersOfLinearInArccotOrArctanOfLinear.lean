module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_05.StatedRules001To020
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

/-! # Rubi section 5.3.5: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.5 u (a+b arctan(c+d x))^p:10"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "f") (.var "x")) (.pow (.var "d") (.int (-1))))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.var "x") (.int (-1)))))) (.var "p"))))]
  substs := [("I1", (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 19027
  description := "RUBI 5.3.5 #10"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.5 u (a+b arctan(c+d x))^p:10" "5 Inverse trig functions/5.3 Inverse tangent/5.3.5 u (a+b arctan(c+d x))^p.m#10"

end

section
open OSR OSR.Calculus OSR.Toolkit

/-- RUBI rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate: `x ↦ c + d x`, up to identities on 1 subterm. -/
theorem rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate_holds_of_laws_integer_exponents {𝕜 : Type} [NontriviallyNormedField 𝕜] (I : FieldInterpretation 𝕜) :
    SubstitutionHolds I "x" rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate.conditions rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate.body rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate.result rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate.integrals
      rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate.substs := by
  have hm1 : I.toInt? (-1 : 𝕜) = some (-1) := by simpa using FieldInterpretation.toInt?_cast I (-1)
  have hd0 : ∀ env : String → 𝕜, (∀ k ∈ rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate.conditions, k.Holds I env) → env "d" ≠ 0 :=
    fun env hcs => by simpa [Condition.Holds, Defined, eval] using hcs (.ne (.var "d") (.int 0)) (by simp [rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate])
  exact substitutionHolds_cPlusDTimesX_of_equal_values (I := I) rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate.body (rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate.integrals.head!.2) (c := "c") (d := "d")
    (by decide) (by decide) (by decide) hd0 (fun env hcs w => by
      have hd := hd0 env hcs
      have e1 : rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate.body = Expr.subst [("y1", (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))] ((.app2 .mul (.pow (.var "y1") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))) (.var "p")))) := by rfl
      have e2 : Expr.subst [("x", cPlusDTimesX "c" "d")] (rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate.integrals.head!.2) =
          Expr.subst [("y1", (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.pow (.var "d") (.int (-1))))))] ((.app2 .mul (.pow (.var "y1") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))) (.var "p")))) := by rfl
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

theorem rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate_holds_real_integer_exponents : rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate.Holds .real := rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate_holds_complex_integer_exponents : rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate.Holds .complex := rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 5.3.5 #10: rewriting as another integral. -/
theorem rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (atc : ArctanDerivativeLaws I) (oc : StrictOrderLaws I) :
    SubstitutionHoldsForAllExponents I P "x" rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate.conditions
      rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate.body rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate.result
      rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate.integrals rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate.substs := by
  intro env hcs t hF
  simp [rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, ⟨hbb, hbc⟩, hbd⟩ := hF
  obtain ⟨hi1, ho1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (c + d * x)⁻¹ ^ 2 = 0 ∨ P.powDefined (1 + (c + d * x)⁻¹ ^ 2) (-1) :=
    hbc.mono fun x h => Or.inl (atc.ne _ h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbb.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbci0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbci.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (c + d * t), P.powDefined ((d * e + (-(c * f))) * d⁻¹ + f * x * d⁻¹) m :=
    ((((hasDerivAt_id' (c + d * t)).const_mul _).mul_const _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ (by
      show P.powDefined ((d * e + (-(c * f))) * d⁻¹ + f * (c + d * t) * d⁻¹) m
      have hw := hba.self_of_nhds
      rw [show e + f * t = (d * e + (-(c * f))) * d⁻¹ + f * (c + d * t) * d⁻¹ by field_simp; grind]
        at hw
      exact K.defined_of_eq_add_int (0) hw (by push_cast; ring)))
  have hu2 : ∀ᶠ x in 𝓝 (c + d * t), ¬x = 0 ∨ P.powDefined x (-1) :=
    Filter.Eventually.mono (isOpen_ne.mem_nhds (hbb0 : c + d * t ≠ 0)) fun _ hw => Or.inl hw
  have hu3 : ∀ᶠ x in 𝓝 (c + d * t), I.arctanDefined (x⁻¹) :=
    ((hasDerivAt_id' (c + d * t)).fun_inv hbb0).continuousAt.eventually
      (atc.nhds _ hbc.self_of_nhds)
  have hu4 : ∀ᶠ x in 𝓝 (c + d * t), P.powDefined (a + b * I.arctan (x⁻¹)) p :=
    (((hasDerivAt_fun_comp (f := fun x => x⁻¹) (atc.arctan _ hbc.self_of_nhds)
      ((hasDerivAt_id' (c + d * t)).fun_inv hbb0)).const_mul _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ hbd.self_of_nhds)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((hasDerivAt_fun_comp (f := fun v => c + d * v) h1 (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).congr_deriv ?_
  have ha1 : (d * e + (-(c * f))) * d⁻¹ + f * (c + d * t) * d⁻¹ = e + f * t := by
    field_simp
    grind
  simp only [ha1]
  clear hu1 hu2 hu3 hu4 hba hbb hbc hbd hbci h1
  generalize P.pow (a + b * I.arctan ((c + d * t)⁻¹)) p = W1 at *
  generalize I.arctan ((c + d * t)⁻¹) = z1 at *
  generalize P.pow (e + f * t) m = W2 at *
  have hfa1 : 1 + (c + d * t)⁻¹ ^ 2 = (1 + (c + d * t) ^ 2) * ((c + d * t) ^ 2)⁻¹ := by field_simp
    <;> ring
  simp only [hfa1] at *
  have hzW0 : 1 + (c + d * t) ^ 2 ≠ 0 := left_ne_zero_of_mul hbci0
  generalize hzW : 1 + (c + d * t) ^ 2 = zW at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz2 : c + d * t = z2 at *
  generalize hz4 : a + b * z1 = z4 at *
  field_simp

theorem rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate_holds_real : rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate.HoldsForAllExponents .real :=
  rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real ArctanDerivativeLaws.real StrictOrderLaws.real

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 5.3.5 #11: rewriting as the same integral. -/
theorem rubi05_03_05Rule011LinearPowerTimesPowerOfLinearInArctanOfLinearUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_05Rule011LinearPowerTimesPowerOfLinearInArctanOfLinearUnevaluated.conditions
      rubi05_03_05Rule011LinearPowerTimesPowerOfLinearInArctanOfLinearUnevaluated.body rubi05_03_05Rule011LinearPowerTimesPowerOfLinearInArctanOfLinearUnevaluated.result
      rubi05_03_05Rule011LinearPowerTimesPowerOfLinearInArctanOfLinearUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi05_03_05Rule011LinearPowerTimesPowerOfLinearInArctanOfLinearUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi05_03_05Rule011LinearPowerTimesPowerOfLinearInArctanOfLinearUnevaluated_holds_real : rubi05_03_05Rule011LinearPowerTimesPowerOfLinearInArctanOfLinearUnevaluated.HoldsForAllExponents .real :=
  rubi05_03_05Rule011LinearPowerTimesPowerOfLinearInArctanOfLinearUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi05_03_05Rule011LinearPowerTimesPowerOfLinearInArctanOfLinearUnevaluated_holds_complex : rubi05_03_05Rule011LinearPowerTimesPowerOfLinearInArctanOfLinearUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi05_03_05Rule011LinearPowerTimesPowerOfLinearInArctanOfLinearUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- 5.3.5 #12: rewriting as the same integral. -/
theorem rubi05_03_05Rule012LinearPowerTimesPowerOfLinearInArccotOfLinearUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_05Rule012LinearPowerTimesPowerOfLinearInArccotOfLinearUnevaluated.conditions
      rubi05_03_05Rule012LinearPowerTimesPowerOfLinearInArccotOfLinearUnevaluated.body rubi05_03_05Rule012LinearPowerTimesPowerOfLinearInArccotOfLinearUnevaluated.result
      rubi05_03_05Rule012LinearPowerTimesPowerOfLinearInArccotOfLinearUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi05_03_05Rule012LinearPowerTimesPowerOfLinearInArccotOfLinearUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  simp only [K.pow_neg_one] at *
  tauto

theorem rubi05_03_05Rule012LinearPowerTimesPowerOfLinearInArccotOfLinearUnevaluated_holds_real : rubi05_03_05Rule012LinearPowerTimesPowerOfLinearInArccotOfLinearUnevaluated.HoldsForAllExponents .real :=
  rubi05_03_05Rule012LinearPowerTimesPowerOfLinearInArccotOfLinearUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi05_03_05Rule012LinearPowerTimesPowerOfLinearInArccotOfLinearUnevaluated_holds_complex : rubi05_03_05Rule012LinearPowerTimesPowerOfLinearInArccotOfLinearUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi05_03_05Rule012LinearPowerTimesPowerOfLinearInArccotOfLinearUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

/-! Rules whose substitution is `y = a + b x`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi05_03_05Rule017QuadraticPowerTimesPowerOfLinearInArctanOfLinearSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi05_03_05Rule017QuadraticPowerTimesPowerOfLinearInArctanOfLinearSubstitution.x rubi05_03_05Rule017QuadraticPowerTimesPowerOfLinearInArctanOfLinearSubstitution.conditions rubi05_03_05Rule017QuadraticPowerTimesPowerOfLinearInArctanOfLinearSubstitution.body rubi05_03_05Rule017QuadraticPowerTimesPowerOfLinearInArctanOfLinearSubstitution.result
      rubi05_03_05Rule017QuadraticPowerTimesPowerOfLinearInArctanOfLinearSubstitution.integrals rubi05_03_05Rule017QuadraticPowerTimesPowerOfLinearInArctanOfLinearSubstitution.substs :=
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
        simp [evalWithPowers, show rubi05_03_05Rule017QuadraticPowerTimesPowerOfLinearInArctanOfLinearSubstitution.x = "x" from rfl, -mul_eq_mul_left_iff]
        linear_combination env "C" * h₁ + (env "A" * env "d" - env "B" * env "c") * h₂))
    (.var rfl) (by decide)) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _ .of_linear_substitution)))
    (.var rfl) (by decide))

theorem rubi05_03_05Rule017QuadraticPowerTimesPowerOfLinearInArctanOfLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi05_03_05Rule017QuadraticPowerTimesPowerOfLinearInArctanOfLinearSubstitution .real :=
  rubi05_03_05Rule017QuadraticPowerTimesPowerOfLinearInArctanOfLinearSubstitution_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi05_03_05Rule017QuadraticPowerTimesPowerOfLinearInArctanOfLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi05_03_05Rule017QuadraticPowerTimesPowerOfLinearInArctanOfLinearSubstitution .complex := .of_off_all_cuts (by decide) <|
  rubi05_03_05Rule017QuadraticPowerTimesPowerOfLinearInArctanOfLinearSubstitution_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex

theorem rubi05_03_05Rule018QuadraticPowerTimesPowerOfLinearInArccotOfLinearSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi05_03_05Rule018QuadraticPowerTimesPowerOfLinearInArccotOfLinearSubstitution.x rubi05_03_05Rule018QuadraticPowerTimesPowerOfLinearInArccotOfLinearSubstitution.conditions rubi05_03_05Rule018QuadraticPowerTimesPowerOfLinearInArccotOfLinearSubstitution.body rubi05_03_05Rule018QuadraticPowerTimesPowerOfLinearInArccotOfLinearSubstitution.result
      rubi05_03_05Rule018QuadraticPowerTimesPowerOfLinearInArccotOfLinearSubstitution.integrals rubi05_03_05Rule018QuadraticPowerTimesPowerOfLinearInArccotOfLinearSubstitution.substs :=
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
        simp [evalWithPowers, show rubi05_03_05Rule018QuadraticPowerTimesPowerOfLinearInArccotOfLinearSubstitution.x = "x" from rfl, -mul_eq_mul_left_iff]
        linear_combination env "C" * h₁ + (env "A" * env "d" - env "B" * env "c") * h₂))
    (.var rfl) (by decide)) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _ (.pow
    .of_linear_substitution (.int _) (by decide))))) (.var rfl) (by decide))

theorem rubi05_03_05Rule018QuadraticPowerTimesPowerOfLinearInArccotOfLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi05_03_05Rule018QuadraticPowerTimesPowerOfLinearInArccotOfLinearSubstitution .real :=
  rubi05_03_05Rule018QuadraticPowerTimesPowerOfLinearInArccotOfLinearSubstitution_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi05_03_05Rule018QuadraticPowerTimesPowerOfLinearInArccotOfLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi05_03_05Rule018QuadraticPowerTimesPowerOfLinearInArccotOfLinearSubstitution .complex := .of_off_all_cuts (by decide) <|
  rubi05_03_05Rule018QuadraticPowerTimesPowerOfLinearInArccotOfLinearSubstitution_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex

theorem rubi05_03_05Rule019LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArctanOfLinearSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi05_03_05Rule019LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArctanOfLinearSubstitution.x rubi05_03_05Rule019LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArctanOfLinearSubstitution.conditions rubi05_03_05Rule019LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArctanOfLinearSubstitution.body rubi05_03_05Rule019LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArctanOfLinearSubstitution.result
      rubi05_03_05Rule019LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArctanOfLinearSubstitution.integrals rubi05_03_05Rule019LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArctanOfLinearSubstitution.substs :=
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
        simp [evalWithPowers, show rubi05_03_05Rule019LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArctanOfLinearSubstitution.x = "x" from rfl, -mul_eq_mul_left_iff]
        linear_combination env "C" * h₁ + (env "A" * env "d" - env "B" * env "c") * h₂))
    (.var rfl) (by decide))) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _ .of_linear_substitution)))
    (.var rfl) (by decide))

theorem rubi05_03_05Rule019LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArctanOfLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi05_03_05Rule019LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArctanOfLinearSubstitution .real :=
  rubi05_03_05Rule019LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArctanOfLinearSubstitution_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi05_03_05Rule019LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArctanOfLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi05_03_05Rule019LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArctanOfLinearSubstitution .complex := .of_off_all_cuts (by decide) <|
  rubi05_03_05Rule019LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArctanOfLinearSubstitution_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex

theorem rubi05_03_05Rule020LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArccotOfLinearSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi05_03_05Rule020LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArccotOfLinearSubstitution.x rubi05_03_05Rule020LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArccotOfLinearSubstitution.conditions rubi05_03_05Rule020LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArccotOfLinearSubstitution.body rubi05_03_05Rule020LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArccotOfLinearSubstitution.result
      rubi05_03_05Rule020LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArccotOfLinearSubstitution.integrals rubi05_03_05Rule020LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArccotOfLinearSubstitution.substs :=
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
        simp [evalWithPowers, show rubi05_03_05Rule020LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArccotOfLinearSubstitution.x = "x" from rfl, -mul_eq_mul_left_iff]
        linear_combination env "C" * h₁ + (env "A" * env "d" - env "B" * env "c") * h₂))
    (.var rfl) (by decide))) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _ (.pow
    .of_linear_substitution (.int _) (by decide))))) (.var rfl) (by decide))

theorem rubi05_03_05Rule020LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArccotOfLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi05_03_05Rule020LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArccotOfLinearSubstitution .real :=
  rubi05_03_05Rule020LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArccotOfLinearSubstitution_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi05_03_05Rule020LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArccotOfLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi05_03_05Rule020LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArccotOfLinearSubstitution .complex := .of_off_all_cuts (by decide) <|
  rubi05_03_05Rule020LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArccotOfLinearSubstitution_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitution_holds_complex_integer_exponents : rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitution.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate) rfl []
    (by simp [rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitution, rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate]) (by simp)
    rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitution_holds_real : rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitution.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate) rfl []
    (by simp [rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitution, rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate]) (by simp)
    rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitution_holds_real_integer_exponents : rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitution.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate) rfl []
    (by simp [rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitution, rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate]) (by simp)
    rubi05_03_05Rule010LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate_holds_real_integer_exponents
