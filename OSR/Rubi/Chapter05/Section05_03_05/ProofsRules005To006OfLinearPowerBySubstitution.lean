module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_05.StatedRules001To020
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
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

/-- integration.rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.5 u (a+b arctan(c+d x))^p:5"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.var "f") (.var "x")) (.pow (.var "d") (.int (-1)))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.var "x")))) (.var "p"))))]
  substs := [("I1", (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int 0),
    .int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 19604
  description := "RUBI 5.3.5 #5"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.5 u (a+b arctan(c+d x))^p:5" "5 Inverse trig functions/5.3 Inverse tangent/5.3.5 u (a+b arctan(c+d x))^p.m#5"

/-- integration.rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.5 u (a+b arctan(c+d x))^p:6"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.var "f") (.var "x")) (.pow (.var "d") (.int (-1)))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.var "x") (.int (-1)))))) (.var "p"))))]
  substs := [("I1", (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int 0),
    .int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 19346
  description := "RUBI 5.3.5 #6"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.5 u (a+b arctan(c+d x))^p:6" "5 Inverse trig functions/5.3 Inverse tangent/5.3.5 u (a+b arctan(c+d x))^p.m#6"

end

section
open OSR OSR.Calculus OSR.Toolkit

/-- RUBI rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate: `x ↦ c + d x`, up to identities on 1 subterm. -/
theorem rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate_holds_of_laws_integer_exponents {𝕜 : Type} [NontriviallyNormedField 𝕜] (I : FieldInterpretation 𝕜) :
    SubstitutionHolds I "x" rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate.conditions rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate.body rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate.result rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate.integrals
      rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate.substs := by
  have hm1 : I.toInt? (-1 : 𝕜) = some (-1) := by simpa using FieldInterpretation.toInt?_cast I (-1)
  have hd0 : ∀ env : String → 𝕜, (∀ k ∈ rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate.conditions, k.Holds I env) → env "d" ≠ 0 :=
    fun env hcs => by simpa [Condition.Holds, Defined, eval] using hcs (.ne (.var "d") (.int 0)) (by simp [rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate])
  exact substitutionHolds_cPlusDTimesX_of_equal_values (I := I) rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate.body (rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate.integrals.head!.2) (c := "c") (d := "d")
    (by decide) (by decide) (by decide) hd0 (fun env hcs w => by
      have hd := hd0 env hcs
      have hr0 := hcs (.eq (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int 0)) (by simp [rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate])
      simp [Condition.Holds, Defined, eval] at hr0
      have e1 : rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate.body = Expr.subst [("y1", (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))] ((.app2 .mul (.pow (.var "y1") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "p")))) := by rfl
      have e2 : Expr.subst [("x", cPlusDTimesX "c" "d")] (rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate.integrals.head!.2) =
          Expr.subst [("y1", (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.pow (.var "d") (.int (-1)))))] ((.app2 .mul (.pow (.var "y1") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "p")))) := by rfl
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

theorem rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate_holds_real_integer_exponents : rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate.Holds .real := rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate_holds_complex_integer_exponents : rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate.Holds .complex := rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

/-- RUBI rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate: `x ↦ c + d x`, up to identities on 1 subterm. -/
theorem rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate_holds_of_laws_integer_exponents {𝕜 : Type} [NontriviallyNormedField 𝕜] (I : FieldInterpretation 𝕜) :
    SubstitutionHolds I "x" rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate.conditions rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate.body rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate.result rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate.integrals
      rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate.substs := by
  have hm1 : I.toInt? (-1 : 𝕜) = some (-1) := by simpa using FieldInterpretation.toInt?_cast I (-1)
  have hd0 : ∀ env : String → 𝕜, (∀ k ∈ rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate.conditions, k.Holds I env) → env "d" ≠ 0 :=
    fun env hcs => by simpa [Condition.Holds, Defined, eval] using hcs (.ne (.var "d") (.int 0)) (by simp [rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate])
  exact substitutionHolds_cPlusDTimesX_of_equal_values (I := I) rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate.body (rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate.integrals.head!.2) (c := "c") (d := "d")
    (by decide) (by decide) (by decide) hd0 (fun env hcs w => by
      have hd := hd0 env hcs
      have hr0 := hcs (.eq (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int 0)) (by simp [rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate])
      simp [Condition.Holds, Defined, eval] at hr0
      have e1 : rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate.body = Expr.subst [("y1", (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))] ((.app2 .mul (.pow (.var "y1") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))) (.var "p")))) := by rfl
      have e2 : Expr.subst [("x", cPlusDTimesX "c" "d")] (rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate.integrals.head!.2) =
          Expr.subst [("y1", (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.pow (.var "d") (.int (-1)))))] ((.app2 .mul (.pow (.var "y1") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))) (.var "p")))) := by rfl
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

theorem rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate_holds_real_integer_exponents : rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate.Holds .real := rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate_holds_complex_integer_exponents : rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate.Holds .complex := rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 5.3.5 #5: rewriting as another integral. -/
theorem rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (atc : ArctanDerivativeLaws I) (oc : StrictOrderLaws I) :
    SubstitutionHoldsForAllExponents I P "x" rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate.conditions
      rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate.body rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate.result
      rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate.integrals rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate.substs := by
  intro env hcs t hF
  simp [rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨he1, hi1, ho1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (c + d * x) ^ 2 = 0 ∨ P.powDefined (1 + (c + d * x) ^ 2) (-1) :=
    hbb.mono fun x h => Or.inl (atc.ne _ h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbi.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (c + d * t), P.powDefined (f * x * d⁻¹) m :=
    (((hasDerivAt_id' (c + d * t)).const_mul _).mul_const _).continuousAt.eventually
      (K.defined_nhds _ _ (by
      show P.powDefined (f * (c + d * t) * d⁻¹) m
      have hw := hba.self_of_nhds
      rw [show e + f * t = f * (c + d * t) * d⁻¹ by field_simp; grind] at hw
      exact K.defined_of_eq_add_int (0) hw (by push_cast; ring)))
  have hu2 : ∀ᶠ x in 𝓝 (c + d * t), I.arctanDefined x :=
    atc.nhds _ hbb.self_of_nhds
  have hu3 : ∀ᶠ x in 𝓝 (c + d * t), P.powDefined (a + b * I.arctan x) p :=
    (((hasDerivAt_fun_comp (f := fun x => x) (atc.arctan _ hbb.self_of_nhds)
      (hasDerivAt_id' (c + d * t))).const_mul _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ hbc.self_of_nhds)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((hasDerivAt_fun_comp (f := fun v => c + d * v) h1 (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).congr_deriv ?_
  have ha1 : f * (c + d * t) * d⁻¹ = e + f * t := by
    field_simp
    grind
  simp only [ha1]
  clear hu1 hu2 hu3 hba hbb hbc hbbi h1
  generalize P.pow (a + b * I.arctan (c + d * t)) p = W1 at *
  generalize I.arctan (c + d * t) = z1 at *
  generalize P.pow (e + f * t) m = W2 at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz3 : a + b * z1 = z3 at *
  generalize hz4 : 1 + (c + d * t) ^ 2 = z4 at *
  field_simp

theorem rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate_holds_real : rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate.HoldsForAllExponents .real :=
  rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real ArctanDerivativeLaws.real StrictOrderLaws.real

/-- 5.3.5 #6: rewriting as another integral. -/
theorem rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (atc : ArctanDerivativeLaws I) (oc : StrictOrderLaws I) :
    SubstitutionHoldsForAllExponents I P "x" rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate.conditions
      rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate.body rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate.result
      rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate.integrals rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate.substs := by
  intro env hcs t hF
  simp [rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, ⟨hbb, hbc⟩, hbd⟩ := hF
  obtain ⟨he1, hi1, ho1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (c + d * x)⁻¹ ^ 2 = 0 ∨ P.powDefined (1 + (c + d * x)⁻¹ ^ 2) (-1) :=
    hbc.mono fun x h => Or.inl (atc.ne _ h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbb.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbci0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbci.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (c + d * t), P.powDefined (f * x * d⁻¹) m :=
    (((hasDerivAt_id' (c + d * t)).const_mul _).mul_const _).continuousAt.eventually
      (K.defined_nhds _ _ (by
      show P.powDefined (f * (c + d * t) * d⁻¹) m
      have hw := hba.self_of_nhds
      rw [show e + f * t = f * (c + d * t) * d⁻¹ by field_simp; grind] at hw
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
  have ha1 : f * (c + d * t) * d⁻¹ = e + f * t := by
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

theorem rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate_holds_real : rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate.HoldsForAllExponents .real :=
  rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real ArctanDerivativeLaws.real StrictOrderLaws.real

end

/-! Rules whose substitution is `y = a + b x`. -/

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitution_holds_complex_integer_exponents : rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitution.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate) rfl []
    (by simp [rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitution, rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate]) (by simp)
    rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitution_holds_real : rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitution.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate) rfl []
    (by simp [rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitution, rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate]) (by simp)
    rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitution_holds_real_integer_exponents : rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitution.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate) rfl []
    (by simp [rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitution, rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate]) (by simp)
    rubi05_03_05Rule005LinearPowerTimesPowerOfLinearInArctanOfLinearSubstitutionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitution_holds_complex_integer_exponents : rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitution.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate) rfl []
    (by simp [rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitution, rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate]) (by simp)
    rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitution_holds_real : rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitution.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate) rfl []
    (by simp [rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitution, rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate]) (by simp)
    rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitution_holds_real_integer_exponents : rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitution.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate) rfl []
    (by simp [rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitution, rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate]) (by simp)
    rubi05_03_05Rule006LinearPowerTimesPowerOfLinearInArccotOfLinearSubstitutionNondegenerate_holds_real_integer_exponents
