module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_03.StatedRules001To013WithPowersOfLinearInLogOfLinear
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.SymbolicDerivative.IntervalBounds
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.LinearSubstitution
import OSR.Toolkit.Logarithmic
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 3.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜}

theorem rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionSplitNumerator_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) : rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionSplitNumerator.HoldsIn I := by
  refine Toolkit.rewriting_holds_with_common_factor (.pow (Toolkit.linearExpression "f" "g") (.var "q")) (.pow (Toolkit.linearExpression "d" "e") (.var "q"))
    (.pow (Toolkit.quotientOfVariables "e" "g") (.var "q")) (Toolkit.powerPOfAPlusBTimesLogarithmOfCTimesPowerN (Toolkit.linearExpression "d" "e")) rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionSplitNumerator.conditions (by decide) ?_
  intro env hc t h
  have he := hc (.ne (.var "e") (.int 0)) (by simp [rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionSplitNumerator])
  have det := hc rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionSplitNumerator.conditions[0]! (by simp [rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionSplitNumerator])
  norm_num [rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionSplitNumerator, Condition.Holds, Defined, eval] at he det
  have eq : env "f" + env "g" * t = env "g" * (env "e")⁻¹ * (env "d" + env "e" * t) := by
    field_simp
    linear_combination det
  rcases hq : I.toInt? (env "q") with _ | q
  · simp [Defined, eval, hq] at h
  norm_num [Defined, Toolkit.linearExpression, eval, hq, eq, he] at h
  norm_num [Defined, Toolkit.linearExpression, Toolkit.quotientOfVariables, eval, Toolkit.toInt_neg_one, hq, he, eq, mul_zpow]
  grind -ring

theorem rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionSplitNumerator_holds_real_integer_exponents : rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionSplitNumerator.Holds .real := rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionSplitNumerator_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionSplitNumerator_holds_complex_integer_exponents : rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionSplitNumerator.Holds .complex := rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionSplitNumerator_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi03_03Rule001PowerOfLinearInLogOfLinearPowerSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi03_03Rule001PowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi03_03Rule001PowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate"; legacyId := some "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:1"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "e") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")))]
  substs := [("I1", (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))]
  independent := ["a", "b", "c", "d", "e", "n", "p"]
  conditions := [.ne (.var "e") (.int 0)]
  priority := 19003
  description := "RUBI 3.3 #1"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:1" "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#1"

/-- integration.rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate"; legacyId := some "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:2"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "e") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.var "f") (.var "x")) (.pow (.var "d") (.int (-1)))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))))]
  substs := [("I1", (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "n", "p", "q"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 19645
  description := "RUBI 3.3 #2"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:2" "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#2"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

/-- RUBI 3.3 #1: `x ↦ d + e x`. -/
theorem rubi03_03Rule001PowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate_holds_of_laws_integer_exponents {𝕜 : Type} [NontriviallyNormedField 𝕜] (I : FieldInterpretation 𝕜) :
    SubstitutionHolds I "x" rubi03_03Rule001PowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate.conditions rubi03_03Rule001PowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate.body rubi03_03Rule001PowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate.result rubi03_03Rule001PowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate.integrals
      rubi03_03Rule001PowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate.substs :=
  substitutionHolds_cPlusDTimesX (I := I) (rubi03_03Rule001PowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate.integrals.head!.2) (c := "d") (d := "e")
    (by decide) (by decide) (by decide) (fun env hcs => by
      simpa [Condition.Holds, Defined, eval] using hcs (.ne (.var "e") (.int 0)) (by simp [rubi03_03Rule001PowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate]))

theorem rubi03_03Rule001PowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate_holds_real_integer_exponents : rubi03_03Rule001PowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate.Holds .real := rubi03_03Rule001PowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi03_03Rule001PowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate_holds_complex_integer_exponents : rubi03_03Rule001PowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate.Holds .complex := rubi03_03Rule001PowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
open OSR OSR.Calculus OSR.Toolkit

/-- RUBI rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate: `x ↦ d + e x`, up to identities on 1 subterm. -/
theorem rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate_holds_of_laws_integer_exponents {𝕜 : Type} [NontriviallyNormedField 𝕜] (I : FieldInterpretation 𝕜) :
    SubstitutionHolds I "x" rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate.conditions rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate.body rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate.result rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate.integrals
      rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate.substs := by
  have hm1 : I.toInt? (-1 : 𝕜) = some (-1) := by simpa using FieldInterpretation.toInt?_cast I (-1)
  have hd0 : ∀ env : String → 𝕜, (∀ k ∈ rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate.conditions, k.Holds I env) → env "e" ≠ 0 :=
    fun env hcs => by simpa [Condition.Holds, Defined, eval] using hcs (.ne (.var "e") (.int 0)) (by simp [rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate])
  exact substitutionHolds_cPlusDTimesX_of_equal_values (I := I) rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate.body (rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate.integrals.head!.2) (c := "d") (d := "e")
    (by decide) (by decide) (by decide) hd0 (fun env hcs w => by
      have hd := hd0 env hcs
      have hzd : env "d" ≠ 0 := by
        simpa [Condition.Holds, Defined, eval] using hcs (.ne (.var "d") (.int 0)) (by simp [rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate])
      have hr0 := hcs (.eq (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int 0)) (by simp [rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate])
      simp [Condition.Holds, Defined, eval] at hr0
      have e1 : rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate.body = Expr.subst [("y1", (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))))] ((.app2 .mul (.pow (.var "y1") (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p")))) := by rfl
      have e2 : Expr.subst [("x", cPlusDTimesX "d" "e")] (rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate.integrals.head!.2) =
          Expr.subst [("y1", (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.pow (.var "d") (.int (-1)))))] ((.app2 .mul (.pow (.var "y1") (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p")))) := by rfl
      rw [e1, e2]
      apply defined_and_eval_subst_congr
      · refine (List.Forall₂.cons ⟨rfl, ?_⟩ List.Forall₂.nil)
        · simp [eval, Function.update, hm1]
          field_simp
          linear_combination (-w) * hr0
      · intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl
        simp [Defined, eval, hm1, hzd])

theorem rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate_holds_real_integer_exponents : rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate.Holds .real := rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate_holds_complex_integer_exponents : rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate.Holds .complex := rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 3.3 #1: rewriting as another integral. -/
theorem rubi03_03Rule001PowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I) :
    SubstitutionHoldsForAllExponents I P "x" rubi03_03Rule001PowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate.conditions
      rubi03_03Rule001PowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate.body rubi03_03Rule001PowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate.result
      rubi03_03Rule001PowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate.integrals rubi03_03Rule001PowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate.substs := by
  intro env hcs t hF
  simp [rubi03_03Rule001PowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env
    "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  have hn1 := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := lc.ln_ne _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (d + e * t), P.powDefined x n :=
    K.defined_nhds _ _ hba.self_of_nhds
  have hu2 : ∀ᶠ x in 𝓝 (d + e * t), I.lnDefined (c * P.pow x n) :=
    ((K.hasDerivAt_comp_div (f := fun x => x) hba.self_of_nhds (hasDerivAt_id' (d + e * t))).const_mul
      _).continuousAt.eventually
      (lc.nhds _ hbb.self_of_nhds)
  have hu3 : ∀ᶠ x in 𝓝 (d + e * t), P.powDefined (a + b * I.ln (c * P.pow x n)) p :=
    (((hasDerivAt_fun_comp (f := fun x => c * P.pow x n) (lc.ln _ hbb.self_of_nhds)
      ((K.hasDerivAt_comp_div (f := fun x => x) hba.self_of_nhds
      (hasDerivAt_id' (d + e * t))).const_mul _)).const_mul _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ hbc.self_of_nhds)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((hasDerivAt_fun_comp (f := fun v => d + e * v) h1 (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).congr_deriv ?_
  clear hu1 hu2 hu3 hba hbb hbc h1
  generalize P.pow (a + b * I.ln (c * P.pow (d + e * t) n)) p = W1 at *
  generalize I.ln (c * P.pow (d + e * t) n) = ln1 at *
  generalize P.pow (d + e * t) n = W2 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hz3 : a + b * ln1 = z3 at *
  field_simp

theorem rubi03_03Rule001PowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate_holds_real : rubi03_03Rule001PowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate.HoldsForAllExponents .real :=
  rubi03_03Rule001PowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real LogDerivativeLaws.real

/-- 3.3 #2: rewriting as another integral. -/
theorem rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I) :
    SubstitutionHoldsForAllExponents I P "x" rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate.conditions
      rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate.body rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate.result
      rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate.integrals rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate.substs := by
  intro env hcs t hF
  simp [rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "n" = n, env "p" = p, env "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, ⟨hbb, hbc⟩, hbd⟩ := hF
  obtain ⟨he1, hn1, hn2⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := lc.ln_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (d + e * t), P.powDefined (f * x * d⁻¹) q :=
    (((hasDerivAt_id' (d + e * t)).const_mul _).mul_const _).continuousAt.eventually
      (K.defined_nhds _ _ (by
      show P.powDefined (f * (d + e * t) * d⁻¹) q
      have hw := hba.self_of_nhds
      rw [show f + g * t = f * (d + e * t) * d⁻¹ by field_simp; grind] at hw
      exact K.defined_of_eq_add_int (0) hw (by push_cast; ring)))
  have hu2 : ∀ᶠ x in 𝓝 (d + e * t), P.powDefined x n :=
    K.defined_nhds _ _ hbb.self_of_nhds
  have hu3 : ∀ᶠ x in 𝓝 (d + e * t), I.lnDefined (c * P.pow x n) :=
    ((K.hasDerivAt_comp_div (f := fun x => x) hbb.self_of_nhds (hasDerivAt_id' (d + e * t))).const_mul
      _).continuousAt.eventually
      (lc.nhds _ hbc.self_of_nhds)
  have hu4 : ∀ᶠ x in 𝓝 (d + e * t), P.powDefined (a + b * I.ln (c * P.pow x n)) p :=
    (((hasDerivAt_fun_comp (f := fun x => c * P.pow x n) (lc.ln _ hbc.self_of_nhds)
      ((K.hasDerivAt_comp_div (f := fun x => x) hbb.self_of_nhds
      (hasDerivAt_id' (d + e * t))).const_mul _)).const_mul _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ hbd.self_of_nhds)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((hasDerivAt_fun_comp (f := fun v => d + e * v) h1 (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).congr_deriv ?_
  have ha1 : f * (d + e * t) * d⁻¹ = f + g * t := by
    field_simp
    grind
  simp only [ha1]
  clear hu1 hu2 hu3 hu4 hba hbb hbc hbd h1
  generalize P.pow (a + b * I.ln (c * P.pow (d + e * t) n)) p = W1 at *
  generalize I.ln (c * P.pow (d + e * t) n) = ln1 at *
  generalize P.pow (f + g * t) q = W2 at *
  generalize P.pow (d + e * t) n = W3 at *
  generalize hz1 : f + g * t = z1 at *
  generalize hz2 : d + e * t = z2 at *
  generalize hz4 : a + b * ln1 = z4 at *
  field_simp

theorem rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate_holds_real : rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate.HoldsForAllExponents .real :=
  rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real LogDerivativeLaws.real

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi03_03Rule001PowerOfLinearInLogOfLinearPowerSubstitution_holds_complex_integer_exponents : rubi03_03Rule001PowerOfLinearInLogOfLinearPowerSubstitution.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi03_03Rule001PowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate) rfl []
    (by simp [rubi03_03Rule001PowerOfLinearInLogOfLinearPowerSubstitution, rubi03_03Rule001PowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate]) (by simp)
    rubi03_03Rule001PowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi03_03Rule001PowerOfLinearInLogOfLinearPowerSubstitution_holds_real : rubi03_03Rule001PowerOfLinearInLogOfLinearPowerSubstitution.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi03_03Rule001PowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate) rfl []
    (by simp [rubi03_03Rule001PowerOfLinearInLogOfLinearPowerSubstitution, rubi03_03Rule001PowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate]) (by simp)
    rubi03_03Rule001PowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi03_03Rule001PowerOfLinearInLogOfLinearPowerSubstitution_holds_real_integer_exponents : rubi03_03Rule001PowerOfLinearInLogOfLinearPowerSubstitution.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi03_03Rule001PowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate) rfl []
    (by simp [rubi03_03Rule001PowerOfLinearInLogOfLinearPowerSubstitution, rubi03_03Rule001PowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate]) (by simp)
    rubi03_03Rule001PowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitution_holds_complex_integer_exponents : rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitution.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate) rfl []
    (by simp [rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitution, rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate]) (by simp)
    rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitution_holds_real : rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitution.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate) rfl []
    (by simp [rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitution, rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate]) (by simp)
    rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitution_holds_real_integer_exponents : rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitution.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate) rfl []
    (by simp [rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitution, rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate]) (by simp)
    rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate_holds_real_integer_exponents
