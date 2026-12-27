module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_05.StatedRules001To020
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.PolynomialDerivatives
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.5: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02 with non-degeneracy conditions (numerically checked) -/
def rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate : CalculusRule where
  id := "integration.rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.2 u (a+b arctanh(c+d x))^p:5"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.var "f") (.var "x")) (.pow (.var "d") (.int (-1)))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.var "x")))) (.var "p"))))]
  substs := [("I1", (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int 0),
    .int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 19638
  description := "RUBI 7.3.2 #5"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.2 u (a+b arctanh(c+d x))^p:5" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.2 u (a+b arctanh(c+d x))^p.m#5"

/-- integration.rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionNondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.5 u (a+b arctanh(c+d x))^p:5"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.var "f") (.var "x")) (.pow (.var "d") (.int (-1)))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.var "x")))) (.var "p"))))]
  substs := [("I1", (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int 0),
    .int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 19315
  description := "RUBI 7.3.5 #5"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.5 u (a+b arctanh(c+d x))^p:5" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.5 u (a+b arctanh(c+d x))^p.m#5"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionNondegenerate_holds_real_integer_exponents : rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionNondegenerate.Holds .real := by
  show SubstitutionHolds FieldInterpretation.real "x" rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionNondegenerate.conditions
    rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionNondegenerate.body rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionNondegenerate.result rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionNondegenerate.integrals
    rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionNondegenerate.substs
  intro env hc t hF
  have hne : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hpos : 0 < env "p" := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
  have hrel : env "d" * env "e" = env "c" * env "f" := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "d") (.var "e"))
      (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int 0))
      (by simp [rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionNondegenerate])
    simp [Condition.Holds, Defined, eval] at h
    linear_combination h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  rcases hkp : intValue? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkp] at h
  have hp : env "p" = (k : ℝ) := (intValue?_eq_some_iff _ _).1 hkp
  have hk : 0 < k := by rw [hp] at hpos; exact_mod_cast hpos
  have hk0 : ¬ k < 0 := by omega
  have hlin : ∀ w, env "f" * (env "c" + env "d" * w) * (env "d")⁻¹ = env "e" + env "f" * w := by
    intro w
    field_simp
    linear_combination -hrel
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionNondegenerate.body →
      (m < 0 → env "e" + env "f" * w ≠ 0) ∧
        (-1 < env "c" + env "d" * w ∧ env "c" + env "d" * w < 1) := by
    intro w h
    simp [rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkp, hk0] at h
    tauto
  obtain ⟨hm0, h1, h2⟩ := hD t hF.self_of_nhds
  have hcf : ContinuousAt (fun u : ℝ => env "f" * u * (env "d")⁻¹) (env "c" + env "d" * t) := by
    fun_prop
  have hnear : ∀ᶠ u : ℝ in 𝓝 (env "c" + env "d" * t),
      (m < 0 → env "f" * u * (env "d")⁻¹ ≠ 0) ∧ (-1 < u ∧ u < 1) := by
    by_cases hmn : m < 0
    · have hv : env "f" * (env "c" + env "d" * t) * (env "d")⁻¹ ≠ 0 := by
        rw [hlin]; exact hm0 hmn
      filter_upwards [hcf.tendsto.eventually (eventually_ne_nhds hv),
        isOpen_Ioi.mem_nhds h1, isOpen_Iio.mem_nhds h2] with u h0 hu hv
      exact ⟨fun _ => h0, hu, hv⟩
    · filter_upwards [isOpen_Ioi.mem_nhds h1, isOpen_Iio.mem_nhds h2] with u hu hv
      exact ⟨fun h => absurd h hmn, hu, hv⟩
  have hsub : substitutedValueAt FieldInterpretation.real env rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionNondegenerate.substs "x" "I1" t =
      env "c" + env "d" * t := by
    simp [rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionNondegenerate, substitutedValueAt, eval]
  refine ⟨?_, ?_⟩
  · intro i hi
    simp only [rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    constructor
    · filter_upwards with w
      intro g hg
      simp only [rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionNondegenerate, List.lookup_cons, beq_self_eq_true,
        Option.some.injEq] at hg
      subst g
      simp [Defined]
    · rw [hsub]
      filter_upwards [hnear] with u hu
      simp only [ne_eq, mul_eq_zero, inv_eq_zero, not_or] at hu
      simp [Defined, eval, FieldInterpretation.real, hkm, hkp, hk0, Toolkit.intValue_real_neg_one, hu.2.1, hu.2.2]
      tauto
  · intro Φ hΦ
    refine ⟨?_, ?_⟩
    · filter_upwards with w
      simp [rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, assignmentWithSubstitutedIntegralValues, Toolkit.intValue_real_neg_one, hne]
    · simp only [rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
      have hΦ' : HasDerivAt (Φ "I1")
          ((env "f" * (env "c" + env "d" * t) * (env "d")⁻¹) ^ m *
            (env "a" + env "b" * Real.artanh (env "c" + env "d" * t)) ^ k)
          (env "c" + env "d" * t) := by
        convert hΦ using 1 <;> simp [substitutedValueAt, eval, FieldInterpretation.real, hkm, hkp, Toolkit.intValue_real_neg_one]
      have h := (hΦ'.comp t (Toolkit.hasDerivAt_real_linear (env "c") (env "d") t)).const_mul (env "d")⁻¹
      have hfun : (fun w => eval FieldInterpretation.real
          (assignmentWithSubstitutedIntegralValues FieldInterpretation.real env (rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionNondegenerate.integrals.map (·.1))
            rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionNondegenerate.substs Φ "x" w) rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionNondegenerate.result) =
          fun w => (env "d")⁻¹ * Φ "I1" (env "c" + env "d" * w) := by
        funext w
        simp [rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionNondegenerate, assignmentWithSubstitutedIntegralValues, substitutedValueAt, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one]
      rw [hfun]
      apply h.congr_deriv
      simp only [hlin]
      simp [rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionNondegenerate, eval, FieldInterpretation.real, hkm, hkp]
      field_simp

theorem rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate_holds_real_integer_exponents : rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate.Holds .real := by
  show SubstitutionHolds FieldInterpretation.real "x" rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate.conditions
    rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate.body rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate.result rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate.integrals
    rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate.substs
  exact rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionNondegenerate_holds_real_integer_exponents

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 7.3.2 #5: rewriting as another integral. -/
theorem rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (oc : StrictOrderLaws I) :
    SubstitutionHoldsForAllExponents I P "x" rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate.conditions
      rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate.body rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate.result
      rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate.integrals rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate.substs := by
  intro env hcs t hF
  simp [rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨he1, hi1, ho1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c + d * x) ^ 2) = 0 ∨ P.powDefined (1 + (-(c + d * x) ^ 2)) (-1)
    :=
    hbb.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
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
  have hu2 : ∀ᶠ x in 𝓝 (c + d * t), I.fnDefined UnaryOperation.arctanh x :=
    ic.arctanh_nhds _ hbb.self_of_nhds
  have hu3 : ∀ᶠ x in 𝓝 (c + d * t), P.powDefined (a + b * I.fn UnaryOperation.arctanh x) p :=
    (((hasDerivAt_fun_comp (f := fun x => x) (ic.hasDerivAt_arctanh _ hbb.self_of_nhds)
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
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh (c + d * t)) p = W1 at *
  generalize I.fn UnaryOperation.arctanh (c + d * t) = z1 at *
  generalize P.pow (e + f * t) m = W2 at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz3 : a + b * z1 = z3 at *
  generalize hz4 : 1 + (-(c + d * t) ^ 2) = z4 at *
  field_simp

theorem rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate_holds_real : rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate.HoldsForAllExponents .real :=
  rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real StrictOrderLaws.real

theorem rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate_holds_off_all_cuts : rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate.HoldsOffAllCuts .complex :=
  rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    StrictOrderLaws.complex

theorem rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate_holds_complex : rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate_holds_off_all_cuts

/-- 7.3.5 #5: rewriting as another integral. -/
theorem rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (oc : StrictOrderLaws I) :
    SubstitutionHoldsForAllExponents I P "x" rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionNondegenerate.conditions
      rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionNondegenerate.body rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionNondegenerate.result
      rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionNondegenerate.integrals rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionNondegenerate.substs := by
  intro env hcs t hF
  simp [rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨he1, hi1, ho1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c + d * x) ^ 2) = 0 ∨ P.powDefined (1 + (-(c + d * x) ^ 2)) (-1)
    :=
    hbb.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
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
  have hu2 : ∀ᶠ x in 𝓝 (c + d * t), I.fnDefined UnaryOperation.arctanh x :=
    ic.arctanh_nhds _ hbb.self_of_nhds
  have hu3 : ∀ᶠ x in 𝓝 (c + d * t), P.powDefined (a + b * I.fn UnaryOperation.arctanh x) p :=
    (((hasDerivAt_fun_comp (f := fun x => x) (ic.hasDerivAt_arctanh _ hbb.self_of_nhds)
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
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh (c + d * t)) p = W1 at *
  generalize I.fn UnaryOperation.arctanh (c + d * t) = z1 at *
  generalize P.pow (e + f * t) m = W2 at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz3 : a + b * z1 = z3 at *
  generalize hz4 : 1 + (-(c + d * t) ^ 2) = z4 at *
  field_simp

theorem rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionNondegenerate_holds_real : rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionNondegenerate.HoldsForAllExponents .real :=
  rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real StrictOrderLaws.real

theorem rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionNondegenerate_holds_complex : rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    StrictOrderLaws.complex

end

/-! Rules whose substitution is `y = a + b x`. -/

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02_holds_complex : rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate) rfl []
    (by simp [rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02, rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate]) (by simp)
    rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02_holds_real : rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate) rfl []
    (by simp [rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02, rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate]) (by simp)
    rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02_holds_real_integer_exponents : rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate) rfl []
    (by simp [rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02, rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate]) (by simp)
    rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitution_holds_complex : rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate) rfl []
    (by simp [rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitution, rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate]) (by simp)
    rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitution_holds_real : rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitution.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate) rfl []
    (by simp [rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitution, rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate]) (by simp)
    rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitution_holds_real_integer_exponents : rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitution.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate) rfl []
    (by simp [rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitution, rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate]) (by simp)
    rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02Nondegenerate_holds_real_integer_exponents
