module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_02.StatedRules003To024
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01 with non-degeneracy conditions (numerically checked) -/
def rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate : CalculusRule where
  id := "integration.rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:173"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.int (-1)))))) (.var "p")) (.pow (.var "x") (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")) (.pow (.var "x") (.int (-1)))))]
  substs := [("I1", (.pow (.var "x") (.var "n")))]
  independent := ["a", "b", "c", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 19379
  description := "RUBI 7.3.1 #173"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:173" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p.m#173"

/-- integration.rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionNondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.2 (d x)^m (a+b arctanh(c x^n))^p:6"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.int (-1)))))) (.var "p")) (.pow (.var "x") (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")) (.pow (.var "x") (.int (-1)))))]
  substs := [("I1", (.pow (.var "x") (.var "n")))]
  independent := ["a", "b", "c", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 19057
  description := "RUBI 7.3.2 #6"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.2 (d x)^m (a+b arctanh(c x^n))^p:6" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.2 (d x)^m (a+b arctanh(c x^n))^p.m#6"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate_holds_real_integer_exponents : rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate.Holds .real := by
  show SubstitutionHolds FieldInterpretation.real "x" rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate.conditions
    rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate.body rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate.result rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate.integrals
    rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate.substs
  intro env hc t hF
  have hne : env "n" ≠ 0 := by
    have h := hc (.ne (.var "n") (.int 0)) (by simp [rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hpos : 0 < env "p" := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
  rcases hkp : intValue? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate, Defined, eval, FieldInterpretation.real, hkp] at h
  rcases hkn : intValue? (env "n") with _ | n
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate, Defined, eval, FieldInterpretation.real, hkp, hkn] at h
  have hp : env "p" = (k : ℝ) := (intValue?_eq_some_iff _ _).1 hkp
  have hn : env "n" = (n : ℝ) := (intValue?_eq_some_iff _ _).1 hkn
  have hk : 0 < k := by rw [hp] at hpos; exact_mod_cast hpos
  have hk0 : ¬ k < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate.body →
      (n < 0 → w ≠ 0) ∧ env "c" * w ^ n ≠ 0 ∧
        (-1 < (env "c" * w ^ n)⁻¹ ∧ (env "c" * w ^ n)⁻¹ < 1) ∧ w ≠ 0 := by
    intro w h
    simp [rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate, Defined, eval, FieldInterpretation.real, hkp, hkn, Toolkit.intValue_real_neg_one, hk0, mul_inv_rev] at h
    simp only [ne_eq, mul_eq_zero, not_or, mul_inv_rev]
    tauto
  obtain ⟨-, hct, ⟨h1, h2⟩, ht0⟩ := hD t hF.self_of_nhds
  have htn : t ^ n ≠ 0 := zpow_ne_zero n ht0
  have hinv : ContinuousAt (fun u : ℝ => (env "c" * u)⁻¹) (t ^ n) :=
    (continuousAt_const.mul continuousAt_id).inv₀ hct
  have hlin : ContinuousAt (fun u : ℝ => env "c" * u) (t ^ n) := by fun_prop
  have hnear : ∀ᶠ u : ℝ in 𝓝 (t ^ n), env "c" * u ≠ 0 ∧
      (-1 < (env "c" * u)⁻¹ ∧ (env "c" * u)⁻¹ < 1) ∧ u ≠ 0 := by
    filter_upwards [hlin.tendsto.eventually (eventually_ne_nhds hct),
      hinv.tendsto.eventually (isOpen_Ioi.mem_nhds h1),
      hinv.tendsto.eventually (isOpen_Iio.mem_nhds h2), eventually_ne_nhds htn] with u h0 hu hv hw
    exact ⟨h0, ⟨hu, hv⟩, hw⟩
  have hsub : substitutedValueAt FieldInterpretation.real env rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate.substs "x" "I1" t = t ^ n := by
    simp [rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate, substitutedValueAt, eval, FieldInterpretation.real, hkn]
  refine ⟨?_, ?_⟩
  · intro i hi
    simp only [rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    constructor
    · filter_upwards [hF] with w hw
      intro g hg
      simp only [rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate, List.lookup_cons, beq_self_eq_true,
        Option.some.injEq] at hg
      subst g
      have hw' := hD w hw
      simpa [Defined, eval, FieldInterpretation.real, hkn] using hw'.1
    · rw [hsub]
      filter_upwards [hnear] with u hu
      have hu0 := hu.1
      simp only [ne_eq, mul_eq_zero, not_or] at hu0
      have hu1 := hu.2.1.1
      have hu2 := hu.2.1.2
      rw [mul_inv_rev] at hu1 hu2
      simp [Defined, eval, FieldInterpretation.real, hkp, Toolkit.intValue_real_neg_one, hk0, hu0.1, hu0.2, hu1, hu2]
  · intro Φ hΦ
    refine ⟨?_, ?_⟩
    · filter_upwards with w
      simp [rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate, Defined, eval, FieldInterpretation.real, assignmentWithSubstitutedIntegralValues, Toolkit.intValue_real_neg_one, hne]
    · simp only [rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
      have hΦ' : HasDerivAt (Φ "I1")
          ((env "a" + env "b" * Real.artanh (env "c" * t ^ n)⁻¹) ^ k * (t ^ n)⁻¹) (t ^ n) := by
        convert hΦ using 1 <;>
        simp [substitutedValueAt, List.lookup, eval, FieldInterpretation.real, hkn, hkp, Toolkit.intValue_real_neg_one,
          -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
      have hG : HasDerivAt (fun w : ℝ => w ^ n) ((n : ℝ) * t ^ (n - 1)) t :=
        hasDerivAt_zpow n t (Or.inl ht0)
      have h := (hΦ'.comp t hG).const_mul (env "n")⁻¹
      have hfun : (fun w => eval FieldInterpretation.real
          (assignmentWithSubstitutedIntegralValues FieldInterpretation.real env (rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate.integrals.map (·.1))
            rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate.substs Φ "x" w) rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate.result) =
          fun w => (env "n")⁻¹ * Φ "I1" (w ^ n) := by
        funext w
        simp [rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate, assignmentWithSubstitutedIntegralValues, substitutedValueAt, List.lookup, eval, FieldInterpretation.real, hkn, Toolkit.intValue_real_neg_one]
      rw [hfun]
      apply h.congr_deriv
      simp [rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate, eval, FieldInterpretation.real, hkp, hkn, Toolkit.intValue_real_neg_one, -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff]
      rw [zpow_sub_one₀ ht0]
      rw [hn] at hne ⊢
      field_simp

theorem rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionNondegenerate_holds_real_integer_exponents : rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionNondegenerate.Holds .real := by
  show SubstitutionHolds FieldInterpretation.real "x" rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionNondegenerate.conditions
    rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionNondegenerate.body rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionNondegenerate.result rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionNondegenerate.integrals
    rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionNondegenerate.substs
  exact rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate_holds_real_integer_exponents

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 7.3.1 #173: rewriting as another integral. -/
theorem rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (al : PowerAlgebraLaws I P) (oc : StrictOrderLaws I) :
    SubstitutionHoldsForAllExponents I P "x" rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate.conditions
      rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate.body rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate.result
      rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate.integrals rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate.substs := by
  intro env hcs t hF
  simp [rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨⟨hba, hbb⟩, hbc⟩, hbd⟩, hbe⟩ := hF
  obtain ⟨hi1, ho1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * P.pow x n)⁻¹ ^ 2) = 0 ∨ P.powDefined
    (1 + (-(c * P.pow x n)⁻¹ ^ 2)) (-1) :=
    hbc.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  obtain ⟨hbba0, hbbb0⟩ :=
    hbb.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbe.self_of_nhds
  have hbci0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbci.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (P.pow t n), ¬c = 0 ∧ ¬x = 0 ∨ P.powDefined (c * x) (-1) :=
    Filter.Eventually.mono (Filter.Eventually.and (Filter.Eventually.of_forall fun _ => hbba0)
      (isOpen_ne.mem_nhds (hbbb0 : P.pow t n ≠ 0))) fun _ hw => Or.inl hw
  have hu2 : ∀ᶠ x in 𝓝 (P.pow t n), I.fnDefined UnaryOperation.arctanh ((c * x)⁻¹) :=
    (((hasDerivAt_id' (P.pow t n)).const_mul _).fun_inv (by grind)).continuousAt.eventually
      (ic.arctanh_nhds _ hbc.self_of_nhds)
  have hu3 : ∀ᶠ x in 𝓝 (P.pow t n), P.powDefined (a + b * I.fn UnaryOperation.arctanh ((c * x)⁻¹)) p :=
    (((hasDerivAt_fun_comp (f := fun x => (c * x)⁻¹) (ic.hasDerivAt_arctanh _ hbc.self_of_nhds)
      (((hasDerivAt_id' (P.pow t n)).const_mul _).fun_inv (by grind))).const_mul _).const_add
      _).continuousAt.eventually
      (K.defined_nhds _ _ hbd.self_of_nhds)
  have hu4 : ∀ᶠ x in 𝓝 (P.pow t n), ¬x = 0 ∨ P.powDefined x (-1) :=
    Filter.Eventually.mono (isOpen_ne.mem_nhds (hbbb0 : P.pow t n ≠ 0)) fun _ hw => Or.inl hw
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((hasDerivAt_fun_comp (f := fun v => P.pow v n) h1 (K.hasDerivAt_comp_div (f := fun v => v)
    hba.self_of_nhds (hasDerivAt_id' t))).const_mul _).congr_deriv ?_
  have hbaw := al.ne_zero _ _ hba.self_of_nhds
  clear hu1 hu2 hu3 hu4 hba hbb hbc hbd hbe hbci h1
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh ((c * P.pow t n)⁻¹)) p = W1 at *
  generalize I.fn UnaryOperation.arctanh ((c * P.pow t n)⁻¹) = z1 at *
  generalize P.pow t n = W2 at *
  have hfa1 : 1 + (-(c * W2)⁻¹ ^ 2) = (1 + (-(c ^ 2 * W2 ^ 2))) * (-((c * W2) ^ 2)⁻¹) := by
    field_simp <;> ring
  simp only [hfa1] at *
  have hzW0 : 1 + (-(c ^ 2 * W2 ^ 2)) ≠ 0 := left_ne_zero_of_mul hbci0
  generalize hzW : 1 + (-(c ^ 2 * W2 ^ 2)) = zW at *
  generalize hz6 : a + b * z1 = z6 at *
  field_simp

theorem rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate_holds_real : rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate.HoldsForAllExponents .real :=
  rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real PowerAlgebraLaws.real
    StrictOrderLaws.real

theorem rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate_holds_off_all_cuts : rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate.HoldsOffAllCuts .complex :=
  rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    PowerAlgebraLaws.complex StrictOrderLaws.complex

theorem rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate_holds_complex : rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate_holds_off_all_cuts

/-- 7.3.2 #6: rewriting as another integral. -/
theorem rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (al : PowerAlgebraLaws I P) (oc : StrictOrderLaws I) :
    SubstitutionHoldsForAllExponents I P "x" rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionNondegenerate.conditions
      rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionNondegenerate.body rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionNondegenerate.result
      rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionNondegenerate.integrals rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionNondegenerate.substs := by
  intro env hcs t hF
  simp [rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨⟨hba, hbb⟩, hbc⟩, hbd⟩, hbe⟩ := hF
  obtain ⟨hi1, ho1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * P.pow x n)⁻¹ ^ 2) = 0 ∨ P.powDefined
    (1 + (-(c * P.pow x n)⁻¹ ^ 2)) (-1) :=
    hbc.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  obtain ⟨hbba0, hbbb0⟩ :=
    hbb.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbe.self_of_nhds
  have hbci0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbci.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (P.pow t n), ¬c = 0 ∧ ¬x = 0 ∨ P.powDefined (c * x) (-1) :=
    Filter.Eventually.mono (Filter.Eventually.and (Filter.Eventually.of_forall fun _ => hbba0)
      (isOpen_ne.mem_nhds (hbbb0 : P.pow t n ≠ 0))) fun _ hw => Or.inl hw
  have hu2 : ∀ᶠ x in 𝓝 (P.pow t n), I.fnDefined UnaryOperation.arctanh ((c * x)⁻¹) :=
    (((hasDerivAt_id' (P.pow t n)).const_mul _).fun_inv (by grind)).continuousAt.eventually
      (ic.arctanh_nhds _ hbc.self_of_nhds)
  have hu3 : ∀ᶠ x in 𝓝 (P.pow t n), P.powDefined (a + b * I.fn UnaryOperation.arctanh ((c * x)⁻¹)) p :=
    (((hasDerivAt_fun_comp (f := fun x => (c * x)⁻¹) (ic.hasDerivAt_arctanh _ hbc.self_of_nhds)
      (((hasDerivAt_id' (P.pow t n)).const_mul _).fun_inv (by grind))).const_mul _).const_add
      _).continuousAt.eventually
      (K.defined_nhds _ _ hbd.self_of_nhds)
  have hu4 : ∀ᶠ x in 𝓝 (P.pow t n), ¬x = 0 ∨ P.powDefined x (-1) :=
    Filter.Eventually.mono (isOpen_ne.mem_nhds (hbbb0 : P.pow t n ≠ 0)) fun _ hw => Or.inl hw
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((hasDerivAt_fun_comp (f := fun v => P.pow v n) h1 (K.hasDerivAt_comp_div (f := fun v => v)
    hba.self_of_nhds (hasDerivAt_id' t))).const_mul _).congr_deriv ?_
  have hbaw := al.ne_zero _ _ hba.self_of_nhds
  clear hu1 hu2 hu3 hu4 hba hbb hbc hbd hbe hbci h1
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh ((c * P.pow t n)⁻¹)) p = W1 at *
  generalize I.fn UnaryOperation.arctanh ((c * P.pow t n)⁻¹) = z1 at *
  generalize P.pow t n = W2 at *
  have hfa1 : 1 + (-(c * W2)⁻¹ ^ 2) = (1 + (-(c ^ 2 * W2 ^ 2))) * (-((c * W2) ^ 2)⁻¹) := by
    field_simp <;> ring
  simp only [hfa1] at *
  have hzW0 : 1 + (-(c ^ 2 * W2 ^ 2)) ≠ 0 := left_ne_zero_of_mul hbci0
  generalize hzW : 1 + (-(c ^ 2 * W2 ^ 2)) = zW at *
  generalize hz6 : a + b * z1 = z6 at *
  field_simp

theorem rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionNondegenerate_holds_real : rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionNondegenerate.HoldsForAllExponents .real :=
  rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real PowerAlgebraLaws.real
    StrictOrderLaws.real

theorem rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionNondegenerate_holds_complex : rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    PowerAlgebraLaws.complex StrictOrderLaws.complex

end

/-! Rules whose substitution is `y = x ^ n`. -/

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01_holds_complex : rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate) rfl []
    (by simp [rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01, rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate]) (by simp)
    rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01_holds_real : rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate) rfl []
    (by simp [rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01, rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate]) (by simp)
    rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01_holds_real_integer_exponents : rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate) rfl []
    (by simp [rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01, rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate]) (by simp)
    rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitution_holds_complex : rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate) rfl []
    (by simp [rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitution, rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate]) (by simp)
    rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitution_holds_real : rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitution.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate) rfl []
    (by simp [rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitution, rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate]) (by simp)
    rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitution_holds_real_integer_exponents : rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitution.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate) rfl []
    (by simp [rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitution, rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate]) (by simp)
    rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate_holds_real_integer_exponents
