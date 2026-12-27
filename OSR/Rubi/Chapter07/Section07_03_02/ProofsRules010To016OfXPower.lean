module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_02.StatedRules003To024
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Rubi.Chapter07.Section07_03.Lemmas
import OSR.Toolkit.CarriedIntegrand
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.NonzeroLinears
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus Filter Topology
variable {K:Type} [NontriviallyNormedField K] (I:FieldInterpretation K) (E:String → K)

theorem rubi07_03_02Rule016XPowerTimesPowerOfLinearInArccothOfXPowerRewriting_holds_real_integer_exponents : rubi07_03_02Rule016XPowerTimesPowerOfLinearInArccothOfXPowerRewriting.Holds .real := by
  apply Toolkit.rewriting_holds_of_equal_values
  intro env _ w
  exact Toolkit.equalValuesWhereDefined_productExpression _ _ _ (Toolkit.equalValuesWhereDefined_powerExpression _ _ _ (Toolkit.equalValuesWhereDefined_sumExpression _ _ _ (Toolkit.equalValuesWhereDefined_productExpression _ _ _ (Section07_03.equalValuesWhereDefined_arctanh _ _))))

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewriting with non-degeneracy conditions (numerically checked) -/
def rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingNondegenerate : CalculusRule where
  id := "integration.rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingNondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.2 (d x)^m (a+b arctanh(c x^n))^p:13"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "n"))) (.pow (.var "c") (.int (-1)))) (.int (-1)))))) (.var "p"))))]
  independent := ["a", "b", "c", "m", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 1),
    .int (.var "n"),
    .gt (.int 0) (.var "n"),
    .ne (.var "c") (.int 0)]
  priority := 14016
  description := "RUBI 7.3.2 #13"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.2 (d x)^m (a+b arctanh(c x^n))^p:13" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.2 (d x)^m (a+b arctanh(c x^n))^p.m#13"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingNondegenerate_holds_real_integer_exponents : rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingNondegenerate.conditions rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingNondegenerate.body
    rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingNondegenerate.result rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingNondegenerate.integrals
  intro env hc t hF
  have hcz : env "c" ≠ 0 := by
    have h := hc (.ne (.var "c") (.int 0)) (by simp [rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hneg : env "n" < 0 := by
    have h := hc (.gt (.int 0) (.var "n")) (by simp [rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
  have hpos : 1 < env "p" := by
    have h := hc (.gt (.var "p") (.int 1)) (by simp [rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  rcases hkp : intValue? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkp] at h
  rcases hkn : intValue? (env "n") with _ | n
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkp, hkn] at h
  have hp : env "p" = (k : ℝ) := (intValue?_eq_some_iff _ _).1 hkp
  have hn : env "n" = (n : ℝ) := (intValue?_eq_some_iff _ _).1 hkn
  have hk0 : ¬ k < 0 := by
    have : (1 : ℝ) < k := hp ▸ hpos
    have : (1 : ℤ) < k := by exact_mod_cast this
    omega
  have hn0 : n < 0 := by rw [hn] at hneg; exact_mod_cast hneg
  have ivn : intValue? (-env "n") = some (-n) := (intValue?_eq_some_iff _ _).2 (by rw [hn]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingNondegenerate.body →
      (m < 0 → w ≠ 0) ∧ w ≠ 0 ∧ (-1 < env "c" * w ^ n ∧ env "c" * w ^ n < 1) := by
    intro w h
    simp [rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkp, hkn, hk0, hn0] at h
    tauto
  have hEq : ∀ w, eval FieldInterpretation.real (Function.update env "x" w) rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingNondegenerate.body =
      eval FieldInterpretation.real (Function.update env "x" w) (rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingNondegenerate.integrals.head!.2) := by
    intro w
    simp [rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingNondegenerate, eval, FieldInterpretation.real, hkm, hkp, hkn, ivn, Toolkit.intValue_real_neg_one]
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have hB := (hD w hw).2
    have hx : w ^ (-n) * (env "c")⁻¹ ≠ 0 := by
      have := zpow_ne_zero (-n) hB.1
      exact mul_ne_zero this (inv_ne_zero hcz)
    simp [Defined, eval, FieldInterpretation.real, hkm, hkp, ivn, Toolkit.intValue_real_neg_one, hk0, hB.2.1, hB.2.2,
      hB.1, hcz, zpow_ne_zero n hB.1]
  · filter_upwards with w
    simp [rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingNondegenerate, Defined]
  · simp only [rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingNondegenerate.result) = Φ "I1" := by
      funext w
      simp [rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingNondegenerate, eval, assignmentWithIntegralValues]
    rw [hfun]
    convert hΦ using 1
    simpa [rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingNondegenerate] using hEq t

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 7.3.2 #13: rewriting as another integral. -/
theorem rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (al : PowerAlgebraLaws I P) (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingNondegenerate.conditions
      rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingNondegenerate.body rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingNondegenerate.result
      rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  have hr1 (x : 𝕜) : P.pow x (-n) = (P.pow x (n))⁻¹ := by
    obtain ⟨k, hk⟩ : ∃ k : ℤ, n = k := hcs.2.2.1.imp fun k hk => (I.toInt?_eq _ _).1 hk
    rw [hk, show -(k : 𝕜) = ((-k : ℤ) : 𝕜) by push_cast; ring, K.pow_int, K.pow_int, zpow_neg]
  simp only [hr1] at hF ⊢
  have hr2 (x : 𝕜) : ((P.pow x (n))⁻¹ * (c)⁻¹)⁻¹ = (c * P.pow x (n)) := by
    rw [mul_inv, inv_inv, inv_inv]; ring
  simp only [hr2] at hF ⊢
  obtain ⟨hba, ⟨hbb, hbc⟩, hbd⟩ := hF
  obtain ⟨hi1, hl1, hi2, ho1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.1 _ hl1
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * P.pow x n) ^ 2) = 0 ∨ P.powDefined
    (1 + (-(c * P.pow x n) ^ 2)) (-1) :=
    hbc.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbci0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbci.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (-n) :=
    hbb.mono fun x h => (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (-1) (0) (0) (-n) h h (by push_cast; ring)).1
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬(P.pow x (n))⁻¹ = 0 ∧ ¬(c)⁻¹ = 0 ∨ P.powDefined ((P.pow x n)⁻¹ * c⁻¹)
    (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbci] with x hba hbb hbc hbd hbci
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := K.ne_zero _ _ hbb
    have hbd0 := K.ne_zero _ _ hbd
    have hbci0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbci
    have hbbw := al.ne_zero _ _ hbb
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  rfl

theorem rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingNondegenerate_holds_real : rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingNondegenerate.HoldsForAllExponents .real :=
  rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real PowerAlgebraLaws.real
    StrictOrderLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingNondegenerate_holds_off_all_cuts : rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingNondegenerate.HoldsOffAllCuts .complex :=
  rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    PowerAlgebraLaws.complex StrictOrderLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingNondegenerate_holds_complex : rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingNondegenerate_holds_off_all_cuts

/-- 7.3.2 #16: rewriting as another integral. -/
theorem rubi07_03_02Rule016XPowerTimesPowerOfLinearInArccothOfXPowerRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (al : PowerAlgebraLaws I P) (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_02Rule016XPowerTimesPowerOfLinearInArccothOfXPowerRewriting.conditions
      rubi07_03_02Rule016XPowerTimesPowerOfLinearInArccothOfXPowerRewriting.body rubi07_03_02Rule016XPowerTimesPowerOfLinearInArccothOfXPowerRewriting.result
      rubi07_03_02Rule016XPowerTimesPowerOfLinearInArccothOfXPowerRewriting.integrals := by
  intro env hcs t hF
  simp [rubi07_03_02Rule016XPowerTimesPowerOfLinearInArccothOfXPowerRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  have hr1 (x : 𝕜) : P.pow x (-n) = (P.pow x (n))⁻¹ := by
    obtain ⟨k, hk⟩ : ∃ k : ℤ, n = k := hcs.2.2.1.imp fun k hk => (I.toInt?_eq _ _).1 hk
    rw [hk, show -(k : 𝕜) = ((-k : ℤ) : 𝕜) by push_cast; ring, K.pow_int, K.pow_int, zpow_neg]
  simp only [hr1] at hF ⊢
  have hr2 (x : 𝕜) : (c * P.pow x (n))⁻¹ = ((P.pow x (n))⁻¹ * (c)⁻¹) := by
    rw [mul_inv]; ring
  simp only [hr2] at hF ⊢
  obtain ⟨hba, ⟨⟨hbb, hbc⟩, hbd⟩, hbe⟩ := hF
  obtain ⟨hi1, hl1, hi2, ho1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.1 _ hl1
  have hbdi : ∀ᶠ x in 𝓝 t, ¬1 + (-((P.pow x n)⁻¹ * c⁻¹) ^ 2) = 0 ∨ P.powDefined
    (1 + (-((P.pow x n)⁻¹ * c⁻¹) ^ 2)) (-1) :=
    hbd.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  obtain ⟨hbca0, hbcb0⟩ :=
    hbc.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hbdi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbdi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (-n) :=
    hbb.mono fun x h => (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (-1) (0) (0) (-n) h h (by push_cast; ring)).1
  have hg1 : ¬c = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  have hbbw := al.ne_zero _ _ hbb.self_of_nhds
  ring

theorem rubi07_03_02Rule016XPowerTimesPowerOfLinearInArccothOfXPowerRewriting_holds_real : rubi07_03_02Rule016XPowerTimesPowerOfLinearInArccothOfXPowerRewriting.HoldsForAllExponents .real :=
  rubi07_03_02Rule016XPowerTimesPowerOfLinearInArccothOfXPowerRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real PowerAlgebraLaws.real
    StrictOrderLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi07_03_02Rule016XPowerTimesPowerOfLinearInArccothOfXPowerRewriting_holds_complex : rubi07_03_02Rule016XPowerTimesPowerOfLinearInArccothOfXPowerRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_02Rule016XPowerTimesPowerOfLinearInArccothOfXPowerRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    PowerAlgebraLaws.complex StrictOrderLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

end

/-! Rules whose substitution is `y = x ^ n`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi07_03_02Rule010XPowerTimesPowerOfLinearInArccothOfXPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi07_03_02Rule010XPowerTimesPowerOfLinearInArccothOfXPowerSubstitution.x rubi07_03_02Rule010XPowerTimesPowerOfLinearInArccothOfXPowerSubstitution.conditions rubi07_03_02Rule010XPowerTimesPowerOfLinearInArccothOfXPowerSubstitution.body rubi07_03_02Rule010XPowerTimesPowerOfLinearInArccothOfXPowerSubstitution.result
      rubi07_03_02Rule010XPowerTimesPowerOfLinearInArccothOfXPowerSubstitution.integrals rubi07_03_02Rule010XPowerTimesPowerOfLinearInArccothOfXPowerSubstitution.substs :=
  substitutionHoldsForAllExponents_power K A "n" (by decide) (fun _ hc => env_ne_zero_of_condition_ne_zero (hc _
  (List.mem_of_getElem? (i := 6) rfl)))
    fun env hc hn v hv => .mul_right (.pow_of_power_substitution K A hv (hc _ (List.mem_of_getElem? (i := 2) rfl)) hn)
    (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _ (.pow (.app2 _ (.var rfl) .pow_eq_var_of_power_substitution)
    (.int _) (by decide))))) (.var rfl) (by decide))

theorem rubi07_03_02Rule010XPowerTimesPowerOfLinearInArccothOfXPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi07_03_02Rule010XPowerTimesPowerOfLinearInArccothOfXPowerSubstitution .real :=
  rubi07_03_02Rule010XPowerTimesPowerOfLinearInArccothOfXPowerSubstitution_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi07_03_02Rule010XPowerTimesPowerOfLinearInArccothOfXPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi07_03_02Rule010XPowerTimesPowerOfLinearInArccothOfXPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_02Rule010XPowerTimesPowerOfLinearInArccothOfXPowerSubstitution_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewriting_holds_complex : rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingNondegenerate) rfl []
    (by simp [rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewriting, rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingNondegenerate]) (by simp)
    rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewriting_holds_real : rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewriting.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingNondegenerate) rfl []
    (by simp [rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewriting, rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingNondegenerate]) (by simp)
    rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewriting_holds_real_integer_exponents : rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewriting.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingNondegenerate) rfl []
    (by simp [rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewriting, rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingNondegenerate]) (by simp)
    rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingNondegenerate_holds_real_integer_exponents
