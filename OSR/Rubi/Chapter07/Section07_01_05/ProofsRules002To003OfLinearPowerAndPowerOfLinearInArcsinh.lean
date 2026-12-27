module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_01_05.StatedRules001To032
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.InverseHyperbolicSine
import OSR.Toolkit.PolynomialDerivatives
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 7.1.5: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi07_01_05Rule002LinearPowerTimesPowerOfLinearInArcsinhReductionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi07_01_05Rule002LinearPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi07_01_05Rule002LinearPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.5 u (a+b arcsinh(c x))^n:2"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))))) (.var "n"))) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "n")) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "m", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.var "m") (.int (-1)),
    .ne (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 9928
  description := "RUBI 7.1.5 #2"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.5 u (a+b arcsinh(c x))^n:2" "7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.5 u (a+b arcsinh(c x))^n.m#2"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi07_01_05Rule002LinearPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate_holds_real_integer_exponents : rubi07_01_05Rule002LinearPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi07_01_05Rule002LinearPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate.conditions rubi07_01_05Rule002LinearPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate.body
    rubi07_01_05Rule002LinearPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate.result rubi07_01_05Rule002LinearPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate.integrals
  intro env hc t hF
  have hW : env "e" * (env "m" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int 0))
      (by simp [rubi07_01_05Rule002LinearPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hpos : 0 < env "n" := by
    have h := hc (.gt (.var "n") (.int 0)) (by simp [rubi07_01_05Rule002LinearPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
  have hW' := hW
  simp only [mul_ne_zero_iff] at hW'
  obtain ⟨he, hm1⟩ := hW'
  rcases hkm : intValue? (env "m") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi07_01_05Rule002LinearPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  rcases hkp : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi07_01_05Rule002LinearPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkp] at h
  have hm : env "m" = (j : ℝ) := (intValue?_eq_some_iff _ _).1 hkm
  have hp : env "n" = (k : ℝ) := (intValue?_eq_some_iff _ _).1 hkp
  have hk : 0 < k := by rw [hp] at hpos; exact_mod_cast hpos
  have hk0 : ¬ k < 0 := by omega
  have hk1 : ¬ k - 1 < 0 := by omega
  have hk1' : ¬ k < 1 := by omega
  have em1 : intValue? (env "m" + 1) = some (j + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [hm]; push_cast; ring)
  have ep1 : intValue? (env "n" + -1) = some (k - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [hp]; push_cast; ring)
  have hj1' : j + 1 < 0 → j < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi07_01_05Rule002LinearPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate.body →
      (j < 0 → env "d" + env "e" * w ≠ 0) := by
    intro w h
    simp [rubi07_01_05Rule002LinearPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkp, hk0] at h
    tauto
  have hd0 := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi07_01_05Rule002LinearPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have hdw := hD w hw
    have hdw' : j + 1 < 0 → env "d" + env "e" * w ≠ 0 := fun h => hdw (hj1' h)
    have hS : 0 < 1 + env "c" ^ 2 * w ^ 2 := by positivity
    simp [Defined, eval, FieldInterpretation.real, em1, ep1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hk1, hS.le, hS.ne']
    tauto
  · filter_upwards [hF] with w hw
    have hdw := hD w hw
    have hdw' : j + 1 < 0 → env "d" + env "e" * w ≠ 0 := fun h => hdw (hj1' h)
    simp [rubi07_01_05Rule002LinearPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, em1, hkp, Toolkit.intValue_real_neg_one, he, hm1, hk0]
    tauto
  · simp only [rubi07_01_05Rule002LinearPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "d" + env "e" * t) ^ (j + 1) *
        (env "a" + env "b" * Real.arsinh (env "c" * t)) ^ (k - 1) *
        (Real.sqrt (1 + env "c" ^ 2 * t ^ 2))⁻¹) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, em1, ep1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi07_01_05Rule002LinearPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi07_01_05Rule002LinearPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate.result) =
        fun w => (env "d" + env "e" * w) ^ (j + 1) *
            (env "a" + env "b" * Real.arsinh (env "c" * w)) ^ k * (env "e" * (env "m" + 1))⁻¹ +
          -env "b" * env "c" * env "n" * (env "e" * (env "m" + 1))⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi07_01_05Rule002LinearPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, em1, hkp, Toolkit.intValue_real_neg_one,
        -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi07_01_05Rule002LinearPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate.body =
        (env "d" + env "e" * t) ^ j * (env "a" + env "b" * Real.arsinh (env "c" * t)) ^ k := by
      simp [rubi07_01_05Rule002LinearPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate, eval, FieldInterpretation.real, hkm, hkp]
    rw [hfun, hEF]
    have hA := ((Toolkit.hasDerivAt_arsinh_mul (env "c") t).const_mul (env "b")).const_add (env "a")
    have hor : env "d" + env "e" * t ≠ 0 ∨ 0 ≤ j + 1 := by
      by_cases hj : j < 0
      · exact Or.inl (hd0 hj)
      · exact Or.inr (by omega)
    have hP := (hasDerivAt_zpow (j + 1) _ hor).comp t (Toolkit.hasDerivAt_real_linear (env "d") (env "e") t)
    have hQ := (hasDerivAt_zpow k _ (Or.inr hk.le)).comp t hA
    refine (((hP.mul hQ).mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_apply]
    rw [show j + 1 - 1 = j by ring]
    have hjr : ((j + 1 : ℤ) : ℝ) = env "m" + 1 := by rw [hm]; push_cast; ring
    have hkr : ((k : ℤ) : ℝ) = env "n" := hp.symm
    rw [hjr, hkr]
    have hS0 : Real.sqrt (1 + env "c" ^ 2 * t ^ 2) ≠ 0 :=
      (Real.sqrt_pos.mpr (by positivity)).ne'
    generalize (env "a" + env "b" * Real.arsinh (env "c" * t)) ^ (k - 1) = R
    generalize (env "a" + env "b" * Real.arsinh (env "c" * t)) ^ k = R1
    generalize (env "d" + env "e" * t) ^ j = P
    generalize (env "d" + env "e" * t) ^ (j + 1) = P1
    field_simp
    ring

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 7.1.5 #2: raising `m` by 1 and lowering `n` by 1. -/
theorem rubi07_01_05Rule002LinearPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_01_05Rule002LinearPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate.conditions
      rubi07_01_05Rule002LinearPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate.body rubi07_01_05Rule002LinearPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate.result
      rubi07_01_05Rule002LinearPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi07_01_05Rule002LinearPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hi1, ho1, hn1, hn2, hn3⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hbbn := ic.eventually_sqrt_radicand_defined_ne_zero (r := fun x => 1 + c ^ 2 * x ^ 2) hbb (fun x => by ring)
  have hbbr3 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + c ^ 2 * x ^ 2) 2 := hbbn.1
  have hbbs3 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c ^ 2 * x ^ 2) 2 = 0 ∨ P.powDefined
    (I.root (1 + c ^ 2 * x ^ 2) 2) (-1) :=
    hbbn.2.mono fun _ h => Or.inl h
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbr32 := ic.root_sq _ hbbr3.self_of_nhds
  have hbbs3u0 := ic.radicand_ne_zero_of_root_ne_zero hbbr3.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs3.self_of_nhds)
  have hbbs30 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs3.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.arcsinh (c * x)) (n + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c ^ 2 * x ^ 2) 2 = 0 ∨ P.powDefined
    (I.root (1 + c ^ 2 * x ^ 2) 2) (-1) := by
    filter_upwards [hba, hbb, hbc, hbbr3, hbbs3] with x hba hbb hbc hbbr3 hbbs3
    have hba0 := K.ne_zero _ _ hba
    have hbc0 := K.ne_zero _ _ hbc
    have hbbs30 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs3
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => d + e * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.arcsinh (c * v)) hbc.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * v) (ic.hasDerivAt_arcsinh (r := 1 + c ^ 2 * t ^ 2) hbb.self_of_nhds
    (by ring)) ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.arcsinh (c * t)) (n + (-1)) = P.pow
    (a + b * I.fn UnaryOperation.arcsinh (c * t)) n / (a + b * I.fn UnaryOperation.arcsinh (c * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbc0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp2 : P.pow (d + e * t) (m + 1) = P.pow (d + e * t) m * (d + e * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hbbr3 hbbs3 hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * I.fn UnaryOperation.arcsinh (c * t)) (n + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arcsinh (c * t)) n = W2 at *
  generalize I.root (1 + c ^ 2 * t ^ 2) 2 = z1 at *
  generalize P.pow (d + e * t) (m + 1) = W3 at *
  generalize I.fn UnaryOperation.arcsinh (c * t) = z2 at *
  generalize P.pow (d + e * t) m = W4 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hz3 : a + b * z2 = z3 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz1 hz3
  grind

theorem rubi07_01_05Rule002LinearPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate_holds_real : rubi07_01_05Rule002LinearPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi07_01_05Rule002LinearPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real StrictOrderLaws.real

theorem rubi07_01_05Rule002LinearPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate_holds_off_all_cuts : rubi07_01_05Rule002LinearPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate.HoldsOffAllCuts .complex :=
  rubi07_01_05Rule002LinearPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    StrictOrderLaws.complex

theorem rubi07_01_05Rule002LinearPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate_holds_complex : rubi07_01_05Rule002LinearPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi07_01_05Rule002LinearPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate_holds_off_all_cuts

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 7.1.5 #3: rewriting as the same integral. -/
theorem rubi07_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinhUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinhUnevaluated.conditions
      rubi07_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinhUnevaluated.body rubi07_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinhUnevaluated.result
      rubi07_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinhUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi07_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinhUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi07_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinhUnevaluated_holds_real : rubi07_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinhUnevaluated.HoldsForAllExponents .real :=
  rubi07_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinhUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi07_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinhUnevaluated_holds_complex : rubi07_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinhUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_01_05Rule003LinearPowerTimesPowerOfLinearInArcsinhUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi07_01_05Rule002LinearPowerTimesPowerOfLinearInArcsinhReductionListCopy_holds_complex : rubi07_01_05Rule002LinearPowerTimesPowerOfLinearInArcsinhReductionListCopy.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi07_01_05Rule002LinearPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi07_01_05Rule002LinearPowerTimesPowerOfLinearInArcsinhReductionListCopy, rubi07_01_05Rule002LinearPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "m") (.int (-1))) (by simp [rubi07_01_05Rule002LinearPowerTimesPowerOfLinearInArcsinhReductionListCopy])
      have h1 := h (.ne (.var "e") (.int 0)) (by simp [rubi07_01_05Rule002LinearPowerTimesPowerOfLinearInArcsinhReductionListCopy])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [rubi07_01_05Rule002LinearPowerTimesPowerOfLinearInArcsinhReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi07_01_05Rule002LinearPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi07_01_05Rule002LinearPowerTimesPowerOfLinearInArcsinhReductionListCopy_holds_real : rubi07_01_05Rule002LinearPowerTimesPowerOfLinearInArcsinhReductionListCopy.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi07_01_05Rule002LinearPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi07_01_05Rule002LinearPowerTimesPowerOfLinearInArcsinhReductionListCopy, rubi07_01_05Rule002LinearPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "m") (.int (-1))) (by simp [rubi07_01_05Rule002LinearPowerTimesPowerOfLinearInArcsinhReductionListCopy])
      have h1 := h (.ne (.var "e") (.int 0)) (by simp [rubi07_01_05Rule002LinearPowerTimesPowerOfLinearInArcsinhReductionListCopy])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [rubi07_01_05Rule002LinearPowerTimesPowerOfLinearInArcsinhReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_01_05Rule002LinearPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi07_01_05Rule002LinearPowerTimesPowerOfLinearInArcsinhReductionListCopy_holds_real_integer_exponents : rubi07_01_05Rule002LinearPowerTimesPowerOfLinearInArcsinhReductionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi07_01_05Rule002LinearPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi07_01_05Rule002LinearPowerTimesPowerOfLinearInArcsinhReductionListCopy, rubi07_01_05Rule002LinearPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "m") (.int (-1))) (by simp [rubi07_01_05Rule002LinearPowerTimesPowerOfLinearInArcsinhReductionListCopy])
      have h1 := h (.ne (.var "e") (.int 0)) (by simp [rubi07_01_05Rule002LinearPowerTimesPowerOfLinearInArcsinhReductionListCopy])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [rubi07_01_05Rule002LinearPowerTimesPowerOfLinearInArcsinhReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_01_05Rule002LinearPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate_holds_real_integer_exponents
