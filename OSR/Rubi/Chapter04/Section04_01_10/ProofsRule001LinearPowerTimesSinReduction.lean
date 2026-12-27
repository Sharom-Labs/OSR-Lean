module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_10.StatedRules001To037
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.10: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_01_10Rule001LinearPowerTimesSinReduction with non-degeneracy conditions (numerically checked) -/
def rubi04_01_10Rule001LinearPowerTimesSinReductionNondegenerate : CalculusRule where
  id := "integration.rubi04_01_10Rule001LinearPowerTimesSinReductionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.10 (c+d x)^m (a+b sin)^n:1"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m"))) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.var "f") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "m")) (.pow (.var "f") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))]
  independent := ["c", "d", "e", "f", "m"]
  conditions := [.gt (.var "m") (.int 0),
    .ne (.var "f") (.int 0)]
  priority := 12646
  description := "RUBI 4.1.10 #1"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.10 (c+d x)^m (a+b sin)^n:1" "4 Trig functions/4.1 Sine/4.1.10 (c+d x)^m (a+b sin)^n.m#1"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi04_01_10Rule001LinearPowerTimesSinReductionNondegenerate_holds_real_integer_exponents : rubi04_01_10Rule001LinearPowerTimesSinReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_01_10Rule001LinearPowerTimesSinReductionNondegenerate.conditions rubi04_01_10Rule001LinearPowerTimesSinReductionNondegenerate.body
    rubi04_01_10Rule001LinearPowerTimesSinReductionNondegenerate.result rubi04_01_10Rule001LinearPowerTimesSinReductionNondegenerate.integrals
  intro env hc t hF
  have hf : env "f" ≠ 0 := by
    have h := hc (.ne (.var "f") (.int 0)) (by simp [rubi04_01_10Rule001LinearPowerTimesSinReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_10Rule001LinearPowerTimesSinReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  have hm : env "m" = (j : _) := (intValue?_eq_some_iff _ _).1 hkm
  have hgt : (0 : ℝ) < env "m" := by
    have h := hc (.gt (.var "m") (.int 0)) (by simp [rubi04_01_10Rule001LinearPowerTimesSinReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
  have hjpos : 0 < j := by
    rw [hm] at hgt; exact_mod_cast hgt
  have hj0 : ¬ j < 0 := by omega
  have hj1 : ¬ j - 1 < 0 := by omega
  have em1 : intValue? (env "m" + -1) = some (j - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [hm]; push_cast; ring)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_10Rule001LinearPowerTimesSinReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards with w
    simp [Defined, eval, FieldInterpretation.real, em1, hj1]
  · filter_upwards with w
    simp [rubi04_01_10Rule001LinearPowerTimesSinReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hkm, hj0, hf]
  · simp only [rubi04_01_10Rule001LinearPowerTimesSinReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "c" + env "d" * t) ^ (j - 1) *
        Real.cos (env "e" + env "f" * t)) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, em1]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_01_10Rule001LinearPowerTimesSinReductionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_01_10Rule001LinearPowerTimesSinReductionNondegenerate.result) =
        fun w => -(env "c" + env "d" * w) ^ j * Real.cos (env "e" + env "f" * w) * (env "f")⁻¹ +
          env "d" * env "m" * (env "f")⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi04_01_10Rule001LinearPowerTimesSinReductionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hkm]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_01_10Rule001LinearPowerTimesSinReductionNondegenerate.body =
        (env "c" + env "d" * t) ^ j * Real.sin (env "e" + env "f" * t) := by
      simp [rubi04_01_10Rule001LinearPowerTimesSinReductionNondegenerate, eval, FieldInterpretation.real, hkm]
    rw [hfun, hEF]
    have hL : HasDerivAt (fun w => env "c" + env "d" * w) (env "d") t := by
      simpa using ((hasDerivAt_id t).const_mul (env "d")).const_add (env "c")
    have hL2 : HasDerivAt (fun w => env "e" + env "f" * w) (env "f") t := by
      simpa using ((hasDerivAt_id t).const_mul (env "f")).const_add (env "e")
    have hP := (hasDerivAt_zpow j _ (Or.inr (by omega))).comp t hL
    have hC := (Real.hasDerivAt_cos _).comp t hL2
    refine ((((hP.neg).mul hC).mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_apply, Pi.neg_apply]
    rw [show ((j : ℤ) : _) = env "m" from hm.symm]
    field_simp
    ring

theorem rubi04_01_10Rule001LinearPowerTimesSinReductionNondegenerate_holds_complex_integer_exponents : rubi04_01_10Rule001LinearPowerTimesSinReductionNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_01_10Rule001LinearPowerTimesSinReductionNondegenerate.conditions rubi04_01_10Rule001LinearPowerTimesSinReductionNondegenerate.body
    rubi04_01_10Rule001LinearPowerTimesSinReductionNondegenerate.result rubi04_01_10Rule001LinearPowerTimesSinReductionNondegenerate.integrals
  intro env hc t hF
  have hf : env "f" ≠ 0 := by
    have h := hc (.ne (.var "f") (.int 0)) (by simp [rubi04_01_10Rule001LinearPowerTimesSinReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_10Rule001LinearPowerTimesSinReductionNondegenerate, Defined, eval, FieldInterpretation.complex, hkm] at h
  have hm : env "m" = (j : _) := (intValue?_eq_some_iff _ _).1 hkm
  have hgt : (0 : ℝ) < (env "m").re := by
    have h := hc (.gt (.var "m") (.int 0)) (by simp [rubi04_01_10Rule001LinearPowerTimesSinReductionNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex] at h
    exact h.2
  have hjpos : 0 < j := by
    rw [hm] at hgt; simpa using hgt
  have hj0 : ¬ j < 0 := by omega
  have hj1 : ¬ j - 1 < 0 := by omega
  have em1 : intValue? (env "m" + -1) = some (j - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [hm]; push_cast; ring)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_10Rule001LinearPowerTimesSinReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards with w
    simp [Defined, eval, FieldInterpretation.complex, em1, hj1]
  · filter_upwards with w
    simp [rubi04_01_10Rule001LinearPowerTimesSinReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, hkm, hj0, hf]
  · simp only [rubi04_01_10Rule001LinearPowerTimesSinReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "c" + env "d" * t) ^ (j - 1) *
        Complex.cos (env "e" + env "f" * t)) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.complex, em1]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi04_01_10Rule001LinearPowerTimesSinReductionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_01_10Rule001LinearPowerTimesSinReductionNondegenerate.result) =
        fun w => -(env "c" + env "d" * w) ^ j * Complex.cos (env "e" + env "f" * w) * (env "f")⁻¹ +
          env "d" * env "m" * (env "f")⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi04_01_10Rule001LinearPowerTimesSinReductionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, hkm]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi04_01_10Rule001LinearPowerTimesSinReductionNondegenerate.body =
        (env "c" + env "d" * t) ^ j * Complex.sin (env "e" + env "f" * t) := by
      simp [rubi04_01_10Rule001LinearPowerTimesSinReductionNondegenerate, eval, FieldInterpretation.complex, hkm]
    rw [hfun, hEF]
    have hL : HasDerivAt (fun w => env "c" + env "d" * w) (env "d") t := by
      simpa using ((hasDerivAt_id t).const_mul (env "d")).const_add (env "c")
    have hL2 : HasDerivAt (fun w => env "e" + env "f" * w) (env "f") t := by
      simpa using ((hasDerivAt_id t).const_mul (env "f")).const_add (env "e")
    have hP := (hasDerivAt_zpow j _ (Or.inr (by omega))).comp t hL
    have hC := (Complex.hasDerivAt_cos _).comp t hL2
    refine ((((hP.neg).mul hC).mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_apply, Pi.neg_apply]
    rw [show ((j : ℤ) : _) = env "m" from hm.symm]
    field_simp
    ring

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.1.10 #1: lowering `m` by 1. -/
theorem rubi04_01_10Rule001LinearPowerTimesSinReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_10Rule001LinearPowerTimesSinReductionNondegenerate.conditions
      rubi04_01_10Rule001LinearPowerTimesSinReductionNondegenerate.body rubi04_01_10Rule001LinearPowerTimesSinReductionNondegenerate.result
      rubi04_01_10Rule001LinearPowerTimesSinReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_10Rule001LinearPowerTimesSinReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨ho1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => c + d * v) hb1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _))).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (c + d * t) (m + (-1)) = P.pow (c + d * t) m / (c + d * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1]
  clear hb1 hd1 h1 hp1
  generalize P.pow (c + d * t) (m + (-1)) = W1 at *
  generalize P.pow (c + d * t) m = W2 at *
  have hsc2 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  generalize hz1 : c + d * t = z1 at *
  field_simp
  subst hz1
  grind

theorem rubi04_01_10Rule001LinearPowerTimesSinReductionNondegenerate_holds_real : rubi04_01_10Rule001LinearPowerTimesSinReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_10Rule001LinearPowerTimesSinReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real StrictOrderLaws.real

theorem rubi04_01_10Rule001LinearPowerTimesSinReductionNondegenerate_holds_off_all_cuts : rubi04_01_10Rule001LinearPowerTimesSinReductionNondegenerate.HoldsOffAllCuts .complex :=
  rubi04_01_10Rule001LinearPowerTimesSinReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    StrictOrderLaws.complex

theorem rubi04_01_10Rule001LinearPowerTimesSinReductionNondegenerate_holds_complex : rubi04_01_10Rule001LinearPowerTimesSinReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_01_10Rule001LinearPowerTimesSinReductionNondegenerate_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_01_10Rule001LinearPowerTimesSinReduction_holds_complex_integer_exponents : rubi04_01_10Rule001LinearPowerTimesSinReduction.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_10Rule001LinearPowerTimesSinReductionNondegenerate) rfl []
    (by simp [rubi04_01_10Rule001LinearPowerTimesSinReduction, rubi04_01_10Rule001LinearPowerTimesSinReductionNondegenerate]) (by simp)
    rubi04_01_10Rule001LinearPowerTimesSinReductionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_10Rule001LinearPowerTimesSinReduction_holds_complex : rubi04_01_10Rule001LinearPowerTimesSinReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_01_10Rule001LinearPowerTimesSinReductionNondegenerate) rfl []
    (by simp [rubi04_01_10Rule001LinearPowerTimesSinReduction, rubi04_01_10Rule001LinearPowerTimesSinReductionNondegenerate]) (by simp)
    rubi04_01_10Rule001LinearPowerTimesSinReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_01_10Rule001LinearPowerTimesSinReduction_holds_real : rubi04_01_10Rule001LinearPowerTimesSinReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_01_10Rule001LinearPowerTimesSinReductionNondegenerate) rfl []
    (by simp [rubi04_01_10Rule001LinearPowerTimesSinReduction, rubi04_01_10Rule001LinearPowerTimesSinReductionNondegenerate]) (by simp)
    rubi04_01_10Rule001LinearPowerTimesSinReductionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_01_10Rule001LinearPowerTimesSinReduction_holds_real_integer_exponents : rubi04_01_10Rule001LinearPowerTimesSinReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_10Rule001LinearPowerTimesSinReductionNondegenerate) rfl []
    (by simp [rubi04_01_10Rule001LinearPowerTimesSinReduction, rubi04_01_10Rule001LinearPowerTimesSinReductionNondegenerate]) (by simp)
    rubi04_01_10Rule001LinearPowerTimesSinReductionNondegenerate_holds_real_integer_exponents
