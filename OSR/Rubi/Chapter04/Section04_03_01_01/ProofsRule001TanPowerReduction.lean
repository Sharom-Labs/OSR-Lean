module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter04.Section04_03_01_01.StatedRules001To015
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.Tangent
import OSR.Toolkit.Trigonometric
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.3.1.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_03_01_01Rule001TanPowerReductionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.1.1 (a+b tan)^n:1"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.var "n"))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.var "I1")))
  integrals := [("I1", (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2)))))]
  independent := ["b", "c", "d", "n"]
  conditions := [.gt (.var "n") (.int 1),
    .ne (.app2 .mul (.var "d") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.int 0)]
  priority := 12824
  description := "RUBI 4.3.1.1 #1"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.3 Tangent/4.3.1.1 (a+b tan)^n:1" "4 Trig functions/4.3 Tangent/4.3.1.1 (a+b tan)^n.m#1"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate_holds_real_integer_exponents : rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate.conditions rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate.body
    rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate.result rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate.integrals
  intro env hc t hF
  have hW : env "d" * (env "n" + -1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "d") (.app2 .add (.var "n") (.app2 .mul (.int (-1))
      (.int 1)))) (.int 0)) (by simp [rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hW' := hW
  simp only [mul_ne_zero_iff] at hW'
  obtain ⟨hd, hn1⟩ := hW'
  rcases hkn : intValue? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkn] at h
  have hn : env "n" = (j : _) := (intValue?_eq_some_iff _ _).1 hkn
  have hgt : (1 : ℝ) < env "n" := by
    have h := hc (.gt (.var "n") (.int 1)) (by simp [rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
  have hjpos : 1 < j := by
    rw [hn] at hgt; exact_mod_cast hgt
  have hj0 : ¬ j < 0 := by omega
  have hj1 : ¬ j - 1 < 0 := by omega
  have hj2 : ¬ j - 2 < 0 := by omega
  have en1 : intValue? (env "n" + -1) = some (j - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [hn]; push_cast; ring)
  have en2 : intValue? (env "n" + -2) = some (j - 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [hn]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate.body →
      Real.cos (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    simp [rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkn, hj0] at h
    exact h
  have hc0 := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [Defined, eval, FieldInterpretation.real, en2, hj2, hD w hw]
  · filter_upwards [hF] with w hw
    simp [rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, en1,
      hj1, hd, hn1, hD w hw]
  · simp only [rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1")
        ((env "b" * Real.tan (env "c" + env "d" * t)) ^ (j - 2)) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, en2]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate.result) =
        fun w => env "b" * (env "b" * Real.tan (env "c" + env "d" * w)) ^ (j - 1) *
            (env "d" * (env "n" + -1))⁻¹ + -env "b" ^ 2 * Φ "I1" w := by
      funext w
      simp [rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, en1]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate.body =
        (env "b" * Real.tan (env "c" + env "d" * t)) ^ j := by
      simp [rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate, eval, FieldInterpretation.real, hkn]
    rw [hfun, hEF]
    have hL : HasDerivAt (fun w => env "c" + env "d" * w) (env "d") t := by
      simpa using ((hasDerivAt_id t).const_mul (env "d")).const_add (env "c")
    have hT := ((Real.hasDerivAt_tan hc0).comp t hL).const_mul (env "b")
    have hP := (hasDerivAt_zpow (j - 1) _ (Or.inr (by omega))).comp t hT
    refine (((hP.const_mul _).mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_apply]
    have e2 : (env "b" * Real.tan (env "c" + env "d" * t)) ^ j =
        (env "b" * Real.tan (env "c" + env "d" * t)) ^ (j - 2) *
          (env "b" * Real.tan (env "c" + env "d" * t)) ^ 2 := by
      have := Toolkit.zpow_add_natCast_of_nonneg (env "b" * Real.tan (env "c" + env "d" * t)) (j - 2) 2 (by omega)
      rwa [show j - 2 + ((2 : ℕ) : ℤ) = j by push_cast; ring] at this
    rw [e2, show j - 1 - 1 = j - 2 by ring]
    have hjr : ((j - 1 : ℤ) : _) = env "n" + -1 := by rw [hn]; push_cast; ring
    rw [hjr]
    have hsc := Real.sin_sq_add_cos_sq (env "c" + env "d" * t)
    rw [Real.tan_eq_sin_div_cos]
    generalize (env "b" * (Real.sin (env "c" + env "d" * t) /
      Real.cos (env "c" + env "d" * t))) ^ (j - 2) = Q
    generalize Real.sin (env "c" + env "d" * t) = S at hsc ⊢
    generalize Real.cos (env "c" + env "d" * t) = C at hc0 hsc ⊢
    field_simp
    linear_combination (-(env "b" ^ 2 * Q)) * hsc

theorem rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate_holds_complex_integer_exponents : rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate.conditions rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate.body
    rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate.result rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate.integrals
  intro env hc t hF
  have hW : env "d" * (env "n" + -1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "d") (.app2 .add (.var "n") (.app2 .mul (.int (-1))
      (.int 1)))) (.int 0)) (by simp [rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hW' := hW
  simp only [mul_ne_zero_iff] at hW'
  obtain ⟨hd, hn1⟩ := hW'
  rcases hkn : intValue? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.complex, hkn] at h
  have hn : env "n" = (j : _) := (intValue?_eq_some_iff _ _).1 hkn
  have hgt : (1 : ℝ) < (env "n").re := by
    have h := hc (.gt (.var "n") (.int 1)) (by simp [rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex] at h
    exact h.2
  have hjpos : 1 < j := by
    rw [hn] at hgt
    have h1 : (1 : ℝ) < j := by simpa using hgt
    exact_mod_cast h1
  have hj0 : ¬ j < 0 := by omega
  have hj1 : ¬ j - 1 < 0 := by omega
  have hj2 : ¬ j - 2 < 0 := by omega
  have en1 : intValue? (env "n" + -1) = some (j - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [hn]; push_cast; ring)
  have en2 : intValue? (env "n" + -2) = some (j - 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [hn]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate.body →
      Complex.cos (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    simp [rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.complex, hkn, hj0] at h
    exact h
  have hc0 := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [Defined, eval, FieldInterpretation.complex, en2, hj2, hD w hw]
  · filter_upwards [hF] with w hw
    simp [rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, en1,
      hj1, hd, hn1, hD w hw]
  · simp only [rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1")
        ((env "b" * Complex.tan (env "c" + env "d" * t)) ^ (j - 2)) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.complex, en2]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate.result) =
        fun w => env "b" * (env "b" * Complex.tan (env "c" + env "d" * w)) ^ (j - 1) *
            (env "d" * (env "n" + -1))⁻¹ + -env "b" ^ 2 * Φ "I1" w := by
      funext w
      simp [rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, en1]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate.body =
        (env "b" * Complex.tan (env "c" + env "d" * t)) ^ j := by
      simp [rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate, eval, FieldInterpretation.complex, hkn]
    rw [hfun, hEF]
    have hL : HasDerivAt (fun w => env "c" + env "d" * w) (env "d") t := by
      simpa using ((hasDerivAt_id t).const_mul (env "d")).const_add (env "c")
    have hT := ((Complex.hasDerivAt_tan hc0).comp t hL).const_mul (env "b")
    have hP := (hasDerivAt_zpow (j - 1) _ (Or.inr (by omega))).comp t hT
    refine (((hP.const_mul _).mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_apply]
    have e2 : (env "b" * Complex.tan (env "c" + env "d" * t)) ^ j =
        (env "b" * Complex.tan (env "c" + env "d" * t)) ^ (j - 2) *
          (env "b" * Complex.tan (env "c" + env "d" * t)) ^ 2 := by
      have := Toolkit.zpow_add_natCast_of_nonneg (env "b" * Complex.tan (env "c" + env "d" * t)) (j - 2) 2 (by omega)
      rwa [show j - 2 + ((2 : ℕ) : ℤ) = j by push_cast; ring] at this
    rw [e2, show j - 1 - 1 = j - 2 by ring]
    have hjr : ((j - 1 : ℤ) : _) = env "n" + -1 := by rw [hn]; push_cast; ring
    rw [hjr]
    have hsc := Complex.sin_sq_add_cos_sq (env "c" + env "d" * t)
    rw [Complex.tan_eq_sin_div_cos]
    generalize (env "b" * (Complex.sin (env "c" + env "d" * t) /
      Complex.cos (env "c" + env "d" * t))) ^ (j - 2) = Q
    generalize Complex.sin (env "c" + env "d" * t) = S at hsc ⊢
    generalize Complex.cos (env "c" + env "d" * t) = C at hc0 hsc ⊢
    field_simp
    linear_combination (-(env "b" ^ 2 * Q)) * hsc

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp]
  _root_.OSR.Rubi.rubi04_03_01_01Rule001TanPowerReductionListCopy
  _root_.OSR.Rubi.rubi04_03_01_01Rule012PowerOfLinearInTanReduction
  _root_.OSR.Rubi.rubi04_03_01_01Rule008PowerOfLinearInTanReduction
  _root_.OSR.Rubi.rubi04_03_01_01Rule013PowerOfLinearInTanReduction
  _root_.OSR.Toolkit.conditionBCPlusADNonzero
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.3.1.1 #1: lowering `n` by 2. -/
theorem rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (tand : ∀ a b t, I.tanDefined (a + b * t) →
      HasDerivAt (fun v => I.tan (a + b * v)) ((1 + I.tan (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate.conditions
      rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate.body
      rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate.result rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨-, hn1, hn2⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb2n := hb2.mono fun x h => K.defined_add_neg_two h
  have hb2m := hb2.mono fun x h => K.defined_add_neg_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have ht := tand c d t hb1.self_of_nhds
  refine ((((K.hasDerivAt_comp_div (f := fun v => b * I.tan (c + d * v)) hb2m.self_of_nhds
    (ht.const_mul _)).const_mul _).mul_const _).add ((h1.const_mul _).neg)).congr_deriv ?_
  rw [K.pow_add_neg_one _ hb20, K.pow_add_neg_two _ hb20]
  generalize P.pow (b * I.tan (c + d * t)) n = V
  generalize I.tan (c + d * t) = tn at *
  generalize hz2 : b * tn = z2 at *
  generalize hw1 : n + -1 = w1 at *
  field_simp
  subst hw1 hz2
  clear hn1 hn2 hb20
  grind

theorem rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate_holds_real : rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.hasDerivAt_real_fieldInterpretation_tan_linear

theorem rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate_holds_off_all_cuts : rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate.HoldsOffAllCuts .complex :=
  rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.hasDerivAt_complex_fieldInterpretation_tan_linear

theorem rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate_holds_complex : rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate_holds_off_all_cuts

end

/-! Integrands that are monomials in two functions of the argument. -/

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_03_01_01Rule001TanPowerReductionListCopy_holds_complex_integer_exponents : rubi04_03_01_01Rule001TanPowerReductionListCopy.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "d") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.int 0))]
    (by simp [rubi04_03_01_01Rule001TanPowerReductionListCopy, rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "n") (.int 1)) (by simp [rubi04_03_01_01Rule001TanPowerReductionListCopy])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_03_01_01Rule001TanPowerReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_03_01_01Rule001TanPowerReductionListCopy_holds_complex : rubi04_03_01_01Rule001TanPowerReductionListCopy.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "d") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.int 0))]
    (by simp [rubi04_03_01_01Rule001TanPowerReductionListCopy, rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "n") (.int 1)) (by simp [rubi04_03_01_01Rule001TanPowerReductionListCopy])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_03_01_01Rule001TanPowerReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_03_01_01Rule001TanPowerReductionListCopy_holds_real : rubi04_03_01_01Rule001TanPowerReductionListCopy.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "d") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.int 0))]
    (by simp [rubi04_03_01_01Rule001TanPowerReductionListCopy, rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "n") (.int 1)) (by simp [rubi04_03_01_01Rule001TanPowerReductionListCopy])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_03_01_01Rule001TanPowerReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_03_01_01Rule001TanPowerReductionListCopy_holds_real_integer_exponents : rubi04_03_01_01Rule001TanPowerReductionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "d") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.int 0))]
    (by simp [rubi04_03_01_01Rule001TanPowerReductionListCopy, rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "n") (.int 1)) (by simp [rubi04_03_01_01Rule001TanPowerReductionListCopy])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_03_01_01Rule001TanPowerReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_03_01_01Rule001TanPowerReductionListCopyNondegenerate_holds_real_integer_exponents
