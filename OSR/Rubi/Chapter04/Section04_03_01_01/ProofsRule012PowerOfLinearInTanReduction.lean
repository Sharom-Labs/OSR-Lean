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

/-- integration.rubi04_03_01_01Rule012PowerOfLinearInTanReduction with non-degeneracy conditions (numerically checked) -/
def rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate : CalculusRule where
  id := "integration.rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.1.1 (a+b tan)^n:10"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n"))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .add (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2))))))]
  independent := ["a", "b", "c", "d", "n"]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
    .gt (.var "n") (.int 1),
    .ne (.app2 .mul (.var "d") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.int 0)]
  priority := 12825
  description := "RUBI 4.3.1.1 #10"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.3 Tangent/4.3.1.1 (a+b tan)^n:10" "4 Trig functions/4.3 Tangent/4.3.1.1 (a+b tan)^n.m#10"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate_holds_real_integer_exponents : rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate.conditions rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate.body
    rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate.result rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate.integrals
  intro env hc t hF
  have hn0 : (env "a") ^ 2 + (env "b") ^ 2 ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real,
        Toolkit.intValue_real_two] using hc (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)) (by simp [rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate])
  have hc2 :=
      hc (.ne (.app2 .mul (.var "d") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.int 0)) (by simp [rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate])
  have hn2_0 : env "d" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc2
  have hn2_1 : env "n" + (-1) ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc2
  rcases hkm : intValue? (env "n") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  have hmpos : 1 < m := by
    have h := hc (.gt (.var "n") (.int 1)) (by simp [rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate])
    have h' : (1 : ℝ) < env "n" := by simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
    rw [(intValue?_eq_some_iff _ _).1 hkm] at h'
    exact_mod_cast h'
  have em1 : intValue? (env "n" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm1 : intValue? (env "n" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "n" + -2) = some (m - 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hm1 : m + 1 < 0 → m < 0 := by omega
  have hm2lt : ¬ m < 2 := by omega
  have hm1lt : ¬ m < 1 := by omega
  have hm1le : ¬ m ≤ 1 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate.body →
      Real.cos (env "c" + env "d" * w) ≠ 0 ∧
          (m < 0 → env "a" + env "b" * Real.tan (env "c" + env "d" * w) ≠ 0) := by
    intro w h
    simp [rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.real, emm2, Toolkit.intValue_real_two] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, emm1, Toolkit.intValue_real_neg_one, hn2_0, hn2_1] at h ⊢
    tauto
  · simp only [rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((((env "a") ^ 2 + ((-1) * (env "b") ^ 2)) +
        (((2 * env "a") * env "b") * Real.tan ((env "c" + (env "d" * t))))) *
        ((env "a" + (env "b" * Real.tan ((env "c" + (env "d" * t)))))) ^ (m - 2)) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, emm2, Toolkit.intValue_real_two, sub_eq_add_neg, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate.result) =
            fun w => ((env "b" *
            ((env "a" + (env "b" * Real.tan ((env "c" + (env "d" * w)))))) ^ (m - 1)) *
            ((env "d" * (env "n" + (-1))))⁻¹) + Φ "I1" w := by
      funext w
      simp [rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, emm1, Toolkit.intValue_real_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate.body =
        ((env "a" + (env "b" * Real.tan ((env "c" + (env "d" * t)))))) ^ (m) := by
      simp [rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate, eval, FieldInterpretation.real, hkm]
    rw [hfun, hEF]
    obtain ⟨hc0, hA0⟩ := hD t hF.self_of_nhds
    have hdisjE : env "a" + env "b" * Real.tan (env "c" + env "d" * t) ≠ 0 ∨ 0 ≤ m - 1 :=
        Or.inr (by omega)
    have hT := Toolkit.hasDerivAt_real_tan_linear (env "c") (env "d") t hc0
    have hA := (hT.const_mul (env "b")).const_add (env "a")
    have hAp := HasDerivAt.comp t (hasDerivAt_zpow (m - 1) _ hdisjE) hA
    refine (((hAp.const_mul _).mul_const _).add hΦ').congr_deriv ?_
    have eA : (env "a" + env "b" * Real.tan (env "c" + env "d" * t)) ^ m =
        (env "a" + env "b" * Real.tan (env "c" + env "d" * t)) ^ (m - 2) *
        (env "a" + env "b" * Real.tan (env "c" + env "d" * t)) ^ 2 := by
      have := zpow_add_natCast_of_ne_zero_or_nonneg (env "a" + env "b" * Real.tan (env "c" + env "d" * t)) (m -
          2) 2 (Or.inr (by omega))
      rwa [show m - 2 + ((2 : ℕ) : ℤ) = m by push_cast; ring] at this
    rw [eA, show m - 1 - 1 = m - 2 by ring]
    have hn2_1c : ((m : ℤ) : ℝ) + (-1) ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hn2_1
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    push_cast
    generalize (env "a" + env "b" * Real.tan (env "c" + env "d" * t)) ^ (m - 2) = P
    generalize Real.tan (env "c" + env "d" * t) = Y
    field_simp
    ring

theorem rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate_holds_complex_integer_exponents : rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate.conditions rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate.body
    rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate.result rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate.integrals
  intro env hc t hF
  have hn0 : (env "a") ^ 2 + (env "b") ^ 2 ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex,
        Toolkit.intValue_complex_two] using hc (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)) (by simp [rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate])
  have hc2 :=
      hc (.ne (.app2 .mul (.var "d") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.int 0)) (by simp [rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate])
  have hn2_0 : env "d" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc2
  have hn2_1 : env "n" + (-1) ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc2
  rcases hkm : intValue? (env "n") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate, Defined, eval, FieldInterpretation.complex, hkm] at h
  have hmpos : 1 < m := by
    have h := hc (.gt (.var "n") (.int 1)) (by simp [rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex] at h
    have h' := h.2
    rw [(intValue?_eq_some_iff _ _).1 hkm] at h'
    have h'' : (1 : ℝ) < m := by simpa using h'
    exact_mod_cast h''
  have em1 : intValue? (env "n" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm1 : intValue? (env "n" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "n" + -2) = some (m - 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hm1 : m + 1 < 0 → m < 0 := by omega
  have hm2lt : ¬ m < 2 := by omega
  have hm1lt : ¬ m < 1 := by omega
  have hm1le : ¬ m ≤ 1 := by omega
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate.body →
      Complex.cos (env "c" + env "d" * w) ≠ 0 ∧
          (m < 0 → env "a" + env "b" * Complex.tan (env "c" + env "d" * w) ≠ 0) := by
    intro w h
    simp [rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate, Defined, eval, FieldInterpretation.complex, hkm] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.complex, emm2, Toolkit.intValue_complex_two] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, emm1, Toolkit.intValue_complex_neg_one, hn2_0,
        hn2_1] at h ⊢
    tauto
  · simp only [rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((((env "a") ^ 2 + ((-1) * (env "b") ^ 2)) +
        (((2 * env "a") * env "b") * Complex.tan ((env "c" + (env "d" * t))))) *
        ((env "a" + (env "b" * Complex.tan ((env "c" + (env "d" * t)))))) ^ (m - 2)) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.complex, emm2, Toolkit.intValue_complex_two, sub_eq_add_neg, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate.result) =
            fun w => ((env "b" *
            ((env "a" + (env "b" * Complex.tan ((env "c" + (env "d" * w)))))) ^ (m - 1)) *
            ((env "d" * (env "n" + (-1))))⁻¹) + Φ "I1" w := by
      funext w
      simp [rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, emm1, Toolkit.intValue_complex_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate.body =
        ((env "a" + (env "b" * Complex.tan ((env "c" + (env "d" * t)))))) ^ (m) := by
      simp [rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate, eval, FieldInterpretation.complex, hkm]
    rw [hfun, hEF]
    obtain ⟨hc0, hA0⟩ := hD t hF.self_of_nhds
    have hdisjE : env "a" + env "b" * Complex.tan (env "c" + env "d" * t) ≠ 0 ∨ 0 ≤ m - 1 :=
        Or.inr (by omega)
    have hT := Toolkit.hasDerivAt_complex_tan_linear (env "c") (env "d") t hc0
    have hA := (hT.const_mul (env "b")).const_add (env "a")
    have hAp := HasDerivAt.comp t (hasDerivAt_zpow (m - 1) _ hdisjE) hA
    refine (((hAp.const_mul _).mul_const _).add hΦ').congr_deriv ?_
    have eA : (env "a" + env "b" * Complex.tan (env "c" + env "d" * t)) ^ m =
        (env "a" + env "b" * Complex.tan (env "c" + env "d" * t)) ^ (m - 2) *
        (env "a" + env "b" * Complex.tan (env "c" + env "d" * t)) ^ 2 := by
      have := zpow_add_natCast_of_ne_zero_or_nonneg (env "a" + env "b" * Complex.tan (env "c" + env "d" * t)) (m -
          2) 2 (Or.inr (by omega))
      rwa [show m - 2 + ((2 : ℕ) : ℤ) = m by push_cast; ring] at this
    rw [eA, show m - 1 - 1 = m - 2 by ring]
    have hn2_1c : ((m : ℤ) : ℂ) + (-1) ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hn2_1
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    push_cast
    generalize (env "a" + env "b" * Complex.tan (env "c" + env "d" * t)) ^ (m - 2) = P
    generalize Complex.tan (env "c" + env "d" * t) = Y
    field_simp
    ring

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
/-- 4.3.1.1 #10: lowering `n` by 2. -/
theorem rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (tand : ∀ a b t, I.tanDefined (a + b * t) →
      HasDerivAt (fun v => I.tan (a + b * v)) ((1 + I.tan (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate.conditions
      rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate.body
      rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate.result rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, -, hn2, hn3⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb2n := hb2.mono fun x h => K.defined_add_neg_two h
  have hb2m := hb2.mono fun x h => K.defined_add_neg_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have ht := tand c d t hb1.self_of_nhds
  refine ((((K.hasDerivAt_comp_div (f := fun v => a + b * I.tan (c + d * v)) hb2m.self_of_nhds
    ((ht.const_mul _).const_add _)).const_mul _).mul_const _).add h1).congr_deriv ?_
  rw [K.pow_add_neg_one _ hb20, K.pow_add_neg_two _ hb20]
  generalize P.pow (a + b * I.tan (c + d * t)) n = V
  generalize I.tan (c + d * t) = tn at *
  generalize hz2 : a + b * tn = z2 at *
  generalize hw1 : a ^ 2 + b ^ 2 = w1 at *
  generalize hw2 : n + -1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  clear hn1 hn2 hn3 hb20
  grind

theorem rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate_holds_real : rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.hasDerivAt_real_fieldInterpretation_tan_linear

theorem rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate_holds_off_all_cuts : rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate.HoldsOffAllCuts .complex :=
  rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.hasDerivAt_complex_fieldInterpretation_tan_linear

theorem rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate_holds_complex : rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate_holds_off_all_cuts

end

/-! Integrands that are monomials in two functions of the argument. -/

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_03_01_01Rule012PowerOfLinearInTanReduction_holds_complex_integer_exponents : rubi04_03_01_01Rule012PowerOfLinearInTanReduction.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "d") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.int 0))]
    (by simp [rubi04_03_01_01Rule012PowerOfLinearInTanReduction, rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "n") (.int 1)) (by simp [rubi04_03_01_01Rule012PowerOfLinearInTanReduction])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_03_01_01Rule012PowerOfLinearInTanReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_03_01_01Rule012PowerOfLinearInTanReduction_holds_complex : rubi04_03_01_01Rule012PowerOfLinearInTanReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "d") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.int 0))]
    (by simp [rubi04_03_01_01Rule012PowerOfLinearInTanReduction, rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "n") (.int 1)) (by simp [rubi04_03_01_01Rule012PowerOfLinearInTanReduction])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_03_01_01Rule012PowerOfLinearInTanReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_03_01_01Rule012PowerOfLinearInTanReduction_holds_real : rubi04_03_01_01Rule012PowerOfLinearInTanReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "d") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.int 0))]
    (by simp [rubi04_03_01_01Rule012PowerOfLinearInTanReduction, rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "n") (.int 1)) (by simp [rubi04_03_01_01Rule012PowerOfLinearInTanReduction])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_03_01_01Rule012PowerOfLinearInTanReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_03_01_01Rule012PowerOfLinearInTanReduction_holds_real_integer_exponents : rubi04_03_01_01Rule012PowerOfLinearInTanReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "d") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.int 0))]
    (by simp [rubi04_03_01_01Rule012PowerOfLinearInTanReduction, rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "n") (.int 1)) (by simp [rubi04_03_01_01Rule012PowerOfLinearInTanReduction])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_03_01_01Rule012PowerOfLinearInTanReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate_holds_real_integer_exponents
