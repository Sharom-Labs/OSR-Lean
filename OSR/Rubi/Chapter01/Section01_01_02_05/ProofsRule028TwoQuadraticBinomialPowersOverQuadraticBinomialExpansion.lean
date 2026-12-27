module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Toolkit.ExpressionAbbreviations
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.Statements

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.5: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansion with non-degeneracy conditions (numerically checked) -/
def rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate : CalculusRule where
  id := "integration.rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:27"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.var "q")) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.var "r"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.var "q")) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.var "r")))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.var "r"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "r", "q"]
  conditions := [.ge (.int (-1)) (.var "q"),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)]
  priority := 18011
  description := "RUBI 1.1.3.5 #27"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:27" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r.m#27"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate_holds_real_integer_exponents : rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate.conditions rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate.body
    rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate.result rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate.integrals
  intro env hc t hF
  have hW : env "b" * env "c" - env "a" * env "d" ≠ 0 := by
    have h := hc (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul
      (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate])
    simp [Condition.Holds, Defined, eval] at h
    intro h'; apply h; linear_combination h'
  rcases hkq : intValue? (env "q") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate, Defined, eval, FieldInterpretation.real, hkq] at h
  rcases hkr : intValue? (env "r") with _ | r
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate, Defined, eval, FieldInterpretation.real, hkq, hkr] at h
  have hqle : env "q" ≤ -1 := by
    have h := hc (.ge (.int (-1)) (.var "q")) (by simp [rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real] at h
    rcases h with h | h
    · exact h.le
    · rw [h]
  have hq : q ≤ -1 := by
    rw [(intValue?_eq_some_iff _ _).1 hkq] at hqle
    exact_mod_cast hqle
  have hq0 : q < 0 := by omega
  have eq1 : intValue? (env "q" + 1) = some (q + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkq]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate.body →
      env "c" + env "d" * w ^ 2 ≠ 0 ∧ (r < 0 → env "e" + env "f" * w ^ 2 ≠ 0) ∧ env "a" + env "b" *
          w ^ 2 ≠ 0 := by
    intro w h
    simp [rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate, Defined, eval, FieldInterpretation.real, hkq, hkr, hq0, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two] at h
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;>
    · filter_upwards [hF] with w hw
      have h := hD w hw
      simp [Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hkq, hkr, eq1, hq0] at h ⊢
      try tauto
  · filter_upwards with w
    simp [rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hkq, hkr, eq1,
        hq0] at *
    try tauto
  · simp only [rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate.result) = fun w => -(env "d") *
            (env "b" * env "c" - env "a" * env "d")⁻¹ * Φ "I1" w + env "b" *
            (env "b" * env "c" - env "a" * env "d")⁻¹ * Φ "I2" w := by
      funext w
      simp [rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
      try ring
    rw [hfun]
    refine ((hΦ1.const_mul _).add (hΦ2.const_mul _)).congr_deriv ?_
    have h0 := hD t hF.self_of_nhds
    simp [rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hkq, hkr, eq1, -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff] at h0 ⊢
    obtain ⟨hX0, -, hA0⟩ := h0
    rw [zpow_add_one₀ hX0]
    have hW' : env "b" * env "c" + -(env "a" * env "d") ≠ 0 := by
      intro h; apply hW; linear_combination h
    generalize (env "c" + env "d" * t ^ 2) ^ q = Q
    generalize (env "e" + env "f" * t ^ 2) ^ r = Q'
    have hW'' : -(env "d" * env "a") + env "b" * env "c" ≠ 0 := by
      intro h; apply hW; linear_combination h
    field_simp
    rw [div_eq_iff (by intro h; apply hW; linear_combination h)]
    ring

theorem rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate_holds_complex_integer_exponents : rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate.conditions rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate.body
    rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate.result rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate.integrals
  intro env hc t hF
  have hW : env "b" * env "c" - env "a" * env "d" ≠ 0 := by
    have h := hc (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul
      (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate])
    simp [Condition.Holds, Defined, eval] at h
    intro h'; apply h; linear_combination h'
  rcases hkq : intValue? (env "q") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate, Defined, eval, FieldInterpretation.complex, hkq] at h
  rcases hkr : intValue? (env "r") with _ | r
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate, Defined, eval, FieldInterpretation.complex, hkq, hkr] at h
  have hqle : (env "q").re ≤ -1 := by
    have h := hc (.ge (.int (-1)) (.var "q")) (by simp [rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex] at h
    rcases h with h | h
    · exact h.2.le
    · rw [← h]; simp
  have hq : q ≤ -1 := by
    rw [(intValue?_eq_some_iff _ _).1 hkq] at hqle
    have : (q : ℝ) ≤ -1 := by simpa using hqle
    exact_mod_cast this
  have hq0 : q < 0 := by omega
  have eq1 : intValue? (env "q" + 1) = some (q + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkq]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate.body →
      env "c" + env "d" * w ^ 2 ≠ 0 ∧ (r < 0 → env "e" + env "f" * w ^ 2 ≠ 0) ∧ env "a" + env "b" *
          w ^ 2 ≠ 0 := by
    intro w h
    simp [rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate, Defined, eval, FieldInterpretation.complex, hkq, hkr, hq0, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two] at h
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;>
    · filter_upwards [hF] with w hw
      have h := hD w hw
      simp [Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, hkq, hkr, eq1, hq0] at h ⊢
      try tauto
  · filter_upwards with w
    simp [rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, hkq, hkr, eq1,
        hq0] at *
    try tauto
  · simp only [rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate.result) = fun w => -(env "d") *
            (env "b" * env "c" - env "a" * env "d")⁻¹ * Φ "I1" w + env "b" *
            (env "b" * env "c" - env "a" * env "d")⁻¹ * Φ "I2" w := by
      funext w
      simp [rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
      try ring
    rw [hfun]
    refine ((hΦ1.const_mul _).add (hΦ2.const_mul _)).congr_deriv ?_
    have h0 := hD t hF.self_of_nhds
    simp [rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate, eval, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, hkq, hkr, eq1,
        -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] at h0 ⊢
    obtain ⟨hX0, -, hA0⟩ := h0
    rw [zpow_add_one₀ hX0]
    have hW' : env "b" * env "c" + -(env "a" * env "d") ≠ 0 := by
      intro h; apply hW; linear_combination h
    generalize (env "c" + env "d" * t ^ 2) ^ q = Q
    generalize (env "e" + env "f" * t ^ 2) ^ r = Q'
    have hW'' : -(env "d" * env "a") + env "b" * env "c" ≠ 0 := by
      intro h; apply hW; linear_combination h
    field_simp
    rw [div_eq_iff (by intro h; apply hW; linear_combination h)]
    ring

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Toolkit.quotientOfVariables _root_.OSR.Toolkit.linearRemainderAfterDivision _root_.OSR.Toolkit.linearRemainderCombinationOfIntegrals
  _root_.OSR.Toolkit.exponentPlusOne _root_.OSR.Toolkit.xPowerN _root_.OSR.Toolkit.powerOfBinomialInXPowerN _root_.OSR.Toolkit.productOfThreeBinomialPowersPKR
  _root_.OSR.Toolkit.productOfThreeBinomialPowersPQMinusOneR _root_.OSR.Toolkit.productOfBinomialPowersKAndQ _root_.OSR.Toolkit.productOfBinomialPowersPAndQTimesBinomial _root_.OSR.Toolkit.integrandsOfBinomialPowersPAndPPlusOne
  _root_.OSR.Toolkit.quotientDByBPowerQ _root_.OSR.Toolkit.binomialPowerPPlusQTimesBinomialPowerR _root_.OSR.Toolkit.productOfBinomialPowersQAndR _root_.OSR.Toolkit.aPowerP
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- #27: one division step, raising the exponent of `c + d x^2`. -/
theorem rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate.conditions
      rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate.body
      rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate.result rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "q" = q, env "r" = r at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, hr⟩ := hcs
  obtain ⟨⟨hC, hE⟩, hA⟩ := hF
  have hA0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hA.self_of_nhds
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hE0 := K.ne_zero _ _ hE.self_of_nhds
  have hCi := hC.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hCi
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  convert (h1.const_mul (-(d * (b * c + -(a * d))⁻¹))).add
    (h2.const_mul (b * (b * c + -(a * d))⁻¹)) using 1
  · funext v; simp only [Pi.add_apply]; ring
  rw [K.pow_eq_pow_mul_zpow (1) hC0 (show q + 1 = q + ((1 : ℤ) : 𝕜) by push_cast; ring)]
  generalize P.pow (c + d * t ^ 2) q = U, P.pow (e + f * t ^ 2) r = V
  simp only [zpow_ofNat]
  generalize hzA : a + b * t ^ 2 = Az at hA0 ⊢
  generalize hzC : c + d * t ^ 2 = Cz at hC0 ⊢
  generalize hs : b * c + -(a * d) = s at hr ⊢
  field_simp
  rw [← hzA, ← hzC]
  rw [← hs]
  ring

theorem rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate_holds_real : rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate_holds_complex : rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_05Rule028TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

end OSR.Rubi
