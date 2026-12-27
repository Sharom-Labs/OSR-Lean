module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter01.Section01_01_03_05.StatedRules001To018
public import OSR.SymbolicDerivative.Laws
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.Decide
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.SymbolicDerivative.ComplexLaws
import OSR.SymbolicDerivative.RealLaws
import OSR.SymbolicDerivative.TwoIntegrals
import OSR.Toolkit.Algebraic
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.IntegerValues
import OSR.Toolkit.ProportionalFactors

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.5: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi01_01_03_05Rule012ThreeBinomialPowersExpansion with non-degeneracy conditions (numerically checked) -/
def rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerate : CalculusRule where
  id := "integration.rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:31"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "n")))) (.var "r")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "n")))) (.var "r")))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "n")))) (.var "r"))))]
  independent := ["a", "b", "c", "d", "e", "f", "n", "q", "p", "r"]
  conditions := [.int (.var "p"),
    .gt (.int 0) (.var "p"),
    .ge (.int (-1)) (.var "q"),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)]
  priority := 18029
  description := "RUBI 1.1.3.5 #31"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:31" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r.m#31"

end

section
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- `integration.rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerate` in the extension, for any domain satisfying `FractionalPower.PowerDerivativeLaws`. -/
theorem rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : FractionalPower.PowerExtension I) (K : FractionalPower.PowerDerivativeLaws I P) :
    FractionalPower.ReductionHoldsForAllExponents I P "x" rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerate.conditions rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerate.body
      rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerate.result rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerate, FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
    env "n" = n, env "p" = p, env "q" = q, env "r" = r at *
  obtain ⟨-, -, -, hD⟩ := hcs
  obtain ⟨⟨⟨hN, hA⟩, -, hC⟩, -, hE⟩ := hF
  have hA0 := hA.self_of_nhds; have hC0 := hC.self_of_nhds
  have hAn := K.ne_zero _ _ hA0; have hCn := K.ne_zero _ _ hC0
  refine ⟨⟨⟨⟨⟨hN, hA⟩, ⟨hN, hC.mono fun v hv => K.defined_add_one hv⟩⟩, ⟨hN, hE⟩⟩,
    ⟨⟨⟨hN, hA.mono fun v hv => K.defined_add_one hv⟩, ⟨hN, hC⟩⟩, ⟨hN, hE⟩⟩⟩, fun Φ h1 h2 => ⟨Or.inl hD, ?_⟩⟩
  have hi := K.mul_pow_neg_one hD
  convert (h1.const_mul (b * P.pow (b * c + -(a * d)) (-1))).add
    ((h2.const_mul (d * P.pow (b * c + -(a * d)) (-1))).neg) using 1
  generalize P.pow (b * c + -(a * d)) (-1) = Di at hi ⊢
  rw [K.pow_add_one p hAn, K.pow_add_one q hCn]
  generalize P.pow (a + b * P.pow t n) p = W, P.pow (c + d * P.pow t n) q = Y,
    P.pow (e + f * P.pow t n) r = Z
  linear_combination (-(W * Y * Z)) * hi

theorem rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerate_holds_real : rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerate_holds_of_laws FieldInterpretation.real FractionalPower.PowerExtension.real FractionalPower.PowerDerivativeLaws.real

theorem rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerate_holds_complex : rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerate_holds_of_laws FieldInterpretation.complex FractionalPower.PowerExtension.complex FractionalPower.PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜}

set_option maxHeartbeats 600000 in
theorem rubi01_01_03_05Rule012ThreeBinomialPowersExpansionProportionalCase_holds_of_laws_integer_exponents (C : DerivativeLaws I) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    rubi01_01_03_05Rule012ThreeBinomialPowersExpansionProportionalCase.HoldsIn I := by
  show ReductionHolds I "x" rubi01_01_03_05Rule012ThreeBinomialPowersExpansionProportionalCase.conditions rubi01_01_03_05Rule012ThreeBinomialPowersExpansionProportionalCase.body rubi01_01_03_05Rule012ThreeBinomialPowersExpansionProportionalCase.result rubi01_01_03_05Rule012ThreeBinomialPowersExpansionProportionalCase.integrals
  refine scaled_rewriting_holds_of_pointwise_eq C _ Toolkit.binomialPowerPPlusQTimesBinomialPowerR Toolkit.quotientDByBPowerQ (by decide) ?_
  intro env hcs t hF
  have hb := hcs (.ne (.var "b") (.int 0)) (by simp [rubi01_01_03_05Rule012ThreeBinomialPowersExpansionProportionalCase])
  have hd := hcs (.ne (.var "d") (.int 0)) (by simp [rubi01_01_03_05Rule012ThreeBinomialPowersExpansionProportionalCase])
  have det := hcs (.eq (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d")))
    (by simp [rubi01_01_03_05Rule012ThreeBinomialPowersExpansionProportionalCase])
  norm_num [Condition.Holds, Defined, eval] at hb hd det
  have h0 := hF.self_of_nhds
  rcases hn : I.toInt? (env "n") with _ | n
  · simp [rubi01_01_03_05Rule012ThreeBinomialPowersExpansionProportionalCase, Toolkit.productOfThreeBinomialPowersPKR, Toolkit.powerOfBinomialInXPowerN, Toolkit.xPowerN, Defined, eval, hn] at h0
  rcases hp : I.toInt? (env "p") with _ | p
  · simp [rubi01_01_03_05Rule012ThreeBinomialPowersExpansionProportionalCase, Toolkit.productOfThreeBinomialPowersPKR, Toolkit.powerOfBinomialInXPowerN, Toolkit.xPowerN, Defined, eval, hp] at h0
  rcases hq : I.toInt? (env "q") with _ | q
  · simp [rubi01_01_03_05Rule012ThreeBinomialPowersExpansionProportionalCase, Toolkit.productOfThreeBinomialPowersPKR, Toolkit.powerOfBinomialInXPowerN, Toolkit.xPowerN, Defined, eval, hq] at h0
  rcases hr : I.toInt? (env "r") with _ | r
  · simp [rubi01_01_03_05Rule012ThreeBinomialPowersExpansionProportionalCase, Toolkit.productOfThreeBinomialPowersPKR, Toolkit.powerOfBinomialInXPowerN, Toolkit.xPowerN, Defined, eval, hr] at h0
  have neg := hcs (.gt (.int 0) (.var "p")) (by simp [rubi01_01_03_05Rule012ThreeBinomialPowersExpansionProportionalCase])
  have ep := (I.toInt?_eq _ _).mp hp
  have hnP : p < 0 := Toolkit.int_lt_of_interpretation_lt hlt (by simpa [Condition.Holds, Defined, eval, ep] using neg)
  have sum : I.toInt? (env "p" + env "q") = some (p+q) :=
    (I.toInt?_eq _ _).mpr (by rw [ep, (I.toInt?_eq _ _).mp hq]; simp)
  norm_num [rubi01_01_03_05Rule012ThreeBinomialPowersExpansionProportionalCase, Toolkit.productOfThreeBinomialPowersPKR, Toolkit.powerOfBinomialInXPowerN, Toolkit.xPowerN, Defined, eval, hn, hp, hq, hr, hnP] at h0
  have ha : env "a" + env "b" * t^n ≠ 0 := by grind
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals norm_num [rubi01_01_03_05Rule012ThreeBinomialPowersExpansionProportionalCase, Toolkit.productOfThreeBinomialPowersPKR, Toolkit.quotientDByBPowerQ, Toolkit.quotientOfVariables, Toolkit.binomialPowerPPlusQTimesBinomialPowerR, Toolkit.powerOfBinomialInXPowerN, Toolkit.xPowerN, Defined,
    IsDifferentiable, eval, Expr.varList, hn, hp, hq, hr, sum, Toolkit.toInt_neg_one, hb, hd, ha]
  all_goals try solve | grind -ring
  rw [Toolkit.mul_zpow_of_proportional_linears _ _ _ _ _ p q hb det ha, mul_assoc]

theorem rubi01_01_03_05Rule012ThreeBinomialPowersExpansionProportionalCase_holds_real_integer_exponents : rubi01_01_03_05Rule012ThreeBinomialPowersExpansionProportionalCase.Holds .real :=
  rubi01_01_03_05Rule012ThreeBinomialPowersExpansionProportionalCase_holds_of_laws_integer_exponents DerivativeLaws.real FieldInterpretation.real_lt_ratCast_iff

theorem rubi01_01_03_05Rule012ThreeBinomialPowersExpansionProportionalCase_holds_complex_integer_exponents : rubi01_01_03_05Rule012ThreeBinomialPowersExpansionProportionalCase.Holds .complex :=
  rubi01_01_03_05Rule012ThreeBinomialPowersExpansionProportionalCase_holds_of_laws_integer_exponents DerivativeLaws.complex FieldInterpretation.complex_lt_ratCast_iff

theorem rubi01_01_03_05Rule012ThreeBinomialPowersExpansionConstantCase_holds_of_laws_integer_exponents (C : DerivativeLaws I) : rubi01_01_03_05Rule012ThreeBinomialPowersExpansionConstantCase.HoldsIn I := by
  show ReductionHolds I "x" rubi01_01_03_05Rule012ThreeBinomialPowersExpansionConstantCase.conditions rubi01_01_03_05Rule012ThreeBinomialPowersExpansionConstantCase.body rubi01_01_03_05Rule012ThreeBinomialPowersExpansionConstantCase.result rubi01_01_03_05Rule012ThreeBinomialPowersExpansionConstantCase.integrals
  refine scaled_rewriting_holds_of_pointwise_eq C _ Toolkit.productOfBinomialPowersQAndR Toolkit.aPowerP (by decide) ?_
  intro env hcs t hF
  have hb := hcs (.eq (.var "b") (.int 0)) (by simp [rubi01_01_03_05Rule012ThreeBinomialPowersExpansionConstantCase])
  norm_num [Condition.Holds, Defined, eval] at hb
  have h0 := hF.self_of_nhds
  rcases hn : I.toInt? (env "n") with _ | n
  · simp [rubi01_01_03_05Rule012ThreeBinomialPowersExpansionConstantCase, Toolkit.productOfThreeBinomialPowersPKR, Toolkit.powerOfBinomialInXPowerN, Toolkit.xPowerN, Defined, eval, hn] at h0
  rcases hp : I.toInt? (env "p") with _ | p
  · simp [rubi01_01_03_05Rule012ThreeBinomialPowersExpansionConstantCase, Toolkit.productOfThreeBinomialPowersPKR, Toolkit.powerOfBinomialInXPowerN, Toolkit.xPowerN, Defined, eval, hp] at h0
  rcases hq : I.toInt? (env "q") with _ | q
  · simp [rubi01_01_03_05Rule012ThreeBinomialPowersExpansionConstantCase, Toolkit.productOfThreeBinomialPowersPKR, Toolkit.powerOfBinomialInXPowerN, Toolkit.xPowerN, Defined, eval, hq] at h0
  rcases hr : I.toInt? (env "r") with _ | r
  · simp [rubi01_01_03_05Rule012ThreeBinomialPowersExpansionConstantCase, Toolkit.productOfThreeBinomialPowersPKR, Toolkit.powerOfBinomialInXPowerN, Toolkit.xPowerN, Defined, eval, hr] at h0
  norm_num [rubi01_01_03_05Rule012ThreeBinomialPowersExpansionConstantCase, Toolkit.productOfThreeBinomialPowersPKR, Toolkit.powerOfBinomialInXPowerN, Toolkit.xPowerN, Defined, eval, hn, hp, hq, hr, hb] at h0
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals norm_num [rubi01_01_03_05Rule012ThreeBinomialPowersExpansionConstantCase, Toolkit.productOfThreeBinomialPowersPKR, Toolkit.aPowerP, Toolkit.productOfBinomialPowersQAndR, Toolkit.powerOfBinomialInXPowerN, Toolkit.xPowerN, Defined,
    IsDifferentiable, eval, Expr.varList, hn, hp, hq, hr, hb, mul_assoc]
  all_goals grind -ring

theorem rubi01_01_03_05Rule012ThreeBinomialPowersExpansionConstantCase_holds_real_integer_exponents : rubi01_01_03_05Rule012ThreeBinomialPowersExpansionConstantCase.Holds .real :=
  rubi01_01_03_05Rule012ThreeBinomialPowersExpansionConstantCase_holds_of_laws_integer_exponents DerivativeLaws.real

theorem rubi01_01_03_05Rule012ThreeBinomialPowersExpansionConstantCase_holds_complex_integer_exponents : rubi01_01_03_05Rule012ThreeBinomialPowersExpansionConstantCase.Holds .complex :=
  rubi01_01_03_05Rule012ThreeBinomialPowersExpansionConstantCase_holds_of_laws_integer_exponents DerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerate_holds_real_integer_exponents : rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerate.conditions rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerate.body
    rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerate.result rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerate.integrals
  intro env hc t hF
  have hbc : env "b" * env "c" - env "a" * env "d" ≠ 0 := by
    have h := hc (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, sub_eq_add_neg] using h
  rcases hkkn : intValue? (env "n") with _ | kn
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerate, Defined, eval, FieldInterpretation.real, hkkn] at h
  rcases hkkp : intValue? (env "p") with _ | kp
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerate, Defined, eval, FieldInterpretation.real, hkkn, hkkp] at h
  rcases hkkq : intValue? (env "q") with _ | kq
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerate, Defined, eval, FieldInterpretation.real, hkkn, hkkp, hkkq] at h
  rcases hkkr : intValue? (env "r") with _ | kr
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerate, Defined, eval, FieldInterpretation.real, hkkn, hkkp, hkkq, hkkr] at h
  have hbc' : env "b" * env "c" + -(env "a" * env "d") ≠ 0 := by rwa [← sub_eq_add_neg]
  have epp1 : intValue? (env "p" + 1) = some (kp + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkkp]; push_cast; ring)
  have eqp1 : intValue? (env "q" + 1) = some (kq + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkkq]; push_cast; ring)
  have ho0 : kp + 1 < 0 → kp < 0 := by omega
  have ho1 : kq + 1 < 0 → kq < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerate.body →
      (kn < 0 → w ≠ 0) ∧ (kp < 0 → env "a" + env "b" * w ^ kn ≠ 0) ∧
          (kq < 0 → env "c" + env "d" * w ^ kn ≠ 0) ∧ (kr < 0 → env "e" + env "f" * w ^ kn ≠ 0) :=
          by
    intro w h
    simp [rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerate, Defined, eval, FieldInterpretation.real, hkkn, hkkp, hkkq, hkkr] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;>
    · filter_upwards [hF] with w hw
      have h := hD w hw
      simp [Defined, eval, FieldInterpretation.real, hkkn, hkkp, hkkq, hkkr, epp1, eqp1] at h ⊢
      tauto
  · filter_upwards with w
    simp [rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hbc']
  · simp only [rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "a" + env "b" * t ^ kn) ^ kp *
        (env "c" + env "d" * t ^ kn) ^ (kq + 1) * (env "e" + env "f" * t ^ kn) ^ kr) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.real, hkkn, hkkp, hkkr, eqp1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "a" + env "b" * t ^ kn) ^ (kp + 1) *
        (env "c" + env "d" * t ^ kn) ^ kq * (env "e" + env "f" * t ^ kn) ^ kr) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.real, hkkn, hkkq, hkkr, epp1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerate.result) = fun w => env "b" *
            (env "b" * env "c" - env "a" * env "d")⁻¹ * Φ "I1" w +
            -(env "d" * (env "b" * env "c" - env "a" * env "d")⁻¹) * Φ "I2" w := by
      funext w
      simp [rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
      try ring
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerate.body =
        (env "a" + env "b" * t ^ kn) ^ kp * (env "c" + env "d" * t ^ kn) ^ kq *
        (env "e" + env "f" * t ^ kn) ^ kr := by
      simp [rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerate, eval, FieldInterpretation.real, hkkn, hkkp, hkkq, hkkr]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    obtain ⟨-, hA0, hC0, -⟩ := hD t hF.self_of_nhds
    have eX0 : (env "c" + env "d" * t ^ kn) ^ (kq + 1) = (env "c" + env "d" * t ^ kn) ^ (kq) *
        (env "c" + env "d" * t ^ kn) ^ 1 := by
      have := zpow_add_natCast_of_ne_zero_or_nonneg (env "c" + env "d" *
          t ^ kn) (kq) 1 ((by by_cases hk : kq < 0; exacts [Or.inl (hC0 hk), Or.inr (by omega)]))
      rwa [show kq + ((1 : ℕ) : ℤ) = kq + 1 by push_cast; ring] at this
    have eX1 : (env "a" + env "b" * t ^ kn) ^ (kp + 1) = (env "a" + env "b" * t ^ kn) ^ (kp) *
        (env "a" + env "b" * t ^ kn) ^ 1 := by
      have := zpow_add_natCast_of_ne_zero_or_nonneg (env "a" + env "b" *
          t ^ kn) (kp) 1 ((by by_cases hk : kp < 0; exacts [Or.inl (hA0 hk), Or.inr (by omega)]))
      rwa [show kp + ((1 : ℕ) : ℤ) = kp + 1 by push_cast; ring] at this
    rw [eX0, eX1]
    rw [pow_one, pow_one]
    generalize (env "a" + env "b" * t ^ kn) ^ kp = G0
    generalize (env "c" + env "d" * t ^ kn) ^ kq = G1
    generalize (env "e" + env "f" * t ^ kn) ^ kr = G2
    generalize t ^ kn = G3
    field_simp
    ring

theorem rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerate_holds_complex_integer_exponents : rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerate.conditions rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerate.body
    rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerate.result rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerate.integrals
  intro env hc t hF
  have hbc : env "b" * env "c" - env "a" * env "d" ≠ 0 := by
    have h := hc (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two, sub_eq_add_neg] using h
  rcases hkkn : intValue? (env "n") with _ | kn
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerate, Defined, eval, FieldInterpretation.complex, hkkn] at h
  rcases hkkp : intValue? (env "p") with _ | kp
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerate, Defined, eval, FieldInterpretation.complex, hkkn, hkkp] at h
  rcases hkkq : intValue? (env "q") with _ | kq
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerate, Defined, eval, FieldInterpretation.complex, hkkn, hkkp, hkkq] at h
  rcases hkkr : intValue? (env "r") with _ | kr
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerate, Defined, eval, FieldInterpretation.complex, hkkn, hkkp, hkkq, hkkr] at h
  have hbc' : env "b" * env "c" + -(env "a" * env "d") ≠ 0 := by rwa [← sub_eq_add_neg]
  have epp1 : intValue? (env "p" + 1) = some (kp + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkkp]; push_cast; ring)
  have eqp1 : intValue? (env "q" + 1) = some (kq + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkkq]; push_cast; ring)
  have ho0 : kp + 1 < 0 → kp < 0 := by omega
  have ho1 : kq + 1 < 0 → kq < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerate.body →
      (kn < 0 → w ≠ 0) ∧ (kp < 0 → env "a" + env "b" * w ^ kn ≠ 0) ∧
          (kq < 0 → env "c" + env "d" * w ^ kn ≠ 0) ∧ (kr < 0 → env "e" + env "f" * w ^ kn ≠ 0) :=
          by
    intro w h
    simp [rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerate, Defined, eval, FieldInterpretation.complex, hkkn, hkkp, hkkq, hkkr] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;>
    · filter_upwards [hF] with w hw
      have h := hD w hw
      simp [Defined, eval, FieldInterpretation.complex, hkkn, hkkp, hkkq, hkkr, epp1, eqp1] at h ⊢
      tauto
  · filter_upwards with w
    simp [rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, hbc']
  · simp only [rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "a" + env "b" * t ^ kn) ^ kp *
        (env "c" + env "d" * t ^ kn) ^ (kq + 1) * (env "e" + env "f" * t ^ kn) ^ kr) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.complex, hkkn, hkkp, hkkr, eqp1, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "a" + env "b" * t ^ kn) ^ (kp + 1) *
        (env "c" + env "d" * t ^ kn) ^ kq * (env "e" + env "f" * t ^ kn) ^ kr) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.complex, hkkn, hkkq, hkkr, epp1, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerate.result) = fun w => env "b" *
            (env "b" * env "c" - env "a" * env "d")⁻¹ * Φ "I1" w +
            -(env "d" * (env "b" * env "c" - env "a" * env "d")⁻¹) * Φ "I2" w := by
      funext w
      simp [rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
      try ring
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerate.body =
        (env "a" + env "b" * t ^ kn) ^ kp * (env "c" + env "d" * t ^ kn) ^ kq *
        (env "e" + env "f" * t ^ kn) ^ kr := by
      simp [rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerate, eval, FieldInterpretation.complex, hkkn, hkkp, hkkq, hkkr]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    obtain ⟨-, hA0, hC0, -⟩ := hD t hF.self_of_nhds
    have eX0 : (env "c" + env "d" * t ^ kn) ^ (kq + 1) = (env "c" + env "d" * t ^ kn) ^ (kq) *
        (env "c" + env "d" * t ^ kn) ^ 1 := by
      have := zpow_add_natCast_of_ne_zero_or_nonneg (env "c" + env "d" *
          t ^ kn) (kq) 1 ((by by_cases hk : kq < 0; exacts [Or.inl (hC0 hk), Or.inr (by omega)]))
      rwa [show kq + ((1 : ℕ) : ℤ) = kq + 1 by push_cast; ring] at this
    have eX1 : (env "a" + env "b" * t ^ kn) ^ (kp + 1) = (env "a" + env "b" * t ^ kn) ^ (kp) *
        (env "a" + env "b" * t ^ kn) ^ 1 := by
      have := zpow_add_natCast_of_ne_zero_or_nonneg (env "a" + env "b" *
          t ^ kn) (kp) 1 ((by by_cases hk : kp < 0; exacts [Or.inl (hA0 hk), Or.inr (by omega)]))
      rwa [show kp + ((1 : ℕ) : ℤ) = kp + 1 by push_cast; ring] at this
    rw [eX0, eX1]
    rw [pow_one, pow_one]
    generalize (env "a" + env "b" * t ^ kn) ^ kp = G0
    generalize (env "c" + env "d" * t ^ kn) ^ kq = G1
    generalize (env "e" + env "f" * t ^ kn) ^ kr = G2
    generalize t ^ kn = G3
    field_simp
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
/-- #31 with `b = 0`: the constant factor `a^p`. -/
theorem rubi01_01_03_05Rule012ThreeBinomialPowersExpansionConstantCase_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_05Rule012ThreeBinomialPowersExpansionConstantCase.conditions
      rubi01_01_03_05Rule012ThreeBinomialPowersExpansionConstantCase.body
      rubi01_01_03_05Rule012ThreeBinomialPowersExpansionConstantCase.result rubi01_01_03_05Rule012ThreeBinomialPowersExpansionConstantCase.integrals := by
  intro env hcs t hF
  simp [rubi01_01_03_05Rule012ThreeBinomialPowersExpansionConstantCase, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "n" = n, env "p" = p, env "q" = q, env "r" = r at *
  obtain ⟨-, -, -, rfl⟩ := hcs
  simp only [zero_mul, add_zero] at *
  obtain ⟨⟨⟨hN, hA⟩, -, hC⟩, -, hE⟩ := hF
  refine ⟨by tauto, fun Φ h1 => ⟨hA.self_of_nhds, ?_⟩⟩
  convert h1.const_mul (P.pow a p) using 1
  ring

theorem rubi01_01_03_05Rule012ThreeBinomialPowersExpansionConstantCase_holds_real : rubi01_01_03_05Rule012ThreeBinomialPowersExpansionConstantCase.HoldsForAllExponents .real :=
  rubi01_01_03_05Rule012ThreeBinomialPowersExpansionConstantCase_holds_of_laws FieldInterpretation.real PowerExtension.real

theorem rubi01_01_03_05Rule012ThreeBinomialPowersExpansionConstantCase_holds_complex : rubi01_01_03_05Rule012ThreeBinomialPowersExpansionConstantCase.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_03_05Rule012ThreeBinomialPowersExpansionConstantCase_holds_of_laws FieldInterpretation.complex PowerExtension.complex

/-- #31 with proportional factors: at `a = b = -1`, `c = d = e = 1`, `f = 0`, `n = 1`, `r = 1`,
`p = -1`, `q = -3/2` and `x = 1` the integrand is defined, but the integral contains
`(-1 - x)^(-5/2)`. -/
theorem rubi01_01_03_05Rule012ThreeBinomialPowersExpansionProportionalCase_not_holds_real : ¬rubi01_01_03_05Rule012ThreeBinomialPowersExpansionProportionalCase.HoldsForAllExponents .real := by
  intro h
  let env : String → ℝ := fun s => if s = "a" then -1 else if s = "b" then -1 else
    if s = "p" then -1 else if s = "q" then -3/2 else if s = "f" then 0 else 1
  have hcs : ∀ c ∈ rubi01_01_03_05Rule012ThreeBinomialPowersExpansionProportionalCase.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real env c :=
    by
    simp [rubi01_01_03_05Rule012ThreeBinomialPowersExpansionProportionalCase, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, env, PowerExtension.real, FieldInterpretation.real]
    exact ⟨⟨-1, (intValue?_eq_some_iff _ _).2 (by norm_num)⟩, Or.inl (by norm_num)⟩
  have hF : ∀ᶠ v in 𝓝 (1 : ℝ), DefinedWithPowers FieldInterpretation.real PowerExtension.real (Function.update env "x" v)
      rubi01_01_03_05Rule012ThreeBinomialPowersExpansionProportionalCase.body := by
    simp [rubi01_01_03_05Rule012ThreeBinomialPowersExpansionProportionalCase, DefinedWithPowers, evalWithPowers, env, PowerExtension.real, FieldInterpretation.real,
      Function.update]
    have hp : ∀ᶠ x in 𝓝 (1 : ℝ), 0 < x := lt_mem_nhds (by norm_num)
    exact ⟨⟨⟨hp.mono fun x h => Or.inl h, hp.mono fun x h => Or.inr ⟨by linarith, -1, by norm_num⟩⟩,
      hp.mono fun x h => Or.inl h, hp.mono fun x h => Or.inl (by linarith)⟩,
      hp.mono fun x h => Or.inl h⟩
  have hI := ((h env hcs 1 hF).1 _ List.mem_cons_self).self_of_nhds
  simp [rubi01_01_03_05Rule012ThreeBinomialPowersExpansionProportionalCase, DefinedWithPowers, evalWithPowers, env, PowerExtension.real, FieldInterpretation.real,
    Function.update] at hI
  exact hI.elim (by norm_num) (Toolkit.not_intCast_of_not_dvd (-5) 2 (by norm_num) (by norm_num))

/-- The same constants over `ℂ`, where the powers are principal. -/
theorem rubi01_01_03_05Rule012ThreeBinomialPowersExpansionProportionalCase_not_holds_off_all_cuts : ¬rubi01_01_03_05Rule012ThreeBinomialPowersExpansionProportionalCase.HoldsOffAllCuts .complex :=
  by
  intro h
  let env : String → ℂ := fun s => if s = "a" then -1 else if s = "b" then -1 else
    if s = "p" then -1 else if s = "q" then -3/2 else if s = "f" then 0 else 1
  have hcs : ∀ c ∈ rubi01_01_03_05Rule012ThreeBinomialPowersExpansionProportionalCase.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env
    c := by
    simp [rubi01_01_03_05Rule012ThreeBinomialPowersExpansionProportionalCase, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, env, PowerExtension.complex, FieldInterpretation.complex]
    exact ⟨⟨-1, (intValue?_eq_some_iff _ _).2 (by norm_num)⟩, Or.inl (by norm_num)⟩
  have hF : ∀ᶠ v in 𝓝 (1 : ℂ), DefinedWithPowers FieldInterpretation.complex PowerExtension.complex (Function.update env "x" v)
      rubi01_01_03_05Rule012ThreeBinomialPowersExpansionProportionalCase.body := by
    simp [rubi01_01_03_05Rule012ThreeBinomialPowersExpansionProportionalCase, DefinedWithPowers, evalWithPowers, env, PowerExtension.complex, FieldInterpretation.complex,
      Function.update]
    have h1 : ∀ᶠ x in 𝓝 (1 : ℂ), x ∈ Complex.slitPlane :=
      Complex.isOpen_slitPlane.mem_nhds (by simp)
    have h2 : ∀ᶠ x in 𝓝 (1 : ℂ), 1 + x ∈ Complex.slitPlane :=
      (continuous_const.add continuous_id).continuousAt.eventually
        (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
    exact ⟨⟨⟨h1.mono fun x h => Or.inl h, h2.mono fun x h => Or.inr
      ⟨fun h0 => Complex.slitPlane_ne_zero h (by linear_combination -h0), -1, by norm_num⟩⟩,
      h1.mono fun x h => Or.inl h, h2.mono fun x h => Or.inl h⟩, h1.mono fun x h => Or.inl h⟩
  have hI := ((h env hcs 1 hF).1 _ List.mem_cons_self).self_of_nhds
  simp [rubi01_01_03_05Rule012ThreeBinomialPowersExpansionProportionalCase, DefinedWithPowers, evalWithPowers, env, PowerExtension.complex, FieldInterpretation.complex,
    Function.update] at hI
  exact hI.elim (by norm_num [Complex.mem_slitPlane_iff])
    (Toolkit.not_intCast_of_not_dvd (-5) 2 (by norm_num) (by norm_num))

end

end OSR.Rubi
