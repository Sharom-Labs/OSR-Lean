module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Toolkit.ExpressionAbbreviations
import OSR.Decide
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

/-- rubi01_01_02_05Rule027TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05 with NeQ[Power[Add[Multiply[b, c], Multiply[-1, a, d]], 2], 0] (numerically checked) -/
def rubi01_01_02_05Rule027TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate : CalculusRule where
  id := "integration.rubi01_01_02_05Rule027TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:26"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.var "q")) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.var "r"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 2)) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 2)) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 2))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.var "r"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.var "q")) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.var "r"))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.pow (.var "x") (.int 2))))))]
  independent := ["a", "b", "c", "d", "e", "f", "r", "q"]
  conditions := [.gt (.int (-1)) (.var "q"),
    .ne (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 2)) (.int 0)]
  priority := 9092
  description := "rubi01_01_02_05Rule027TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05 with NeQ[Power[Add[Multiply[b, c], Multiply[-1, a, d]], 2], 0] (numerically checked)"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:26" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r.m#26"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **1.1.3.5 #26** with `(b c - a d)² ≠ 0` and `q < -1`: `b² (c + d x²)² - d (a + b x²) (2 b c - a d + b d x²) = (b c - a d)²`. -/
theorem rubi01_01_02_05Rule027TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    ReductionHolds I "x" rubi01_01_02_05Rule027TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate.conditions rubi01_01_02_05Rule027TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate.body rubi01_01_02_05Rule027TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate.result rubi01_01_02_05Rule027TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate.integrals := by
  intro env hc t hF
  have hW : (env "b" * env "c" + -1 * env "a" * env "d") ^ 2 ≠ 0 := by
    have h := hc (.ne (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 2)) (.int 0)) (by simp [rubi01_01_02_05Rule027TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate])
    simpa [Condition.Holds, Defined, eval, Toolkit.toInt_two] using h
  have hg_q := hc (.gt (.int (-1)) (.var "q")) (by simp [rubi01_01_02_05Rule027TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate])
  rcases hk_q : I.toInt? (env "q") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_02_05Rule027TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate, Defined, eval, hk_q] at h
  have h_q : env "q" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_q
  rcases hk_r : I.toInt? (env "r") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_02_05Rule027TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate, Defined, eval, hk_q, hk_r] at h
  have h_r : env "r" = (l : 𝕜) := (I.toInt?_eq _ _).1 hk_r
  have hk1 : k < -1 := by
    simp only [Condition.Holds, Defined, eval, true_and] at hg_q
    rw [h_q] at hg_q
    have h' : I.lt ((k : ℚ) : 𝕜) ((((-1 : ℤ)) : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; simpa using hg_q
    exact_mod_cast (hlt _ _).1 h'
  have e1 : I.toInt? (env "q" + 2) = some (k + 2) := (I.toInt?_eq _ _).2 (by rw [h_q]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi01_01_02_05Rule027TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate.body →
      (k < 0 → (env "c" + env "d" * w ^ 2) ≠ 0) ∧ (l < 0 → (env "e" + env "f" * w ^ 2) ≠ 0) ∧ (env "a" + env "b" * w ^ 2) ≠ 0 := by
    intro w h
    simp [rubi01_01_02_05Rule027TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate, Defined, eval, hk_q, hk_r, Toolkit.toInt_two, Toolkit.toInt_neg_one] at h
    refine ⟨?_, ?_, ?_⟩ <;> tauto
  have ht := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_01_02_05Rule027TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      have hw' := hD w hw
      simp [Defined, eval, hk_q, hk_r, e1, Toolkit.toInt_two, Toolkit.toInt_neg_one, hw'.2.2]
      refine ⟨fun h => ?_, fun h => ?_⟩ <;> first | exact absurd h (by omega) | exact hw'.1 (by omega) | exact hw'.2.1 (by omega)
    · filter_upwards [hF] with w hw
      have hw' := hD w hw
      simp [Defined, eval, hk_q, hk_r, e1, Toolkit.toInt_two, Toolkit.toInt_neg_one, hw'.2.2]
      refine ⟨fun h => ?_, fun h => ?_⟩ <;> first | exact absurd h (by omega) | exact hw'.1 (by omega) | exact hw'.2.1 (by omega)
  · exact Eventually.of_forall fun w => by
      simp [rubi01_01_02_05Rule027TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate, Defined, eval, assignmentWithIntegralValues, Toolkit.toInt_two, Toolkit.toInt_neg_one]
      first | exact hb0 | (intro h; apply hW; linear_combination (env "b" * env "c" + -1 * env "a" * env "d") * h)
  · simp only [rubi01_01_02_05Rule027TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "c" + env "d" * t ^ 2) ^ (k + 2) * (env "e" + env "f" * t ^ 2) ^ l * (env "a" + env "b" * t ^ 2)⁻¹) t := by
      convert hΦ1 using 1
      simp [eval, hk_q, hk_r, e1, Toolkit.toInt_two, Toolkit.toInt_neg_one]
      try first | ring1 | simp
    have hΦ2' : HasDerivAt (Φ "I2") ((env "c" + env "d" * t ^ 2) ^ k * (env "e" + env "f" * t ^ 2) ^ l * (2 * env "b" * env "c" + -1 * env "a" * env "d" + env "b" * env "d" * t ^ 2)) t := by
      convert hΦ2 using 1
      simp [eval, hk_q, hk_r, e1, Toolkit.toInt_two, Toolkit.toInt_neg_one]
      try first | ring1 | simp
    have hEF : eval I (Function.update env "x" t) rubi01_01_02_05Rule027TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate.body = (env "c" + env "d" * t ^ 2) ^ k * (env "e" + env "f" * t ^ 2) ^ l * (env "a" + env "b" * t ^ 2)⁻¹ := by
      simp [rubi01_01_02_05Rule027TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate, eval, hk_q, hk_r, Toolkit.toInt_two, Toolkit.toInt_neg_one]
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_01_02_05Rule027TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate.integrals.map (·.1)) Φ "x" w) rubi01_01_02_05Rule027TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate.result) =
        fun w => env "b" ^ 2 * ((env "b" * env "c" + -1 * env "a" * env "d") ^ 2)⁻¹ * Φ "I1" w + -1 * env "d" * ((env "b" * env "c" + -1 * env "a" * env "d") ^ 2)⁻¹ * Φ "I2" w := by
      funext w
      simp [rubi01_01_02_05Rule027TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate, eval, assignmentWithIntegralValues, Toolkit.toInt_two, Toolkit.toInt_neg_one]
      try first | ring1 | simp
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    have hC0 : (env "c" + env "d" * t ^ 2) ≠ 0 := ht.1 (by omega)
    have hZ : (env "c" + env "d" * t ^ 2) ^ (k + 2) = (env "c" + env "d" * t ^ 2) ^ k * (env "c" + env "d" * t ^ 2) ^ 2 := by
      rw [zpow_add₀ hC0]; norm_cast
    rw [hZ]
    have hA : (env "a" + env "b" * t ^ 2) * (env "a" + env "b" * t ^ 2)⁻¹ = 1 := mul_inv_cancel₀ ht.2.2
    have hu : (env "b" * env "c" + -1 * env "a" * env "d") ^ 2 * ((env "b" * env "c" + -1 * env "a" * env "d") ^ 2)⁻¹ = 1 := mul_inv_cancel₀ hW
    generalize (env "c" + env "d" * t ^ 2) ^ k = Z
    generalize (env "e" + env "f" * t ^ 2) ^ l = Y
    generalize (env "a" + env "b" * t ^ 2)⁻¹ = Ai at hA ⊢
    generalize ((env "b" * env "c" + -1 * env "a" * env "d") ^ 2)⁻¹ = u at hu ⊢
    linear_combination (Z * Y) * (Ai * hu + (env "d" * u * (2 * env "b" * env "c" + -1 * env "a" * env "d" + env "b" * env "d" * t ^ 2)) * hA)

theorem rubi01_01_02_05Rule027TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate_holds_real_integer_exponents : rubi01_01_02_05Rule027TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate.Holds .real :=
  rubi01_01_02_05Rule027TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real FieldInterpretation.real_lt_ratCast_iff

theorem rubi01_01_02_05Rule027TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate_holds_complex_integer_exponents : rubi01_01_02_05Rule027TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate.Holds .complex :=
  rubi01_01_02_05Rule027TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex FieldInterpretation.complex_lt_ratCast_iff

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Toolkit.quotientOfVariables _root_.OSR.Toolkit.linearRemainderAfterDivision _root_.OSR.Toolkit.linearRemainderCombinationOfIntegrals
  _root_.OSR.Toolkit.exponentPlusOne _root_.OSR.Toolkit.xPowerN _root_.OSR.Toolkit.powerOfBinomialInXPowerN _root_.OSR.Toolkit.productOfThreeBinomialPowersPKR
  _root_.OSR.Toolkit.productOfThreeBinomialPowersPQMinusOneR _root_.OSR.Toolkit.productOfBinomialPowersKAndQ _root_.OSR.Toolkit.productOfBinomialPowersPAndQTimesBinomial _root_.OSR.Toolkit.integrandsOfBinomialPowersPAndPPlusOne
  _root_.OSR.Toolkit.quotientDByBPowerQ _root_.OSR.Toolkit.binomialPowerPPlusQTimesBinomialPowerR _root_.OSR.Toolkit.productOfBinomialPowersQAndR _root_.OSR.Toolkit.aPowerP
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- #26: two division steps, raising the exponent of `c + d x^2`. -/
theorem rubi01_01_02_05Rule027TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_05Rule027TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate.conditions
      rubi01_01_02_05Rule027TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate.body
      rubi01_01_02_05Rule027TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate.result rubi01_01_02_05Rule027TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_05Rule027TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "q" = q, env "r" = r at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, hD⟩ := hcs
  have hr : b * c + -(a * d) ≠ 0 := fun h => hD (by simp [h])
  obtain ⟨⟨hC, hE⟩, hA⟩ := hF
  have hA0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hA.self_of_nhds
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hE0 := K.ne_zero _ _ hE.self_of_nhds
  have hCi := hC.mono fun x hx => K.defined_add_int (2) hx
  push_cast at hCi
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  convert (h1.const_mul (b ^ 2 * ((b * c + -(a * d)) ^ 2)⁻¹)).add
    (h2.const_mul (-(d * ((b * c + -(a * d)) ^ 2)⁻¹))) using 1
  · funext v; simp only [Pi.add_apply]; ring
  rw [K.pow_eq_pow_mul_zpow (2) hC0 (show q + 2 = q + ((2 : ℤ) : 𝕜) by push_cast; ring)]
  generalize P.pow (c + d * t ^ 2) q = U, P.pow (e + f * t ^ 2) r = V
  simp only [zpow_ofNat]
  generalize hzA : a + b * t ^ 2 = Az at hA0 ⊢
  generalize hzC : c + d * t ^ 2 = Cz at hC0 ⊢
  generalize hs : b * c + -(a * d) = s at hr ⊢
  field_simp
  rw [← hzA, ← hzC]
  rw [← hs]
  ring

theorem rubi01_01_02_05Rule027TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate_holds_real : rubi01_01_02_05Rule027TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate.HoldsForAllExponents .real :=
  rubi01_01_02_05Rule027TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_05Rule027TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate_holds_complex : rubi01_01_02_05Rule027TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_05Rule027TwoQuadraticBinomialPowersOverQuadraticBinomialExpansionCopyFrom01_01_03_05Nondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

end OSR.Rubi
