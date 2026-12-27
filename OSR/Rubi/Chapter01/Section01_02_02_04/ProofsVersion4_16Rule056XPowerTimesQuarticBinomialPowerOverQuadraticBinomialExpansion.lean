module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter01.Section01_02_02_04.StatedVersion4_16Rules044To066OfXPowerWithQuadraticBinomialAndQuartic
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.Decide
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.TrinomialDerivatives

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.2.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR.Toolkit
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion with NeQ[Power[d, 2], 0]; NeQ[Multiply[Power[d, 2], Power[f, 4]], 0] (numerically checked) -/
def rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate : CalculusRule where
  id := "integration.rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:56"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.pow (.pow (.var "d") (.int 2)) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.pow (.app2 .mul (.pow (.var "d") (.int 2)) (.pow (.var "f") (.int 4))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.app2 .add (.var "d") (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.var "x") (.int 2))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int 4))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "c", "d", "e", "f", "m", "p"]
  conditions := [.gt (.var "p") (.int 0),
    .gt (.int (-2)) (.var "m"),
    .ne (.pow (.var "d") (.int 2)) (.int 0),
    .ne (.app2 .mul (.pow (.var "d") (.int 2)) (.pow (.var "f") (.int 4))) (.int 0)]
  priority := 9083
  description := "rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion with NeQ[Power[d, 2], 0]; NeQ[Multiply[Power[d, 2], Power[f, 4]], 0] (numerically checked)"
  provenance := provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:56" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p.m#56"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- counterexample: at a = -3, c = 1, e = -3, f = 1, m = -3, p = 1 and the other metavariables 0 the conditions hold and the integrand is defined near x = 1, but the result is not defined at x = 1 (Lean theorems rubi1224r56_counterexample_real and rubi1224r56_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion_not_holds_real_integer_exponents : ¬ rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion.Holds .real := by
  show ¬ ReductionHolds FieldInterpretation.real "x" rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion.conditions rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion.body rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion.result rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion.integrals
  refine not_reductionHolds_of_result_undefined (fun s => if s = "a" ∨ s = "e" ∨ s = "m" then -3 else if s = "c" ∨ s = "f" ∨ s = "p" then 1 else 0) (1 : ℝ) (by simp [rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion, Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_three, Toolkit.intValue_four, Toolkit.intValue_neg_one, Toolkit.intValue_neg_two, Toolkit.intValue_neg_three, Toolkit.intValue_ofNat, Toolkit.intValue_neg_ofNat] <;> first | positivity | norm_num)
    (by filter_upwards [eventually_ne_nhds (show (1 : ℝ) ≠ 0 by norm_num)] with w hw; simp [rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion, Defined, eval, FieldInterpretation.real, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_three, Toolkit.intValue_four, Toolkit.intValue_neg_one, Toolkit.intValue_neg_two, Toolkit.intValue_neg_three, Toolkit.intValue_ofNat, Toolkit.intValue_neg_ofNat, hw] <;> first | positivity | norm_num)
    (fun h w => w * (((rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion.integrals.lookup h).map (eval FieldInterpretation.real (Function.update (fun s => if s = "a" ∨ s = "e" ∨ s = "m" then -3 else if s = "c" ∨ s = "f" ∨ s = "p" then 1 else 0) "x" (1 : ℝ)))).getD 0)) ?_ ?_
  · simp only [rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    and_intros
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion, Defined, eval, FieldInterpretation.real, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_three, Toolkit.intValue_four, Toolkit.intValue_neg_one, Toolkit.intValue_neg_two, Toolkit.intValue_neg_three, Toolkit.intValue_ofNat, Toolkit.intValue_neg_ofNat, assignmentWithIntegralValues] at h <;> norm_num at h

/-- counterexample: at a = -3, c = 1, e = -3, f = 1, m = -3, p = 1 and the other metavariables 0 the conditions hold and the integrand is defined near x = 1, but the result is not defined at x = 1 (Lean theorems rubi1224r56_counterexample_real and rubi1224r56_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion_not_holds_complex_integer_exponents : ¬ rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion.Holds .complex := by
  show ¬ ReductionHolds FieldInterpretation.complex "x" rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion.conditions rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion.body rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion.result rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion.integrals
  refine not_reductionHolds_of_result_undefined (fun s => if s = "a" ∨ s = "e" ∨ s = "m" then -3 else if s = "c" ∨ s = "f" ∨ s = "p" then 1 else 0) (1 : ℂ) (by simp [rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion, Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_three, Toolkit.intValue_four, Toolkit.intValue_neg_one, Toolkit.intValue_neg_two, Toolkit.intValue_neg_three, Toolkit.intValue_ofNat, Toolkit.intValue_neg_ofNat] <;> first | positivity | norm_num)
    (by filter_upwards [eventually_ne_nhds (show (1 : ℂ) ≠ 0 by norm_num)] with w hw; simp [rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_three, Toolkit.intValue_four, Toolkit.intValue_neg_one, Toolkit.intValue_neg_two, Toolkit.intValue_neg_three, Toolkit.intValue_ofNat, Toolkit.intValue_neg_ofNat, hw] <;> first | positivity | norm_num)
    (fun h w => w * (((rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion.integrals.lookup h).map (eval FieldInterpretation.complex (Function.update (fun s => if s = "a" ∨ s = "e" ∨ s = "m" then -3 else if s = "c" ∨ s = "f" ∨ s = "p" then 1 else 0) "x" (1 : ℂ)))).getD 0)) ?_ ?_
  · simp only [rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    and_intros
    all_goals (simp [List.lookup]; exact hasDerivAt_mul_const _)
  · intro h
    simp [rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_three, Toolkit.intValue_four, Toolkit.intValue_neg_one, Toolkit.intValue_neg_two, Toolkit.intValue_neg_three, Toolkit.intValue_ofNat, Toolkit.intValue_neg_ofNat, assignmentWithIntegralValues] at h <;> norm_num at h

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **1.2.2.4 #56**: partial fractions in `x²` with the converted conditions. -/
theorem rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    ReductionHolds I "x" rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.conditions rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.body rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.result rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.integrals := by
  intro env hc t hF
  have hW1 : env "d" ^ 2 ≠ 0 := by
    have h := hc (.ne (.pow (.var "d") (.int 2)) (.int 0)) (by simp [rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate])
    simpa [Condition.Holds, Defined, eval, Toolkit.toInt_two] using h
  have hW2 : (env "d" ^ 2 * env "f" ^ 4) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.pow (.var "d") (.int 2)) (.pow (.var "f") (.int 4))) (.int 0)) (by simp [rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate])
    simpa [Condition.Holds, Defined, eval, Toolkit.toInt_two, toInt_four_eq_some] using h
  have hf0 : env "f" ≠ 0 := fun h => hW2 (by rw [h]; ring)
  have hgp := hc (.gt (.var "p") (.int 0)) (by simp [rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate])
  have hgm := hc (.gt (.int (-2)) (.var "m")) (by simp [rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate])
  rcases hkm : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate, Defined, eval, hkm] at h
  rcases hkp : I.toInt? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate, Defined, eval, hkm, hkp] at h
  have hm : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hkm
  have hp : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hq1 : 0 < q := by
    simp only [Condition.Holds, Defined, eval, true_and] at hgp
    rw [hp] at hgp
    have h' : I.lt ((0 : ℚ) : 𝕜) ((q : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_zero]; simpa using hgp
    exact_mod_cast (hlt _ _).1 h'
  have hk0 : k < 0 := by
    simp only [Condition.Holds, Defined, eval, true_and] at hgm
    rw [hm] at hgm
    have h' : I.lt ((k : ℚ) : 𝕜) ((((-2 : ℤ)) : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; simpa using hgm
    have := (hlt _ _).1 h'
    have : k < -2 := by exact_mod_cast this
    omega
  have e3 : I.toInt? (env "p" + -1) = some (q - 1) := (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have e4 : I.toInt? (env "p" - 1) = some (q - 1) := (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have e5 : I.toInt? (env "p" + -1 * 1) = some (q - 1) := (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have e6 : I.toInt? (env "m" + 4) = some (k + 4) := (I.toInt?_eq _ _).2 (by rw [hm]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.body →
      w ≠ 0 ∧ (env "d" + env "e" * w ^ 2) ≠ 0 := by
    intro w h
    simp [rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate, Defined, eval, hkm, hkp, Toolkit.toInt_two, toInt_four_eq_some, Toolkit.toInt_neg_one] at h
    constructor <;> tauto
  have ht := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      obtain ⟨hw0, hB0⟩ := hD w hw
      simp [Defined, eval, hkm, e3, e4, e5, Toolkit.toInt_two, toInt_four_eq_some, hf0, hw0]
      first | done | omega | tauto
    · filter_upwards [hF] with w hw
      obtain ⟨hw0, hB0⟩ := hD w hw
      simp [Defined, eval, e6, e3, e4, e5, Toolkit.toInt_two, toInt_four_eq_some, Toolkit.toInt_neg_one, hf0, hw0, hB0]
      first | done | omega | tauto
  · exact Eventually.of_forall fun w => by
      simp [rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate, Defined, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one, Toolkit.toInt_two, toInt_four_eq_some]
      first | done | exact ⟨hW1, hW2⟩ | tauto | simp_all
  · simp only [rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "f" * t) ^ k * (env "d" + -1 * env "e" * t ^ 2) * (env "a" + env "c" * t ^ 4) ^ (q - 1)) t := by
      convert hΦ1 using 1
      simp [eval, hkm, e3, e4, e5, Toolkit.toInt_two, toInt_four_eq_some]
      try ring
    have hΦ2' : HasDerivAt (Φ "I2") ((env "f" * t) ^ (k + 4) * (env "a" + env "c" * t ^ 4) ^ (q - 1) * (env "d" + env "e" * t ^ 2)⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, e6, e3, e4, e5, Toolkit.toInt_two, toInt_four_eq_some, Toolkit.toInt_neg_one]
      try ring
    have hEF : eval I (Function.update env "x" t) rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.body =
        (env "f" * t) ^ k * (env "a" + env "c" * t ^ 4) ^ q * (env "d" + env "e" * t ^ 2)⁻¹ := by
      simp [rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate, eval, hkm, hkp, Toolkit.toInt_two, toInt_four_eq_some, Toolkit.toInt_neg_one]
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.integrals.map (·.1)) Φ "x" w) rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.result) =
        fun w => env "a" * (env "d" ^ 2)⁻¹ * Φ "I1" w + (env "c" * env "d" ^ 2 + env "a" * env "e" ^ 2) * ((env "d" ^ 2 * env "f" ^ 4))⁻¹ * Φ "I2" w := by
      funext w
      simp [rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one, Toolkit.toInt_two, toInt_four_eq_some]
      try ring
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    have hYA : (env "a" + env "c" * t ^ 4) ^ q = (env "a" + env "c" * t ^ 4) ^ (q - 1) * (env "a" + env "c" * t ^ 4) := by
      rw [← Toolkit.zpow_add_one_of _ _ (Or.inr (by omega)), sub_add_cancel]
    have hFs : (env "f" * t) ^ (k + 4) = (env "f" * t) ^ k * (env "f" * t) ^ 4 := by
      rw [zpow_add₀ (mul_ne_zero hf0 ht.1)]; norm_cast
    rw [hYA, hFs]
    have hB : (env "d" + env "e" * t ^ 2) * (env "d" + env "e" * t ^ 2)⁻¹ = 1 := mul_inv_cancel₀ ht.2
    have hu1 : env "d" ^ 2 * (env "d" ^ 2)⁻¹ = 1 := mul_inv_cancel₀ hW1
    have hu2 : (env "d" ^ 2 * env "f" ^ 4) * ((env "d" ^ 2 * env "f" ^ 4))⁻¹ = 1 := mul_inv_cancel₀ hW2
    generalize (env "f" * t) ^ k = C
    generalize (env "a" + env "c" * t ^ 4) ^ (q - 1) = Y
    generalize (env "d" + env "e" * t ^ 2)⁻¹ = Bi at hB ⊢
    generalize (env "d" ^ 2)⁻¹ = u1 at hu1 ⊢
    generalize ((env "d" ^ 2 * env "f" ^ 4))⁻¹ = u2 at hu2 ⊢
    linear_combination (C * Y) * ((-(env "a") * u1 * (env "d" + -1 * env "e" * t ^ 2)) * hB +
      ((env "a" + env "c" * t ^ 4) * Bi - (env "c" * env "d" ^ 2 + env "a" * env "e" ^ 2) * t ^ 4 * Bi * env "f" ^ 4 * u2) * hu1 +
      ((env "c" * env "d" ^ 2 + env "a" * env "e" ^ 2) * t ^ 4 * Bi * u1) * hu2)

theorem rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_real_integer_exponents : rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.Holds .real :=
  rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real FieldInterpretation.real_lt_ratCast_iff

theorem rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_complex_integer_exponents : rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.Holds .complex :=
  rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex FieldInterpretation.complex_lt_ratCast_iff

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- #56: one division step by `d + e x^2`, `b = 0`. -/
theorem rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.conditions
      rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.body
      rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.result rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m,
    env "p" = p at *
  simp only [K.pow_two, Toolkit.pow_four K, K.pow_neg_one] at *
  obtain ⟨-, -, hd2, hf4⟩ := hcs
  obtain ⟨⟨hX, hQ⟩, hE⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hQ0 := K.ne_zero _ _ hQ.self_of_nhds
  have hf := left_ne_zero_of_mul hX0; have ht := right_ne_zero_of_mul hX0
  have hEn := K.ne_zero_of_ne_zero_or_powDefined_neg_one hE.self_of_nhds
  have hXk := hX.mono fun x hx => K.defined_add_int (4) hx
  have hQk := hQ.mono fun x hx => K.defined_add_int (-1) hx
  push_cast at hXk hQk
  have hd : d ≠ 0 := fun h => hd2 (by simp [h])
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by simp_all, ?_⟩⟩
  convert (h1.const_mul (a * (d ^ 2)⁻¹)).add (h2.const_mul
    ((c * d ^ 2 + a * e ^ 2) * (d ^ 2 * f ^ 4)⁻¹)) using 1
  rw [K.pow_eq_pow_mul_zpow (4) hX0 (show m + 4 = m + ((4 : ℤ) : 𝕜) by push_cast; ring),
    K.pow_eq_pow_mul_zpow (-1) hQ0 (show p + -1 = p + ((-1 : ℤ) : 𝕜) by push_cast; ring)]
  generalize P.pow (f * t) m = U, P.pow (a + c * t ^ 4) p = W
  simp only [zpow_neg, zpow_ofNat, pow_one]
  generalize hq : a + c * t ^ 4 = q at hQ0 ⊢
  field_simp
  rw [← hq]
  ring

theorem rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_real : rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_complex : rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

end OSR.Rubi
