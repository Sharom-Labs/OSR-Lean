module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_12.StatedRules055To094OfPowerTimesPowersOfSinOrCosOfBinomial
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.SymbolicDerivative.OneIntegral
import OSR.SymbolicDerivative.RealLaws
import OSR.Toolkit.IntegerPowerSteps
import OSR.Toolkit.NonzeroLinears
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.12: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_01_12Rule055XPowerTimesPowerOfSinOfBinomialReduction with non-degeneracy conditions (numerically checked) -/
def rubi04_01_12Rule055XPowerTimesPowerOfSinOfBinomialReductionNondegenerate : CalculusRule where
  id := "integration.rubi04_01_12Rule055XPowerTimesPowerOfSinOfBinomialReductionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:51"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p")))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "n")) (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))))) (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "n")) (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.int 2)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "n") (.int 2))) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.var "p") (.int 2))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .add (.var "p") (.int 2)) (.pow (.app2 .add (.var "p") (.int 1)) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.int 2)))))]
  independent := ["a", "b", "m", "n", "p"]
  conditions := [.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.int 1)) (.int 0),
    .gt (.int (-1)) (.var "p"),
    .ne (.var "p") (.int (-2)),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 10601
  description := "RUBI 4.1.12 #51"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:51" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#51"

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology

set_option maxHeartbeats 1750000 in
theorem rubi04_01_12Rule055XPowerTimesPowerOfSinOfBinomialReductionNondegenerate_holds_real_integer_exponents : rubi04_01_12Rule055XPowerTimesPowerOfSinOfBinomialReductionNondegenerate.Holds .real := by
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.real rubi04_01_12Rule055XPowerTimesPowerOfSinOfBinomialReductionNondegenerate.body (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "n")) (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))))) (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "n")) (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.int 2)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "n") (.int 2))) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.var "p") (.int 2))) (.int (-1))))) (rubi04_01_12Rule055XPowerTimesPowerOfSinOfBinomialReductionNondegenerate.integrals[0]!).2 (.app2 .mul (.app2 .add (.var "p") (.int 2)) (.pow (.app2 .add (.var "p") (.int 1)) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | m
  · have h := hF.self_of_nhds
    simp [rubi04_01_12Rule055XPowerTimesPowerOfSinOfBinomialReductionNondegenerate, FieldInterpretation.real, Defined, eval, hm] at h
  have em := (intValue?_eq_some_iff _ _).mp hm
  rcases hn : intValue? (env "n") with _ | n
  · have h := hF.self_of_nhds
    simp [rubi04_01_12Rule055XPowerTimesPowerOfSinOfBinomialReductionNondegenerate, FieldInterpretation.real, Defined, eval, hn] at h
  have en := (intValue?_eq_some_iff _ _).mp hn
  rcases hp : intValue? (env "p") with _ | p
  · have h := hF.self_of_nhds
    simp [rubi04_01_12Rule055XPowerTimesPowerOfSinOfBinomialReductionNondegenerate, FieldInterpretation.real, Defined, eval, hp] at h
  have ep := (intValue?_eq_some_iff _ _).mp hp
  have idx0 : intValue? ((((p:ℝ) + 1) + -1) : ℝ) = some (p) :=
    (intValue?_eq_some_iff _ _).mpr (by ring)
  have idx1 : intValue? ((((p:ℝ) + 2) + -1) : ℝ) = some (p + 1) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx2 : intValue? (((n:ℝ) + -1) : ℝ) = some (n - 1) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx3 : intValue? (((p:ℝ) + 1) : ℝ) = some (p + 1) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx4 : intValue? (((p:ℝ) + 2) : ℝ) = some (p + 2) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx5 : intValue? ((-1 + -1) : ℝ) = some (-2) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx6 : intValue? ((2 + -1) : ℝ) = some (1) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx7 : intValue? ((m:ℝ) : ℝ) = some (m) :=
    (intValue?_eq_some_iff _ _).mpr (by ring)
  have idx8 : intValue? ((n:ℝ) : ℝ) = some (n) :=
    (intValue?_eq_some_iff _ _).mpr (by ring)
  have idx9 : intValue? ((p:ℝ) : ℝ) = some (p) :=
    (intValue?_eq_some_iff _ _).mpr (by ring)
  have idx10 : intValue? (-1 : ℝ) = some (-1) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx11 : intValue? (-2 : ℝ) = some (-2) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx12 : intValue? (0 : ℝ) = some (0) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx13 : intValue? (1 : ℝ) = some (1) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx14 : intValue? (2 : ℝ) = some (2) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx15 : intValue? (3 : ℝ) = some (3) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  norm_num at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10 idx11 idx12 idx13 idx14 idx15
  try simp only [sub_eq_add_neg] at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10 idx11 idx12 idx13 idx14 idx15
  have guard0 := hcs (rubi04_01_12Rule055XPowerTimesPowerOfSinOfBinomialReductionNondegenerate.conditions[0]!) (by simp [rubi04_01_12Rule055XPowerTimesPowerOfSinOfBinomialReductionNondegenerate])
  norm_num [rubi04_01_12Rule055XPowerTimesPowerOfSinOfBinomialReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, en, ep, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15] at guard0
  have guard1 := hcs (rubi04_01_12Rule055XPowerTimesPowerOfSinOfBinomialReductionNondegenerate.conditions[1]!) (by simp [rubi04_01_12Rule055XPowerTimesPowerOfSinOfBinomialReductionNondegenerate])
  norm_num [rubi04_01_12Rule055XPowerTimesPowerOfSinOfBinomialReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, en, ep, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15] at guard1
  have bound1 : p < -1 := by exact_mod_cast guard1
  have guard2 := hcs (rubi04_01_12Rule055XPowerTimesPowerOfSinOfBinomialReductionNondegenerate.conditions[2]!) (by simp [rubi04_01_12Rule055XPowerTimesPowerOfSinOfBinomialReductionNondegenerate])
  norm_num [rubi04_01_12Rule055XPowerTimesPowerOfSinOfBinomialReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, en, ep, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15] at guard2
  have guard3 := hcs (rubi04_01_12Rule055XPowerTimesPowerOfSinOfBinomialReductionNondegenerate.conditions[3]!) (by simp [rubi04_01_12Rule055XPowerTimesPowerOfSinOfBinomialReductionNondegenerate])
  norm_num [rubi04_01_12Rule055XPowerTimesPowerOfSinOfBinomialReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, en, ep, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15] at guard3
  have hmrel : m = 2*n-1 := by
    have h : m + -(2*n) + 1 = 0 := by exact_mod_cast guard0
    omega
  have h0 := hF.self_of_nhds
  norm_num [rubi04_01_12Rule055XPowerTimesPowerOfSinOfBinomialReductionNondegenerate, Defined, eval, FieldInterpretation.real, em, en, ep, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15] at h0
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rubi04_01_12Rule055XPowerTimesPowerOfSinOfBinomialReductionNondegenerate, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, DerivativeLaws.real, FieldInterpretation.real, em, en, ep, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15]
  all_goals try solve | grind -ring (splits := 5)
  have dom1 : (Real.sin (env "a" + (env "b" * (t^n)))) ≠ 0 ∨ 0 ≤ p := by grind -ring
  have power1_1 : (Real.sin (env "a" + (env "b" * (t^n))))^(p + (1)) = (Real.sin (env "a" + (env "b" * (t^n))))^p * (Real.sin (env "a" + (env "b" * (t^n))))^1 := by
    convert zpow_add_int (Real.sin (env "a" + (env "b" * (t^n)))) p 1 dom1 using 2
  have power1_2 : (Real.sin (env "a" + (env "b" * (t^n))))^(p + (2)) = (Real.sin (env "a" + (env "b" * (t^n))))^p * (Real.sin (env "a" + (env "b" * (t^n))))^2 := by
    convert zpow_add_int (Real.sin (env "a" + (env "b" * (t^n)))) p 2 dom1 using 2
  try simp only [power1_1, power1_2]
  generalize (Real.sin (env "a" + (env "b" * (t^n))))^p = W1
  have powers : t^m = t^(n + -1)*t^n := by
    rw [hmrel]
    by_cases z : t = 0
    · subst t
      by_cases nz : n = 0
      · simp [nz]
      · simp [zero_zpow _ nz, zero_zpow _ (show 2*n-1 ≠ 0 by omega)]
    · rw [← zpow_add₀ z]
      congr 1
      omega
  rw [powers]
  have circle := Real.sin_sq_add_cos_sq (env "a" + (env "b" * (t^n)))
  generalize Real.sin (env "a" + (env "b" * (t^n))) = S at *
  generalize Real.cos (env "a" + (env "b" * (t^n))) = C at *
  field_simp [*]
  grind (splits := 0)

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.12 #51: raising `p` by 2. -/
theorem rubi04_01_12Rule055XPowerTimesPowerOfSinOfBinomialReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (al : PowerAlgebraLaws I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_12Rule055XPowerTimesPowerOfSinOfBinomialReductionNondegenerate.conditions
      rubi04_01_12Rule055XPowerTimesPowerOfSinOfBinomialReductionNondegenerate.body rubi04_01_12Rule055XPowerTimesPowerOfSinOfBinomialReductionNondegenerate.result
      rubi04_01_12Rule055XPowerTimesPowerOfSinOfBinomialReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_12Rule055XPowerTimesPowerOfSinOfBinomialReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2, hb3⟩ := hF
  obtain ⟨he1, hl1, hn1, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.sin (a + b * P.pow x n)) (p + 2) :=
    hb3.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.sin (a + b * P.pow x n)) (p + 1) :=
    hb3.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬b ^ 2 = 0 := by grind
  have hg2 : ¬n ^ 2 = 0 := by grind
  have hg3 : ¬p + 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).fun_mul
    (hasDerivAt_fun_comp (f := fun v => a + b * P.pow v n) (fc.cos _)
    (((K.hasDerivAt_comp_div (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _))).fun_mul (K.hasDerivAt_comp_div (f := fun v => I.sin (a + b * P.pow v n))
    hd2.self_of_nhds (hasDerivAt_fun_comp (f := fun v => a + b * P.pow v n) (fc.sin _)
    (((K.hasDerivAt_comp_div (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _)))).mul_const _).fun_add ((((K.hasDerivAt_comp_div
    (f := fun v => I.sin (a + b * P.pow v n)) hd1.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => a + b * P.pow v n) (fc.sin _)
    (((K.hasDerivAt_comp_div (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _))).const_mul _).mul_const _).fun_neg)).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.sin (a + b * P.pow t n)) (p + 1) = P.pow (I.sin (a + b * P.pow t n)) p *
    (I.sin (a + b * P.pow t n)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb30 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (I.sin (a + b * P.pow t n)) (p + 2) = P.pow (I.sin (a + b * P.pow t n)) p *
    (I.sin (a + b * P.pow t n)) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb30 _ _ 2 (by push_cast; ring)
  have hb2w := al.ne_zero _ _ hb2.self_of_nhds
  have hp3 : P.pow t m = (P.pow t n) ^ 2 * (t)⁻¹ := by
    have h := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (2) (0) (-1) m hb2.self_of_nhds hb2.self_of_nhds
      (by push_cast; linear_combination (1) * he1)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, mul_one, pow_one, pow_zero]
  simp only [hp1, hp2, hp3]
  clear hb1 hb2 hb3 hd1 hd2 h1 hp1 hp2 hp3
  generalize P.pow (I.sin (a + b * P.pow t n)) (p + 1) = W1 at *
  generalize P.pow (I.sin (a + b * P.pow t n)) (p + 2) = W2 at *
  generalize P.pow (I.sin (a + b * P.pow t n)) p = W3 at *
  have hsc3 := fc.sq (a + b * P.pow t n)
  generalize I.sin (a + b * P.pow t n) = sn1 at *
  generalize I.cos (a + b * P.pow t n) = cs1 at *
  generalize P.pow t n = W4 at *
  generalize P.pow t m = W5 at *
  generalize hw1 : p + 1 = w1 at *
  generalize hw2 : p + 2 = w2 at *
  field_simp
  subst hw1 hw2
  grind

theorem rubi04_01_12Rule055XPowerTimesPowerOfSinOfBinomialReductionNondegenerate_holds_real : rubi04_01_12Rule055XPowerTimesPowerOfSinOfBinomialReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_12Rule055XPowerTimesPowerOfSinOfBinomialReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real PowerAlgebraLaws.real
    Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_12Rule055XPowerTimesPowerOfSinOfBinomialReductionNondegenerate_holds_off_all_cuts : rubi04_01_12Rule055XPowerTimesPowerOfSinOfBinomialReductionNondegenerate.HoldsOffAllCuts .complex :=
  rubi04_01_12Rule055XPowerTimesPowerOfSinOfBinomialReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    PowerAlgebraLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_12Rule055XPowerTimesPowerOfSinOfBinomialReductionNondegenerate_holds_complex : rubi04_01_12Rule055XPowerTimesPowerOfSinOfBinomialReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_01_12Rule055XPowerTimesPowerOfSinOfBinomialReductionNondegenerate_holds_off_all_cuts

end

/-! Rules whose substitution is `y = x ^ (m + 1)`. -/

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_01_12Rule055XPowerTimesPowerOfSinOfBinomialReduction_holds_complex : rubi04_01_12Rule055XPowerTimesPowerOfSinOfBinomialReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_01_12Rule055XPowerTimesPowerOfSinOfBinomialReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi04_01_12Rule055XPowerTimesPowerOfSinOfBinomialReduction, rubi04_01_12Rule055XPowerTimesPowerOfSinOfBinomialReductionNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.int 1)) (.int 0)) (by simp [rubi04_01_12Rule055XPowerTimesPowerOfSinOfBinomialReduction])
      have h1 := h (.gt (.int (-1)) (.var "p")) (by simp [rubi04_01_12Rule055XPowerTimesPowerOfSinOfBinomialReduction])
      have h2 := h (.ne (.var "p") (.int (-2))) (by simp [rubi04_01_12Rule055XPowerTimesPowerOfSinOfBinomialReduction])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_12Rule055XPowerTimesPowerOfSinOfBinomialReduction])
      have h4 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_01_12Rule055XPowerTimesPowerOfSinOfBinomialReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_12Rule055XPowerTimesPowerOfSinOfBinomialReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_01_12Rule055XPowerTimesPowerOfSinOfBinomialReduction_holds_real : rubi04_01_12Rule055XPowerTimesPowerOfSinOfBinomialReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_01_12Rule055XPowerTimesPowerOfSinOfBinomialReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi04_01_12Rule055XPowerTimesPowerOfSinOfBinomialReduction, rubi04_01_12Rule055XPowerTimesPowerOfSinOfBinomialReductionNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.int 1)) (.int 0)) (by simp [rubi04_01_12Rule055XPowerTimesPowerOfSinOfBinomialReduction])
      have h1 := h (.gt (.int (-1)) (.var "p")) (by simp [rubi04_01_12Rule055XPowerTimesPowerOfSinOfBinomialReduction])
      have h2 := h (.ne (.var "p") (.int (-2))) (by simp [rubi04_01_12Rule055XPowerTimesPowerOfSinOfBinomialReduction])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_12Rule055XPowerTimesPowerOfSinOfBinomialReduction])
      have h4 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_01_12Rule055XPowerTimesPowerOfSinOfBinomialReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_12Rule055XPowerTimesPowerOfSinOfBinomialReductionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_01_12Rule055XPowerTimesPowerOfSinOfBinomialReduction_holds_real_integer_exponents : rubi04_01_12Rule055XPowerTimesPowerOfSinOfBinomialReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_12Rule055XPowerTimesPowerOfSinOfBinomialReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi04_01_12Rule055XPowerTimesPowerOfSinOfBinomialReduction, rubi04_01_12Rule055XPowerTimesPowerOfSinOfBinomialReductionNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.int 1)) (.int 0)) (by simp [rubi04_01_12Rule055XPowerTimesPowerOfSinOfBinomialReduction])
      have h1 := h (.gt (.int (-1)) (.var "p")) (by simp [rubi04_01_12Rule055XPowerTimesPowerOfSinOfBinomialReduction])
      have h2 := h (.ne (.var "p") (.int (-2))) (by simp [rubi04_01_12Rule055XPowerTimesPowerOfSinOfBinomialReduction])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_12Rule055XPowerTimesPowerOfSinOfBinomialReduction])
      have h4 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_01_12Rule055XPowerTimesPowerOfSinOfBinomialReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_12Rule055XPowerTimesPowerOfSinOfBinomialReductionNondegenerate_holds_real_integer_exponents
