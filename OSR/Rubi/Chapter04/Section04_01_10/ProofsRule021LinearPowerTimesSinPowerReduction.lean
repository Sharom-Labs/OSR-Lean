module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_10.StatedRules001To037
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.SymbolicDerivative.RealLaws
import OSR.SymbolicDerivative.TwoIntegrals
import OSR.Toolkit.IntegerPowerSteps
import OSR.Toolkit.NonzeroLinears
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.10: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_01_10Rule021LinearPowerTimesSinPowerReduction with non-degeneracy conditions (numerically checked) -/
def rubi04_01_10Rule021LinearPowerTimesSinPowerReductionNondegenerate : CalculusRule where
  id := "integration.rubi04_01_10Rule021LinearPowerTimesSinPowerReductionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.10 (c+d x)^m (a+b sin)^n:21"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))
  result := (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int 2)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "f") (.int 2))) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.var "n") (.int 2))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .add (.var "n") (.int 2)) (.pow (.app2 .mul (.pow (.var "b") (.int 2)) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "d") (.int 2)) (.var "m")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "f") (.int 2))) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.var "n") (.int 2))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int 2))))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int 2)))))]
  independent := ["b", "c", "d", "e", "f", "m", "n"]
  conditions := [.gt (.int (-1)) (.var "n"),
    .ne (.var "n") (.int (-2)),
    .gt (.var "m") (.int 1),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "n") (.int 1))) (.int 0)]
  priority := 13788
  description := "RUBI 4.1.10 #21"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.10 (c+d x)^m (a+b sin)^n:21" "4 Trig functions/4.1 Sine/4.1.10 (c+d x)^m (a+b sin)^n.m#21"

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology

set_option maxHeartbeats 1750000 in
theorem rubi04_01_10Rule021LinearPowerTimesSinPowerReductionNondegenerate_holds_real_integer_exponents : rubi04_01_10Rule021LinearPowerTimesSinPowerReductionNondegenerate.Holds .real := by
  refine two_integral_reduction_holds_on_open DerivativeLaws.real rubi04_01_10Rule021LinearPowerTimesSinPowerReductionNondegenerate.body (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int 2)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "f") (.int 2))) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.var "n") (.int 2))) (.int (-1))))) (rubi04_01_10Rule021LinearPowerTimesSinPowerReductionNondegenerate.integrals[0]!).2 (rubi04_01_10Rule021LinearPowerTimesSinPowerReductionNondegenerate.integrals[1]!).2 (.app2 .mul (.app2 .add (.var "n") (.int 2)) (.pow (.app2 .mul (.pow (.var "b") (.int 2)) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "d") (.int 2)) (.var "m")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "f") (.int 2))) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.var "n") (.int 2))) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | m
  · have h := hF.self_of_nhds
    simp [rubi04_01_10Rule021LinearPowerTimesSinPowerReductionNondegenerate, FieldInterpretation.real, Defined, eval, hm] at h
  have em := (intValue?_eq_some_iff _ _).mp hm
  rcases hn : intValue? (env "n") with _ | n
  · have h := hF.self_of_nhds
    simp [rubi04_01_10Rule021LinearPowerTimesSinPowerReductionNondegenerate, FieldInterpretation.real, Defined, eval, hn] at h
  have en := (intValue?_eq_some_iff _ _).mp hn
  have idx0 : intValue? ((((m:ℝ) + (-1*1)) + -1) : ℝ) = some (m - 2) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx1 : intValue? ((((n:ℝ) + 1) + -1) : ℝ) = some (n) :=
    (intValue?_eq_some_iff _ _).mpr (by ring)
  have idx2 : intValue? ((((n:ℝ) + 2) + -1) : ℝ) = some (n + 1) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx3 : intValue? (((m:ℝ) + (-1*1)) : ℝ) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx4 : intValue? (((m:ℝ) + (-1*2)) : ℝ) = some (m - 2) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx5 : intValue? (((m:ℝ) + -1) : ℝ) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx6 : intValue? (((n:ℝ) + 1) : ℝ) = some (n + 1) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx7 : intValue? (((n:ℝ) + 2) : ℝ) = some (n + 2) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx8 : intValue? ((-1 + -1) : ℝ) = some (-2) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx9 : intValue? ((2 + -1) : ℝ) = some (1) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx10 : intValue? ((m:ℝ) : ℝ) = some (m) :=
    (intValue?_eq_some_iff _ _).mpr (by ring)
  have idx11 : intValue? ((n:ℝ) : ℝ) = some (n) :=
    (intValue?_eq_some_iff _ _).mpr (by ring)
  have idx12 : intValue? (-1 : ℝ) = some (-1) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx13 : intValue? (-2 : ℝ) = some (-2) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx14 : intValue? (0 : ℝ) = some (0) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx15 : intValue? (1 : ℝ) = some (1) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx16 : intValue? (2 : ℝ) = some (2) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx17 : intValue? (3 : ℝ) = some (3) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  norm_num at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10 idx11 idx12 idx13 idx14 idx15 idx16 idx17
  try simp only [sub_eq_add_neg] at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10 idx11 idx12 idx13 idx14 idx15 idx16 idx17
  have guard0 := hcs (rubi04_01_10Rule021LinearPowerTimesSinPowerReductionNondegenerate.conditions[0]!) (by simp [rubi04_01_10Rule021LinearPowerTimesSinPowerReductionNondegenerate])
  norm_num [rubi04_01_10Rule021LinearPowerTimesSinPowerReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15, idx16, idx17] at guard0
  have bound0 : n < -1 := by exact_mod_cast guard0
  have guard1 := hcs (rubi04_01_10Rule021LinearPowerTimesSinPowerReductionNondegenerate.conditions[1]!) (by simp [rubi04_01_10Rule021LinearPowerTimesSinPowerReductionNondegenerate])
  norm_num [rubi04_01_10Rule021LinearPowerTimesSinPowerReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15, idx16, idx17] at guard1
  have guard2 := hcs (rubi04_01_10Rule021LinearPowerTimesSinPowerReductionNondegenerate.conditions[2]!) (by simp [rubi04_01_10Rule021LinearPowerTimesSinPowerReductionNondegenerate])
  norm_num [rubi04_01_10Rule021LinearPowerTimesSinPowerReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15, idx16, idx17] at guard2
  have bound2 : 1 < m := by exact_mod_cast guard2
  have guard3 := hcs (rubi04_01_10Rule021LinearPowerTimesSinPowerReductionNondegenerate.conditions[3]!) (by simp [rubi04_01_10Rule021LinearPowerTimesSinPowerReductionNondegenerate])
  norm_num [rubi04_01_10Rule021LinearPowerTimesSinPowerReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15, idx16, idx17] at guard3
  have h0 := hF.self_of_nhds
  norm_num [rubi04_01_10Rule021LinearPowerTimesSinPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15, idx16, idx17] at h0
  repeat' casesm* _ ∧ _
  have hSin : n < 0 → env "b" ≠ 0 ∧ Real.sin (env "e"+env "f"*t) ≠ 0 := by assumption
  have hProd := mul_ne_zero (hSin (by omega)).1 (hSin (by omega)).2
  have n2 : (n:ℝ)+2 ≠ 0 := by intro h; apply guard1; linarith only [h]
  have ni2 : n ≠ -2 := by exact_mod_cast guard1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rubi04_01_10Rule021LinearPowerTimesSinPowerReductionNondegenerate, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, DerivativeLaws.real, FieldInterpretation.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15, idx16, idx17]
  all_goals try solve | grind -ring (splits := 5)
  have dom0 : (env "c" + (env "d" * t)) ≠ 0 ∨ 0 ≤ (m + (-2)) := by grind -ring
  have power0_1 : (env "c" + (env "d" * t))^(m + (-1)) = (env "c" + (env "d" * t))^(m + (-2)) * (env "c" + (env "d" * t))^1 := by
    exact (congrArg (fun exponent : ℤ => (env "c" + (env "d" * t))^exponent)
      (show (m + (-1)) = (m + (-2))+(1:ℕ) by omega)).trans (zpow_add_int (env "c" + (env "d" * t)) (m + (-2)) 1 dom0)
  have power0_2 : (env "c" + (env "d" * t))^m = (env "c" + (env "d" * t))^(m + (-2)) * (env "c" + (env "d" * t))^2 := by
    exact (congrArg (fun exponent : ℤ => (env "c" + (env "d" * t))^exponent)
      (show m = (m + (-2))+(2:ℕ) by omega)).trans (zpow_add_int (env "c" + (env "d" * t)) (m + (-2)) 2 dom0)
  try simp only [power0_1, power0_2]
  generalize (env "c" + (env "d" * t))^(m + (-2)) = W0
  have dom1 : (env "b" * (Real.sin (env "e" + (env "f" * t)))) ≠ 0 ∨ 0 ≤ n := by grind -ring
  have power1_1 : (env "b" * (Real.sin (env "e" + (env "f" * t))))^(n + (1)) = (env "b" * (Real.sin (env "e" + (env "f" * t))))^n * (env "b" * (Real.sin (env "e" + (env "f" * t))))^1 := by
    exact (congrArg (fun exponent : ℤ => (env "b" * (Real.sin (env "e" + (env "f" * t))))^exponent)
      (show (n + (1)) = n+(1:ℕ) by omega)).trans (zpow_add_int (env "b" * (Real.sin (env "e" + (env "f" * t)))) n 1 dom1)
  have power1_2 : (env "b" * (Real.sin (env "e" + (env "f" * t))))^(n + (2)) = (env "b" * (Real.sin (env "e" + (env "f" * t))))^n * (env "b" * (Real.sin (env "e" + (env "f" * t))))^2 := by
    exact (congrArg (fun exponent : ℤ => (env "b" * (Real.sin (env "e" + (env "f" * t))))^exponent)
      (show (n + (2)) = n+(2:ℕ) by omega)).trans (zpow_add_int (env "b" * (Real.sin (env "e" + (env "f" * t)))) n 2 dom1)
  try simp only [power1_1, power1_2]
  generalize (env "b" * (Real.sin (env "e" + (env "f" * t))))^n = W1
  have circle := Real.sin_sq_add_cos_sq (env "e" + (env "f" * t))
  generalize Real.sin (env "e" + (env "f" * t)) = S at *
  generalize Real.cos (env "e" + (env "f" * t)) = C at *
  field_simp [*]
  grind (splits := 0)

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.10 #21: splitting into two integrals. -/
theorem rubi04_01_10Rule021LinearPowerTimesSinPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_10Rule021LinearPowerTimesSinPowerReductionNondegenerate.conditions
      rubi04_01_10Rule021LinearPowerTimesSinPowerReductionNondegenerate.body rubi04_01_10Rule021LinearPowerTimesSinPowerReductionNondegenerate.result
      rubi04_01_10Rule021LinearPowerTimesSinPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_10Rule021LinearPowerTimesSinPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hl1, hn1, hl2, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hl2 := ord.1 _ hl2
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.sin (e + f * x)) (n + 2) :=
    hb2.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (m + (-2)) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.sin (e + f * x)) (n + 1) :=
    hb2.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd4 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hg1 : ¬b ^ 2 = 0 := by grind
  have hg2 : ¬f ^ 2 = 0 := by grind
  have hg3 : ¬n + 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((((((K.hasDerivAt_comp_div (f := fun v => c + d * v) hb1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _))).fun_mul (K.hasDerivAt_comp_div (f := fun v => b * I.sin (e + f * v)) hd3.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).mul_const _).fun_add (((((K.hasDerivAt_comp_div (f := fun v => c + d * v)
    hd4.self_of_nhds (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => b * I.sin (e + f * v)) hd1.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).mul_const _).fun_neg)).fun_add (h1.const_mul _)).fun_add
    (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (b * I.sin (e + f * t)) (n + 1) = P.pow (b * I.sin (e + f * t)) n *
    (b * I.sin (e + f * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb20 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (b * I.sin (e + f * t)) (n + 2) = P.pow (b * I.sin (e + f * t)) n *
    (b * I.sin (e + f * t)) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb20 _ _ 2 (by push_cast; ring)
  have hp3 : P.pow (c + d * t) (m + (-1)) = P.pow (c + d * t) m / (c + d * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  have hp4 : P.pow (c + d * t) (m + (-2)) = P.pow (c + d * t) m / (c + d * t) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb10 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1, hp2, hp3, hp4]
  clear hb1 hb2 hd1 hd2 hd3 hd4 h1 h2 hp1 hp2 hp3 hp4
  generalize P.pow (b * I.sin (e + f * t)) (n + 1) = W1 at *
  generalize P.pow (b * I.sin (e + f * t)) (n + 2) = W2 at *
  generalize P.pow (b * I.sin (e + f * t)) n = W3 at *
  generalize P.pow (c + d * t) (m + (-1)) = W4 at *
  generalize P.pow (c + d * t) (m + (-2)) = W5 at *
  generalize P.pow (c + d * t) m = W6 at *
  have hsc6 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  generalize hz1 : c + d * t = z1 at *
  have hb2_b : b ≠ 0 := by
    rintro rfl
    simp at hb20
  have hb2_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hb20
  generalize hw1 : n + 1 = w1 at *
  generalize hw2 : n + 2 = w2 at *
  field_simp
  subst hw1 hw2 hz1
  grind

theorem rubi04_01_10Rule021LinearPowerTimesSinPowerReductionNondegenerate_holds_real : rubi04_01_10Rule021LinearPowerTimesSinPowerReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_10Rule021LinearPowerTimesSinPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_10Rule021LinearPowerTimesSinPowerReductionNondegenerate_holds_off_all_cuts : rubi04_01_10Rule021LinearPowerTimesSinPowerReductionNondegenerate.HoldsOffAllCuts .complex :=
  rubi04_01_10Rule021LinearPowerTimesSinPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_10Rule021LinearPowerTimesSinPowerReductionNondegenerate_holds_complex : rubi04_01_10Rule021LinearPowerTimesSinPowerReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_01_10Rule021LinearPowerTimesSinPowerReductionNondegenerate_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_01_10Rule021LinearPowerTimesSinPowerReduction_holds_complex : rubi04_01_10Rule021LinearPowerTimesSinPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_01_10Rule021LinearPowerTimesSinPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi04_01_10Rule021LinearPowerTimesSinPowerReduction, rubi04_01_10Rule021LinearPowerTimesSinPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "n")) (by simp [rubi04_01_10Rule021LinearPowerTimesSinPowerReduction])
      have h1 := h (.ne (.var "n") (.int (-2))) (by simp [rubi04_01_10Rule021LinearPowerTimesSinPowerReduction])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_10Rule021LinearPowerTimesSinPowerReduction])
      have h3 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_01_10Rule021LinearPowerTimesSinPowerReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_10Rule021LinearPowerTimesSinPowerReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_01_10Rule021LinearPowerTimesSinPowerReduction_holds_real : rubi04_01_10Rule021LinearPowerTimesSinPowerReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_01_10Rule021LinearPowerTimesSinPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi04_01_10Rule021LinearPowerTimesSinPowerReduction, rubi04_01_10Rule021LinearPowerTimesSinPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "n")) (by simp [rubi04_01_10Rule021LinearPowerTimesSinPowerReduction])
      have h1 := h (.ne (.var "n") (.int (-2))) (by simp [rubi04_01_10Rule021LinearPowerTimesSinPowerReduction])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_10Rule021LinearPowerTimesSinPowerReduction])
      have h3 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_01_10Rule021LinearPowerTimesSinPowerReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_10Rule021LinearPowerTimesSinPowerReductionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_01_10Rule021LinearPowerTimesSinPowerReduction_holds_real_integer_exponents : rubi04_01_10Rule021LinearPowerTimesSinPowerReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_10Rule021LinearPowerTimesSinPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi04_01_10Rule021LinearPowerTimesSinPowerReduction, rubi04_01_10Rule021LinearPowerTimesSinPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "n")) (by simp [rubi04_01_10Rule021LinearPowerTimesSinPowerReduction])
      have h1 := h (.ne (.var "n") (.int (-2))) (by simp [rubi04_01_10Rule021LinearPowerTimesSinPowerReduction])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_10Rule021LinearPowerTimesSinPowerReduction])
      have h3 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_01_10Rule021LinearPowerTimesSinPowerReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_10Rule021LinearPowerTimesSinPowerReductionNondegenerate_holds_real_integer_exponents
