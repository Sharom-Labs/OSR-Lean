module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_01_02.StatedRules001To038
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.SymbolicDerivative.OneIntegral
import OSR.SymbolicDerivative.RealLaws
import OSR.Toolkit.IntegerPowerSteps
import OSR.Toolkit.TrigReduction
import OSR.Toolkit.Trigonometric
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.1.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_01_01_02Rule025CosPowerTimesPowerOfLinearInSinReduction with non-degeneracy conditions (numerically checked) -/
def rubi04_01_01_02Rule025CosPowerTimesPowerOfLinearInSinReductionNondegenerate : CalculusRule where
  id := "integration.rubi04_01_01_02Rule025CosPowerTimesPowerOfLinearInSinReductionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.1.2 (g cos)^p (a+b sin)^m:25"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.app2 .add (.var "b") (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.pow (.app2 .mul (.app2 .mul (.var "f") (.var "g")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.var "g") (.int 2)) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "p") (.int 2))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2))))) (.app2 .add (.app2 .add (.app2 .mul (.pow (.var "b") (.int 2)) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.app2 .mul (.pow (.var "a") (.int 2)) (.app2 .add (.var "p") (.int 2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1))) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))))]
  independent := ["a", "b", "e", "f", "g", "m", "p"]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .gt (.var "m") (.int 1),
    .gt (.int (-1)) (.var "p"),
    .or (.int (.app2 .mul (.int 2) (.var "m"))) (.int (.var "m")),
    .or (.int (.app2 .mul (.int 2) (.var "p"))) (.int (.var "m")),
    .ne (.app2 .mul (.app2 .mul (.var "f") (.var "g")) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 18607
  description := "RUBI 4.1.1.2 #25"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.1.2 (g cos)^p (a+b sin)^m:25" "4 Trig functions/4.1 Sine/4.1.1.2 (g cos)^p (a+b sin)^m.m#25"

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology

set_option maxHeartbeats 1750000 in
theorem rubi04_01_01_02Rule025CosPowerTimesPowerOfLinearInSinReductionNondegenerate_holds_real_integer_exponents : rubi04_01_01_02Rule025CosPowerTimesPowerOfLinearInSinReductionNondegenerate.Holds .real := by
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.real rubi04_01_01_02Rule025CosPowerTimesPowerOfLinearInSinReductionNondegenerate.body (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "g") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.app2 .add (.var "b") (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.pow (.app2 .mul (.app2 .mul (.var "f") (.var "g")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (rubi04_01_01_02Rule025CosPowerTimesPowerOfLinearInSinReductionNondegenerate.integrals[0]!).2 (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.var "g") (.int 2)) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | m
  · have h := hF.self_of_nhds
    simp [rubi04_01_01_02Rule025CosPowerTimesPowerOfLinearInSinReductionNondegenerate, FieldInterpretation.real, Defined, eval, hm] at h
  have em := (intValue?_eq_some_iff _ _).mp hm
  rcases hp : intValue? (env "p") with _ | p
  · have h := hF.self_of_nhds
    simp [rubi04_01_01_02Rule025CosPowerTimesPowerOfLinearInSinReductionNondegenerate, FieldInterpretation.real, Defined, eval, hp] at h
  have ep := (intValue?_eq_some_iff _ _).mp hp
  have idx0 : intValue? ((((m:ℝ) + (-1*1)) + -1) : ℝ) = some (m - 2) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx1 : intValue? ((((p:ℝ) + 1) + -1) : ℝ) = some (p) :=
    (intValue?_eq_some_iff _ _).mpr (by ring)
  have idx2 : intValue? (((m:ℝ) + (-1*1)) : ℝ) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx3 : intValue? (((m:ℝ) + (-1*2)) : ℝ) = some (m - 2) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx4 : intValue? (((p:ℝ) + 1) : ℝ) = some (p + 1) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx5 : intValue? (((p:ℝ) + 2) : ℝ) = some (p + 2) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx6 : intValue? ((-1 + -1) : ℝ) = some (-2) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx7 : intValue? ((m:ℝ) : ℝ) = some (m) :=
    (intValue?_eq_some_iff _ _).mpr (by ring)
  have idx8 : intValue? ((p:ℝ) : ℝ) = some (p) :=
    (intValue?_eq_some_iff _ _).mpr (by ring)
  have idx9 : intValue? (-1 : ℝ) = some (-1) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx10 : intValue? (-2 : ℝ) = some (-2) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx11 : intValue? (0 : ℝ) = some (0) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx12 : intValue? (1 : ℝ) = some (1) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx13 : intValue? (2 : ℝ) = some (2) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx14 : intValue? (3 : ℝ) = some (3) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  norm_num at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10 idx11 idx12 idx13 idx14
  try simp only [sub_eq_add_neg] at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10 idx11 idx12 idx13 idx14
  have guard0 := hcs (rubi04_01_01_02Rule025CosPowerTimesPowerOfLinearInSinReductionNondegenerate.conditions[0]!) (by simp [rubi04_01_01_02Rule025CosPowerTimesPowerOfLinearInSinReductionNondegenerate])
  norm_num [rubi04_01_01_02Rule025CosPowerTimesPowerOfLinearInSinReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, ep, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14] at guard0
  have guard1 := hcs (rubi04_01_01_02Rule025CosPowerTimesPowerOfLinearInSinReductionNondegenerate.conditions[1]!) (by simp [rubi04_01_01_02Rule025CosPowerTimesPowerOfLinearInSinReductionNondegenerate])
  norm_num [rubi04_01_01_02Rule025CosPowerTimesPowerOfLinearInSinReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, ep, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14] at guard1
  have bound1 : 1 < m := by exact_mod_cast guard1
  have guard2 := hcs (rubi04_01_01_02Rule025CosPowerTimesPowerOfLinearInSinReductionNondegenerate.conditions[2]!) (by simp [rubi04_01_01_02Rule025CosPowerTimesPowerOfLinearInSinReductionNondegenerate])
  norm_num [rubi04_01_01_02Rule025CosPowerTimesPowerOfLinearInSinReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, ep, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14] at guard2
  have bound2 : p < -1 := by exact_mod_cast guard2
  have guard5 := hcs (rubi04_01_01_02Rule025CosPowerTimesPowerOfLinearInSinReductionNondegenerate.conditions[5]!) (by simp [rubi04_01_01_02Rule025CosPowerTimesPowerOfLinearInSinReductionNondegenerate])
  norm_num [rubi04_01_01_02Rule025CosPowerTimesPowerOfLinearInSinReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, ep, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14] at guard5
  have h0 := hF.self_of_nhds
  norm_num [rubi04_01_01_02Rule025CosPowerTimesPowerOfLinearInSinReductionNondegenerate, Defined, eval, FieldInterpretation.real, em, ep, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14] at h0
  repeat' casesm* _ ∧ _
  have sourceCos : p < 0 → env "g" ≠ 0 ∧ Real.cos (env "e"+env "f"*t) ≠ 0 := by assumption
  have cosNotZero := (sourceCos (by omega)).2
  have productNonzero := mul_ne_zero (sourceCos (by omega)).1 cosNotZero
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rubi04_01_01_02Rule025CosPowerTimesPowerOfLinearInSinReductionNondegenerate, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, DerivativeLaws.real, FieldInterpretation.real, em, ep, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14]
  all_goals try solve | grind -ring (splits := 5)
  have dom0 : (env "g" * (Real.cos (env "e" + (env "f" * t)))) ≠ 0 ∨ 0 ≤ p := by grind -ring
  have power0_1 : (env "g" * (Real.cos (env "e" + (env "f" * t))))^(p + (1)) = (env "g" * (Real.cos (env "e" + (env "f" * t))))^p * (env "g" * (Real.cos (env "e" + (env "f" * t))))^1 := by
    exact (congrArg (fun exponent : ℤ => (env "g" * (Real.cos (env "e" + (env "f" * t))))^exponent)
      (show (p + (1)) = p+(1:ℕ) by omega)).trans (zpow_add_int (env "g" * (Real.cos (env "e" + (env "f" * t)))) p 1 dom0)
  have power0_2 : (env "g" * (Real.cos (env "e" + (env "f" * t))))^(p + (2)) = (env "g" * (Real.cos (env "e" + (env "f" * t))))^p * (env "g" * (Real.cos (env "e" + (env "f" * t))))^2 := by
    exact (congrArg (fun exponent : ℤ => (env "g" * (Real.cos (env "e" + (env "f" * t))))^exponent)
      (show (p + (2)) = p+(2:ℕ) by omega)).trans (zpow_add_int (env "g" * (Real.cos (env "e" + (env "f" * t)))) p 2 dom0)
  try simp only [power0_1, power0_2]
  generalize (env "g" * (Real.cos (env "e" + (env "f" * t))))^p = W0
  have dom1 : (env "a" + (env "b" * (Real.sin (env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ (m + (-2)) := by grind -ring
  have power1_1 : (env "a" + (env "b" * (Real.sin (env "e" + (env "f" * t)))))^(m + (-1)) = (env "a" + (env "b" * (Real.sin (env "e" + (env "f" * t)))))^(m + (-2)) * (env "a" + (env "b" * (Real.sin (env "e" + (env "f" * t)))))^1 := by
    exact (congrArg (fun exponent : ℤ => (env "a" + (env "b" * (Real.sin (env "e" + (env "f" * t)))))^exponent)
      (show (m + (-1)) = (m + (-2))+(1:ℕ) by omega)).trans (zpow_add_int (env "a" + (env "b" * (Real.sin (env "e" + (env "f" * t))))) (m + (-2)) 1 dom1)
  have power1_2 : (env "a" + (env "b" * (Real.sin (env "e" + (env "f" * t)))))^m = (env "a" + (env "b" * (Real.sin (env "e" + (env "f" * t)))))^(m + (-2)) * (env "a" + (env "b" * (Real.sin (env "e" + (env "f" * t)))))^2 := by
    exact (congrArg (fun exponent : ℤ => (env "a" + (env "b" * (Real.sin (env "e" + (env "f" * t)))))^exponent)
      (show m = (m + (-2))+(2:ℕ) by omega)).trans (zpow_add_int (env "a" + (env "b" * (Real.sin (env "e" + (env "f" * t))))) (m + (-2)) 2 dom1)
  try simp only [power1_1, power1_2]
  generalize (env "a" + (env "b" * (Real.sin (env "e" + (env "f" * t)))))^(m + (-2)) = W1
  have circle := Real.sin_sq_add_cos_sq (env "e" + (env "f" * t))
  generalize Real.sin (env "e" + (env "f" * t)) = S at *
  generalize Real.cos (env "e" + (env "f" * t)) = C at *
  field_simp [*]
  grind (splits := 0)

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp]
  _root_.OSR.Rubi.rubi04_01_01_02Rule033CosPowerTimesPowerOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_01_02Rule003CosPowerTimesLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_01_02Rule025CosPowerTimesPowerOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReduction
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.1.2 #25: raising `p` by 2 and lowering `m` by 2. -/
theorem rubi04_01_01_02Rule025CosPowerTimesPowerOfLinearInSinReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_01_02Rule025CosPowerTimesPowerOfLinearInSinReductionNondegenerate.conditions
      rubi04_01_01_02Rule025CosPowerTimesPowerOfLinearInSinReductionNondegenerate.body
      rubi04_01_01_02Rule025CosPowerTimesPowerOfLinearInSinReductionNondegenerate.result rubi04_01_01_02Rule025CosPowerTimesPowerOfLinearInSinReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_01_02Rule025CosPowerTimesPowerOfLinearInSinReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "g" = g, env "m" = m, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, -, -, -, -, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb1q := hb1.mono fun x h => K.defined_add_two h
  have hb2n := hb2.mono fun x h => K.defined_add_neg_two h
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  have hb2m := hb2.mono fun x h => K.defined_add_neg_one h
  have hg1 : ¬g ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  refine ((((((K.hasDerivAt_comp_div (f := fun v => g * I.cos (e + f * v)) hb1p.self_of_nhds
    (hc.const_mul _)).mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.sin (e + f * v))
    hb2m.self_of_nhds ((hs.const_mul _).const_add _))).mul
    ((hs.const_mul _).const_add _)).mul_const _).neg).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb10, K.pow_add_neg_one _ hb20, K.pow_add_two _ hb10, K.pow_add_neg_two _
    hb20]
  generalize P.pow (a + b * I.sin (e + f * t)) m = V
  generalize P.pow (g * I.cos (e + f * t)) p = U
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : g * cs = z1 at *
  generalize hz2 : a + b * sn = z2 at *
  clear trig
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  generalize hw2 : p + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz2
  clear hn1 hn2 hn3 hn4 hg1 hb10 hb20
  grind

theorem rubi04_01_01_02Rule025CosPowerTimesPowerOfLinearInSinReductionNondegenerate_holds_real : rubi04_01_01_02Rule025CosPowerTimesPowerOfLinearInSinReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_01_02Rule025CosPowerTimesPowerOfLinearInSinReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives

theorem rubi04_01_01_02Rule025CosPowerTimesPowerOfLinearInSinReductionNondegenerate_holds_off_all_cuts : rubi04_01_01_02Rule025CosPowerTimesPowerOfLinearInSinReductionNondegenerate.HoldsOffAllCuts .complex :=
  rubi04_01_01_02Rule025CosPowerTimesPowerOfLinearInSinReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives

theorem rubi04_01_01_02Rule025CosPowerTimesPowerOfLinearInSinReductionNondegenerate_holds_complex : rubi04_01_01_02Rule025CosPowerTimesPowerOfLinearInSinReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_01_01_02Rule025CosPowerTimesPowerOfLinearInSinReductionNondegenerate_holds_off_all_cuts

end

/-! Substitutions with a factor `√(cos² w) / cos w` -/

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_01_02Rule024CosPowerTimesPowerOfLinearInSinReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_01_02Rule024CosPowerTimesPowerOfLinearInSinReduction.conditions rubi04_01_01_02Rule024CosPowerTimesPowerOfLinearInSinReduction.body rubi04_01_01_02Rule024CosPowerTimesPowerOfLinearInSinReduction.result rubi04_01_01_02Rule024CosPowerTimesPowerOfLinearInSinReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_01_02Rule024CosPowerTimesPowerOfLinearInSinReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_01_02Rule024CosPowerTimesPowerOfLinearInSinReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "g" = g, env "e" = e, env "f" = f, env "p" = p, env "a" = a, env "b" = b,
      env "m" = m at *
  obtain ⟨H1, Hg1, Ho1, Ho2, -, -, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨H7, H8⟩ := hF
  have hp1 := L.shift (v := g * I.cos (e + f * x)) (e := p + 1) (r := P.pow (g * I.cos
      (e + f * x)) p * (g * I.cos (e + f * x))) 1 1 H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := g * I.cos (e + f * x)) (e := p + 1 + -1) (r := P.pow (g * I.cos
      (e + f * x)) p) 1 0 H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + -1) (r := P.pow (a + b * I.sin
      (e + f * x)) m * (a + b * I.sin (e + f * x))⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := g * I.cos (e + f * x)) (e := p + 2) (r := P.pow (g * I.cos
      (e + f * x)) p * (g * I.cos (e + f * x)) ^ 2) 1 2 H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp5 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + -1 * 1) (r := P.pow (a + b * I.sin
      (e + f * x)) m * (a + b * I.sin (e + f * x))⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  have hn1 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho2 Ho2
      (by push_cast; linear_combination -h)
  have hn2 : f * g * (p + 1) ≠ 0 := by
    rw [show f * g * (p + 1) = f * g * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H3) (H2)) (hn1)
  have hn3 : g ^ 2 * (p + 1) ≠ 0 := by
    rw [show g ^ 2 * (p + 1) = (p + 1) * g ^ 2 by ring]
    exact mul_ne_zero (hn1) (pow_ne_zero _ H2)
  refine ⟨⟨hp4.1, hp5.1⟩, ⟨⟨⟨hp1.1, H8⟩, hn2⟩, hn3⟩, ?_⟩
  refine eq_of_eq_add_mul_sub (P.pow (a + b * I.sin (e + f * x)) m * P.pow (g * I.cos (e + f * x)) p)
      (L.fn.cos_sq_eq (e + f * x)) ?_
  have hx1 : a + b * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hn4 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.cos (e + f * x) = X1 at *
  generalize I.sin (e + f * x) = X2 at *
  generalize P.pow (g * X1) p = X3 at *
  generalize P.pow (a + b * X2) m = X4 at *
  generalize eD1 : a + b * X2 = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi04_01_01_02Rule024CosPowerTimesPowerOfLinearInSinReduction_holds_real : rubi04_01_01_02Rule024CosPowerTimesPowerOfLinearInSinReduction.HoldsForAllExponents .real := rubi04_01_01_02Rule024CosPowerTimesPowerOfLinearInSinReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi04_01_01_02Rule024CosPowerTimesPowerOfLinearInSinReduction_holds_complex : rubi04_01_01_02Rule024CosPowerTimesPowerOfLinearInSinReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_01_02Rule024CosPowerTimesPowerOfLinearInSinReduction_holds_of_laws InterpretationLaws.complex .complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_01_01_02Rule025CosPowerTimesPowerOfLinearInSinReduction_holds_complex : rubi04_01_01_02Rule025CosPowerTimesPowerOfLinearInSinReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_01_01_02Rule025CosPowerTimesPowerOfLinearInSinReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "f") (.var "g")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi04_01_01_02Rule025CosPowerTimesPowerOfLinearInSinReduction, rubi04_01_01_02Rule025CosPowerTimesPowerOfLinearInSinReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "p")) (by simp [rubi04_01_01_02Rule025CosPowerTimesPowerOfLinearInSinReduction])
      have h1 := h (.or (.int (.app2 .mul (.int 2) (.var "p"))) (.int (.var "m"))) (by simp [rubi04_01_01_02Rule025CosPowerTimesPowerOfLinearInSinReduction])
      have h2 := h (.ne (.var "g") (.int 0)) (by simp [rubi04_01_01_02Rule025CosPowerTimesPowerOfLinearInSinReduction])
      have h3 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_01_01_02Rule025CosPowerTimesPowerOfLinearInSinReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_01_02Rule025CosPowerTimesPowerOfLinearInSinReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_01_01_02Rule025CosPowerTimesPowerOfLinearInSinReduction_holds_real : rubi04_01_01_02Rule025CosPowerTimesPowerOfLinearInSinReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_01_01_02Rule025CosPowerTimesPowerOfLinearInSinReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "f") (.var "g")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi04_01_01_02Rule025CosPowerTimesPowerOfLinearInSinReduction, rubi04_01_01_02Rule025CosPowerTimesPowerOfLinearInSinReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "p")) (by simp [rubi04_01_01_02Rule025CosPowerTimesPowerOfLinearInSinReduction])
      have h1 := h (.or (.int (.app2 .mul (.int 2) (.var "p"))) (.int (.var "m"))) (by simp [rubi04_01_01_02Rule025CosPowerTimesPowerOfLinearInSinReduction])
      have h2 := h (.ne (.var "g") (.int 0)) (by simp [rubi04_01_01_02Rule025CosPowerTimesPowerOfLinearInSinReduction])
      have h3 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_01_01_02Rule025CosPowerTimesPowerOfLinearInSinReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_01_02Rule025CosPowerTimesPowerOfLinearInSinReductionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_01_01_02Rule025CosPowerTimesPowerOfLinearInSinReduction_holds_real_integer_exponents : rubi04_01_01_02Rule025CosPowerTimesPowerOfLinearInSinReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_01_02Rule025CosPowerTimesPowerOfLinearInSinReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "f") (.var "g")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi04_01_01_02Rule025CosPowerTimesPowerOfLinearInSinReduction, rubi04_01_01_02Rule025CosPowerTimesPowerOfLinearInSinReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "p")) (by simp [rubi04_01_01_02Rule025CosPowerTimesPowerOfLinearInSinReduction])
      have h1 := h (.or (.int (.app2 .mul (.int 2) (.var "p"))) (.int (.var "m"))) (by simp [rubi04_01_01_02Rule025CosPowerTimesPowerOfLinearInSinReduction])
      have h2 := h (.ne (.var "g") (.int 0)) (by simp [rubi04_01_01_02Rule025CosPowerTimesPowerOfLinearInSinReduction])
      have h3 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_01_01_02Rule025CosPowerTimesPowerOfLinearInSinReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_01_02Rule025CosPowerTimesPowerOfLinearInSinReductionNondegenerate_holds_real_integer_exponents
