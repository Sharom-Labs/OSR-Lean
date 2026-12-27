module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_04.StatedRules080To090OfXPower
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.SymbolicDerivative.OneIntegral
import OSR.SymbolicDerivative.RealLaws
import OSR.Toolkit.BranchCutShapes
import OSR.Toolkit.IntegerPowerSteps
import OSR.Toolkit.OffLogLaws
import OSR.Toolkit.Syntax

@[expose] public section
noncomputable section

/-! # Rubi section 5.3.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi05_03_04Rule081XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi05_03_04Rule081XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi05_03_04Rule081XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:73"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "p")) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "q", "p"]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 3)) (.int 0),
    .gt (.var "p") (.int 0),
    .ne (.var "m") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 9706
  description := "RUBI 5.3.4 #73"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:73" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#73"

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology

set_option maxHeartbeats 1750000 in
theorem rubi05_03_04Rule081XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate_holds_real_integer_exponents : rubi05_03_04Rule081XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate.Holds .real := by
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.real rubi05_03_04Rule081XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate.body (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (rubi05_03_04Rule081XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate.integrals[0]!).2 (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "p")) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | m
  · have h := hF.self_of_nhds
    simp [rubi05_03_04Rule081XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate, FieldInterpretation.real, Defined, eval, hm] at h
  have em := (intValue?_eq_some_iff _ _).mp hm
  rcases hp : intValue? (env "p") with _ | p
  · have h := hF.self_of_nhds
    simp [rubi05_03_04Rule081XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate, FieldInterpretation.real, Defined, eval, hp] at h
  have ep := (intValue?_eq_some_iff _ _).mp hp
  rcases hq : intValue? (env "q") with _ | q
  · have h := hF.self_of_nhds
    simp [rubi05_03_04Rule081XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate, FieldInterpretation.real, Defined, eval, hq] at h
  have eq := (intValue?_eq_some_iff _ _).mp hq
  have idx0 : intValue? ((((m:ℝ) + 1) + -1) : ℝ) = some (m) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx1 : intValue? ((((q:ℝ) + 1) + -1) : ℝ) = some (q) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx2 : intValue? (((m:ℝ) + 1) : ℝ) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx3 : intValue? (((p:ℝ) + (-1*1)) : ℝ) = some (p - 1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx4 : intValue? (((p:ℝ) + -1) : ℝ) = some (p - 1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx5 : intValue? (((q:ℝ) + 1) : ℝ) = some (q + 1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx6 : intValue? ((-1 + -1) : ℝ) = some (-2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx7 : intValue? ((2 + -1) : ℝ) = some (1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx8 : intValue? ((m:ℝ) : ℝ) = some (m) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx9 : intValue? ((p:ℝ) : ℝ) = some (p) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx10 : intValue? ((q:ℝ) : ℝ) = some (q) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx11 : intValue? (-1 : ℝ) = some (-1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx12 : intValue? (-2 : ℝ) = some (-2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx13 : intValue? (0 : ℝ) = some (0) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx14 : intValue? (1 : ℝ) = some (1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx15 : intValue? (2 : ℝ) = some (2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx16 : intValue? (3 : ℝ) = some (3) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  nextNorm at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10 idx11 idx12 idx13 idx14 idx15 idx16
  nextSub at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10 idx11 idx12 idx13 idx14 idx15 idx16
  have guard0 := hcs (rubi05_03_04Rule081XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate.conditions[0]!) (by simp [rubi05_03_04Rule081XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate])
  norm_num [rubi05_03_04Rule081XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, ep, eq, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15, idx16] at guard0
  have guard1 := hcs (rubi05_03_04Rule081XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate.conditions[1]!) (by simp [rubi05_03_04Rule081XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate])
  norm_num [rubi05_03_04Rule081XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, ep, eq, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15, idx16] at guard1
  have guard2 := hcs (rubi05_03_04Rule081XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate.conditions[2]!) (by simp [rubi05_03_04Rule081XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate])
  norm_num [rubi05_03_04Rule081XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, ep, eq, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15, idx16] at guard2
  have bound2 : 0 < p := by nextBound guard2
  have guard3 := hcs (rubi05_03_04Rule081XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate.conditions[3]!) (by simp [rubi05_03_04Rule081XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate])
  norm_num [rubi05_03_04Rule081XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, ep, eq, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15, idx16] at guard3
  have guard4 := hcs (rubi05_03_04Rule081XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate.conditions[4]!) (by simp [rubi05_03_04Rule081XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate])
  norm_num [rubi05_03_04Rule081XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, ep, eq, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15, idx16] at guard4
  have intGuard1 : (m + 2*q + 3 : ℤ) = 0 := by exact_mod_cast guard1
  have intGuard3 : (m : ℤ) ≠ -1 := by exact_mod_cast guard3
  have h0 := hF.self_of_nhds
  norm_num [rubi05_03_04Rule081XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, em, ep, eq, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15, idx16] at h0
  have denomin : 1 + (env "c" * t)^2 ≠ 0 := by positivity
  have denomin' : 1 + (env "c")^2 * t^2 ≠ 0 := by positivity
  have denomInv : 1 + ((env "c" * t)⁻¹)^2 ≠ 0 := by positivity
  have factorQ : (env "d" + env "e"*t^2) = env "d"*(1+(env "c"*t)^2) := by rw [guard0]; ring
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rubi05_03_04Rule081XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, DerivativeLaws.real, FieldInterpretation.real, em, ep, eq, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15, idx16]
  all_goals try solve | grind -ring (splits := 5)
  have dom0 : (env "f" * t) ≠ 0 ∨ 0 ≤ m := by nextDom
  have power0_1 : (env "f" * t)^(m + (1)) = (env "f" * t)^m * (env "f" * t)^1 := by
    exact (congrArg (fun exponent : ℤ => (env "f" * t)^exponent)
      (show (m + (1)) = m+(1:ℕ) by omega)).trans (zpow_add_int (env "f" * t) m 1 dom0)
  try simp only [power0_1]
  generalize (env "f" * t)^m = W0
  have dom1 : (env "d" + (env "e" * (t^2))) ≠ 0 ∨ 0 ≤ q := by nextDom
  have power1_1 : (env "d" + (env "e" * (t^2)))^(q + (1)) = (env "d" + (env "e" * (t^2)))^q * (env "d" + (env "e" * (t^2)))^1 := by
    exact (congrArg (fun exponent : ℤ => (env "d" + (env "e" * (t^2)))^exponent)
      (show (q + (1)) = q+(1:ℕ) by omega)).trans (zpow_add_int (env "d" + (env "e" * (t^2))) q 1 dom1)
  try simp only [power1_1]
  generalize (env "d" + (env "e" * (t^2)))^q = W1
  have dom2 : (env "a" + (env "b" * (Real.arctan (env "c" * t)))) ≠ 0 ∨ 0 ≤ (p + (-1)) := by nextDom
  have power2_1 : (env "a" + (env "b" * (Real.arctan (env "c" * t))))^p = (env "a" + (env "b" * (Real.arctan (env "c" * t))))^(p + (-1)) * (env "a" + (env "b" * (Real.arctan (env "c" * t))))^1 := by
    exact (congrArg (fun exponent : ℤ => (env "a" + (env "b" * (Real.arctan (env "c" * t))))^exponent)
      (show p = (p + (-1))+(1:ℕ) by omega)).trans (zpow_add_int (env "a" + (env "b" * (Real.arctan (env "c" * t)))) (p + (-1)) 1 dom2)
  try simp only [power2_1]
  generalize (env "a" + (env "b" * (Real.arctan (env "c" * t))))^(p + (-1)) = W2
  field_simp [*]
  grobner

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 5.3.4 #73: raising `m` by 1 and lowering `p` by 1. -/
theorem rubi05_03_04Rule081XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (atc : ArctanDerivativeLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule081XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate.conditions
      rubi05_03_04Rule081XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate.body rubi05_03_04Rule081XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate.result
      rubi05_03_04Rule081XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi05_03_04Rule081XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨he1, he2, ho1, hn1, ⟨hn2, hn3⟩, hn4⟩ := hcs
  subst he1
  have ho1n := oc.ne _ _ ho1
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (c * x) ^ 2 = 0 ∨ P.powDefined (1 + (c * x) ^ 2) (-1) :=
    hbc.mono fun x h => Or.inl (atc.ne _ h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbci0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbci.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.arctan (c * x)) (p + (-1)) :=
    hbd.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (d + c ^ 2 * d * x ^ 2) (q + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => f * v) hd1.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => d + c ^ 2 * d * v ^ 2) hd3.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.arctan (c * v)) hbd.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * v) (atc.arctan _ hbc.self_of_nhds)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.arctan (c * t)) (p + (-1)) = P.pow (a + b * I.arctan (c * t)) p /
    (a + b * I.arctan (c * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbd0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbd0)).symm
  have hp2 : P.pow (d + c ^ 2 * d * t ^ 2) (q + 1) = P.pow (d + c ^ 2 * d * t ^ 2) q *
    (d + c ^ 2 * d * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (f * t) (m + 1) = P.pow (f * t) m * (f * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hbd hbci hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + b * I.arctan (c * t)) (p + (-1)) = W1 at *
  generalize P.pow (d + c ^ 2 * d * t ^ 2) (q + 1) = W2 at *
  generalize P.pow (a + b * I.arctan (c * t)) p = W3 at *
  generalize P.pow (d + c ^ 2 * d * t ^ 2) q = W4 at *
  generalize P.pow (f * t) (m + 1) = W5 at *
  generalize I.arctan (c * t) = z1 at *
  generalize P.pow (f * t) m = W6 at *
  have hfa1 : d + c ^ 2 * d * t ^ 2 = d * (1 + c ^ 2 * t ^ 2) := by ring
  have hfa2 : 1 + (c * t) ^ 2 = 1 + c ^ 2 * t ^ 2 := by ring
  simp only [hfa1, hfa2] at *
  generalize hzW : 1 + c ^ 2 * t ^ 2 = zW at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz4 : a + b * z1 = z4 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz4
  grind

theorem rubi05_03_04Rule081XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate_holds_real : rubi05_03_04Rule081XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi05_03_04Rule081XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real ArctanDerivativeLaws.real StrictOrderLaws.real

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi05_03_04Rule080XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) (ac : ArctanDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule080XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReduction.conditions rubi05_03_04Rule080XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReduction.body rubi05_03_04Rule080XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReduction.result rubi05_03_04Rule080XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReduction.integrals := by
  refine L.reduction_holds (derivative% rubi05_03_04Rule080XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi05_03_04Rule080XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "q" = q, env "a" = a,
      env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨rfl, hq1, Ho1, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain rfl : m = (-1) * 2 * (q + 1) := by linear_combination hq1
  obtain ⟨⟨H8, H9⟩, ⟨H10, H11⟩, H12⟩ := hF
  have hp1 := L.shift (v := d + c ^ 2 * d * x ^ 2) (e := q + 1) (r := P.pow (d + c ^ 2 * d
      * x ^ 2) q * (d + c ^ 2 * d * x ^ 2)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * I.arctan (c * x)⁻¹) (e := p + 1) (r := P.pow (a + b
      * I.arctan (c * x)⁻¹) p * (a + b * I.arctan (c * x)⁻¹)) 1 1 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := f * x) (e := ((-1) * 2 * (q + 1)) + -1) (r := P.pow (f * x) ((-1) * 2
      * (q + 1)) * (f * x)⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := d + c ^ 2 * d * x ^ 2) (e := q + 1 + -1) (r := P.pow (d + c ^ 2 * d
      * x ^ 2) q) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.shift (v := a + b * I.arctan (c * x)⁻¹) (e := p + 1 + -1) (r := P.pow (a + b
      * I.arctan (c * x)⁻¹) p) 1 0 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.shift (v := f * x) (e := ((-1) * 2 * (q + 1)) + -1 * 1) (r := P.pow (f * x) ((-1)
      * 2 * (q + 1)) * (f * x)⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hn1 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : b * c * d * (p + 1) ≠ 0 := by
    rw [show b * c * d * (p + 1) = b * c * d * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H6) (H7)) (H3)) (hn1)
  have hn3 : b * c * (p + 1) ≠ 0 := by
    rw [show b * c * (p + 1) = b * c * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H6) (H7)) (hn1)
  refine ⟨⟨⟨hp6.1, H9⟩, ⟨H10, H11⟩, hp2.1⟩, ⟨⟨⟨⟨⟨H8, hp1.1⟩, ⟨H10, H11⟩, hp2.1⟩, hn2⟩, hn3⟩,
      fun _ => FunctionHasDerivativeAt.arctan ac H11 rfl⟩, ?_⟩
  have hn4 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by linear_combination f * h)
  have hx1 : 1 + (c * x)⁻¹ ^ 2 ≠ 0 := (ac.ne _ H11)
  have hn5 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.arctan (c * x)⁻¹ = X1 at *
  generalize P.pow (d + c ^ 2 * d * x ^ 2) q = X2 at *
  generalize P.pow (a + b * X1) p = X3 at *
  generalize P.pow (f * x) ((-1) * 2 * (q + 1)) = X4 at *
  generalize eD1 : 1 + (c * x)⁻¹ ^ 2 = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi05_03_04Rule080XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule080XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReduction.heads rubi05_03_04Rule080XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule080XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReduction.heads], fun E _ =>
    rubi05_03_04Rule080XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (NatCombinationOfPositiveDifferencesNonzeroLaw.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi05_03_04Rule080XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule080XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReduction.heads rubi05_03_04Rule080XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule080XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReduction.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi05_03_04Rule080XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (NatCombinationOfPositiveDifferencesNonzeroLaw.complex_away_from_log_cut E) (ArctanDerivativeLaws.complex_away_from_log_cut E)

end

end OSR.Rubi
