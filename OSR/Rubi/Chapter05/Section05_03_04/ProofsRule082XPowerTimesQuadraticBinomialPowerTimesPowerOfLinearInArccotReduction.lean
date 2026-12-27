module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Toolkit.ExpressionAbbreviations
import Mathlib.Data.String.Basic
import OSR.IntegrationFindings
import OSR.SymbolicDerivative.OneIntegral
import OSR.SymbolicDerivative.RealLaws
import OSR.Toolkit.IntegerPowerSteps
import OSR.Toolkit.Syntax

@[expose] public section
noncomputable section

/-! # Rubi section 5.3.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi05_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReduction with non-degeneracy conditions (numerically checked) -/
def rubi05_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionNondegenerate : CalculusRule where
  id := "integration.rubi05_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionNondegenerate"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:74"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "p")) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "q", "p"]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 3)) (.int 0),
    .gt (.var "p") (.int 0),
    .ne (.var "m") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 15618
  description := "RUBI 5.3.4 #74"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:74" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#74"

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology

set_option maxHeartbeats 1750000 in
theorem rubi05_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionNondegenerate_holds_real_integer_exponents : rubi05_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionNondegenerate.Holds .real := by
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.real rubi05_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionNondegenerate.body (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (rubi05_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionNondegenerate.integrals[0]!).2 (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "p")) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | m
  · have h := hF.self_of_nhds
    simp [rubi05_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionNondegenerate, FieldInterpretation.real, Defined, eval, hm] at h
  have em := (intValue?_eq_some_iff _ _).mp hm
  rcases hp : intValue? (env "p") with _ | p
  · have h := hF.self_of_nhds
    simp [rubi05_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionNondegenerate, FieldInterpretation.real, Defined, eval, hp] at h
  have ep := (intValue?_eq_some_iff _ _).mp hp
  rcases hq : intValue? (env "q") with _ | q
  · have h := hF.self_of_nhds
    simp [rubi05_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionNondegenerate, FieldInterpretation.real, Defined, eval, hq] at h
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
  have guard0 := hcs (rubi05_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionNondegenerate.conditions[0]!) (by simp [rubi05_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionNondegenerate])
  norm_num [rubi05_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, ep, eq, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15, idx16] at guard0
  have guard1 := hcs (rubi05_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionNondegenerate.conditions[1]!) (by simp [rubi05_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionNondegenerate])
  norm_num [rubi05_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, ep, eq, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15, idx16] at guard1
  have guard2 := hcs (rubi05_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionNondegenerate.conditions[2]!) (by simp [rubi05_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionNondegenerate])
  norm_num [rubi05_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, ep, eq, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15, idx16] at guard2
  have bound2 : 0 < p := by nextBound guard2
  have guard3 := hcs (rubi05_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionNondegenerate.conditions[3]!) (by simp [rubi05_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionNondegenerate])
  norm_num [rubi05_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, ep, eq, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15, idx16] at guard3
  have guard4 := hcs (rubi05_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionNondegenerate.conditions[4]!) (by simp [rubi05_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionNondegenerate])
  norm_num [rubi05_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, ep, eq, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15, idx16] at guard4
  have intGuard1 : (m + 2*q + 3 : ℤ) = 0 := by exact_mod_cast guard1
  have intGuard3 : (m : ℤ) ≠ -1 := by exact_mod_cast guard3
  have invDenom : 1+(t⁻¹*(env "c")⁻¹)^2 ≠ 0 := by positivity
  have h0 := hF.self_of_nhds
  norm_num [rubi05_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionNondegenerate, Defined, eval, FieldInterpretation.real, em, ep, eq, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15, idx16] at h0
  have denomin : 1 + (env "c" * t)^2 ≠ 0 := by positivity
  have denomin' : 1 + (env "c")^2 * t^2 ≠ 0 := by positivity
  have denomInv : 1 + ((env "c" * t)⁻¹)^2 ≠ 0 := by positivity
  have factorQ : (env "d" + env "e"*t^2) = env "d"*(1+(env "c"*t)^2) := by rw [guard0]; ring
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rubi05_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionNondegenerate, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, DerivativeLaws.real, FieldInterpretation.real, em, ep, eq, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15, idx16]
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
  have dom2 : (env "a" + (env "b" * (Real.arctan (t⁻¹ * (env "c")⁻¹)))) ≠ 0 ∨ 0 ≤ (p + (-1)) := by nextDom
  have power2_1 : (env "a" + (env "b" * (Real.arctan (t⁻¹ * (env "c")⁻¹))))^p = (env "a" + (env "b" * (Real.arctan (t⁻¹ * (env "c")⁻¹))))^(p + (-1)) * (env "a" + (env "b" * (Real.arctan (t⁻¹ * (env "c")⁻¹))))^1 := by
    exact (congrArg (fun exponent : ℤ => (env "a" + (env "b" * (Real.arctan (t⁻¹ * (env "c")⁻¹))))^exponent)
      (show p = (p + (-1))+(1:ℕ) by omega)).trans (zpow_add_int (env "a" + (env "b" * (Real.arctan (t⁻¹ * (env "c")⁻¹)))) (p + (-1)) 1 dom2)
  try simp only [power2_1]
  generalize (env "a" + (env "b" * (Real.arctan (t⁻¹ * (env "c")⁻¹))))^(p + (-1)) = W2
  field_simp [*]
  grobner

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 5.3.4 #74: raising `m` by 1 and lowering `p` by 1. -/
theorem rubi05_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (atc : ArctanDerivativeLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionNondegenerate.conditions
      rubi05_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionNondegenerate.body rubi05_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionNondegenerate.result
      rubi05_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi05_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, ⟨hbc, hbd⟩, hbe⟩ := hF
  obtain ⟨he1, he2, ho1, hn1, ⟨hn2, hn3⟩, hn4⟩ := hcs
  subst he1
  have ho1n := oc.ne _ _ ho1
  have hbdi : ∀ᶠ x in 𝓝 t, ¬1 + (c * x)⁻¹ ^ 2 = 0 ∨ P.powDefined (1 + (c * x)⁻¹ ^ 2) (-1) :=
    hbd.mono fun x h => Or.inl (atc.ne _ h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  obtain ⟨hbca0, hbcb0⟩ :=
    hbc.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hbdi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbdi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.arctan ((c * x)⁻¹)) (p + (-1)) :=
    hbe.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (d + c ^ 2 * d * x ^ 2) (q + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => f * v) hd1.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => d + c ^ 2 * d * v ^ 2) hd3.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.arctan ((c * v)⁻¹)) hbe.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => (c * v)⁻¹) (atc.arctan _ hbd.self_of_nhds)
    (((hasDerivAt_id' t).const_mul _).fun_inv (by grind))).const_mul _).const_add _))).mul_const
    _).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.arctan ((c * t)⁻¹)) (p + (-1)) = P.pow (a + b * I.arctan ((c * t)⁻¹))
    p / (a + b * I.arctan ((c * t)⁻¹)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbe0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbe0)).symm
  have hp2 : P.pow (d + c ^ 2 * d * t ^ 2) (q + 1) = P.pow (d + c ^ 2 * d * t ^ 2) q *
    (d + c ^ 2 * d * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (f * t) (m + 1) = P.pow (f * t) m * (f * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hbd hbe hbdi hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + b * I.arctan ((c * t)⁻¹)) (p + (-1)) = W1 at *
  generalize P.pow (a + b * I.arctan ((c * t)⁻¹)) p = W2 at *
  generalize P.pow (d + c ^ 2 * d * t ^ 2) (q + 1) = W3 at *
  generalize P.pow (d + c ^ 2 * d * t ^ 2) q = W4 at *
  generalize P.pow (f * t) (m + 1) = W5 at *
  generalize I.arctan ((c * t)⁻¹) = z1 at *
  generalize P.pow (f * t) m = W6 at *
  have hfa1 : 1 + (c * t)⁻¹ ^ 2 = (1 + c ^ 2 * t ^ 2) * ((c * t) ^ 2)⁻¹ := by field_simp <;> ring
  have hfa2 : d + c ^ 2 * d * t ^ 2 = d * (1 + c ^ 2 * t ^ 2) := by ring
  simp only [hfa1, hfa2] at *
  have hzW0 : 1 + c ^ 2 * t ^ 2 ≠ 0 := left_ne_zero_of_mul hbdi0
  generalize hzW : 1 + c ^ 2 * t ^ 2 = zW at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz7 : a + b * z1 = z7 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz7
  grind

theorem rubi05_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionNondegenerate_holds_real : rubi05_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionNondegenerate.HoldsForAllExponents .real :=
  rubi05_03_04Rule082XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real ArctanDerivativeLaws.real StrictOrderLaws.real

end

end OSR.Rubi
