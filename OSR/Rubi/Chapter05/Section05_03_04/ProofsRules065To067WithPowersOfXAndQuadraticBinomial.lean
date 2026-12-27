module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_04.StatedRules053To068WithPowersOfXAndQuadraticBinomial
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

/-- integration.rubi05_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi05_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi05_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:59"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "p")) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))))]
  independent := ["a", "b", "c", "d", "e", "q", "p"]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .gt (.var "p") (.int 0),
    .ne (.var "q") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "q") (.int 1))) (.int 0)]
  priority := 9634
  description := "RUBI 5.3.4 #59"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:59" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#59"

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology

set_option maxHeartbeats 1750000 in
theorem rubi05_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate_holds_real_integer_exponents : rubi05_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate.Holds .real := by
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.real rubi05_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate.body (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (rubi05_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate.integrals[0]!).2 (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "p")) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hp : intValue? (env "p") with _ | p
  · have h := hF.self_of_nhds
    simp [rubi05_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate, FieldInterpretation.real, Defined, eval, hp] at h
  have ep := (intValue?_eq_some_iff _ _).mp hp
  rcases hq : intValue? (env "q") with _ | q
  · have h := hF.self_of_nhds
    simp [rubi05_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate, FieldInterpretation.real, Defined, eval, hq] at h
  have eq := (intValue?_eq_some_iff _ _).mp hq
  have idx0 : intValue? ((((q:ℝ) + 1) + -1) : ℝ) = some (q) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx1 : intValue? (((p:ℝ) + (-1*1)) : ℝ) = some (p - 1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx2 : intValue? (((p:ℝ) + -1) : ℝ) = some (p - 1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx3 : intValue? (((q:ℝ) + 1) : ℝ) = some (q + 1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx4 : intValue? ((-1 + -1) : ℝ) = some (-2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx5 : intValue? ((2 + -1) : ℝ) = some (1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx6 : intValue? ((p:ℝ) : ℝ) = some (p) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx7 : intValue? ((q:ℝ) : ℝ) = some (q) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx8 : intValue? (-1 : ℝ) = some (-1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx9 : intValue? (-2 : ℝ) = some (-2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx10 : intValue? (0 : ℝ) = some (0) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx11 : intValue? (1 : ℝ) = some (1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx12 : intValue? (2 : ℝ) = some (2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx13 : intValue? (3 : ℝ) = some (3) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  nextNorm at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10 idx11 idx12 idx13
  nextSub at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10 idx11 idx12 idx13
  have guard0 := hcs (rubi05_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate.conditions[0]!) (by simp [rubi05_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate])
  norm_num [rubi05_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, ep, eq, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13] at guard0
  have guard1 := hcs (rubi05_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate.conditions[1]!) (by simp [rubi05_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate])
  norm_num [rubi05_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, ep, eq, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13] at guard1
  have bound1 : 0 < p := by nextBound guard1
  have guard2 := hcs (rubi05_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate.conditions[2]!) (by simp [rubi05_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate])
  norm_num [rubi05_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, ep, eq, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13] at guard2
  have guard3 := hcs (rubi05_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate.conditions[3]!) (by simp [rubi05_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate])
  norm_num [rubi05_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, ep, eq, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13] at guard3
  have intGuard2 : (q : ℤ) ≠ -1 := by exact_mod_cast guard2
  have h0 := hF.self_of_nhds
  norm_num [rubi05_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, ep, eq, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13] at h0
  have denomin : 1 + (env "c" * t)^2 ≠ 0 := by positivity
  have denomin' : 1 + (env "c")^2 * t^2 ≠ 0 := by positivity
  have denomInv : 1 + ((env "c" * t)⁻¹)^2 ≠ 0 := by positivity
  have factorQ : (env "d" + env "e"*t^2) = env "d"*(1+(env "c"*t)^2) := by rw [guard0]; ring
  repeat' casesm* _ ∧ _
  have c_nonzero : env "c" ≠ 0 := by
    intro hc
    rw [hc] at guard0
    simp at guard0
    contradiction
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rubi05_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, DerivativeLaws.real, FieldInterpretation.real, ep, eq, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13]
  all_goals try solve | grind -ring (splits := 5)
  have dom0 : (env "d" + (env "e" * (t^2))) ≠ 0 ∨ 0 ≤ q := by nextDom
  have power0_1 : (env "d" + (env "e" * (t^2)))^(q + (1)) = (env "d" + (env "e" * (t^2)))^q * (env "d" + (env "e" * (t^2)))^1 := by
    exact (congrArg (fun exponent : ℤ => (env "d" + (env "e" * (t^2)))^exponent)
      (show (q + (1)) = q+(1:ℕ) by omega)).trans (zpow_add_int (env "d" + (env "e" * (t^2))) q 1 dom0)
  try simp only [power0_1]
  generalize (env "d" + (env "e" * (t^2)))^q = W0
  have dom1 : (env "a" + (env "b" * (Real.arctan (env "c" * t)))) ≠ 0 ∨ 0 ≤ (p + (-1)) := by nextDom
  have power1_1 : (env "a" + (env "b" * (Real.arctan (env "c" * t))))^p = (env "a" + (env "b" * (Real.arctan (env "c" * t))))^(p + (-1)) * (env "a" + (env "b" * (Real.arctan (env "c" * t))))^1 := by
    exact (congrArg (fun exponent : ℤ => (env "a" + (env "b" * (Real.arctan (env "c" * t))))^exponent)
      (show p = (p + (-1))+(1:ℕ) by omega)).trans (zpow_add_int (env "a" + (env "b" * (Real.arctan (env "c" * t)))) (p + (-1)) 1 dom1)
  try simp only [power1_1]
  generalize (env "a" + (env "b" * (Real.arctan (env "c" * t))))^(p + (-1)) = W1
  field_simp [*]
  grobner

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 5.3.4 #59: lowering `p` by 1. -/
theorem rubi05_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (atc : ArctanDerivativeLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate.conditions
      rubi05_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate.body rubi05_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate.result
      rubi05_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi05_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env
    "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨he1, ho1, hn1, hn2, hn3⟩ := hcs
  subst he1
  have ho1n := oc.ne _ _ ho1
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (c * x) ^ 2 = 0 ∨ P.powDefined (1 + (c * x) ^ 2) (-1) :=
    hbb.mono fun x h => Or.inl (atc.ne _ h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.arctan (c * x)) (p + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + c ^ 2 * d * x ^ 2) (q + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬(c ^ 2 * d) = 0 := by grind
  have hg2 : ¬c = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => d + c ^ 2 * d * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.arctan (c * v)) hbc.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * v) (atc.arctan _ hbb.self_of_nhds)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.arctan (c * t)) (p + (-1)) = P.pow (a + b * I.arctan (c * t)) p /
    (a + b * I.arctan (c * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbc0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp2 : P.pow (d + c ^ 2 * d * t ^ 2) (q + 1) = P.pow (d + c ^ 2 * d * t ^ 2) q *
    (d + c ^ 2 * d * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hbbi hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * I.arctan (c * t)) (p + (-1)) = W1 at *
  generalize P.pow (d + c ^ 2 * d * t ^ 2) (q + 1) = W2 at *
  generalize P.pow (a + b * I.arctan (c * t)) p = W3 at *
  generalize P.pow (d + c ^ 2 * d * t ^ 2) q = W4 at *
  generalize I.arctan (c * t) = z1 at *
  have hfa1 : d + c ^ 2 * d * t ^ 2 = d * (1 + c ^ 2 * t ^ 2) := by ring
  have hfa2 : 1 + (c * t) ^ 2 = 1 + c ^ 2 * t ^ 2 := by ring
  simp only [hfa1, hfa2] at *
  generalize hzW : 1 + c ^ 2 * t ^ 2 = zW at *
  have hfd_d : d ≠ 0 := by grind
  generalize hz3 : a + b * z1 = z3 at *
  generalize hw1 : q + 1 = w1 at *
  field_simp
  subst hw1 hz3
  grind

theorem rubi05_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate_holds_real : rubi05_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi05_03_04Rule067XTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real ArctanDerivativeLaws.real StrictOrderLaws.real

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 5.3.4 #57: rewriting as another integral. -/
theorem rubi05_03_04Rule065XPowerTimesLinearInArctanOverQuadraticBinomialRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (atc : ArctanDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule065XPowerTimesLinearInArctanOverQuadraticBinomialRewriting.conditions
      rubi05_03_04Rule065XPowerTimesLinearInArctanOverQuadraticBinomialRewriting.body rubi05_03_04Rule065XPowerTimesLinearInArctanOverQuadraticBinomialRewriting.result
      rubi05_03_04Rule065XPowerTimesLinearInArctanOverQuadraticBinomialRewriting.integrals := by
  intro env hcs t hF
  simp [rubi05_03_04Rule065XPowerTimesLinearInArctanOverQuadraticBinomialRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hi1, -⟩ := hcs
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (c * x) ^ 2 = 0 ∨ P.powDefined (1 + (c * x) ^ 2) (-1) :=
    hbb.mono fun x h => Or.inl (atc.ne _ h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbc.self_of_nhds
  have hbbi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbi.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc hbbi h1
  generalize I.arctan (c * t) = z1 at *
  generalize P.pow t m = W1 at *
  have hfa1 : 1 + (c * t) ^ 2 = 1 + c ^ 2 * t ^ 2 := by ring
  simp only [hfa1] at *
  generalize hzW : 1 + c ^ 2 * t ^ 2 = zW at *
  generalize hz3 : d + e * t ^ 2 = z3 at *
  field_simp

omit [CharZero 𝕜] in
/-- 5.3.4 #58: rewriting as another integral. -/
theorem rubi05_03_04Rule066XPowerTimesLinearInArccotOverQuadraticBinomialRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (atc : ArctanDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule066XPowerTimesLinearInArccotOverQuadraticBinomialRewriting.conditions
      rubi05_03_04Rule066XPowerTimesLinearInArccotOverQuadraticBinomialRewriting.body rubi05_03_04Rule066XPowerTimesLinearInArccotOverQuadraticBinomialRewriting.result
      rubi05_03_04Rule066XPowerTimesLinearInArccotOverQuadraticBinomialRewriting.integrals := by
  intro env hcs t hF
  simp [rubi05_03_04Rule066XPowerTimesLinearInArccotOverQuadraticBinomialRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb, hbc⟩, hbd⟩ := hF
  obtain ⟨hi1, -⟩ := hcs
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (c * x)⁻¹ ^ 2 = 0 ∨ P.powDefined (1 + (c * x)⁻¹ ^ 2) (-1) :=
    hbc.mono fun x h => Or.inl (atc.ne _ h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  obtain ⟨hbba0, hbbb0⟩ :=
    hbb.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbd0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbd.self_of_nhds
  have hbci0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbci.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc hbd hbci h1
  generalize I.arctan ((c * t)⁻¹) = z1 at *
  generalize P.pow t m = W1 at *
  have hfa1 : 1 + (c * t)⁻¹ ^ 2 = (1 + c ^ 2 * t ^ 2) * ((c * t) ^ 2)⁻¹ := by field_simp <;> ring
  simp only [hfa1] at *
  have hzW0 : 1 + c ^ 2 * t ^ 2 ≠ 0 := left_ne_zero_of_mul hbci0
  generalize hzW : 1 + c ^ 2 * t ^ 2 = zW at *
  generalize hz6 : d + e * t ^ 2 = z6 at *
  field_simp

end

end OSR.Rubi
