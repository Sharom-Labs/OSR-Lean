module

public import OSR.FractionalPower.HalfPowers
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter05.Section05_03_04.StatedRules034To052WithPowersOfQuadraticBinomial
import Mathlib.Data.String.Basic
import OSR.FractionalPower.Functions
import OSR.IntegrationFindings
import OSR.SymbolicDerivative.RealLaws
import OSR.SymbolicDerivative.TwoIntegrals
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowerSteps
import OSR.Toolkit.NonzeroLinears
import OSR.Toolkit.Syntax

@[expose] public section
noncomputable section

/-! # Rubi section 5.3.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi05_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi05_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi05_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:31"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p")))
  result := (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "p")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 4) (.var "c")) (.var "d")) (.pow (.app2 .add (.var "q") (.int 1)) (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.var "q") (.int 1))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 3)) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.var "p")) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.int 4) (.pow (.app2 .add (.var "q") (.int 1)) (.int 2))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p")))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 2))))))]
  independent := ["a", "b", "c", "d", "e", "p", "q"]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .gt (.int (-1)) (.var "q"),
    .gt (.var "p") (.int 1),
    .ne (.var "q") (.app2 .mul (.int (-3)) (.pow (.int 2) (.int (-1)))),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 4) (.var "c")) (.var "d")) (.pow (.app2 .add (.var "q") (.int 1)) (.int 2))) (.int 0)]
  priority := 9629
  description := "RUBI 5.3.4 #31"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:31" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#31"

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology

set_option maxHeartbeats 1750000 in
theorem rubi05_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate_holds_real_integer_exponents : rubi05_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate.Holds .real := by
  refine two_integral_reduction_holds_on_open DerivativeLaws.real rubi05_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate.body (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "p")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 4) (.var "c")) (.var "d")) (.pow (.app2 .add (.var "q") (.int 1)) (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.var "q") (.int 1))) (.int (-1))))) (rubi05_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate.integrals[0]!).2 (rubi05_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate.integrals[1]!).2 (.app2 .mul (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 3)) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.var "p")) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.int 4) (.pow (.app2 .add (.var "q") (.int 1)) (.int 2))) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hp : intValue? (env "p") with _ | p
  · have h := hF.self_of_nhds
    simp [rubi05_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate, FieldInterpretation.real, Defined, eval, hp] at h
  have ep := (intValue?_eq_some_iff _ _).mp hp
  rcases hq : intValue? (env "q") with _ | q
  · have h := hF.self_of_nhds
    simp [rubi05_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate, FieldInterpretation.real, Defined, eval, hq] at h
  have eq := (intValue?_eq_some_iff _ _).mp hq
  have idx0 : intValue? ((((p:ℝ) + (-1*1)) + -1) : ℝ) = some (p - 2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx1 : intValue? ((((q:ℝ) + 1) + -1) : ℝ) = some (q) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx2 : intValue? (((p:ℝ) + (-1*1)) : ℝ) = some (p - 1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx3 : intValue? (((p:ℝ) + (-1*2)) : ℝ) = some (p - 2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx4 : intValue? (((p:ℝ) + -1) : ℝ) = some (p - 1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx5 : intValue? (((q:ℝ) + 1) : ℝ) = some (q + 1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx6 : intValue? ((-1 + -1) : ℝ) = some (-2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx7 : intValue? ((2 + -1) : ℝ) = some (1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx8 : intValue? ((p:ℝ) : ℝ) = some (p) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx9 : intValue? ((q:ℝ) : ℝ) = some (q) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx10 : intValue? (-1 : ℝ) = some (-1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx11 : intValue? (-2 : ℝ) = some (-2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx12 : intValue? (0 : ℝ) = some (0) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx13 : intValue? (1 : ℝ) = some (1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx14 : intValue? (2 : ℝ) = some (2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx15 : intValue? (3 : ℝ) = some (3) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  nextNorm at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10 idx11 idx12 idx13 idx14 idx15
  nextSub at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10 idx11 idx12 idx13 idx14 idx15
  have guard0 := hcs (rubi05_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate.conditions[0]!) (by simp [rubi05_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate])
  norm_num [rubi05_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, ep, eq, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15] at guard0
  have guard1 := hcs (rubi05_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate.conditions[1]!) (by simp [rubi05_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate])
  norm_num [rubi05_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, ep, eq, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15] at guard1
  have bound1 : q < -1 := by nextBound guard1
  have guard2 := hcs (rubi05_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate.conditions[2]!) (by simp [rubi05_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate])
  norm_num [rubi05_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, ep, eq, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15] at guard2
  have bound2 : 1 < p := by nextBound guard2
  have guard3 := hcs (rubi05_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate.conditions[3]!) (by simp [rubi05_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate])
  norm_num [rubi05_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, ep, eq, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15] at guard3
  have guard4 := hcs (rubi05_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate.conditions[4]!) (by simp [rubi05_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate])
  norm_num [rubi05_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, ep, eq, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15] at guard4
  have h0 := hF.self_of_nhds
  norm_num [rubi05_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, ep, eq, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15] at h0
  have denomin : 1 + (env "c" * t)^2 ≠ 0 := by positivity
  have denomin' : 1 + (env "c")^2 * t^2 ≠ 0 := by positivity
  have denomInv : 1 + ((env "c" * t)⁻¹)^2 ≠ 0 := by positivity
  have factorQ : (env "d" + env "e"*t^2) = env "d"*(1+(env "c"*t)^2) := by rw [guard0]; ring
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rubi05_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, DerivativeLaws.real, FieldInterpretation.real, ep, eq, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15]
  all_goals try solve | grind -ring (splits := 5)
  have dom0 : (env "d" + (env "e" * (t^2))) ≠ 0 ∨ 0 ≤ q := by nextDom
  have power0_1 : (env "d" + (env "e" * (t^2)))^(q + (1)) = (env "d" + (env "e" * (t^2)))^q * (env "d" + (env "e" * (t^2)))^1 := by
    exact (congrArg (fun exponent : ℤ => (env "d" + (env "e" * (t^2)))^exponent)
      (show (q + (1)) = q+(1:ℕ) by omega)).trans (zpow_add_int (env "d" + (env "e" * (t^2))) q 1 dom0)
  try simp only [power0_1]
  generalize (env "d" + (env "e" * (t^2)))^q = W0
  have dom1 : (env "a" + (env "b" * (Real.arctan (env "c" * t)))) ≠ 0 ∨ 0 ≤ (p + (-2)) := by nextDom
  have power1_1 : (env "a" + (env "b" * (Real.arctan (env "c" * t))))^(p + (-1)) = (env "a" + (env "b" * (Real.arctan (env "c" * t))))^(p + (-2)) * (env "a" + (env "b" * (Real.arctan (env "c" * t))))^1 := by
    exact (congrArg (fun exponent : ℤ => (env "a" + (env "b" * (Real.arctan (env "c" * t))))^exponent)
      (show (p + (-1)) = (p + (-2))+(1:ℕ) by omega)).trans (zpow_add_int (env "a" + (env "b" * (Real.arctan (env "c" * t)))) (p + (-2)) 1 dom1)
  have power1_2 : (env "a" + (env "b" * (Real.arctan (env "c" * t))))^p = (env "a" + (env "b" * (Real.arctan (env "c" * t))))^(p + (-2)) * (env "a" + (env "b" * (Real.arctan (env "c" * t))))^2 := by
    exact (congrArg (fun exponent : ℤ => (env "a" + (env "b" * (Real.arctan (env "c" * t))))^exponent)
      (show p = (p + (-2))+(2:ℕ) by omega)).trans (zpow_add_int (env "a" + (env "b" * (Real.arctan (env "c" * t)))) (p + (-2)) 2 dom1)
  try simp only [power1_1, power1_2]
  generalize (env "a" + (env "b" * (Real.arctan (env "c" * t))))^(p + (-2)) = W1
  field_simp [*]
  grobner

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 5.3.4 #30: lowering `p` by 2. -/
theorem rubi05_03_04Rule036PowerOfLinearInArccotOverQuadraticBinomialToThreeHalvesReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (hp : HalfIntegerPowerLaws I P) (ic : InverseFunctionDerivativeLaws I) (atc : ArctanDerivativeLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule036PowerOfLinearInArccotOverQuadraticBinomialToThreeHalvesReduction.conditions
      rubi05_03_04Rule036PowerOfLinearInArccotOverQuadraticBinomialToThreeHalvesReduction.body rubi05_03_04Rule036PowerOfLinearInArccotOverQuadraticBinomialToThreeHalvesReduction.result
      rubi05_03_04Rule036PowerOfLinearInArccotOverQuadraticBinomialToThreeHalvesReduction.integrals := by
  intro env hcs t hF
  simp [rubi05_03_04Rule036PowerOfLinearInArccotOverQuadraticBinomialToThreeHalvesReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  simp only [Toolkit.not_exists_toInt_three_halves I, false_or] at *
  simp only [hp.pow_three, hp.def_three, Filter.eventually_and] at *
  obtain ⟨⟨⟨hba, hbb⟩, hbc⟩, ⟨hbd, hbe⟩, hbf⟩ := hF
  obtain ⟨he1, hl1⟩ := hcs
  subst he1
  have hl1 := ord.1 _ hl1
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (c * x)⁻¹ ^ 2 = 0 ∨ P.powDefined (1 + (c * x)⁻¹ ^ 2) (-1) :=
    hbb.mono fun x h => Or.inl (atc.ne _ h)
  obtain ⟨hbaa0, hbab0⟩ :=
    hba.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd2 := ic.root_sq _ hbd.self_of_nhds
  have hbe0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbe.self_of_nhds
  have hbf0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbf.self_of_nhds
  have hbbi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.arctan ((c * x)⁻¹)) (p + (-2)) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.arctan ((c * x)⁻¹)) (p + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, (¬c = 0 ∧ ¬d = 0) ∧ ¬I.root (d + (c ^ 2 * d) * x ^ 2) 2 = 0 ∨
    P.powDefined (c * d * I.root (d + c ^ 2 * d * x ^ 2) 2) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbe, hbf, hbbi] with x hba hbb hbc hbd hbe hbf hbbi
    have hba0 := hba.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbc0 := K.ne_zero _ _ hbc
    have hbe0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbe
    have hbf0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbf
    have hbf1 : I.root (d + c ^ 2 * d * x ^ 2) 2 ≠ 0 := fun h => hbf0 (by rw [h]; simp)
    have hbbi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbi
    exact Or.inl (by grind)
  have hdi2 : ∀ᶠ x in 𝓝 t, ¬d = 0 ∧ ¬I.root (d + (c ^ 2 * d) * x ^ 2) 2 = 0 ∨ P.powDefined
    (d * I.root (d + c ^ 2 * d * x ^ 2) 2) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbe, hbf, hbbi] with x hba hbb hbc hbd hbe hbf hbbi
    have hba0 := hba.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbc0 := K.ne_zero _ _ hbc
    have hbe0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbe
    have hbf0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbf
    have hbf1 : I.root (d + c ^ 2 * d * x ^ 2) 2 ≠ 0 := fun h => hbf0 (by rw [h]; simp)
    have hbbi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbi
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => a + b * I.arctan ((c * v)⁻¹)) hd2.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => (c * v)⁻¹) (atc.arctan _ hbb.self_of_nhds)
    (((hasDerivAt_id' t).const_mul _).fun_inv (by grind))).const_mul _).const_add _)).const_mul
    _).fun_mul (((hasDerivAt_fun_comp (f := fun v => d + c ^ 2 * d * v ^ 2) (ic.root _ hbd.self_of_nhds hbe0)
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).const_mul _).fun_inv
    (by grind))).fun_neg).fun_add (((hasDerivAt_id' t).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.arctan ((c * v)⁻¹)) hbc.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => (c * v)⁻¹) (atc.arctan _ hbb.self_of_nhds)
    (((hasDerivAt_id' t).const_mul _).fun_inv (by grind))).const_mul _).const_add _))).fun_mul
    (((hasDerivAt_fun_comp (f := fun v => d + c ^ 2 * d * v ^ 2) (ic.root _ hbd.self_of_nhds hbe0)
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).const_mul _).fun_inv
    (by grind)))).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.arctan ((c * t)⁻¹)) (p + (-1)) = P.pow (a + b * I.arctan ((c * t)⁻¹))
    p / (a + b * I.arctan ((c * t)⁻¹)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbc0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp2 : P.pow (a + b * I.arctan ((c * t)⁻¹)) (p + (-2)) = P.pow (a + b * I.arctan ((c * t)⁻¹))
    p / (a + b * I.arctan ((c * t)⁻¹)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbc0 p (p + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hbe hbf hbbi hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * I.arctan ((c * t)⁻¹)) (p + (-1)) = W1 at *
  generalize P.pow (a + b * I.arctan ((c * t)⁻¹)) (p + (-2)) = W2 at *
  generalize P.pow (a + b * I.arctan ((c * t)⁻¹)) p = W3 at *
  generalize I.root (d + c ^ 2 * d * t ^ 2) 2 = z1 at *
  generalize I.arctan ((c * t)⁻¹) = z2 at *
  have hfa1 : 1 + (c * t)⁻¹ ^ 2 = (1 + c ^ 2 * t ^ 2) * ((c * t) ^ 2)⁻¹ := by field_simp <;> ring
  have hfa2 : d + c ^ 2 * d * t ^ 2 = d * (1 + c ^ 2 * t ^ 2) := by ring
  simp only [hfa1, hfa2] at *
  have hzW0 : 1 + c ^ 2 * t ^ 2 ≠ 0 := left_ne_zero_of_mul hbbi0
  generalize hzW : 1 + c ^ 2 * t ^ 2 = zW at *
  have hfd_d : d ≠ 0 := by grind
  generalize hz5 : a + b * z2 = z5 at *
  have hbf_z1 : z1 ≠ 0 := by
    rintro rfl
    simp at hbf0
  field_simp
  subst hz5
  grind

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 5.3.4 #31: splitting into two integrals. -/
theorem rubi05_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (atc : ArctanDerivativeLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate.conditions
      rubi05_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate.body rubi05_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate.result
      rubi05_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi05_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env
    "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨he1, hl1, hl2, hn1, ⟨hn2, hn3⟩, hn4⟩ := hcs
  subst he1
  have hl1 := ord.2 _ hl1
  have hl2 := ord.1 _ hl2
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (c * x) ^ 2 = 0 ∨ P.powDefined (1 + (c * x) ^ 2) (-1) :=
    hbb.mono fun x h => Or.inl (atc.ne _ h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + c ^ 2 * d * x ^ 2) (q + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.arctan (c * x)) (p + (-2)) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.arctan (c * x)) (p + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hg1 : ¬q + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((((((K.hasDerivAt_comp_div (f := fun v => d + c ^ 2 * d * v ^ 2) hd1.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.arctan (c * v)) hd3.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * v) (atc.arctan _ hbb.self_of_nhds)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).mul_const _).fun_add
    (((((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp_div (f := fun v => d + c ^ 2 * d * v ^ 2)
    hd1.self_of_nhds ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.arctan (c * v)) hbc.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * v) (atc.arctan _ hbb.self_of_nhds)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).mul_const _).fun_neg)).fun_add
    (h1.const_mul _)).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.arctan (c * t)) (p + (-1)) = P.pow (a + b * I.arctan (c * t)) p /
    (a + b * I.arctan (c * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbc0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp2 : P.pow (a + b * I.arctan (c * t)) (p + (-2)) = P.pow (a + b * I.arctan (c * t)) p /
    (a + b * I.arctan (c * t)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbc0 p (p + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp3 : P.pow (d + c ^ 2 * d * t ^ 2) (q + 1) = P.pow (d + c ^ 2 * d * t ^ 2) q *
    (d + c ^ 2 * d * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hbbi hd1 hd2 hd3 h1 h2 hp1 hp2 hp3
  generalize P.pow (a + b * I.arctan (c * t)) (p + (-1)) = W1 at *
  generalize P.pow (a + b * I.arctan (c * t)) (p + (-2)) = W2 at *
  generalize P.pow (d + c ^ 2 * d * t ^ 2) (q + 1) = W3 at *
  generalize P.pow (a + b * I.arctan (c * t)) p = W4 at *
  generalize P.pow (d + c ^ 2 * d * t ^ 2) q = W5 at *
  generalize I.arctan (c * t) = z1 at *
  have hfa1 : d + c ^ 2 * d * t ^ 2 = d * (1 + c ^ 2 * t ^ 2) := by ring
  have hfa2 : 1 + (c * t) ^ 2 = 1 + c ^ 2 * t ^ 2 := by ring
  simp only [hfa1, hfa2] at *
  generalize hzW : 1 + c ^ 2 * t ^ 2 = zW at *
  generalize hz3 : a + b * z1 = z3 at *
  generalize hw1 : (q + 1) ^ 2 = w1 at *
  generalize hw2 : q + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz3
  grind

theorem rubi05_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate_holds_real : rubi05_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi05_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real ArctanDerivativeLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

end

end OSR.Rubi
