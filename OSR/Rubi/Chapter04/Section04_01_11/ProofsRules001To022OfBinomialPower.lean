module

public import OSR.Rubi.Chapter04.Section04_01_11.StatedRules001To022
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import OSR.Decide
import OSR.FractionalPower.RealCounterexample
import OSR.IntegrationFindings
import OSR.Toolkit.General
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.Sine
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.11: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopyNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.11 (e x)^m (a+b x^n)^p sin:13"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "e") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "e") (.var "m"))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1))) (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))]
  independent := ["a", "b", "c", "d", "e", "m", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.int (-1)) (.var "p"),
    .eq (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))),
    .or (.int (.var "n")) (.gt (.var "e") (.int 0)),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 18340
  description := "RUBI 4.1.11 #13"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.11 (e x)^m (a+b x^n)^p sin:13" "4 Trig functions/4.1 Sine/4.1.11 (e x)^m (a+b x^n)^p sin.m#13"

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology

set_option maxHeartbeats 1750000 in
theorem rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopyNondegenerate_holds_real_integer_exponents : rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopyNondegenerate.Holds .real := by
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.real rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopyNondegenerate.body (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "e") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopyNondegenerate.integrals[0]!).2 (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "e") (.var "m"))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | m
  · have h := hF.self_of_nhds
    simp [rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopyNondegenerate, FieldInterpretation.real, Defined, eval, hm] at h
  have em := (intValue?_eq_some_iff _ _).mp hm
  rcases hn : intValue? (env "n") with _ | n
  · have h := hF.self_of_nhds
    simp [rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopyNondegenerate, FieldInterpretation.real, Defined, eval, hn] at h
  have en := (intValue?_eq_some_iff _ _).mp hn
  rcases hp : intValue? (env "p") with _ | p
  · have h := hF.self_of_nhds
    simp [rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopyNondegenerate, FieldInterpretation.real, Defined, eval, hp] at h
  have ep := (intValue?_eq_some_iff _ _).mp hp
  have idx0 : intValue? ((((p:ℝ) + 1) + -1) : ℝ) = some (p) :=
    (intValue?_eq_some_iff _ _).mpr (by ring)
  have idx1 : intValue? (((m:ℝ) + -1) : ℝ) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx2 : intValue? (((n:ℝ) + -1) : ℝ) = some (n - 1) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx3 : intValue? (((p:ℝ) + 1) : ℝ) = some (p + 1) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx4 : intValue? ((-1 + -1) : ℝ) = some (-2) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx5 : intValue? ((m:ℝ) : ℝ) = some (m) :=
    (intValue?_eq_some_iff _ _).mpr (by ring)
  have idx6 : intValue? ((n:ℝ) : ℝ) = some (n) :=
    (intValue?_eq_some_iff _ _).mpr (by ring)
  have idx7 : intValue? ((p:ℝ) : ℝ) = some (p) :=
    (intValue?_eq_some_iff _ _).mpr (by ring)
  have idx8 : intValue? (-1 : ℝ) = some (-1) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx9 : intValue? (-2 : ℝ) = some (-2) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx10 : intValue? (0 : ℝ) = some (0) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx11 : intValue? (1 : ℝ) = some (1) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx12 : intValue? (2 : ℝ) = some (2) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx13 : intValue? (3 : ℝ) = some (3) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  norm_num at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10 idx11 idx12 idx13
  try simp only [sub_eq_add_neg] at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10 idx11 idx12 idx13
  have guard1 := hcs (rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopyNondegenerate.conditions[1]!) (by simp [rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopyNondegenerate])
  norm_num [rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopyNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, en, ep, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13] at guard1
  have bound1 : p < -1 := by exact_mod_cast guard1
  have guard2 := hcs (rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopyNondegenerate.conditions[2]!) (by simp [rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopyNondegenerate])
  norm_num [rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopyNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, en, ep, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13] at guard2
  have guard4 := hcs (rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopyNondegenerate.conditions[4]!) (by simp [rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopyNondegenerate])
  norm_num [rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopyNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, en, ep, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13] at guard4
  have hmrel : m = n + -1 := by exact_mod_cast guard2
  have h0 := hF.self_of_nhds
  norm_num [rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, em, en, ep, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13] at h0
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopyNondegenerate, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, DerivativeLaws.real, FieldInterpretation.real, em, en, ep, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13]
  all_goals try solve | grind -ring (splits := 5)
  simp only [mul_zpow, hmrel] 
  field_simp [*]
  ring

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_01_11Rule014XPowerTimesBinomialPowerTimesCosReduction with non-degeneracy conditions (numerically checked) -/
def rubi04_01_11Rule014XPowerTimesBinomialPowerTimesCosReductionNondegenerate : CalculusRule where
  id := "integration.rubi04_01_11Rule014XPowerTimesBinomialPowerTimesCosReductionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.11 (e x)^m (a+b x^n)^p sin:14"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "e") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.pow (.var "e") (.var "m"))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1))) (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))]
  independent := ["a", "b", "c", "d", "e", "m", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.int (-1)) (.var "p"),
    .eq (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))),
    .or (.int (.var "n")) (.gt (.var "e") (.int 0)),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 18330
  description := "RUBI 4.1.11 #14"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.11 (e x)^m (a+b x^n)^p sin:14" "4 Trig functions/4.1 Sine/4.1.11 (e x)^m (a+b x^n)^p sin.m#14"

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology

set_option maxHeartbeats 1750000 in
theorem rubi04_01_11Rule014XPowerTimesBinomialPowerTimesCosReductionNondegenerate_holds_real_integer_exponents : rubi04_01_11Rule014XPowerTimesBinomialPowerTimesCosReductionNondegenerate.Holds .real := by
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.real rubi04_01_11Rule014XPowerTimesBinomialPowerTimesCosReductionNondegenerate.body (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "e") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (rubi04_01_11Rule014XPowerTimesBinomialPowerTimesCosReductionNondegenerate.integrals[0]!).2 (.app2 .mul (.app2 .mul (.var "d") (.pow (.var "e") (.var "m"))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | m
  · have h := hF.self_of_nhds
    simp [rubi04_01_11Rule014XPowerTimesBinomialPowerTimesCosReductionNondegenerate, FieldInterpretation.real, Defined, eval, hm] at h
  have em := (intValue?_eq_some_iff _ _).mp hm
  rcases hn : intValue? (env "n") with _ | n
  · have h := hF.self_of_nhds
    simp [rubi04_01_11Rule014XPowerTimesBinomialPowerTimesCosReductionNondegenerate, FieldInterpretation.real, Defined, eval, hn] at h
  have en := (intValue?_eq_some_iff _ _).mp hn
  rcases hp : intValue? (env "p") with _ | p
  · have h := hF.self_of_nhds
    simp [rubi04_01_11Rule014XPowerTimesBinomialPowerTimesCosReductionNondegenerate, FieldInterpretation.real, Defined, eval, hp] at h
  have ep := (intValue?_eq_some_iff _ _).mp hp
  have idx0 : intValue? ((((p:ℝ) + 1) + -1) : ℝ) = some (p) :=
    (intValue?_eq_some_iff _ _).mpr (by ring)
  have idx1 : intValue? (((m:ℝ) + -1) : ℝ) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx2 : intValue? (((n:ℝ) + -1) : ℝ) = some (n - 1) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx3 : intValue? (((p:ℝ) + 1) : ℝ) = some (p + 1) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx4 : intValue? ((-1 + -1) : ℝ) = some (-2) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx5 : intValue? ((m:ℝ) : ℝ) = some (m) :=
    (intValue?_eq_some_iff _ _).mpr (by ring)
  have idx6 : intValue? ((n:ℝ) : ℝ) = some (n) :=
    (intValue?_eq_some_iff _ _).mpr (by ring)
  have idx7 : intValue? ((p:ℝ) : ℝ) = some (p) :=
    (intValue?_eq_some_iff _ _).mpr (by ring)
  have idx8 : intValue? (-1 : ℝ) = some (-1) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx9 : intValue? (-2 : ℝ) = some (-2) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx10 : intValue? (0 : ℝ) = some (0) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx11 : intValue? (1 : ℝ) = some (1) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx12 : intValue? (2 : ℝ) = some (2) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx13 : intValue? (3 : ℝ) = some (3) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  norm_num at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10 idx11 idx12 idx13
  try simp only [sub_eq_add_neg] at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10 idx11 idx12 idx13
  have guard1 := hcs (rubi04_01_11Rule014XPowerTimesBinomialPowerTimesCosReductionNondegenerate.conditions[1]!) (by simp [rubi04_01_11Rule014XPowerTimesBinomialPowerTimesCosReductionNondegenerate])
  norm_num [rubi04_01_11Rule014XPowerTimesBinomialPowerTimesCosReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, en, ep, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13] at guard1
  have bound1 : p < -1 := by exact_mod_cast guard1
  have guard2 := hcs (rubi04_01_11Rule014XPowerTimesBinomialPowerTimesCosReductionNondegenerate.conditions[2]!) (by simp [rubi04_01_11Rule014XPowerTimesBinomialPowerTimesCosReductionNondegenerate])
  norm_num [rubi04_01_11Rule014XPowerTimesBinomialPowerTimesCosReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, en, ep, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13] at guard2
  have guard4 := hcs (rubi04_01_11Rule014XPowerTimesBinomialPowerTimesCosReductionNondegenerate.conditions[4]!) (by simp [rubi04_01_11Rule014XPowerTimesBinomialPowerTimesCosReductionNondegenerate])
  norm_num [rubi04_01_11Rule014XPowerTimesBinomialPowerTimesCosReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, en, ep, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13] at guard4
  have hmrel : m = n + -1 := by exact_mod_cast guard2
  have h0 := hF.self_of_nhds
  norm_num [rubi04_01_11Rule014XPowerTimesBinomialPowerTimesCosReductionNondegenerate, Defined, eval, FieldInterpretation.real, em, en, ep, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13] at h0
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rubi04_01_11Rule014XPowerTimesBinomialPowerTimesCosReductionNondegenerate, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, DerivativeLaws.real, FieldInterpretation.real, em, en, ep, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13]
  all_goals try solve | grind -ring (splits := 5)
  simp only [mul_zpow, hmrel] 
  field_simp [*]
  ring

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem rubi04_01_11Rule007BinomialPowerTimesSinRewriting_holds_of_laws_integer_exponents [CharZero 𝕜] (I : FieldInterpretation 𝕜)
    (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    ReductionHolds I "x" rubi04_01_11Rule007BinomialPowerTimesSinRewriting.conditions rubi04_01_11Rule007BinomialPowerTimesSinRewriting.body rubi04_01_11Rule007BinomialPowerTimesSinRewriting.result rubi04_01_11Rule007BinomialPowerTimesSinRewriting.integrals := by
  intro env hc t hF
  have hgt := hc (.gt (.int 0) (.var "n")) (by simp [rubi04_01_11Rule007BinomialPowerTimesSinRewriting])
  rcases hkn : I.toInt? (env "n") with _ | n
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_11Rule007BinomialPowerTimesSinRewriting, Defined, eval, hkn] at h
  rcases hkp : I.toInt? (env "p") with _ | p
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_11Rule007BinomialPowerTimesSinRewriting, Defined, eval, hkp] at h
  have hn := Toolkit.eq_intCast_of_toInt hkn
  have hp := Toolkit.eq_intCast_of_toInt hkp
  have hneg : n < 0 := by
    simp only [Condition.Holds, Defined, eval, true_and] at hgt
    rw [hn] at hgt
    have h' : I.lt ((n : ℚ) : 𝕜) ((0 : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_zero]; simpa using hgt
    exact_mod_cast (hlt _ _).1 h'
  have hnp : I.toInt? (env "n" * env "p") = some (n * p) :=
    (I.toInt?_eq _ _).2 (by rw [hn, hp]; push_cast; ring)
  have hmn : I.toInt? (-env "n") = some (-n) :=
    (I.toInt?_eq _ _).2 (by rw [hn]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi04_01_11Rule007BinomialPowerTimesSinRewriting.body →
      w ≠ 0 ∧ (p < 0 → env "a" + env "b" * w ^ n ≠ 0) := by
    intro w h
    simp [rubi04_01_11Rule007BinomialPowerTimesSinRewriting, Defined, eval, hkn, hkp] at h
    exact ⟨by tauto, by tauto⟩
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_11Rule007BinomialPowerTimesSinRewriting, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hw0, hpz⟩ := hD w hw
    simp [Defined, eval, hnp, hmn, hkp, hw0]
    intro hp0 h0
    apply hpz hp0
    have hwn : w ^ n ≠ 0 := zpow_ne_zero n hw0
    have := congrArg (· * w ^ n) h0
    simp only [zero_mul, add_mul, mul_assoc, inv_mul_cancel₀ hwn, mul_one] at this
    linear_combination this
  · exact Eventually.of_forall fun _ => by simp [rubi04_01_11Rule007BinomialPowerTimesSinRewriting, Defined]
  · simp only [rubi04_01_11Rule007BinomialPowerTimesSinRewriting, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi04_01_11Rule007BinomialPowerTimesSinRewriting.integrals.map (·.1)) Φ "x" w)
        rubi04_01_11Rule007BinomialPowerTimesSinRewriting.result) = Φ "I1" := by
      funext w
      simp [rubi04_01_11Rule007BinomialPowerTimesSinRewriting, eval, assignmentWithIntegralValues]
    rw [hfun]
    refine hΦ.congr_deriv ?_
    obtain ⟨ht0, -⟩ := hD t hF.self_of_nhds
    simp [rubi04_01_11Rule007BinomialPowerTimesSinRewriting, eval, hnp, hmn, hkn, hkp]
    rw [Toolkit.zpow_mul_binomial_inv_zpow_eq t _ _ n p ht0]
    exact Or.inl rfl

theorem rubi04_01_11Rule007BinomialPowerTimesSinRewriting_holds_real_integer_exponents : rubi04_01_11Rule007BinomialPowerTimesSinRewriting.Holds .real := rubi04_01_11Rule007BinomialPowerTimesSinRewriting_holds_of_laws_integer_exponents FieldInterpretation.real FieldInterpretation.real_lt_ratCast_iff

theorem rubi04_01_11Rule007BinomialPowerTimesSinRewriting_holds_complex_integer_exponents : rubi04_01_11Rule007BinomialPowerTimesSinRewriting.Holds .complex := rubi04_01_11Rule007BinomialPowerTimesSinRewriting_holds_of_laws_integer_exponents FieldInterpretation.complex FieldInterpretation.complex_lt_ratCast_iff

theorem rubi04_01_11Rule008BinomialPowerTimesCosRewriting_holds_of_laws_integer_exponents [CharZero 𝕜] (I : FieldInterpretation 𝕜)
    (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    ReductionHolds I "x" rubi04_01_11Rule008BinomialPowerTimesCosRewriting.conditions rubi04_01_11Rule008BinomialPowerTimesCosRewriting.body rubi04_01_11Rule008BinomialPowerTimesCosRewriting.result rubi04_01_11Rule008BinomialPowerTimesCosRewriting.integrals := by
  intro env hc t hF
  have hgt := hc (.gt (.int 0) (.var "n")) (by simp [rubi04_01_11Rule008BinomialPowerTimesCosRewriting])
  rcases hkn : I.toInt? (env "n") with _ | n
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_11Rule008BinomialPowerTimesCosRewriting, Defined, eval, hkn] at h
  rcases hkp : I.toInt? (env "p") with _ | p
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_11Rule008BinomialPowerTimesCosRewriting, Defined, eval, hkp] at h
  have hn := Toolkit.eq_intCast_of_toInt hkn
  have hp := Toolkit.eq_intCast_of_toInt hkp
  have hneg : n < 0 := by
    simp only [Condition.Holds, Defined, eval, true_and] at hgt
    rw [hn] at hgt
    have h' : I.lt ((n : ℚ) : 𝕜) ((0 : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_zero]; simpa using hgt
    exact_mod_cast (hlt _ _).1 h'
  have hnp : I.toInt? (env "n" * env "p") = some (n * p) :=
    (I.toInt?_eq _ _).2 (by rw [hn, hp]; push_cast; ring)
  have hmn : I.toInt? (-env "n") = some (-n) :=
    (I.toInt?_eq _ _).2 (by rw [hn]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi04_01_11Rule008BinomialPowerTimesCosRewriting.body →
      w ≠ 0 ∧ (p < 0 → env "a" + env "b" * w ^ n ≠ 0) := by
    intro w h
    simp [rubi04_01_11Rule008BinomialPowerTimesCosRewriting, Defined, eval, hkn, hkp] at h
    exact ⟨by tauto, by tauto⟩
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_11Rule008BinomialPowerTimesCosRewriting, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hw0, hpz⟩ := hD w hw
    simp [Defined, eval, hnp, hmn, hkp, hw0]
    intro hp0 h0
    apply hpz hp0
    have hwn : w ^ n ≠ 0 := zpow_ne_zero n hw0
    have := congrArg (· * w ^ n) h0
    simp only [zero_mul, add_mul, mul_assoc, inv_mul_cancel₀ hwn, mul_one] at this
    linear_combination this
  · exact Eventually.of_forall fun _ => by simp [rubi04_01_11Rule008BinomialPowerTimesCosRewriting, Defined]
  · simp only [rubi04_01_11Rule008BinomialPowerTimesCosRewriting, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi04_01_11Rule008BinomialPowerTimesCosRewriting.integrals.map (·.1)) Φ "x" w)
        rubi04_01_11Rule008BinomialPowerTimesCosRewriting.result) = Φ "I1" := by
      funext w
      simp [rubi04_01_11Rule008BinomialPowerTimesCosRewriting, eval, assignmentWithIntegralValues]
    rw [hfun]
    refine hΦ.congr_deriv ?_
    obtain ⟨ht0, -⟩ := hD t hF.self_of_nhds
    simp [rubi04_01_11Rule008BinomialPowerTimesCosRewriting, eval, hnp, hmn, hkn, hkp]
    rw [Toolkit.zpow_mul_binomial_inv_zpow_eq t _ _ n p ht0]
    exact Or.inl rfl

theorem rubi04_01_11Rule008BinomialPowerTimesCosRewriting_holds_real_integer_exponents : rubi04_01_11Rule008BinomialPowerTimesCosRewriting.Holds .real := rubi04_01_11Rule008BinomialPowerTimesCosRewriting_holds_of_laws_integer_exponents FieldInterpretation.real FieldInterpretation.real_lt_ratCast_iff

theorem rubi04_01_11Rule008BinomialPowerTimesCosRewriting_holds_complex_integer_exponents : rubi04_01_11Rule008BinomialPowerTimesCosRewriting.Holds .complex := rubi04_01_11Rule008BinomialPowerTimesCosRewriting_holds_of_laws_integer_exponents FieldInterpretation.complex FieldInterpretation.complex_lt_ratCast_iff

theorem rubi04_01_11Rule019XPowerTimesBinomialPowerTimesSinRewriting_holds_of_laws_integer_exponents [CharZero 𝕜] (I : FieldInterpretation 𝕜)
    (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    ReductionHolds I "x" rubi04_01_11Rule019XPowerTimesBinomialPowerTimesSinRewriting.conditions rubi04_01_11Rule019XPowerTimesBinomialPowerTimesSinRewriting.body rubi04_01_11Rule019XPowerTimesBinomialPowerTimesSinRewriting.result rubi04_01_11Rule019XPowerTimesBinomialPowerTimesSinRewriting.integrals := by
  intro env hc t hF
  have hgt := hc (.gt (.int 0) (.var "n")) (by simp [rubi04_01_11Rule019XPowerTimesBinomialPowerTimesSinRewriting])
  rcases hkn : I.toInt? (env "n") with _ | n
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_11Rule019XPowerTimesBinomialPowerTimesSinRewriting, Defined, eval, hkn] at h
  rcases hkp : I.toInt? (env "p") with _ | p
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_11Rule019XPowerTimesBinomialPowerTimesSinRewriting, Defined, eval, hkp] at h
  rcases hkm : I.toInt? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_11Rule019XPowerTimesBinomialPowerTimesSinRewriting, Defined, eval, hkm] at h
  have hn := Toolkit.eq_intCast_of_toInt hkn
  have hp := Toolkit.eq_intCast_of_toInt hkp
  have hneg : n < 0 := by
    simp only [Condition.Holds, Defined, eval, true_and] at hgt
    rw [hn] at hgt
    have h' : I.lt ((n : ℚ) : 𝕜) ((0 : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_zero]; simpa using hgt
    exact_mod_cast (hlt _ _).1 h'
  have hnp : I.toInt? (env "m" + env "n" * env "p") = some (m + n * p) :=
    (I.toInt?_eq _ _).2 (by rw [Toolkit.eq_intCast_of_toInt hkm, hn, hp]; push_cast; ring)
  have hmn : I.toInt? (-env "n") = some (-n) :=
    (I.toInt?_eq _ _).2 (by rw [hn]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi04_01_11Rule019XPowerTimesBinomialPowerTimesSinRewriting.body →
      w ≠ 0 ∧ (p < 0 → env "a" + env "b" * w ^ n ≠ 0) := by
    intro w h
    simp [rubi04_01_11Rule019XPowerTimesBinomialPowerTimesSinRewriting, Defined, eval, hkn, hkp, hkm] at h
    exact ⟨by tauto, by tauto⟩
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_11Rule019XPowerTimesBinomialPowerTimesSinRewriting, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hw0, hpz⟩ := hD w hw
    simp [Defined, eval, hnp, hmn, hkp, hw0]
    intro hp0 h0
    apply hpz hp0
    have hwn : w ^ n ≠ 0 := zpow_ne_zero n hw0
    have := congrArg (· * w ^ n) h0
    simp only [zero_mul, add_mul, mul_assoc, inv_mul_cancel₀ hwn, mul_one] at this
    linear_combination this
  · exact Eventually.of_forall fun _ => by simp [rubi04_01_11Rule019XPowerTimesBinomialPowerTimesSinRewriting, Defined]
  · simp only [rubi04_01_11Rule019XPowerTimesBinomialPowerTimesSinRewriting, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi04_01_11Rule019XPowerTimesBinomialPowerTimesSinRewriting.integrals.map (·.1)) Φ "x" w)
        rubi04_01_11Rule019XPowerTimesBinomialPowerTimesSinRewriting.result) = Φ "I1" := by
      funext w
      simp [rubi04_01_11Rule019XPowerTimesBinomialPowerTimesSinRewriting, eval, assignmentWithIntegralValues]
    rw [hfun]
    refine hΦ.congr_deriv ?_
    obtain ⟨ht0, -⟩ := hD t hF.self_of_nhds
    simp [rubi04_01_11Rule019XPowerTimesBinomialPowerTimesSinRewriting, eval, hnp, hmn, hkn, hkp, hkm]
    rw [zpow_add₀ ht0, mul_assoc (t ^ m), Toolkit.zpow_mul_binomial_inv_zpow_eq t _ _ n p ht0]
    exact Or.inl rfl

theorem rubi04_01_11Rule019XPowerTimesBinomialPowerTimesSinRewriting_holds_real_integer_exponents : rubi04_01_11Rule019XPowerTimesBinomialPowerTimesSinRewriting.Holds .real := rubi04_01_11Rule019XPowerTimesBinomialPowerTimesSinRewriting_holds_of_laws_integer_exponents FieldInterpretation.real FieldInterpretation.real_lt_ratCast_iff

theorem rubi04_01_11Rule019XPowerTimesBinomialPowerTimesSinRewriting_holds_complex_integer_exponents : rubi04_01_11Rule019XPowerTimesBinomialPowerTimesSinRewriting.Holds .complex := rubi04_01_11Rule019XPowerTimesBinomialPowerTimesSinRewriting_holds_of_laws_integer_exponents FieldInterpretation.complex FieldInterpretation.complex_lt_ratCast_iff

theorem rubi04_01_11Rule020XPowerTimesBinomialPowerTimesCosRewriting_holds_of_laws_integer_exponents [CharZero 𝕜] (I : FieldInterpretation 𝕜)
    (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    ReductionHolds I "x" rubi04_01_11Rule020XPowerTimesBinomialPowerTimesCosRewriting.conditions rubi04_01_11Rule020XPowerTimesBinomialPowerTimesCosRewriting.body rubi04_01_11Rule020XPowerTimesBinomialPowerTimesCosRewriting.result rubi04_01_11Rule020XPowerTimesBinomialPowerTimesCosRewriting.integrals := by
  intro env hc t hF
  have hgt := hc (.gt (.int 0) (.var "n")) (by simp [rubi04_01_11Rule020XPowerTimesBinomialPowerTimesCosRewriting])
  rcases hkn : I.toInt? (env "n") with _ | n
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_11Rule020XPowerTimesBinomialPowerTimesCosRewriting, Defined, eval, hkn] at h
  rcases hkp : I.toInt? (env "p") with _ | p
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_11Rule020XPowerTimesBinomialPowerTimesCosRewriting, Defined, eval, hkp] at h
  rcases hkm : I.toInt? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_11Rule020XPowerTimesBinomialPowerTimesCosRewriting, Defined, eval, hkm] at h
  have hn := Toolkit.eq_intCast_of_toInt hkn
  have hp := Toolkit.eq_intCast_of_toInt hkp
  have hneg : n < 0 := by
    simp only [Condition.Holds, Defined, eval, true_and] at hgt
    rw [hn] at hgt
    have h' : I.lt ((n : ℚ) : 𝕜) ((0 : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_zero]; simpa using hgt
    exact_mod_cast (hlt _ _).1 h'
  have hnp : I.toInt? (env "m" + env "n" * env "p") = some (m + n * p) :=
    (I.toInt?_eq _ _).2 (by rw [Toolkit.eq_intCast_of_toInt hkm, hn, hp]; push_cast; ring)
  have hmn : I.toInt? (-env "n") = some (-n) :=
    (I.toInt?_eq _ _).2 (by rw [hn]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi04_01_11Rule020XPowerTimesBinomialPowerTimesCosRewriting.body →
      w ≠ 0 ∧ (p < 0 → env "a" + env "b" * w ^ n ≠ 0) := by
    intro w h
    simp [rubi04_01_11Rule020XPowerTimesBinomialPowerTimesCosRewriting, Defined, eval, hkn, hkp, hkm] at h
    exact ⟨by tauto, by tauto⟩
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_11Rule020XPowerTimesBinomialPowerTimesCosRewriting, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hw0, hpz⟩ := hD w hw
    simp [Defined, eval, hnp, hmn, hkp, hw0]
    intro hp0 h0
    apply hpz hp0
    have hwn : w ^ n ≠ 0 := zpow_ne_zero n hw0
    have := congrArg (· * w ^ n) h0
    simp only [zero_mul, add_mul, mul_assoc, inv_mul_cancel₀ hwn, mul_one] at this
    linear_combination this
  · exact Eventually.of_forall fun _ => by simp [rubi04_01_11Rule020XPowerTimesBinomialPowerTimesCosRewriting, Defined]
  · simp only [rubi04_01_11Rule020XPowerTimesBinomialPowerTimesCosRewriting, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi04_01_11Rule020XPowerTimesBinomialPowerTimesCosRewriting.integrals.map (·.1)) Φ "x" w)
        rubi04_01_11Rule020XPowerTimesBinomialPowerTimesCosRewriting.result) = Φ "I1" := by
      funext w
      simp [rubi04_01_11Rule020XPowerTimesBinomialPowerTimesCosRewriting, eval, assignmentWithIntegralValues]
    rw [hfun]
    refine hΦ.congr_deriv ?_
    obtain ⟨ht0, -⟩ := hD t hF.self_of_nhds
    simp [rubi04_01_11Rule020XPowerTimesBinomialPowerTimesCosRewriting, eval, hnp, hmn, hkn, hkp, hkm]
    rw [zpow_add₀ ht0, mul_assoc (t ^ m), Toolkit.zpow_mul_binomial_inv_zpow_eq t _ _ n p ht0]
    exact Or.inl rfl

theorem rubi04_01_11Rule020XPowerTimesBinomialPowerTimesCosRewriting_holds_real_integer_exponents : rubi04_01_11Rule020XPowerTimesBinomialPowerTimesCosRewriting.Holds .real := rubi04_01_11Rule020XPowerTimesBinomialPowerTimesCosRewriting_holds_of_laws_integer_exponents FieldInterpretation.real FieldInterpretation.real_lt_ratCast_iff

theorem rubi04_01_11Rule020XPowerTimesBinomialPowerTimesCosRewriting_holds_complex_integer_exponents : rubi04_01_11Rule020XPowerTimesBinomialPowerTimesCosRewriting.Holds .complex := rubi04_01_11Rule020XPowerTimesBinomialPowerTimesCosRewriting_holds_of_laws_integer_exponents FieldInterpretation.complex FieldInterpretation.complex_lt_ratCast_iff

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample
local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (RealCounterexample.real_root_ne_zero (by nlinarith))
              | exact Or.inl (by nlinarith)
              | positivity))

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.1.11 #2: rewriting as another integral. -/
theorem rubi04_01_11Rule002BinomialPowerTimesCosRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_11Rule002BinomialPowerTimesCosRewriting.conditions
      rubi04_01_11Rule002BinomialPowerTimesCosRewriting.body rubi04_01_11Rule002BinomialPowerTimesCosRewriting.result
      rubi04_01_11Rule002BinomialPowerTimesCosRewriting.integrals := by
  intro env hcs t hF
  simp [rubi04_01_11Rule002BinomialPowerTimesCosRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hi1, ho1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb h1
  generalize P.pow (a + b * P.pow t n) p = W1 at *
  have hsc1 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn1 at *
  generalize I.cos (c + d * t) = cs1 at *
  generalize P.pow t n = W2 at *
  generalize hz2 : a + b * W2 = z2 at *
  field_simp

theorem rubi04_01_11Rule002BinomialPowerTimesCosRewriting_holds_real : rubi04_01_11Rule002BinomialPowerTimesCosRewriting.HoldsForAllExponents .real :=
  rubi04_01_11Rule002BinomialPowerTimesCosRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real StrictOrderLaws.real

theorem rubi04_01_11Rule002BinomialPowerTimesCosRewriting_holds_complex : rubi04_01_11Rule002BinomialPowerTimesCosRewriting.HoldsForAllExponents .complex :=
  rubi04_01_11Rule002BinomialPowerTimesCosRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    StrictOrderLaws.complex

omit [CharZero 𝕜] in
/-- 4.1.11 #5: rewriting as another integral. -/
theorem rubi04_01_11Rule005BinomialPowerTimesSinRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_11Rule005BinomialPowerTimesSinRewriting.conditions
      rubi04_01_11Rule005BinomialPowerTimesSinRewriting.body rubi04_01_11Rule005BinomialPowerTimesSinRewriting.result
      rubi04_01_11Rule005BinomialPowerTimesSinRewriting.integrals := by
  intro env hcs t hF
  simp [rubi04_01_11Rule005BinomialPowerTimesSinRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hi1, ho1, hi2, ho2, -⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho12n := oc.ne _ _ (oc.trans _ _ _ ho1 ho2)
  have ho2n := oc.ne _ _ ho2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb h1
  generalize P.pow (a + b * P.pow t n) p = W1 at *
  have hsc1 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn1 at *
  generalize I.cos (c + d * t) = cs1 at *
  generalize P.pow t n = W2 at *
  generalize hz2 : a + b * W2 = z2 at *
  field_simp

theorem rubi04_01_11Rule005BinomialPowerTimesSinRewriting_holds_real : rubi04_01_11Rule005BinomialPowerTimesSinRewriting.HoldsForAllExponents .real :=
  rubi04_01_11Rule005BinomialPowerTimesSinRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real StrictOrderLaws.real

theorem rubi04_01_11Rule005BinomialPowerTimesSinRewriting_holds_complex : rubi04_01_11Rule005BinomialPowerTimesSinRewriting.HoldsForAllExponents .complex :=
  rubi04_01_11Rule005BinomialPowerTimesSinRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    StrictOrderLaws.complex

omit [CharZero 𝕜] in
/-- 4.1.11 #6: rewriting as another integral. -/
theorem rubi04_01_11Rule006BinomialPowerTimesCosRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_11Rule006BinomialPowerTimesCosRewriting.conditions
      rubi04_01_11Rule006BinomialPowerTimesCosRewriting.body rubi04_01_11Rule006BinomialPowerTimesCosRewriting.result
      rubi04_01_11Rule006BinomialPowerTimesCosRewriting.integrals := by
  intro env hcs t hF
  simp [rubi04_01_11Rule006BinomialPowerTimesCosRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hi1, ho1, hi2, ho2, -⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho12n := oc.ne _ _ (oc.trans _ _ _ ho1 ho2)
  have ho2n := oc.ne _ _ ho2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb h1
  generalize P.pow (a + b * P.pow t n) p = W1 at *
  have hsc1 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn1 at *
  generalize I.cos (c + d * t) = cs1 at *
  generalize P.pow t n = W2 at *
  generalize hz2 : a + b * W2 = z2 at *
  field_simp

theorem rubi04_01_11Rule006BinomialPowerTimesCosRewriting_holds_real : rubi04_01_11Rule006BinomialPowerTimesCosRewriting.HoldsForAllExponents .real :=
  rubi04_01_11Rule006BinomialPowerTimesCosRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real StrictOrderLaws.real

theorem rubi04_01_11Rule006BinomialPowerTimesCosRewriting_holds_complex : rubi04_01_11Rule006BinomialPowerTimesCosRewriting.HoldsForAllExponents .complex :=
  rubi04_01_11Rule006BinomialPowerTimesCosRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    StrictOrderLaws.complex

omit [CharZero 𝕜] in
/-- 4.1.11 #9: rewriting as the same integral. -/
theorem rubi04_01_11Rule009BinomialPowerTimesSinUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_11Rule009BinomialPowerTimesSinUnevaluated.conditions
      rubi04_01_11Rule009BinomialPowerTimesSinUnevaluated.body rubi04_01_11Rule009BinomialPowerTimesSinUnevaluated.result
      rubi04_01_11Rule009BinomialPowerTimesSinUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi04_01_11Rule009BinomialPowerTimesSinUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi04_01_11Rule009BinomialPowerTimesSinUnevaluated_holds_real : rubi04_01_11Rule009BinomialPowerTimesSinUnevaluated.HoldsForAllExponents .real :=
  rubi04_01_11Rule009BinomialPowerTimesSinUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi04_01_11Rule009BinomialPowerTimesSinUnevaluated_holds_complex : rubi04_01_11Rule009BinomialPowerTimesSinUnevaluated.HoldsForAllExponents .complex :=
  rubi04_01_11Rule009BinomialPowerTimesSinUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 4.1.11 #10: rewriting as the same integral. -/
theorem rubi04_01_11Rule010BinomialPowerTimesCosUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_11Rule010BinomialPowerTimesCosUnevaluated.conditions
      rubi04_01_11Rule010BinomialPowerTimesCosUnevaluated.body rubi04_01_11Rule010BinomialPowerTimesCosUnevaluated.result
      rubi04_01_11Rule010BinomialPowerTimesCosUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi04_01_11Rule010BinomialPowerTimesCosUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi04_01_11Rule010BinomialPowerTimesCosUnevaluated_holds_real : rubi04_01_11Rule010BinomialPowerTimesCosUnevaluated.HoldsForAllExponents .real :=
  rubi04_01_11Rule010BinomialPowerTimesCosUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi04_01_11Rule010BinomialPowerTimesCosUnevaluated_holds_complex : rubi04_01_11Rule010BinomialPowerTimesCosUnevaluated.HoldsForAllExponents .complex :=
  rubi04_01_11Rule010BinomialPowerTimesCosUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 4.1.11 #11: rewriting as another integral. -/
theorem rubi04_01_11Rule011XPowerTimesBinomialPowerTimesSinRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_11Rule011XPowerTimesBinomialPowerTimesSinRewriting.conditions
      rubi04_01_11Rule011XPowerTimesBinomialPowerTimesSinRewriting.body rubi04_01_11Rule011XPowerTimesBinomialPowerTimesSinRewriting.result
      rubi04_01_11Rule011XPowerTimesBinomialPowerTimesSinRewriting.integrals := by
  intro env hcs t hF
  simp [rubi04_01_11Rule011XPowerTimesBinomialPowerTimesSinRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hi1, ho1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc h1
  generalize P.pow (a + b * P.pow t n) p = W1 at *
  have hsc1 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn1 at *
  generalize I.cos (c + d * t) = cs1 at *
  generalize P.pow (e * t) m = W2 at *
  generalize P.pow t n = W3 at *
  have hba_e : e ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz3 : a + b * W3 = z3 at *
  field_simp

theorem rubi04_01_11Rule011XPowerTimesBinomialPowerTimesSinRewriting_holds_real : rubi04_01_11Rule011XPowerTimesBinomialPowerTimesSinRewriting.HoldsForAllExponents .real :=
  rubi04_01_11Rule011XPowerTimesBinomialPowerTimesSinRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real StrictOrderLaws.real

theorem rubi04_01_11Rule011XPowerTimesBinomialPowerTimesSinRewriting_holds_complex : rubi04_01_11Rule011XPowerTimesBinomialPowerTimesSinRewriting.HoldsForAllExponents .complex :=
  rubi04_01_11Rule011XPowerTimesBinomialPowerTimesSinRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    StrictOrderLaws.complex

omit [CharZero 𝕜] in
/-- 4.1.11 #12: rewriting as another integral. -/
theorem rubi04_01_11Rule012XPowerTimesBinomialPowerTimesCosRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_11Rule012XPowerTimesBinomialPowerTimesCosRewriting.conditions
      rubi04_01_11Rule012XPowerTimesBinomialPowerTimesCosRewriting.body rubi04_01_11Rule012XPowerTimesBinomialPowerTimesCosRewriting.result
      rubi04_01_11Rule012XPowerTimesBinomialPowerTimesCosRewriting.integrals := by
  intro env hcs t hF
  simp [rubi04_01_11Rule012XPowerTimesBinomialPowerTimesCosRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hi1, ho1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc h1
  generalize P.pow (a + b * P.pow t n) p = W1 at *
  have hsc1 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn1 at *
  generalize I.cos (c + d * t) = cs1 at *
  generalize P.pow (e * t) m = W2 at *
  generalize P.pow t n = W3 at *
  have hba_e : e ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz3 : a + b * W3 = z3 at *
  field_simp

theorem rubi04_01_11Rule012XPowerTimesBinomialPowerTimesCosRewriting_holds_real : rubi04_01_11Rule012XPowerTimesBinomialPowerTimesCosRewriting.HoldsForAllExponents .real :=
  rubi04_01_11Rule012XPowerTimesBinomialPowerTimesCosRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real StrictOrderLaws.real

theorem rubi04_01_11Rule012XPowerTimesBinomialPowerTimesCosRewriting_holds_complex : rubi04_01_11Rule012XPowerTimesBinomialPowerTimesCosRewriting.HoldsForAllExponents .complex :=
  rubi04_01_11Rule012XPowerTimesBinomialPowerTimesCosRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    StrictOrderLaws.complex

omit [CharZero 𝕜] in
/-- 4.1.11 #17: rewriting as another integral. -/
theorem rubi04_01_11Rule017XPowerTimesBinomialPowerTimesSinRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_11Rule017XPowerTimesBinomialPowerTimesSinRewriting.conditions
      rubi04_01_11Rule017XPowerTimesBinomialPowerTimesSinRewriting.body rubi04_01_11Rule017XPowerTimesBinomialPowerTimesSinRewriting.result
      rubi04_01_11Rule017XPowerTimesBinomialPowerTimesSinRewriting.integrals := by
  intro env hcs t hF
  simp [rubi04_01_11Rule017XPowerTimesBinomialPowerTimesSinRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hi1, ho1, hi2, ho2, -, hi3⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho12n := oc.ne _ _ (oc.trans _ _ _ ho1 ho2)
  have ho2n := oc.ne _ _ ho2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc h1
  generalize P.pow (a + b * P.pow t n) p = W1 at *
  have hsc1 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn1 at *
  generalize I.cos (c + d * t) = cs1 at *
  generalize P.pow t m = W2 at *
  generalize P.pow t n = W3 at *
  generalize hz3 : a + b * W3 = z3 at *
  field_simp

theorem rubi04_01_11Rule017XPowerTimesBinomialPowerTimesSinRewriting_holds_real : rubi04_01_11Rule017XPowerTimesBinomialPowerTimesSinRewriting.HoldsForAllExponents .real :=
  rubi04_01_11Rule017XPowerTimesBinomialPowerTimesSinRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real StrictOrderLaws.real

theorem rubi04_01_11Rule017XPowerTimesBinomialPowerTimesSinRewriting_holds_complex : rubi04_01_11Rule017XPowerTimesBinomialPowerTimesSinRewriting.HoldsForAllExponents .complex :=
  rubi04_01_11Rule017XPowerTimesBinomialPowerTimesSinRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    StrictOrderLaws.complex

omit [CharZero 𝕜] in
/-- 4.1.11 #18: rewriting as another integral. -/
theorem rubi04_01_11Rule018XPowerTimesBinomialPowerTimesCosRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_11Rule018XPowerTimesBinomialPowerTimesCosRewriting.conditions
      rubi04_01_11Rule018XPowerTimesBinomialPowerTimesCosRewriting.body rubi04_01_11Rule018XPowerTimesBinomialPowerTimesCosRewriting.result
      rubi04_01_11Rule018XPowerTimesBinomialPowerTimesCosRewriting.integrals := by
  intro env hcs t hF
  simp [rubi04_01_11Rule018XPowerTimesBinomialPowerTimesCosRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hi1, ho1, hi2, ho2, -, hi3⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho12n := oc.ne _ _ (oc.trans _ _ _ ho1 ho2)
  have ho2n := oc.ne _ _ ho2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc h1
  generalize P.pow (a + b * P.pow t n) p = W1 at *
  have hsc1 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn1 at *
  generalize I.cos (c + d * t) = cs1 at *
  generalize P.pow t m = W2 at *
  generalize P.pow t n = W3 at *
  generalize hz3 : a + b * W3 = z3 at *
  field_simp

theorem rubi04_01_11Rule018XPowerTimesBinomialPowerTimesCosRewriting_holds_real : rubi04_01_11Rule018XPowerTimesBinomialPowerTimesCosRewriting.HoldsForAllExponents .real :=
  rubi04_01_11Rule018XPowerTimesBinomialPowerTimesCosRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real StrictOrderLaws.real

theorem rubi04_01_11Rule018XPowerTimesBinomialPowerTimesCosRewriting_holds_complex : rubi04_01_11Rule018XPowerTimesBinomialPowerTimesCosRewriting.HoldsForAllExponents .complex :=
  rubi04_01_11Rule018XPowerTimesBinomialPowerTimesCosRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    StrictOrderLaws.complex

omit [CharZero 𝕜] in
/-- 4.1.11 #21: rewriting as the same integral. -/
theorem rubi04_01_11Rule021XPowerTimesBinomialPowerTimesSinUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_11Rule021XPowerTimesBinomialPowerTimesSinUnevaluated.conditions
      rubi04_01_11Rule021XPowerTimesBinomialPowerTimesSinUnevaluated.body rubi04_01_11Rule021XPowerTimesBinomialPowerTimesSinUnevaluated.result
      rubi04_01_11Rule021XPowerTimesBinomialPowerTimesSinUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi04_01_11Rule021XPowerTimesBinomialPowerTimesSinUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "m" = m, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi04_01_11Rule021XPowerTimesBinomialPowerTimesSinUnevaluated_holds_real : rubi04_01_11Rule021XPowerTimesBinomialPowerTimesSinUnevaluated.HoldsForAllExponents .real :=
  rubi04_01_11Rule021XPowerTimesBinomialPowerTimesSinUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi04_01_11Rule021XPowerTimesBinomialPowerTimesSinUnevaluated_holds_complex : rubi04_01_11Rule021XPowerTimesBinomialPowerTimesSinUnevaluated.HoldsForAllExponents .complex :=
  rubi04_01_11Rule021XPowerTimesBinomialPowerTimesSinUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 4.1.11 #22: rewriting as the same integral. -/
theorem rubi04_01_11Rule022XPowerTimesBinomialPowerTimesCosUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_11Rule022XPowerTimesBinomialPowerTimesCosUnevaluated.conditions
      rubi04_01_11Rule022XPowerTimesBinomialPowerTimesCosUnevaluated.body rubi04_01_11Rule022XPowerTimesBinomialPowerTimesCosUnevaluated.result
      rubi04_01_11Rule022XPowerTimesBinomialPowerTimesCosUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi04_01_11Rule022XPowerTimesBinomialPowerTimesCosUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "m" = m, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi04_01_11Rule022XPowerTimesBinomialPowerTimesCosUnevaluated_holds_real : rubi04_01_11Rule022XPowerTimesBinomialPowerTimesCosUnevaluated.HoldsForAllExponents .real :=
  rubi04_01_11Rule022XPowerTimesBinomialPowerTimesCosUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi04_01_11Rule022XPowerTimesBinomialPowerTimesCosUnevaluated_holds_complex : rubi04_01_11Rule022XPowerTimesBinomialPowerTimesCosUnevaluated.HoldsForAllExponents .complex :=
  rubi04_01_11Rule022XPowerTimesBinomialPowerTimesCosUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.1.11 #13: raising `p` by 1. -/
theorem rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (al : PowerAlgebraLaws I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopyNondegenerate.conditions
      rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopyNondegenerate.body rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopyNondegenerate.result
      rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hb1, hb2, hb3⟩ := hF
  obtain ⟨hi1, hl1, he1, hio1, ⟨hn1, hn2⟩, hn3⟩ := hcs
  subst he1
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * P.pow x n) (p + 1) :=
    hb3.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined x (n + (-1)) :=
    hb2.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hmi : (∃ k : ℤ, n + (-1) = k) ∨ I.lt 0 e :=
    hio1.imp (fun ⟨k, hk⟩ => ⟨k + (-1), by
      have hk := (I.toInt?_eq _ _).1 hk
      push_cast
      linear_combination hk⟩) id
  obtain ⟨hme, hmp⟩ := al.mul_base e t (n + (-1)) hmi hb1.self_of_nhds hd2.self_of_nhds
  have hme0 := K.ne_zero _ _ hme
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => a + b * P.pow v n) hd1.self_of_nhds
    (((K.hasDerivAt_comp_div (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _)).const_mul _).fun_mul (hasDerivAt_fun_comp (f := fun v => c + d * v) (fc.sin _)
    (((hasDerivAt_id' t).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  simp only [hmp]
  have hp1 : P.pow (a + b * P.pow t n) (p + 1) = P.pow (a + b * P.pow t n) p * (a + b * P.pow t n)
    ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb30 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow t (n + (-1)) = P.pow t n / t ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb20 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb20)).symm
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * P.pow t n) (p + 1) = W1 at *
  generalize P.pow (a + b * P.pow t n) p = W2 at *
  generalize P.pow e (n + (-1)) = W3 at *
  generalize P.pow t (n + (-1)) = W4 at *
  have hsc4 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn1 at *
  generalize I.cos (c + d * t) = cs1 at *
  generalize P.pow t n = W5 at *
  have hb1_e : e ≠ 0 := by
    rintro rfl
    simp at hb10
  have hb1_t : t ≠ 0 := by
    rintro rfl
    simp at hb10
  generalize hz3 : a + b * W5 = z3 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz3
  grind

theorem rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopyNondegenerate_holds_real : rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real PowerAlgebraLaws.real
    Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopyNondegenerate_holds_complex : rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopyNondegenerate.HoldsForAllExponents .complex :=
  rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    PowerAlgebraLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

omit [CharZero 𝕜] in
/-- 4.1.11 #14: raising `p` by 1. -/
theorem rubi04_01_11Rule014XPowerTimesBinomialPowerTimesCosReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (al : PowerAlgebraLaws I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_11Rule014XPowerTimesBinomialPowerTimesCosReductionNondegenerate.conditions
      rubi04_01_11Rule014XPowerTimesBinomialPowerTimesCosReductionNondegenerate.body rubi04_01_11Rule014XPowerTimesBinomialPowerTimesCosReductionNondegenerate.result
      rubi04_01_11Rule014XPowerTimesBinomialPowerTimesCosReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_11Rule014XPowerTimesBinomialPowerTimesCosReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hb1, hb2, hb3⟩ := hF
  obtain ⟨hi1, hl1, he1, hio1, ⟨hn1, hn2⟩, hn3⟩ := hcs
  subst he1
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * P.pow x n) (p + 1) :=
    hb3.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined x (n + (-1)) :=
    hb2.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hmi : (∃ k : ℤ, n + (-1) = k) ∨ I.lt 0 e :=
    hio1.imp (fun ⟨k, hk⟩ => ⟨k + (-1), by
      have hk := (I.toInt?_eq _ _).1 hk
      push_cast
      linear_combination hk⟩) id
  obtain ⟨hme, hmp⟩ := al.mul_base e t (n + (-1)) hmi hb1.self_of_nhds hd2.self_of_nhds
  have hme0 := K.ne_zero _ _ hme
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => a + b * P.pow v n) hd1.self_of_nhds
    (((K.hasDerivAt_comp_div (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _)).const_mul _).fun_mul (hasDerivAt_fun_comp (f := fun v => c + d * v) (fc.cos _)
    (((hasDerivAt_id' t).const_mul _).const_add _))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  simp only [hmp]
  have hp1 : P.pow (a + b * P.pow t n) (p + 1) = P.pow (a + b * P.pow t n) p * (a + b * P.pow t n)
    ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb30 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow t (n + (-1)) = P.pow t n / t ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb20 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb20)).symm
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * P.pow t n) (p + 1) = W1 at *
  generalize P.pow (a + b * P.pow t n) p = W2 at *
  generalize P.pow e (n + (-1)) = W3 at *
  generalize P.pow t (n + (-1)) = W4 at *
  have hsc4 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn1 at *
  generalize I.cos (c + d * t) = cs1 at *
  generalize P.pow t n = W5 at *
  have hb1_e : e ≠ 0 := by
    rintro rfl
    simp at hb10
  have hb1_t : t ≠ 0 := by
    rintro rfl
    simp at hb10
  generalize hz3 : a + b * W5 = z3 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz3
  grind

theorem rubi04_01_11Rule014XPowerTimesBinomialPowerTimesCosReductionNondegenerate_holds_real : rubi04_01_11Rule014XPowerTimesBinomialPowerTimesCosReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_11Rule014XPowerTimesBinomialPowerTimesCosReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real PowerAlgebraLaws.real
    Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_11Rule014XPowerTimesBinomialPowerTimesCosReductionNondegenerate_holds_complex : rubi04_01_11Rule014XPowerTimesBinomialPowerTimesCosReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi04_01_11Rule014XPowerTimesBinomialPowerTimesCosReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    PowerAlgebraLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_11Rule003BinomialPowerTimesSinReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_11Rule003BinomialPowerTimesSinReduction.conditions rubi04_01_11Rule003BinomialPowerTimesSinReduction.body rubi04_01_11Rule003BinomialPowerTimesSinReduction.result rubi04_01_11Rule003BinomialPowerTimesSinReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_11Rule003BinomialPowerTimesSinReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_11Rule003BinomialPowerTimesSinReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "p" = p, env "c" = c, env "d" = d at *
  obtain ⟨⟨k1, rfl⟩, Ho1, ⟨k2, rfl⟩, Ho2, H1, H2, H3⟩ := hc
  obtain ⟨H4, H5⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k2 : 𝕜)) (r := x ^ k2) k2 (L.pow.ne_zero _ _ H4)
      (by push_cast; ring) (rfl)
  have hz1 : x ^ (1 - k2) = (x ^ k2)⁻¹ * x := zpow_eq_of_exponent_shift (n := k2) (L.pow.ne_zero _ _ H4) (-1) 1
      (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := x) (e := -1 * (k2 : 𝕜) + 1) (r := (x ^ k2)⁻¹ * x) (1 - k2)
      ((L.pow.ne_zero _ _ H4))
      (by push_cast; ring) (hz1)
  have hz2 : x ^ (-k2) = (x ^ k2)⁻¹ := zpow_eq_of_exponent_shift (n := k2) (L.pow.ne_zero _ _ H4) (-1) 0 (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := x) (e := -1 * (k2 : 𝕜) + 1 + -1) (r := (x ^ k2)⁻¹) (-k2)
      ((L.pow.ne_zero _ _ H4))
      (by push_cast; ring) (hz2)
  have hz3 : x ^ (k2 - 1) = x ^ k2 * x⁻¹ := zpow_eq_of_exponent_shift (n := k2) (L.pow.ne_zero _ _ H4) 1 (-1)
      (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := x) (e := (k2 : 𝕜) + -1) (r := x ^ k2 * x⁻¹) (k2 - 1)
      ((L.pow.ne_zero _ _ H4))
      (by push_cast; ring) (hz3)
  have hp5 := L.pow_eq_of_zpow_eq (v := x) (e := -1 * (k2 : 𝕜)) (r := (x ^ k2)⁻¹) (-k2)
      ((L.pow.ne_zero _ _ H4))
      (by push_cast; ring) (hz2)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true] at H5 ⊢
  have hn1 : x ^ k2 * b + a ≠ 0 := fun h => (L.pow.ne_zero _ _ H5) (by linear_combination h)
  have hp6 := L.pow_eq_of_zpow_eq (v := a + b * x ^ k2) (e := (k1 : 𝕜)) (r := (x ^ k2 * b + a) ^ k1) k1
      (L.pow.ne_zero _ _ H5)
      (by push_cast; ring) (by
      rw [show a + b * x ^ k2 = (x ^ k2 * b + a) by ring, ])
  have hz4 : (x ^ k2 * b + a) ^ (k1 + 1) = (x ^ k2 * b + a) ^ k1 * (x ^ k2 * b + a) := zpow_eq_of_exponent_shift
      (n := k1) hn1 1 1 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp7 := L.pow_eq_of_zpow_eq (v := a + b * x ^ k2) (e := (k1 : 𝕜) + 1) (r := (x ^ k2 * b + a) ^ k1 *
      (x ^ k2 * b + a)) (k1 + 1) ((L.pow.ne_zero _ _ H5))
      (by push_cast; ring) (by
      rw [show a + b * x ^ k2 = (x ^ k2 * b + a) by ring, hz4])
  have hp8 := L.pow_eq_of_zpow_eq (v := a + b * x ^ k2) (e := (k1 : 𝕜) + 1 + -1) (r :=
      (x ^ k2 * b + a) ^ k1) k1 ((L.pow.ne_zero _ _ H5))
      (by push_cast; ring) (by
      rw [show a + b * x ^ k2 = (x ^ k2 * b + a) by ring, ])
  simp only [hp6.2, hp7.2, hp8.2, and_true]
  have hn2 : (k2 : 𝕜) ≠ 0 := fun h => O.combination _ _ _ _ 1 0 2 (by decide) Ho2 Ho2
      (by push_cast; linear_combination h)
  have hn3 : (k1 : 𝕜) + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn4 : b * (k2 : 𝕜) * ((k1 : 𝕜) + 1) ≠ 0 := by
    rw [show b * (k2 : 𝕜) * ((k1 : 𝕜) + 1) = b * (k2 : 𝕜) * ((k1 : 𝕜) + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H2) (hn2)) (hn3)
  refine ⟨⟨⟨hp5.1, hp1.1, hp7.1⟩, hp2.1, hp1.1, hp7.1⟩, ⟨⟨⟨⟨hp2.1, hp1.1, hp7.1⟩, hn4⟩, hn4⟩, hn4⟩,
      ?_⟩
  have hx1 : x ^ k2 ≠ 0 := (zpow_ne_zero k2 (L.pow.ne_zero _ _ H4))
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H4)
  have hn5 : (k1 : 𝕜) + 1 ≠ 0 := fun h => hn3 (by linear_combination h)
  generalize x ^ k2 = X1 at *
  generalize (X1 * b + a) ^ k1 = X2 at *
  generalize I.sin (c + d * x) = X3 at *
  generalize I.cos (c + d * x) = X4 at *
  generalize eD1 : (k1 : 𝕜) + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_01_11Rule003BinomialPowerTimesSinReduction_holds_real : rubi04_01_11Rule003BinomialPowerTimesSinReduction.HoldsForAllExponents .real := rubi04_01_11Rule003BinomialPowerTimesSinReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi04_01_11Rule003BinomialPowerTimesSinReduction_holds_complex : rubi04_01_11Rule003BinomialPowerTimesSinReduction.HoldsForAllExponents .complex := rubi04_01_11Rule003BinomialPowerTimesSinReduction_holds_of_laws InterpretationLaws.complex .complex

theorem rubi04_01_11Rule003BinomialPowerTimesSinReductionListCopy_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_11Rule003BinomialPowerTimesSinReductionListCopy.conditions rubi04_01_11Rule003BinomialPowerTimesSinReductionListCopy.body
        rubi04_01_11Rule003BinomialPowerTimesSinReductionListCopy.result rubi04_01_11Rule003BinomialPowerTimesSinReductionListCopy.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_11Rule003BinomialPowerTimesSinReductionListCopy) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_11Rule003BinomialPowerTimesSinReductionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "p" = p, env "c" = c, env "d" = d at *
  obtain ⟨⟨k1, rfl⟩, Ho1, ⟨k2, rfl⟩, Ho2, H1, H2, H3⟩ := hc
  obtain ⟨H4, H5⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k2 : 𝕜)) (r := x ^ k2) k2 (L.pow.ne_zero _ _ H4)
      (by push_cast; ring) (rfl)
  have hz1 : x ^ (1 - k2) = (x ^ k2)⁻¹ * x := zpow_eq_of_exponent_shift (n := k2) (L.pow.ne_zero _ _ H4) (-1) 1
      (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := x) (e := -1 * (k2 : 𝕜) + 1) (r := (x ^ k2)⁻¹ * x) (1 - k2)
      ((L.pow.ne_zero _ _ H4))
      (by push_cast; ring) (hz1)
  have hz2 : x ^ (-k2) = (x ^ k2)⁻¹ := zpow_eq_of_exponent_shift (n := k2) (L.pow.ne_zero _ _ H4) (-1) 0 (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := x) (e := -1 * (k2 : 𝕜) + 1 + -1) (r := (x ^ k2)⁻¹) (-k2)
      ((L.pow.ne_zero _ _ H4))
      (by push_cast; ring) (hz2)
  have hz3 : x ^ (k2 - 1) = x ^ k2 * x⁻¹ := zpow_eq_of_exponent_shift (n := k2) (L.pow.ne_zero _ _ H4) 1 (-1)
      (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := x) (e := (k2 : 𝕜) + -1) (r := x ^ k2 * x⁻¹) (k2 - 1)
      ((L.pow.ne_zero _ _ H4))
      (by push_cast; ring) (hz3)
  have hp5 := L.pow_eq_of_zpow_eq (v := x) (e := -1 * (k2 : 𝕜)) (r := (x ^ k2)⁻¹) (-k2)
      ((L.pow.ne_zero _ _ H4))
      (by push_cast; ring) (hz2)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true] at H5 ⊢
  have hn1 : x ^ k2 * b + a ≠ 0 := fun h => (L.pow.ne_zero _ _ H5) (by linear_combination h)
  have hp6 := L.pow_eq_of_zpow_eq (v := a + b * x ^ k2) (e := (k1 : 𝕜)) (r := (x ^ k2 * b + a) ^ k1) k1
      (L.pow.ne_zero _ _ H5)
      (by push_cast; ring) (by
      rw [show a + b * x ^ k2 = (x ^ k2 * b + a) by ring, ])
  have hz4 : (x ^ k2 * b + a) ^ (k1 + 1) = (x ^ k2 * b + a) ^ k1 * (x ^ k2 * b + a) := zpow_eq_of_exponent_shift
      (n := k1) hn1 1 1 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp7 := L.pow_eq_of_zpow_eq (v := a + b * x ^ k2) (e := (k1 : 𝕜) + 1) (r := (x ^ k2 * b + a) ^ k1 *
      (x ^ k2 * b + a)) (k1 + 1) ((L.pow.ne_zero _ _ H5))
      (by push_cast; ring) (by
      rw [show a + b * x ^ k2 = (x ^ k2 * b + a) by ring, hz4])
  have hp8 := L.pow_eq_of_zpow_eq (v := a + b * x ^ k2) (e := (k1 : 𝕜) + 1 + -1) (r :=
      (x ^ k2 * b + a) ^ k1) k1 ((L.pow.ne_zero _ _ H5))
      (by push_cast; ring) (by
      rw [show a + b * x ^ k2 = (x ^ k2 * b + a) by ring, ])
  simp only [hp6.2, hp7.2, hp8.2, and_true]
  have hn2 : (k2 : 𝕜) ≠ 0 := fun h => O.combination _ _ _ _ 1 0 2 (by decide) Ho2 Ho2
      (by push_cast; linear_combination h)
  have hn3 : (k1 : 𝕜) + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn4 : b * (k2 : 𝕜) * ((k1 : 𝕜) + 1) ≠ 0 := by
    rw [show b * (k2 : 𝕜) * ((k1 : 𝕜) + 1) = b * (k2 : 𝕜) * ((k1 : 𝕜) + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H2) (hn2)) (hn3)
  refine ⟨⟨⟨hp5.1, hp1.1, hp7.1⟩, hp2.1, hp1.1, hp7.1⟩, ⟨⟨⟨⟨hp2.1, hp1.1, hp7.1⟩, hn4⟩, hn4⟩, hn4⟩,
      ?_⟩
  have hx1 : x ^ k2 ≠ 0 := (zpow_ne_zero k2 (L.pow.ne_zero _ _ H4))
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H4)
  have hn5 : (k1 : 𝕜) + 1 ≠ 0 := fun h => hn3 (by linear_combination h)
  generalize x ^ k2 = X1 at *
  generalize (X1 * b + a) ^ k1 = X2 at *
  generalize I.sin (c + d * x) = X3 at *
  generalize I.cos (c + d * x) = X4 at *
  generalize eD1 : (k1 : 𝕜) + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_01_11Rule003BinomialPowerTimesSinReductionListCopy_holds_real : rubi04_01_11Rule003BinomialPowerTimesSinReductionListCopy.HoldsForAllExponents .real :=
    rubi04_01_11Rule003BinomialPowerTimesSinReductionListCopy_holds_of_laws InterpretationLaws.real .real

theorem rubi04_01_11Rule003BinomialPowerTimesSinReductionListCopy_holds_complex : rubi04_01_11Rule003BinomialPowerTimesSinReductionListCopy.HoldsForAllExponents .complex :=
    rubi04_01_11Rule003BinomialPowerTimesSinReductionListCopy_holds_of_laws InterpretationLaws.complex .complex

theorem rubi04_01_11Rule004BinomialPowerTimesCosReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_11Rule004BinomialPowerTimesCosReduction.conditions rubi04_01_11Rule004BinomialPowerTimesCosReduction.body rubi04_01_11Rule004BinomialPowerTimesCosReduction.result rubi04_01_11Rule004BinomialPowerTimesCosReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_11Rule004BinomialPowerTimesCosReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_11Rule004BinomialPowerTimesCosReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "p" = p, env "c" = c, env "d" = d at *
  obtain ⟨⟨k1, rfl⟩, Ho1, ⟨k2, rfl⟩, Ho2, H1, H2, H3⟩ := hc
  obtain ⟨H4, H5⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k2 : 𝕜)) (r := x ^ k2) k2 (L.pow.ne_zero _ _ H4)
      (by push_cast; ring) (rfl)
  have hz1 : x ^ (1 - k2) = (x ^ k2)⁻¹ * x := zpow_eq_of_exponent_shift (n := k2) (L.pow.ne_zero _ _ H4) (-1) 1
      (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := x) (e := -1 * (k2 : 𝕜) + 1) (r := (x ^ k2)⁻¹ * x) (1 - k2)
      ((L.pow.ne_zero _ _ H4))
      (by push_cast; ring) (hz1)
  have hz2 : x ^ (-k2) = (x ^ k2)⁻¹ := zpow_eq_of_exponent_shift (n := k2) (L.pow.ne_zero _ _ H4) (-1) 0 (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := x) (e := -1 * (k2 : 𝕜) + 1 + -1) (r := (x ^ k2)⁻¹) (-k2)
      ((L.pow.ne_zero _ _ H4))
      (by push_cast; ring) (hz2)
  have hz3 : x ^ (k2 - 1) = x ^ k2 * x⁻¹ := zpow_eq_of_exponent_shift (n := k2) (L.pow.ne_zero _ _ H4) 1 (-1)
      (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := x) (e := (k2 : 𝕜) + -1) (r := x ^ k2 * x⁻¹) (k2 - 1)
      ((L.pow.ne_zero _ _ H4))
      (by push_cast; ring) (hz3)
  have hp5 := L.pow_eq_of_zpow_eq (v := x) (e := -1 * (k2 : 𝕜)) (r := (x ^ k2)⁻¹) (-k2)
      ((L.pow.ne_zero _ _ H4))
      (by push_cast; ring) (hz2)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true] at H5 ⊢
  have hn1 : x ^ k2 * b + a ≠ 0 := fun h => (L.pow.ne_zero _ _ H5) (by linear_combination h)
  have hp6 := L.pow_eq_of_zpow_eq (v := a + b * x ^ k2) (e := (k1 : 𝕜)) (r := (x ^ k2 * b + a) ^ k1) k1
      (L.pow.ne_zero _ _ H5)
      (by push_cast; ring) (by
      rw [show a + b * x ^ k2 = (x ^ k2 * b + a) by ring, ])
  have hz4 : (x ^ k2 * b + a) ^ (k1 + 1) = (x ^ k2 * b + a) ^ k1 * (x ^ k2 * b + a) := zpow_eq_of_exponent_shift
      (n := k1) hn1 1 1 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp7 := L.pow_eq_of_zpow_eq (v := a + b * x ^ k2) (e := (k1 : 𝕜) + 1) (r := (x ^ k2 * b + a) ^ k1 *
      (x ^ k2 * b + a)) (k1 + 1) ((L.pow.ne_zero _ _ H5))
      (by push_cast; ring) (by
      rw [show a + b * x ^ k2 = (x ^ k2 * b + a) by ring, hz4])
  have hp8 := L.pow_eq_of_zpow_eq (v := a + b * x ^ k2) (e := (k1 : 𝕜) + 1 + -1) (r :=
      (x ^ k2 * b + a) ^ k1) k1 ((L.pow.ne_zero _ _ H5))
      (by push_cast; ring) (by
      rw [show a + b * x ^ k2 = (x ^ k2 * b + a) by ring, ])
  simp only [hp6.2, hp7.2, hp8.2, and_true]
  have hn2 : (k2 : 𝕜) ≠ 0 := fun h => O.combination _ _ _ _ 1 0 2 (by decide) Ho2 Ho2
      (by push_cast; linear_combination h)
  have hn3 : (k1 : 𝕜) + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn4 : b * (k2 : 𝕜) * ((k1 : 𝕜) + 1) ≠ 0 := by
    rw [show b * (k2 : 𝕜) * ((k1 : 𝕜) + 1) = b * (k2 : 𝕜) * ((k1 : 𝕜) + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H2) (hn2)) (hn3)
  refine ⟨⟨⟨hp5.1, hp1.1, hp7.1⟩, hp2.1, hp1.1, hp7.1⟩, ⟨⟨⟨⟨hp2.1, hp1.1, hp7.1⟩, hn4⟩, hn4⟩, hn4⟩,
      ?_⟩
  have hx1 : x ^ k2 ≠ 0 := (zpow_ne_zero k2 (L.pow.ne_zero _ _ H4))
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H4)
  have hn5 : (k1 : 𝕜) + 1 ≠ 0 := fun h => hn3 (by linear_combination h)
  generalize x ^ k2 = X1 at *
  generalize (X1 * b + a) ^ k1 = X2 at *
  generalize I.cos (c + d * x) = X3 at *
  generalize I.sin (c + d * x) = X4 at *
  generalize eD1 : (k1 : 𝕜) + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_01_11Rule004BinomialPowerTimesCosReduction_holds_real : rubi04_01_11Rule004BinomialPowerTimesCosReduction.HoldsForAllExponents .real := rubi04_01_11Rule004BinomialPowerTimesCosReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi04_01_11Rule004BinomialPowerTimesCosReduction_holds_complex : rubi04_01_11Rule004BinomialPowerTimesCosReduction.HoldsForAllExponents .complex := rubi04_01_11Rule004BinomialPowerTimesCosReduction_holds_of_laws InterpretationLaws.complex .complex

theorem rubi04_01_11Rule004BinomialPowerTimesCosReductionListCopy_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_11Rule004BinomialPowerTimesCosReductionListCopy.conditions rubi04_01_11Rule004BinomialPowerTimesCosReductionListCopy.body
        rubi04_01_11Rule004BinomialPowerTimesCosReductionListCopy.result rubi04_01_11Rule004BinomialPowerTimesCosReductionListCopy.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_11Rule004BinomialPowerTimesCosReductionListCopy) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_11Rule004BinomialPowerTimesCosReductionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "p" = p, env "c" = c, env "d" = d at *
  obtain ⟨⟨k1, rfl⟩, Ho1, ⟨k2, rfl⟩, Ho2, H1, H2, H3⟩ := hc
  obtain ⟨H4, H5⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k2 : 𝕜)) (r := x ^ k2) k2 (L.pow.ne_zero _ _ H4)
      (by push_cast; ring) (rfl)
  have hz1 : x ^ (1 - k2) = (x ^ k2)⁻¹ * x := zpow_eq_of_exponent_shift (n := k2) (L.pow.ne_zero _ _ H4) (-1) 1
      (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := x) (e := -1 * (k2 : 𝕜) + 1) (r := (x ^ k2)⁻¹ * x) (1 - k2)
      ((L.pow.ne_zero _ _ H4))
      (by push_cast; ring) (hz1)
  have hz2 : x ^ (-k2) = (x ^ k2)⁻¹ := zpow_eq_of_exponent_shift (n := k2) (L.pow.ne_zero _ _ H4) (-1) 0 (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := x) (e := -1 * (k2 : 𝕜) + 1 + -1) (r := (x ^ k2)⁻¹) (-k2)
      ((L.pow.ne_zero _ _ H4))
      (by push_cast; ring) (hz2)
  have hz3 : x ^ (k2 - 1) = x ^ k2 * x⁻¹ := zpow_eq_of_exponent_shift (n := k2) (L.pow.ne_zero _ _ H4) 1 (-1)
      (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := x) (e := (k2 : 𝕜) + -1) (r := x ^ k2 * x⁻¹) (k2 - 1)
      ((L.pow.ne_zero _ _ H4))
      (by push_cast; ring) (hz3)
  have hp5 := L.pow_eq_of_zpow_eq (v := x) (e := -1 * (k2 : 𝕜)) (r := (x ^ k2)⁻¹) (-k2)
      ((L.pow.ne_zero _ _ H4))
      (by push_cast; ring) (hz2)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true] at H5 ⊢
  have hn1 : x ^ k2 * b + a ≠ 0 := fun h => (L.pow.ne_zero _ _ H5) (by linear_combination h)
  have hp6 := L.pow_eq_of_zpow_eq (v := a + b * x ^ k2) (e := (k1 : 𝕜)) (r := (x ^ k2 * b + a) ^ k1) k1
      (L.pow.ne_zero _ _ H5)
      (by push_cast; ring) (by
      rw [show a + b * x ^ k2 = (x ^ k2 * b + a) by ring, ])
  have hz4 : (x ^ k2 * b + a) ^ (k1 + 1) = (x ^ k2 * b + a) ^ k1 * (x ^ k2 * b + a) := zpow_eq_of_exponent_shift
      (n := k1) hn1 1 1 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp7 := L.pow_eq_of_zpow_eq (v := a + b * x ^ k2) (e := (k1 : 𝕜) + 1) (r := (x ^ k2 * b + a) ^ k1 *
      (x ^ k2 * b + a)) (k1 + 1) ((L.pow.ne_zero _ _ H5))
      (by push_cast; ring) (by
      rw [show a + b * x ^ k2 = (x ^ k2 * b + a) by ring, hz4])
  have hp8 := L.pow_eq_of_zpow_eq (v := a + b * x ^ k2) (e := (k1 : 𝕜) + 1 + -1) (r :=
      (x ^ k2 * b + a) ^ k1) k1 ((L.pow.ne_zero _ _ H5))
      (by push_cast; ring) (by
      rw [show a + b * x ^ k2 = (x ^ k2 * b + a) by ring, ])
  simp only [hp6.2, hp7.2, hp8.2, and_true]
  have hn2 : (k2 : 𝕜) ≠ 0 := fun h => O.combination _ _ _ _ 1 0 2 (by decide) Ho2 Ho2
      (by push_cast; linear_combination h)
  have hn3 : (k1 : 𝕜) + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn4 : b * (k2 : 𝕜) * ((k1 : 𝕜) + 1) ≠ 0 := by
    rw [show b * (k2 : 𝕜) * ((k1 : 𝕜) + 1) = b * (k2 : 𝕜) * ((k1 : 𝕜) + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H2) (hn2)) (hn3)
  refine ⟨⟨⟨hp5.1, hp1.1, hp7.1⟩, hp2.1, hp1.1, hp7.1⟩, ⟨⟨⟨⟨hp2.1, hp1.1, hp7.1⟩, hn4⟩, hn4⟩, hn4⟩,
      ?_⟩
  have hx1 : x ^ k2 ≠ 0 := (zpow_ne_zero k2 (L.pow.ne_zero _ _ H4))
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H4)
  have hn5 : (k1 : 𝕜) + 1 ≠ 0 := fun h => hn3 (by linear_combination h)
  generalize x ^ k2 = X1 at *
  generalize (X1 * b + a) ^ k1 = X2 at *
  generalize I.cos (c + d * x) = X3 at *
  generalize I.sin (c + d * x) = X4 at *
  generalize eD1 : (k1 : 𝕜) + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_01_11Rule004BinomialPowerTimesCosReductionListCopy_holds_real : rubi04_01_11Rule004BinomialPowerTimesCosReductionListCopy.HoldsForAllExponents .real :=
    rubi04_01_11Rule004BinomialPowerTimesCosReductionListCopy_holds_of_laws InterpretationLaws.real .real

theorem rubi04_01_11Rule004BinomialPowerTimesCosReductionListCopy_holds_complex : rubi04_01_11Rule004BinomialPowerTimesCosReductionListCopy.HoldsForAllExponents .complex :=
    rubi04_01_11Rule004BinomialPowerTimesCosReductionListCopy_holds_of_laws InterpretationLaws.complex .complex

theorem rubi04_01_11Rule015XPowerTimesBinomialPowerTimesSinReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_11Rule015XPowerTimesBinomialPowerTimesSinReduction.conditions rubi04_01_11Rule015XPowerTimesBinomialPowerTimesSinReduction.body rubi04_01_11Rule015XPowerTimesBinomialPowerTimesSinReduction.result rubi04_01_11Rule015XPowerTimesBinomialPowerTimesSinReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_11Rule015XPowerTimesBinomialPowerTimesSinReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_11Rule015XPowerTimesBinomialPowerTimesSinReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p, env "c" = c,
      env "d" = d at *
  obtain ⟨⟨k1, rfl⟩, Ho1, ⟨k2, rfl⟩, Hg1, Ho2, -, H1, H2, H3, H4⟩ := hc
  obtain ⟨H5, H6, H7⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k2 : 𝕜)) (r := x ^ k2) k2 (L.pow.ne_zero _ _ H6)
      (by push_cast; ring) (rfl)
  have hz1 : x ^ (1 - k2) = (x ^ k2)⁻¹ * x := zpow_eq_of_exponent_shift (n := k2) (L.pow.ne_zero _ _ H5) (-1) 1
      (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb1 : x ^ (1 - k2) = (x ^ k2)⁻¹ * x := hz1
  have hp2 := L.shift (v := x) (e := m + -1 * (k2 : 𝕜) + 1) (r := P.pow x m * ((x ^ k2)⁻¹ * x)) 1
      (1 - k2) H5 rfl
      (by push_cast; ring) (by
          rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hz2 : x ^ (-k2) = (x ^ k2)⁻¹ := zpow_eq_of_exponent_shift (n := k2) (L.pow.ne_zero _ _ H5) (-1) 0 (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb2 : x ^ (-k2) = (x ^ k2)⁻¹ := hz2
  have hp3 := L.shift (v := x) (e := m + -1 * (k2 : 𝕜) + 1 + -1) (r := P.pow x m * (x ^ k2)⁻¹) 1
      (-k2) H5 rfl
      (by push_cast; ring) (by
          rw [hb2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hz3 : x ^ (k2 - 1) = x ^ k2 * x⁻¹ := zpow_eq_of_exponent_shift (n := k2) (L.pow.ne_zero _ _ H5) 1 (-1)
      (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := x) (e := (k2 : 𝕜) + -1) (r := x ^ k2 * x⁻¹) (k2 - 1)
      ((L.pow.ne_zero _ _ H5))
      (by push_cast; ring) (hz3)
  have hp5 := L.shift (v := x) (e := m + -1 * (k2 : 𝕜)) (r := P.pow x m * (x ^ k2)⁻¹) 1 (-k2) H5 rfl
      (by push_cast; ring) (by
          rw [hb2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true] at H7 ⊢
  have hn1 : x ^ k2 * b + a ≠ 0 := fun h => (L.pow.ne_zero _ _ H7) (by linear_combination h)
  have hp6 := L.pow_eq_of_zpow_eq (v := a + b * x ^ k2) (e := (k1 : 𝕜)) (r := (x ^ k2 * b + a) ^ k1) k1
      (L.pow.ne_zero _ _ H7)
      (by push_cast; ring) (by
      rw [show a + b * x ^ k2 = (x ^ k2 * b + a) by ring, ])
  have hz4 : (x ^ k2 * b + a) ^ (k1 + 1) = (x ^ k2 * b + a) ^ k1 * (x ^ k2 * b + a) := zpow_eq_of_exponent_shift
      (n := k1) hn1 1 1 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp7 := L.pow_eq_of_zpow_eq (v := a + b * x ^ k2) (e := (k1 : 𝕜) + 1) (r := (x ^ k2 * b + a) ^ k1 *
      (x ^ k2 * b + a)) (k1 + 1) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (by
      rw [show a + b * x ^ k2 = (x ^ k2 * b + a) by ring, hz4])
  have hp8 := L.pow_eq_of_zpow_eq (v := a + b * x ^ k2) (e := (k1 : 𝕜) + 1 + -1) (r :=
      (x ^ k2 * b + a) ^ k1) k1 ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (by
      rw [show a + b * x ^ k2 = (x ^ k2 * b + a) by ring, ])
  simp only [hp6.2, hp7.2, hp8.2, and_true]
  have hn2 : (k1 : 𝕜) + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn3 : b * (k2 : 𝕜) * ((k1 : 𝕜) + 1) ≠ 0 := by
    rw [show b * (k2 : 𝕜) * ((k1 : 𝕜) + 1) = b * (k2 : 𝕜) * ((k1 : 𝕜) + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H3) ((L.root_of_pos _ Hg1).2)) (hn2)
  refine ⟨⟨⟨hp5.1, hp1.1, hp7.1⟩, hp2.1, hp1.1, hp7.1⟩, ⟨⟨⟨⟨hp2.1, hp1.1, hp7.1⟩, hn3⟩, hn3⟩, hn3⟩,
      ?_⟩
  have hx1 : x ^ k2 ≠ 0 := (zpow_ne_zero k2 (L.pow.ne_zero _ _ H5))
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hx3 : (k2 : 𝕜) ≠ 0 := (L.root_of_pos _ Hg1).2
  have hn4 : (k1 : 𝕜) + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize P.pow x m = X1 at *
  generalize x ^ k2 = X2 at *
  generalize (X2 * b + a) ^ k1 = X3 at *
  generalize I.sin (c + d * x) = X4 at *
  generalize I.cos (c + d * x) = X5 at *
  generalize eD1 : (k1 : 𝕜) + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_01_11Rule015XPowerTimesBinomialPowerTimesSinReduction_holds_real : rubi04_01_11Rule015XPowerTimesBinomialPowerTimesSinReduction.HoldsForAllExponents .real := rubi04_01_11Rule015XPowerTimesBinomialPowerTimesSinReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi04_01_11Rule015XPowerTimesBinomialPowerTimesSinReduction_holds_complex : rubi04_01_11Rule015XPowerTimesBinomialPowerTimesSinReduction.HoldsForAllExponents .complex := rubi04_01_11Rule015XPowerTimesBinomialPowerTimesSinReduction_holds_of_laws InterpretationLaws.complex .complex

theorem rubi04_01_11Rule016XPowerTimesBinomialPowerTimesCosReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_11Rule016XPowerTimesBinomialPowerTimesCosReduction.conditions rubi04_01_11Rule016XPowerTimesBinomialPowerTimesCosReduction.body rubi04_01_11Rule016XPowerTimesBinomialPowerTimesCosReduction.result rubi04_01_11Rule016XPowerTimesBinomialPowerTimesCosReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_11Rule016XPowerTimesBinomialPowerTimesCosReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_11Rule016XPowerTimesBinomialPowerTimesCosReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p, env "c" = c,
      env "d" = d at *
  obtain ⟨⟨k1, rfl⟩, Ho1, ⟨k2, rfl⟩, Hg1, Ho2, -, H1, H2, H3, H4⟩ := hc
  obtain ⟨H5, H6, H7⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k2 : 𝕜)) (r := x ^ k2) k2 (L.pow.ne_zero _ _ H6)
      (by push_cast; ring) (rfl)
  have hz1 : x ^ (1 - k2) = (x ^ k2)⁻¹ * x := zpow_eq_of_exponent_shift (n := k2) (L.pow.ne_zero _ _ H5) (-1) 1
      (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb1 : x ^ (1 - k2) = (x ^ k2)⁻¹ * x := hz1
  have hp2 := L.shift (v := x) (e := m + -1 * (k2 : 𝕜) + 1) (r := P.pow x m * ((x ^ k2)⁻¹ * x)) 1
      (1 - k2) H5 rfl
      (by push_cast; ring) (by
          rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hz2 : x ^ (-k2) = (x ^ k2)⁻¹ := zpow_eq_of_exponent_shift (n := k2) (L.pow.ne_zero _ _ H5) (-1) 0 (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb2 : x ^ (-k2) = (x ^ k2)⁻¹ := hz2
  have hp3 := L.shift (v := x) (e := m + -1 * (k2 : 𝕜) + 1 + -1) (r := P.pow x m * (x ^ k2)⁻¹) 1
      (-k2) H5 rfl
      (by push_cast; ring) (by
          rw [hb2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hz3 : x ^ (k2 - 1) = x ^ k2 * x⁻¹ := zpow_eq_of_exponent_shift (n := k2) (L.pow.ne_zero _ _ H5) 1 (-1)
      (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := x) (e := (k2 : 𝕜) + -1) (r := x ^ k2 * x⁻¹) (k2 - 1)
      ((L.pow.ne_zero _ _ H5))
      (by push_cast; ring) (hz3)
  have hp5 := L.shift (v := x) (e := m + -1 * (k2 : 𝕜)) (r := P.pow x m * (x ^ k2)⁻¹) 1 (-k2) H5 rfl
      (by push_cast; ring) (by
          rw [hb2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true] at H7 ⊢
  have hn1 : x ^ k2 * b + a ≠ 0 := fun h => (L.pow.ne_zero _ _ H7) (by linear_combination h)
  have hp6 := L.pow_eq_of_zpow_eq (v := a + b * x ^ k2) (e := (k1 : 𝕜)) (r := (x ^ k2 * b + a) ^ k1) k1
      (L.pow.ne_zero _ _ H7)
      (by push_cast; ring) (by
      rw [show a + b * x ^ k2 = (x ^ k2 * b + a) by ring, ])
  have hz4 : (x ^ k2 * b + a) ^ (k1 + 1) = (x ^ k2 * b + a) ^ k1 * (x ^ k2 * b + a) := zpow_eq_of_exponent_shift
      (n := k1) hn1 1 1 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp7 := L.pow_eq_of_zpow_eq (v := a + b * x ^ k2) (e := (k1 : 𝕜) + 1) (r := (x ^ k2 * b + a) ^ k1 *
      (x ^ k2 * b + a)) (k1 + 1) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (by
      rw [show a + b * x ^ k2 = (x ^ k2 * b + a) by ring, hz4])
  have hp8 := L.pow_eq_of_zpow_eq (v := a + b * x ^ k2) (e := (k1 : 𝕜) + 1 + -1) (r :=
      (x ^ k2 * b + a) ^ k1) k1 ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (by
      rw [show a + b * x ^ k2 = (x ^ k2 * b + a) by ring, ])
  simp only [hp6.2, hp7.2, hp8.2, and_true]
  have hn2 : (k1 : 𝕜) + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn3 : b * (k2 : 𝕜) * ((k1 : 𝕜) + 1) ≠ 0 := by
    rw [show b * (k2 : 𝕜) * ((k1 : 𝕜) + 1) = b * (k2 : 𝕜) * ((k1 : 𝕜) + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H3) ((L.root_of_pos _ Hg1).2)) (hn2)
  refine ⟨⟨⟨hp5.1, hp1.1, hp7.1⟩, hp2.1, hp1.1, hp7.1⟩, ⟨⟨⟨⟨hp2.1, hp1.1, hp7.1⟩, hn3⟩, hn3⟩, hn3⟩,
      ?_⟩
  have hx1 : x ^ k2 ≠ 0 := (zpow_ne_zero k2 (L.pow.ne_zero _ _ H5))
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hx3 : (k2 : 𝕜) ≠ 0 := (L.root_of_pos _ Hg1).2
  have hn4 : (k1 : 𝕜) + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize P.pow x m = X1 at *
  generalize x ^ k2 = X2 at *
  generalize (X2 * b + a) ^ k1 = X3 at *
  generalize I.cos (c + d * x) = X4 at *
  generalize I.sin (c + d * x) = X5 at *
  generalize eD1 : (k1 : 𝕜) + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_01_11Rule016XPowerTimesBinomialPowerTimesCosReduction_holds_real : rubi04_01_11Rule016XPowerTimesBinomialPowerTimesCosReduction.HoldsForAllExponents .real := rubi04_01_11Rule016XPowerTimesBinomialPowerTimesCosReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi04_01_11Rule016XPowerTimesBinomialPowerTimesCosReduction_holds_complex : rubi04_01_11Rule016XPowerTimesBinomialPowerTimesCosReduction.HoldsForAllExponents .complex := rubi04_01_11Rule016XPowerTimesBinomialPowerTimesCosReduction_holds_of_laws InterpretationLaws.complex .complex

theorem rubi04_01_11Rule001BinomialPowerTimesSinRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_11Rule001BinomialPowerTimesSinRewriting.conditions rubi04_01_11Rule001BinomialPowerTimesSinRewriting.body rubi04_01_11Rule001BinomialPowerTimesSinRewriting.result rubi04_01_11Rule001BinomialPowerTimesSinRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_11Rule001BinomialPowerTimesSinRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "p" = p, env "c" = c, env "d" = d at *
  obtain ⟨⟨k1, rfl⟩, Hg1, H1, H2, H3, H4⟩ := hc
  obtain ⟨H5, H6⟩ := hF
  have hn1 : P.pow x n * b + a ≠ 0 := fun h => (L.pow.ne_zero _ _ H6) (by linear_combination h)
  have hp1 := L.pow_eq_of_zpow_eq (v := a + b * P.pow x n) (e := (k1 : 𝕜)) (r := (P.pow x n * b + a) ^ k1) k1
      (L.pow.ne_zero _ _ H6)
      (by push_cast; ring) (by
      rw [show a + b * P.pow x n = (P.pow x n * b + a) by ring, ])
  simp only [hp1.2, and_true]
  refine ⟨⟨H5, hp1.1⟩, ?_⟩
  ring

theorem rubi04_01_11Rule001BinomialPowerTimesSinRewriting_holds_real : rubi04_01_11Rule001BinomialPowerTimesSinRewriting.HoldsForAllExponents .real := rubi04_01_11Rule001BinomialPowerTimesSinRewriting_holds_of_laws InterpretationLaws.real

theorem rubi04_01_11Rule001BinomialPowerTimesSinRewriting_holds_complex : rubi04_01_11Rule001BinomialPowerTimesSinRewriting.HoldsForAllExponents .complex := rubi04_01_11Rule001BinomialPowerTimesSinRewriting_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopy_holds_complex : rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopy.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopy, rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "p")) (by simp [rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopy])
      have h1 := h (.gt (.int (-1)) (.var "p")) (by simp [rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopy])
      have h2 := h (.eq (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (by simp [rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopy])
      have h3 := h (.or (.int (.var "n")) (.gt (.var "e") (.int 0))) (by simp [rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopy])
      have h4 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopy])
      have h5 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopyNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopy_holds_real : rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopy.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopy, rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "p")) (by simp [rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopy])
      have h1 := h (.gt (.int (-1)) (.var "p")) (by simp [rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopy])
      have h2 := h (.eq (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (by simp [rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopy])
      have h3 := h (.or (.int (.var "n")) (.gt (.var "e") (.int 0))) (by simp [rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopy])
      have h4 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopy])
      have h5 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopyNondegenerate_holds_real

theorem OSR.Rubi.rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopy_holds_real_integer_exponents : rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopy, rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "p")) (by simp [rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopy])
      have h1 := h (.gt (.int (-1)) (.var "p")) (by simp [rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopy])
      have h2 := h (.eq (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (by simp [rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopy])
      have h3 := h (.or (.int (.var "n")) (.gt (.var "e") (.int 0))) (by simp [rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopy])
      have h4 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopy])
      have h5 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopyNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_01_11Rule014XPowerTimesBinomialPowerTimesCosReduction_holds_complex : rubi04_01_11Rule014XPowerTimesBinomialPowerTimesCosReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_01_11Rule014XPowerTimesBinomialPowerTimesCosReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi04_01_11Rule014XPowerTimesBinomialPowerTimesCosReduction, rubi04_01_11Rule014XPowerTimesBinomialPowerTimesCosReductionNondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "p")) (by simp [rubi04_01_11Rule014XPowerTimesBinomialPowerTimesCosReduction])
      have h1 := h (.gt (.int (-1)) (.var "p")) (by simp [rubi04_01_11Rule014XPowerTimesBinomialPowerTimesCosReduction])
      have h2 := h (.eq (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (by simp [rubi04_01_11Rule014XPowerTimesBinomialPowerTimesCosReduction])
      have h3 := h (.or (.int (.var "n")) (.gt (.var "e") (.int 0))) (by simp [rubi04_01_11Rule014XPowerTimesBinomialPowerTimesCosReduction])
      have h4 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_11Rule014XPowerTimesBinomialPowerTimesCosReduction])
      have h5 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_01_11Rule014XPowerTimesBinomialPowerTimesCosReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_11Rule014XPowerTimesBinomialPowerTimesCosReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_01_11Rule014XPowerTimesBinomialPowerTimesCosReduction_holds_real : rubi04_01_11Rule014XPowerTimesBinomialPowerTimesCosReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_01_11Rule014XPowerTimesBinomialPowerTimesCosReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi04_01_11Rule014XPowerTimesBinomialPowerTimesCosReduction, rubi04_01_11Rule014XPowerTimesBinomialPowerTimesCosReductionNondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "p")) (by simp [rubi04_01_11Rule014XPowerTimesBinomialPowerTimesCosReduction])
      have h1 := h (.gt (.int (-1)) (.var "p")) (by simp [rubi04_01_11Rule014XPowerTimesBinomialPowerTimesCosReduction])
      have h2 := h (.eq (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (by simp [rubi04_01_11Rule014XPowerTimesBinomialPowerTimesCosReduction])
      have h3 := h (.or (.int (.var "n")) (.gt (.var "e") (.int 0))) (by simp [rubi04_01_11Rule014XPowerTimesBinomialPowerTimesCosReduction])
      have h4 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_11Rule014XPowerTimesBinomialPowerTimesCosReduction])
      have h5 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_01_11Rule014XPowerTimesBinomialPowerTimesCosReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_11Rule014XPowerTimesBinomialPowerTimesCosReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_01_11Rule014XPowerTimesBinomialPowerTimesCosReduction_holds_real_integer_exponents : rubi04_01_11Rule014XPowerTimesBinomialPowerTimesCosReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_11Rule014XPowerTimesBinomialPowerTimesCosReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi04_01_11Rule014XPowerTimesBinomialPowerTimesCosReduction, rubi04_01_11Rule014XPowerTimesBinomialPowerTimesCosReductionNondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "p")) (by simp [rubi04_01_11Rule014XPowerTimesBinomialPowerTimesCosReduction])
      have h1 := h (.gt (.int (-1)) (.var "p")) (by simp [rubi04_01_11Rule014XPowerTimesBinomialPowerTimesCosReduction])
      have h2 := h (.eq (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (by simp [rubi04_01_11Rule014XPowerTimesBinomialPowerTimesCosReduction])
      have h3 := h (.or (.int (.var "n")) (.gt (.var "e") (.int 0))) (by simp [rubi04_01_11Rule014XPowerTimesBinomialPowerTimesCosReduction])
      have h4 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_11Rule014XPowerTimesBinomialPowerTimesCosReduction])
      have h5 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_01_11Rule014XPowerTimesBinomialPowerTimesCosReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_11Rule014XPowerTimesBinomialPowerTimesCosReductionNondegenerate_holds_real_integer_exponents
