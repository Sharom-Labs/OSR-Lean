module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_11.StatedRules001To018
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Rubi.Stated.Common
import OSR.SymbolicDerivative.OneIntegral
import OSR.SymbolicDerivative.RealLaws
import OSR.Toolkit.CarriedIntegrand
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowerSteps
import OSR.Toolkit.IntegerValues
import OSR.Toolkit.LiteralSubstitution
import OSR.Toolkit.SubstitutionRule
import OSR.Toolkit.Syntax
import OSR.Toolkit.TrigReduction
import OSR.Toolkit.Trigonometric
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.5.11: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rubi04_05_11Rule001PowerOfLinearInSecOfBinomialSubstitution_holds_real_integer_exponents : rubi04_05_11Rule001PowerOfLinearInSecOfBinomialSubstitution.Holds .real := by
  intro env guards t source
  have gi := guards _ (show rubi04_05_11Rule001PowerOfLinearInSecOfBinomialSubstitution.conditions[0]! ∈ rubi04_05_11Rule001PowerOfLinearInSecOfBinomialSubstitution.conditions by simp [rubi04_05_11Rule001PowerOfLinearInSecOfBinomialSubstitution])
  have gp := guards _ (show rubi04_05_11Rule001PowerOfLinearInSecOfBinomialSubstitution.conditions[1]! ∈ rubi04_05_11Rule001PowerOfLinearInSecOfBinomialSubstitution.conditions by simp [rubi04_05_11Rule001PowerOfLinearInSecOfBinomialSubstitution])
  norm_num [rubi04_05_11Rule001PowerOfLinearInSecOfBinomialSubstitution, Condition.Holds, Defined, eval, FieldInterpretation.real] at gi gp
  obtain ⟨_,k,hk⟩ := gi
  have atT := source.self_of_nhds
  have ha : ∃ a : ℤ, intValue? (env "n") = some a := by
    norm_num [rubi04_05_11Rule001PowerOfLinearInSecOfBinomialSubstitution, Defined, eval, FieldInterpretation.real] at atT
    grind
  obtain ⟨j,hj⟩ := ha
  have unit := Toolkit.eq_one_of_int_of_inv_int hj hk (inv_pos.mpr gp.2)
  have center (z:ℝ) : substitutedValueAt FieldInterpretation.real env rubi04_05_11Rule001PowerOfLinearInSecOfBinomialSubstitution.substs "x" "I1" z = z := by
    norm_num [rubi04_05_11Rule001PowerOfLinearInSecOfBinomialSubstitution,substitutedValueAt,eval,FieldInterpretation.real,unit]
  constructor
  · intro i hi
    simp only [rubi04_05_11Rule001PowerOfLinearInSecOfBinomialSubstitution,List.mem_singleton] at hi
    subst i
    refine ⟨?_, ?_⟩
    · filter_upwards with v
      intro g eq
      change some (.pow (.var "x") (.var "n") : Expr) = some g at eq
      simp only [Option.some.injEq] at eq
      subst g
      change Defined FieldInterpretation.real (Function.update env "x" v) (.pow (.var "x") (.var "n"))
      norm_num [Defined,eval,FieldInterpretation.real,unit]
    · change ∀ᶠ u in 𝓝 (substitutedValueAt FieldInterpretation.real env rubi04_05_11Rule001PowerOfLinearInSecOfBinomialSubstitution.substs "x" "I1" t), Defined .real (Function.update env "x" u) rubi04_05_11Rule001PowerOfLinearInSecOfBinomialSubstitution.integrals[0]!.2
      rw [center]
      filter_upwards [source] with v hv
      simpa [rubi04_05_11Rule001PowerOfLinearInSecOfBinomialSubstitution, Defined,eval,FieldInterpretation.real,unit] using hv
  · intro Φ slope
    have d := slope _ (show rubi04_05_11Rule001PowerOfLinearInSecOfBinomialSubstitution.integrals[0]! ∈ rubi04_05_11Rule001PowerOfLinearInSecOfBinomialSubstitution.integrals by simp [rubi04_05_11Rule001PowerOfLinearInSecOfBinomialSubstitution])
    change HasDerivAt (Φ "I1") (eval .real (Function.update env "x" (substitutedValueAt .real env rubi04_05_11Rule001PowerOfLinearInSecOfBinomialSubstitution.substs "x" "I1" t)) rubi04_05_11Rule001PowerOfLinearInSecOfBinomialSubstitution.integrals[0]!.2) (substitutedValueAt .real env rubi04_05_11Rule001PowerOfLinearInSecOfBinomialSubstitution.substs "x" "I1" t) at d
    rw [center] at d
    refine ⟨Eventually.of_forall fun v => ?_, ?_⟩
    · norm_num [rubi04_05_11Rule001PowerOfLinearInSecOfBinomialSubstitution, assignmentWithSubstitutedIntegralValues, Defined,eval,FieldInterpretation.real,unit]
    · change HasDerivAt (fun v => eval .real (assignmentWithSubstitutedIntegralValues .real env ["I1"] rubi04_05_11Rule001PowerOfLinearInSecOfBinomialSubstitution.substs Φ "x" v) rubi04_05_11Rule001PowerOfLinearInSecOfBinomialSubstitution.result) (eval .real (Function.update env "x" t) rubi04_05_11Rule001PowerOfLinearInSecOfBinomialSubstitution.body) t
      simpa [rubi04_05_11Rule001PowerOfLinearInSecOfBinomialSubstitution, assignmentWithSubstitutedIntegralValues,substitutedValueAt,eval,FieldInterpretation.real,unit] using d

theorem rubi04_05_11Rule002PowerOfLinearInCscOfBinomialSubstitution_holds_real_integer_exponents : rubi04_05_11Rule002PowerOfLinearInCscOfBinomialSubstitution.Holds .real := by
  intro env guards t source
  have gi := guards _ (show rubi04_05_11Rule002PowerOfLinearInCscOfBinomialSubstitution.conditions[0]! ∈ rubi04_05_11Rule002PowerOfLinearInCscOfBinomialSubstitution.conditions by simp [rubi04_05_11Rule002PowerOfLinearInCscOfBinomialSubstitution])
  have gp := guards _ (show rubi04_05_11Rule002PowerOfLinearInCscOfBinomialSubstitution.conditions[1]! ∈ rubi04_05_11Rule002PowerOfLinearInCscOfBinomialSubstitution.conditions by simp [rubi04_05_11Rule002PowerOfLinearInCscOfBinomialSubstitution])
  norm_num [rubi04_05_11Rule002PowerOfLinearInCscOfBinomialSubstitution, Condition.Holds, Defined, eval, FieldInterpretation.real] at gi gp
  obtain ⟨_,k,hk⟩ := gi
  have atT := source.self_of_nhds
  have ha : ∃ a : ℤ, intValue? (env "n") = some a := by
    norm_num [rubi04_05_11Rule002PowerOfLinearInCscOfBinomialSubstitution, Defined, eval, FieldInterpretation.real] at atT
    grind
  obtain ⟨j,hj⟩ := ha
  have unit := Toolkit.eq_one_of_int_of_inv_int hj hk (inv_pos.mpr gp.2)
  have center (z:ℝ) : substitutedValueAt FieldInterpretation.real env rubi04_05_11Rule002PowerOfLinearInCscOfBinomialSubstitution.substs "x" "I1" z = z := by
    norm_num [rubi04_05_11Rule002PowerOfLinearInCscOfBinomialSubstitution,substitutedValueAt,eval,FieldInterpretation.real,unit]
  constructor
  · intro i hi
    simp only [rubi04_05_11Rule002PowerOfLinearInCscOfBinomialSubstitution,List.mem_singleton] at hi
    subst i
    refine ⟨?_, ?_⟩
    · filter_upwards with v
      intro g eq
      change some (.pow (.var "x") (.var "n") : Expr) = some g at eq
      simp only [Option.some.injEq] at eq
      subst g
      change Defined FieldInterpretation.real (Function.update env "x" v) (.pow (.var "x") (.var "n"))
      norm_num [Defined,eval,FieldInterpretation.real,unit]
    · change ∀ᶠ u in 𝓝 (substitutedValueAt FieldInterpretation.real env rubi04_05_11Rule002PowerOfLinearInCscOfBinomialSubstitution.substs "x" "I1" t), Defined .real (Function.update env "x" u) rubi04_05_11Rule002PowerOfLinearInCscOfBinomialSubstitution.integrals[0]!.2
      rw [center]
      filter_upwards [source] with v hv
      simpa [rubi04_05_11Rule002PowerOfLinearInCscOfBinomialSubstitution, Defined,eval,FieldInterpretation.real,unit] using hv
  · intro Φ slope
    have d := slope _ (show rubi04_05_11Rule002PowerOfLinearInCscOfBinomialSubstitution.integrals[0]! ∈ rubi04_05_11Rule002PowerOfLinearInCscOfBinomialSubstitution.integrals by simp [rubi04_05_11Rule002PowerOfLinearInCscOfBinomialSubstitution])
    change HasDerivAt (Φ "I1") (eval .real (Function.update env "x" (substitutedValueAt .real env rubi04_05_11Rule002PowerOfLinearInCscOfBinomialSubstitution.substs "x" "I1" t)) rubi04_05_11Rule002PowerOfLinearInCscOfBinomialSubstitution.integrals[0]!.2) (substitutedValueAt .real env rubi04_05_11Rule002PowerOfLinearInCscOfBinomialSubstitution.substs "x" "I1" t) at d
    rw [center] at d
    refine ⟨Eventually.of_forall fun v => ?_, ?_⟩
    · norm_num [rubi04_05_11Rule002PowerOfLinearInCscOfBinomialSubstitution, assignmentWithSubstitutedIntegralValues, Defined,eval,FieldInterpretation.real,unit]
    · change HasDerivAt (fun v => eval .real (assignmentWithSubstitutedIntegralValues .real env ["I1"] rubi04_05_11Rule002PowerOfLinearInCscOfBinomialSubstitution.substs Φ "x" v) rubi04_05_11Rule002PowerOfLinearInCscOfBinomialSubstitution.result) (eval .real (Function.update env "x" t) rubi04_05_11Rule002PowerOfLinearInCscOfBinomialSubstitution.body) t
      simpa [rubi04_05_11Rule002PowerOfLinearInCscOfBinomialSubstitution, assignmentWithSubstitutedIntegralValues,substitutedValueAt,eval,FieldInterpretation.real,unit] using d

end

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

/-- integration.rubi04_05_11Rule017XPowerTimesPowerOfSecOfBinomialTimesSinOfBinomialReductionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi04_05_11Rule017XPowerTimesPowerOfSecOfBinomialTimesSinOfBinomialReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi04_05_11Rule017XPowerTimesPowerOfSecOfBinomialTimesSinOfBinomialReductionListCopyNondegenerate"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.11 (e x)^m (a+b sec(c+d x^n))^p:17"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p"))) (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1))) (.pow (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n")))) (.pow (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))))]
  independent := ["a", "b", "p", "m", "n"]
  conditions := [.int (.var "n"),
    .ge (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 0),
    .ne (.var "p") (.int 1),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.int 0)]
  priority := 17808
  description := "RUBI 4.5.11 #17"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.11 (e x)^m (a+b sec(c+d x^n))^p:17" "4 Trig functions/4.5 Secant/4.5.11 (e x)^m (a+b sec(c+d x^n))^p.m#17"

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology

set_option maxHeartbeats 400000 in
theorem rubi04_05_11Rule017XPowerTimesPowerOfSecOfBinomialTimesSinOfBinomialReductionListCopyNondegenerate_holds_real_integer_exponents : rubi04_05_11Rule017XPowerTimesPowerOfSecOfBinomialTimesSinOfBinomialReductionListCopyNondegenerate.Holds .real := by
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.real rubi04_05_11Rule017XPowerTimesPowerOfSecOfBinomialTimesSinOfBinomialReductionListCopyNondegenerate.body (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1))) (.pow (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.int (-1)))) (rubi04_05_11Rule017XPowerTimesPowerOfSecOfBinomialTimesSinOfBinomialReductionListCopyNondegenerate.integrals[0]!).2 (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | m
  · have h := hF.self_of_nhds
    simp [rubi04_05_11Rule017XPowerTimesPowerOfSecOfBinomialTimesSinOfBinomialReductionListCopyNondegenerate, FieldInterpretation.real, Defined, eval, hm] at h
  have em := (intValue?_eq_some_iff _ _).mp hm
  rcases hn : intValue? (env "n") with _ | n
  · have h := hF.self_of_nhds
    simp [rubi04_05_11Rule017XPowerTimesPowerOfSecOfBinomialTimesSinOfBinomialReductionListCopyNondegenerate, FieldInterpretation.real, Defined, eval, hn] at h
  have en := (intValue?_eq_some_iff _ _).mp hn
  rcases hp : intValue? (env "p") with _ | p
  · have h := hF.self_of_nhds
    simp [rubi04_05_11Rule017XPowerTimesPowerOfSecOfBinomialTimesSinOfBinomialReductionListCopyNondegenerate, FieldInterpretation.real, Defined, eval, hp] at h
  have ep := (intValue?_eq_some_iff _ _).mp hp
  have idx0 : intValue? (((((m:ℝ) + (-1*(n:ℝ))) + 1) + -1) : ℝ) = some (m - n) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx1 : intValue? ((((m:ℝ) + (-1*(n:ℝ))) + 1) : ℝ) = some (m - n + 1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx2 : intValue? ((((p:ℝ) + (-1*1)) + -1) : ℝ) = some (p - 2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx3 : intValue? (((m:ℝ) + (-1*(n:ℝ))) : ℝ) = some (m - n) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx4 : intValue? (((n:ℝ) + -1) : ℝ) = some (n - 1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx5 : intValue? (((p:ℝ) + (-1*1)) : ℝ) = some (p - 1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx6 : intValue? ((-1 + -1) : ℝ) = some (-2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx7 : intValue? ((m:ℝ) : ℝ) = some (m) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx8 : intValue? ((n:ℝ) : ℝ) = some (n) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx9 : intValue? ((p:ℝ) : ℝ) = some (p) :=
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
  have guard1 := hcs (rubi04_05_11Rule017XPowerTimesPowerOfSecOfBinomialTimesSinOfBinomialReductionListCopyNondegenerate.conditions[1]!) (by simp [rubi04_05_11Rule017XPowerTimesPowerOfSecOfBinomialTimesSinOfBinomialReductionListCopyNondegenerate])
  norm_num [rubi04_05_11Rule017XPowerTimesPowerOfSecOfBinomialTimesSinOfBinomialReductionListCopyNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, en, ep, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15] at guard1
  have bound1 : n ≤ m := by
    rcases guard1 with h | h
    all_goals first | omega | (norm_cast at h; omega)
  have guard2 := hcs (rubi04_05_11Rule017XPowerTimesPowerOfSecOfBinomialTimesSinOfBinomialReductionListCopyNondegenerate.conditions[2]!) (by simp [rubi04_05_11Rule017XPowerTimesPowerOfSecOfBinomialTimesSinOfBinomialReductionListCopyNondegenerate])
  norm_num [rubi04_05_11Rule017XPowerTimesPowerOfSecOfBinomialTimesSinOfBinomialReductionListCopyNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, en, ep, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15] at guard2
  have guard3 := hcs (rubi04_05_11Rule017XPowerTimesPowerOfSecOfBinomialTimesSinOfBinomialReductionListCopyNondegenerate.conditions[3]!) (by simp [rubi04_05_11Rule017XPowerTimesPowerOfSecOfBinomialTimesSinOfBinomialReductionListCopyNondegenerate])
  norm_num [rubi04_05_11Rule017XPowerTimesPowerOfSecOfBinomialTimesSinOfBinomialReductionListCopyNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, en, ep, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15] at guard3
  have intGuard2 : (p : ℤ) ≠ 1 := by exact_mod_cast guard2
  have nonzeroN : n ≠ 0 := by intro hz; simp [hz] at guard3
  have h0 := hF.self_of_nhds
  norm_num [rubi04_05_11Rule017XPowerTimesPowerOfSecOfBinomialTimesSinOfBinomialReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, em, en, ep, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15] at h0
  repeat' casesm* _ ∧ _
  have trigNZ : RealFunctions.sec (env "a" + env "b" * t^n) ≠ 0 := by
    simpa [RealFunctions.sec] using (show Real.cos (env "a" + env "b" * t^n) ≠ 0 by assumption)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rubi04_05_11Rule017XPowerTimesPowerOfSecOfBinomialTimesSinOfBinomialReductionListCopyNondegenerate, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, DerivativeLaws.real, FieldInterpretation.real, em, en, ep, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15]
  all_goals try solve | grind -ring (splits := 5)
  have domN : n < 0 → t ≠ 0 := by grind -ring
  have liftMN : t^(m + -n + 1) = t^(m + -n)*t := by
    simpa only [pow_one, Nat.cast_one] using zpow_add_int t (m + -n) 1 (Or.inr (by omega))
  have joinMN : t^m = t^(m + -n) * t^(n + -1) * t := by
    by_cases ht : t=0
    · have hnn : ¬n<0 := fun hh => domN hh ht
      have hnpos : 0 < n := by omega
      have hmpos : m ≠ 0 := by omega
      simp [ht,zero_zpow _ hmpos]
    · rw [← zpow_add₀ ht, ← zpow_add_one₀ ht]; congr 1; omega
  generalize (env "a" + (env "b" * (t^n))) = Z at *
  have dom1 : (RealFunctions.sec Z) ≠ 0 ∨ 0 ≤ (p + (-2)) := Or.inl trigNZ
  have power1_1 : (RealFunctions.sec Z)^(p + (-1)) = (RealFunctions.sec Z)^(p + (-2)) * (RealFunctions.sec Z)^1 := by
    exact (congrArg (fun exponent : ℤ => (RealFunctions.sec Z)^exponent)
      (show (p + (-1)) = (p + (-2))+(1:ℕ) by omega)).trans (zpow_add_int (RealFunctions.sec Z) (p + (-2)) 1 dom1)
  have power1_2 : (RealFunctions.sec Z)^p = (RealFunctions.sec Z)^(p + (-2)) * (RealFunctions.sec Z)^2 := by
    exact (congrArg (fun exponent : ℤ => (RealFunctions.sec Z)^exponent)
      (show p = (p + (-2))+(2:ℕ) by omega)).trans (zpow_add_int (RealFunctions.sec Z) (p + (-2)) 2 dom1)
  try simp only [power1_1, power1_2]
  generalize (RealFunctions.sec Z)^(p + (-2)) = W1
  simp only [liftMN,joinMN]
  nextTrig at *
  have circle := Real.sin_sq_add_cos_sq Z
  generalize Real.sin Z = S at *
  generalize Real.cos Z = C at *
  field_simp [*]
  grobner

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_05_11Rule018XPowerTimesPowerOfCscOfBinomialTimesCosOfBinomialReduction with non-degeneracy conditions (numerically checked) -/
def rubi04_05_11Rule018XPowerTimesPowerOfCscOfBinomialTimesCosOfBinomialReductionNondegenerate : CalculusRule where
  id := "integration.rubi04_05_11Rule018XPowerTimesPowerOfCscOfBinomialTimesCosOfBinomialReductionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.11 (e x)^m (a+b sec(c+d x^n))^p:18"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p"))) (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "x") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)))) (.pow (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n")))) (.pow (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))))]
  independent := ["a", "b", "p", "m", "n"]
  conditions := [.int (.var "n"),
    .ge (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 0),
    .ne (.var "p") (.int 1),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.int 0)]
  priority := 17830
  description := "RUBI 4.5.11 #18"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.11 (e x)^m (a+b sec(c+d x^n))^p:18" "4 Trig functions/4.5 Secant/4.5.11 (e x)^m (a+b sec(c+d x^n))^p.m#18"

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology

set_option maxHeartbeats 400000 in
theorem rubi04_05_11Rule018XPowerTimesPowerOfCscOfBinomialTimesCosOfBinomialReductionNondegenerate_holds_real_integer_exponents : rubi04_05_11Rule018XPowerTimesPowerOfCscOfBinomialTimesCosOfBinomialReductionNondegenerate.Holds .real := by
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.real rubi04_05_11Rule018XPowerTimesPowerOfCscOfBinomialTimesCosOfBinomialReductionNondegenerate.body (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "x") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)))) (.pow (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.int (-1)))) (rubi04_05_11Rule018XPowerTimesPowerOfCscOfBinomialTimesCosOfBinomialReductionNondegenerate.integrals[0]!).2 (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | m
  · have h := hF.self_of_nhds
    simp [rubi04_05_11Rule018XPowerTimesPowerOfCscOfBinomialTimesCosOfBinomialReductionNondegenerate, FieldInterpretation.real, Defined, eval, hm] at h
  have em := (intValue?_eq_some_iff _ _).mp hm
  rcases hn : intValue? (env "n") with _ | n
  · have h := hF.self_of_nhds
    simp [rubi04_05_11Rule018XPowerTimesPowerOfCscOfBinomialTimesCosOfBinomialReductionNondegenerate, FieldInterpretation.real, Defined, eval, hn] at h
  have en := (intValue?_eq_some_iff _ _).mp hn
  rcases hp : intValue? (env "p") with _ | p
  · have h := hF.self_of_nhds
    simp [rubi04_05_11Rule018XPowerTimesPowerOfCscOfBinomialTimesCosOfBinomialReductionNondegenerate, FieldInterpretation.real, Defined, eval, hp] at h
  have ep := (intValue?_eq_some_iff _ _).mp hp
  have idx0 : intValue? (((((m:ℝ) + (-1*(n:ℝ))) + 1) + -1) : ℝ) = some (m - n) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx1 : intValue? ((((m:ℝ) + (-1*(n:ℝ))) + 1) : ℝ) = some (m - n + 1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx2 : intValue? ((((p:ℝ) + (-1*1)) + -1) : ℝ) = some (p - 2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx3 : intValue? (((m:ℝ) + (-1*(n:ℝ))) : ℝ) = some (m - n) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx4 : intValue? (((n:ℝ) + -1) : ℝ) = some (n - 1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx5 : intValue? (((p:ℝ) + (-1*1)) : ℝ) = some (p - 1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx6 : intValue? ((-1 + -1) : ℝ) = some (-2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx7 : intValue? ((m:ℝ) : ℝ) = some (m) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx8 : intValue? ((n:ℝ) : ℝ) = some (n) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx9 : intValue? ((p:ℝ) : ℝ) = some (p) :=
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
  have guard1 := hcs (rubi04_05_11Rule018XPowerTimesPowerOfCscOfBinomialTimesCosOfBinomialReductionNondegenerate.conditions[1]!) (by simp [rubi04_05_11Rule018XPowerTimesPowerOfCscOfBinomialTimesCosOfBinomialReductionNondegenerate])
  norm_num [rubi04_05_11Rule018XPowerTimesPowerOfCscOfBinomialTimesCosOfBinomialReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, en, ep, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15] at guard1
  have bound1 : n ≤ m := by
    rcases guard1 with h | h
    all_goals first | omega | (norm_cast at h; omega)
  have guard2 := hcs (rubi04_05_11Rule018XPowerTimesPowerOfCscOfBinomialTimesCosOfBinomialReductionNondegenerate.conditions[2]!) (by simp [rubi04_05_11Rule018XPowerTimesPowerOfCscOfBinomialTimesCosOfBinomialReductionNondegenerate])
  norm_num [rubi04_05_11Rule018XPowerTimesPowerOfCscOfBinomialTimesCosOfBinomialReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, en, ep, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15] at guard2
  have guard3 := hcs (rubi04_05_11Rule018XPowerTimesPowerOfCscOfBinomialTimesCosOfBinomialReductionNondegenerate.conditions[3]!) (by simp [rubi04_05_11Rule018XPowerTimesPowerOfCscOfBinomialTimesCosOfBinomialReductionNondegenerate])
  norm_num [rubi04_05_11Rule018XPowerTimesPowerOfCscOfBinomialTimesCosOfBinomialReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, en, ep, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15] at guard3
  have intGuard2 : (p : ℤ) ≠ 1 := by exact_mod_cast guard2
  have nonzeroN : n ≠ 0 := by intro hz; simp [hz] at guard3
  have h0 := hF.self_of_nhds
  norm_num [rubi04_05_11Rule018XPowerTimesPowerOfCscOfBinomialTimesCosOfBinomialReductionNondegenerate, Defined, eval, FieldInterpretation.real, em, en, ep, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15] at h0
  repeat' casesm* _ ∧ _
  have trigNZ : RealFunctions.csc (env "a" + env "b" * t^n) ≠ 0 := by
    simpa [RealFunctions.csc] using (show Real.sin (env "a" + env "b" * t^n) ≠ 0 by assumption)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rubi04_05_11Rule018XPowerTimesPowerOfCscOfBinomialTimesCosOfBinomialReductionNondegenerate, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, DerivativeLaws.real, FieldInterpretation.real, em, en, ep, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15]
  all_goals try solve | grind -ring (splits := 5)
  have domN : n < 0 → t ≠ 0 := by grind -ring
  have liftMN : t^(m + -n + 1) = t^(m + -n)*t := by
    simpa only [pow_one, Nat.cast_one] using zpow_add_int t (m + -n) 1 (Or.inr (by omega))
  have joinMN : t^m = t^(m + -n) * t^(n + -1) * t := by
    by_cases ht : t=0
    · have hnn : ¬n<0 := fun hh => domN hh ht
      have hnpos : 0 < n := by omega
      have hmpos : m ≠ 0 := by omega
      simp [ht,zero_zpow _ hmpos]
    · rw [← zpow_add₀ ht, ← zpow_add_one₀ ht]; congr 1; omega
  generalize (env "a" + (env "b" * (t^n))) = Z at *
  have dom1 : (RealFunctions.csc Z) ≠ 0 ∨ 0 ≤ (p + (-2)) := Or.inl trigNZ
  have power1_1 : (RealFunctions.csc Z)^(p + (-1)) = (RealFunctions.csc Z)^(p + (-2)) * (RealFunctions.csc Z)^1 := by
    exact (congrArg (fun exponent : ℤ => (RealFunctions.csc Z)^exponent)
      (show (p + (-1)) = (p + (-2))+(1:ℕ) by omega)).trans (zpow_add_int (RealFunctions.csc Z) (p + (-2)) 1 dom1)
  have power1_2 : (RealFunctions.csc Z)^p = (RealFunctions.csc Z)^(p + (-2)) * (RealFunctions.csc Z)^2 := by
    exact (congrArg (fun exponent : ℤ => (RealFunctions.csc Z)^exponent)
      (show p = (p + (-2))+(2:ℕ) by omega)).trans (zpow_add_int (RealFunctions.csc Z) (p + (-2)) 2 dom1)
  try simp only [power1_1, power1_2]
  generalize (RealFunctions.csc Z)^(p + (-2)) = W1
  simp only [liftMN,joinMN]
  nextTrig at *
  have circle := Real.sin_sq_add_cos_sq Z
  generalize Real.sin Z = S at *
  generalize Real.cos Z = C at *
  field_simp [*]
  grobner

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.5.11 #4: rewriting as the same integral. -/
theorem rubi04_05_11Rule004PowerOfLinearInCscOfBinomialUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_11Rule004PowerOfLinearInCscOfBinomialUnevaluated.conditions
      rubi04_05_11Rule004PowerOfLinearInCscOfBinomialUnevaluated.body rubi04_05_11Rule004PowerOfLinearInCscOfBinomialUnevaluated.result
      rubi04_05_11Rule004PowerOfLinearInCscOfBinomialUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi04_05_11Rule004PowerOfLinearInCscOfBinomialUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi04_05_11Rule004PowerOfLinearInCscOfBinomialUnevaluated_holds_real : rubi04_05_11Rule004PowerOfLinearInCscOfBinomialUnevaluated.HoldsForAllExponents .real :=
  rubi04_05_11Rule004PowerOfLinearInCscOfBinomialUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi04_05_11Rule004PowerOfLinearInCscOfBinomialUnevaluated_holds_complex : rubi04_05_11Rule004PowerOfLinearInCscOfBinomialUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_11Rule004PowerOfLinearInCscOfBinomialUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 4.5.11 #11: rewriting as the same integral. -/
theorem rubi04_05_11Rule011XPowerTimesPowerOfLinearInSecOfBinomialUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_11Rule011XPowerTimesPowerOfLinearInSecOfBinomialUnevaluated.conditions
      rubi04_05_11Rule011XPowerTimesPowerOfLinearInSecOfBinomialUnevaluated.body rubi04_05_11Rule011XPowerTimesPowerOfLinearInSecOfBinomialUnevaluated.result
      rubi04_05_11Rule011XPowerTimesPowerOfLinearInSecOfBinomialUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi04_05_11Rule011XPowerTimesPowerOfLinearInSecOfBinomialUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi04_05_11Rule011XPowerTimesPowerOfLinearInSecOfBinomialUnevaluated_holds_real : rubi04_05_11Rule011XPowerTimesPowerOfLinearInSecOfBinomialUnevaluated.HoldsForAllExponents .real :=
  rubi04_05_11Rule011XPowerTimesPowerOfLinearInSecOfBinomialUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi04_05_11Rule011XPowerTimesPowerOfLinearInSecOfBinomialUnevaluated_holds_complex : rubi04_05_11Rule011XPowerTimesPowerOfLinearInSecOfBinomialUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_11Rule011XPowerTimesPowerOfLinearInSecOfBinomialUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp]
  _root_.OSR.Rubi.rubi04_05_11Rule017XPowerTimesPowerOfSecOfBinomialTimesSinOfBinomialReductionListCopy
  _root_.OSR.Rubi.rubi04_05_11Rule018XPowerTimesPowerOfCscOfBinomialTimesCosOfBinomialReduction
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem Section04_05_11.real_pow_neg (u p : ℝ) (h : PowerExtension.real.powDefined u p) :
    PowerExtension.real.pow u p ≠ 0 ∧ PowerExtension.real.pow u (-p) = (PowerExtension.real.pow u p)⁻¹ ∧
      PowerExtension.real.powDefined u (-p) := by
  change u ^ p ≠ 0 ∧ u ^ (-p) = (u ^ p)⁻¹ ∧ _
  rcases h with h | ⟨h, k, rfl⟩
  · exact ⟨(Real.rpow_pos_of_pos h p).ne', Real.rpow_neg h.le p, Or.inl h⟩
  · rw [← Int.cast_neg, Real.rpow_intCast, Real.rpow_intCast, zpow_neg]
    exact ⟨zpow_ne_zero k h, rfl, Or.inr ⟨h, -k, rfl⟩⟩

theorem Section04_05_11.complex_pow_neg (u p : ℂ) (h : PowerExtension.complex.powDefined u p) :
    PowerExtension.complex.pow u p ≠ 0 ∧ PowerExtension.complex.pow u (-p) = (PowerExtension.complex.pow u p)⁻¹ ∧
      PowerExtension.complex.powDefined u (-p) := by
  have hu := PowerDerivativeLaws.complex.ne_zero _ _ h
  refine ⟨fun h0 => hu ((Complex.cpow_eq_zero_iff _ _).1 h0).1, Complex.cpow_neg _ _, ?_⟩
  exact h.elim Or.inl fun ⟨h1, k, hk⟩ => Or.inr ⟨h1, -k, by rw [hk]; push_cast; rfl⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp]
  _root_.OSR.Rubi.rubi04_05_11Rule017XPowerTimesPowerOfSecOfBinomialTimesSinOfBinomialReductionListCopy
  _root_.OSR.Rubi.rubi04_05_11Rule018XPowerTimesPowerOfCscOfBinomialTimesCosOfBinomialReduction
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

theorem Section04_05_11.real_tanDefined_of_sec_defined (z : ℝ) (h : FieldInterpretation.real.fnDefined .sec z) : FieldInterpretation.real.tanDefined z :=
  h

theorem Section04_05_11.complex_tanDefined_of_sec_defined (z : ℂ) (h : FieldInterpretation.complex.fnDefined .sec z) :
  FieldInterpretation.complex.tanDefined z := h

theorem Section04_05_11.real_pow_zpow_eq_self_of_mul_eq_one (u p : ℝ) (k : ℤ) (h : PowerExtension.real.powDefined u p) (hp : p * k = 1) :
    PowerExtension.real.pow u p ^ k = u := by
  change (u ^ p) ^ k = u
  rcases h with h | ⟨h, j, rfl⟩
  · rw [← Real.rpow_intCast, ← Real.rpow_mul h.le, hp, Real.rpow_one]
  · rw [Real.rpow_intCast, ← zpow_mul, show j * k = 1 by exact_mod_cast hp, zpow_one]

theorem Section04_05_11.complex_pow_zpow_eq_self_of_mul_eq_one (u p : ℂ) (k : ℤ) (h : PowerExtension.complex.powDefined u p)
  (hp : p * k = 1) :
    PowerExtension.complex.pow u p ^ k = u := by
  change (u ^ p) ^ k = u
  rw [← Complex.cpow_mul_int, hp, Complex.cpow_one]

omit [CharZero 𝕜] in
/-- 4.5.11 #1: rewriting as another integral. -/
theorem rubi04_05_11Rule001PowerOfLinearInSecOfBinomialSubstitution_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (pinv : ∀ u p (k : ℤ), P.powDefined u p → p * k = 1 → P.pow u p ^ k = u)
    (neg : ∀ u p, P.powDefined u p →
      P.pow u p ≠ 0 ∧ P.pow u (-p) = (P.pow u p)⁻¹ ∧ P.powDefined u (-p))
    (opn : ∀ c d t,
      (I.tanDefined (c + d * t) → (∀ᶠ x in 𝓝 t, I.tanDefined (c + d * x)) ∧
        ContinuousAt (fun x => I.tan (c + d * x)) t ∧
        (∀ᶠ x in 𝓝 t, I.fnDefined .sec (c + d * x)) ∧
        ContinuousAt (fun x => I.fn .sec (c + d * x)) t) ∧
      (I.fnDefined .csc (c + d * t) → (∀ᶠ x in 𝓝 t, I.fnDefined .csc (c + d * x)) ∧
        ContinuousAt (fun x => I.fn .csc (c + d * x)) t ∧
        (∀ᶠ x in 𝓝 t, I.fnDefined .cot (c + d * x)) ∧
        ContinuousAt (fun x => I.fn .cot (c + d * x)) t))
    (secdf : ∀ z, I.fnDefined .sec z → I.tanDefined z) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_05_11Rule001PowerOfLinearInSecOfBinomialSubstitution.conditions rubi04_05_11Rule001PowerOfLinearInSecOfBinomialSubstitution.body
      rubi04_05_11Rule001PowerOfLinearInSecOfBinomialSubstitution.result rubi04_05_11Rule001PowerOfLinearInSecOfBinomialSubstitution.integrals rubi04_05_11Rule001PowerOfLinearInSecOfBinomialSubstitution.substs := by
  intro env hcs t hF
  simp [rubi04_05_11Rule001PowerOfLinearInSecOfBinomialSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hn, k, hk⟩, -⟩ := hcs
  have hk := (I.toInt?_eq _ _).1 hk
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  have ht := K.ne_zero _ _ hb1.self_of_nhds
  have hn0 : n ≠ 0 := hn.elim id (K.ne_zero _ _)
  have hN := (neg _ _ hb1.self_of_nhds).1
  have e1 : n⁻¹ + -1 = ((k - 1 : ℤ) : 𝕜) := by rw [hk]; push_cast; ring
  have e2 := pinv t n k hb1.self_of_nhds (by rw [← hk]; exact mul_inv_cancel₀ hn0)
  have hd := hb2.self_of_nhds
  have ho := (opn c d (P.pow t n)).1 (secdf _ hd)
  refine ⟨⟨hb1, ⟨hn, e1 ▸ K.defined_intCast_nhds_of_ne_zero hN _⟩, ho.2.2.1,
    (continuousAt_const.add (continuousAt_const.mul ho.2.2.2)).eventually
      (K.defined_nhds _ _ hb3.self_of_nhds)⟩, fun Φ h1 => ⟨hn, ?_⟩⟩
  refine ((h1.comp t (K.hasDerivAt_pow_div hb1.self_of_nhds)).const_mul _).congr_deriv ?_
  rw [e1, K.pow_int, zpow_sub_one₀ hN, e2]
  field_simp

theorem rubi04_05_11Rule001PowerOfLinearInSecOfBinomialSubstitution_holds_real : rubi04_05_11Rule001PowerOfLinearInSecOfBinomialSubstitution.HoldsForAllExponents .real :=
  rubi04_05_11Rule001PowerOfLinearInSecOfBinomialSubstitution_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Section04_05_11.real_pow_zpow_eq_self_of_mul_eq_one Section04_05_11.real_pow_neg Toolkit.real_trig_eventually_defined_and_continuousAt Section04_05_11.real_tanDefined_of_sec_defined

theorem rubi04_05_11Rule001PowerOfLinearInSecOfBinomialSubstitution_holds_complex : rubi04_05_11Rule001PowerOfLinearInSecOfBinomialSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_11Rule001PowerOfLinearInSecOfBinomialSubstitution_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Section04_05_11.complex_pow_zpow_eq_self_of_mul_eq_one Section04_05_11.complex_pow_neg
    Toolkit.complex_trig_eventually_defined_and_continuousAt Section04_05_11.complex_tanDefined_of_sec_defined

omit [CharZero 𝕜] in
/-- 4.5.11 #2: rewriting as another integral. -/
theorem rubi04_05_11Rule002PowerOfLinearInCscOfBinomialSubstitution_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (pinv : ∀ u p (k : ℤ), P.powDefined u p → p * k = 1 → P.pow u p ^ k = u)
    (neg : ∀ u p, P.powDefined u p →
      P.pow u p ≠ 0 ∧ P.pow u (-p) = (P.pow u p)⁻¹ ∧ P.powDefined u (-p))
    (opn : ∀ c d t,
      (I.tanDefined (c + d * t) → (∀ᶠ x in 𝓝 t, I.tanDefined (c + d * x)) ∧
        ContinuousAt (fun x => I.tan (c + d * x)) t ∧
        (∀ᶠ x in 𝓝 t, I.fnDefined .sec (c + d * x)) ∧
        ContinuousAt (fun x => I.fn .sec (c + d * x)) t) ∧
      (I.fnDefined .csc (c + d * t) → (∀ᶠ x in 𝓝 t, I.fnDefined .csc (c + d * x)) ∧
        ContinuousAt (fun x => I.fn .csc (c + d * x)) t ∧
        (∀ᶠ x in 𝓝 t, I.fnDefined .cot (c + d * x)) ∧
        ContinuousAt (fun x => I.fn .cot (c + d * x)) t)) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_05_11Rule002PowerOfLinearInCscOfBinomialSubstitution.conditions rubi04_05_11Rule002PowerOfLinearInCscOfBinomialSubstitution.body
      rubi04_05_11Rule002PowerOfLinearInCscOfBinomialSubstitution.result rubi04_05_11Rule002PowerOfLinearInCscOfBinomialSubstitution.integrals rubi04_05_11Rule002PowerOfLinearInCscOfBinomialSubstitution.substs := by
  intro env hcs t hF
  simp [rubi04_05_11Rule002PowerOfLinearInCscOfBinomialSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hn, k, hk⟩, -⟩ := hcs
  have hk := (I.toInt?_eq _ _).1 hk
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  have ht := K.ne_zero _ _ hb1.self_of_nhds
  have hn0 : n ≠ 0 := hn.elim id (K.ne_zero _ _)
  have hN := (neg _ _ hb1.self_of_nhds).1
  have e1 : n⁻¹ + -1 = ((k - 1 : ℤ) : 𝕜) := by rw [hk]; push_cast; ring
  have e2 := pinv t n k hb1.self_of_nhds (by rw [← hk]; exact mul_inv_cancel₀ hn0)
  have hd := hb2.self_of_nhds
  have ho := (opn c d (P.pow t n)).2 (hd)
  refine ⟨⟨hb1, ⟨hn, e1 ▸ K.defined_intCast_nhds_of_ne_zero hN _⟩, ho.1,
    (continuousAt_const.add (continuousAt_const.mul ho.2.1)).eventually
      (K.defined_nhds _ _ hb3.self_of_nhds)⟩, fun Φ h1 => ⟨hn, ?_⟩⟩
  refine ((h1.comp t (K.hasDerivAt_pow_div hb1.self_of_nhds)).const_mul _).congr_deriv ?_
  rw [e1, K.pow_int, zpow_sub_one₀ hN, e2]
  field_simp

theorem rubi04_05_11Rule002PowerOfLinearInCscOfBinomialSubstitution_holds_real : rubi04_05_11Rule002PowerOfLinearInCscOfBinomialSubstitution.HoldsForAllExponents .real :=
  rubi04_05_11Rule002PowerOfLinearInCscOfBinomialSubstitution_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Section04_05_11.real_pow_zpow_eq_self_of_mul_eq_one Section04_05_11.real_pow_neg Toolkit.real_trig_eventually_defined_and_continuousAt

theorem rubi04_05_11Rule002PowerOfLinearInCscOfBinomialSubstitution_holds_complex : rubi04_05_11Rule002PowerOfLinearInCscOfBinomialSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_11Rule002PowerOfLinearInCscOfBinomialSubstitution_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Section04_05_11.complex_pow_zpow_eq_self_of_mul_eq_one Section04_05_11.complex_pow_neg
    Toolkit.complex_trig_eventually_defined_and_continuousAt

omit [CharZero 𝕜] in
/-- 4.5.11 #17: lowering `p` by 1. -/
theorem rubi04_05_11Rule017XPowerTimesPowerOfSecOfBinomialTimesSinOfBinomialReductionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0)
    (cscne : ∀ z, I.fnDefined .csc z → I.sin z ≠ 0)
    (cot : ∀ z, I.fn .cot z = I.cos z * (I.sin z)⁻¹) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_11Rule017XPowerTimesPowerOfSecOfBinomialTimesSinOfBinomialReductionListCopyNondegenerate.conditions
      rubi04_05_11Rule017XPowerTimesPowerOfSecOfBinomialTimesSinOfBinomialReductionListCopyNondegenerate.body
      rubi04_05_11Rule017XPowerTimesPowerOfSecOfBinomialTimesSinOfBinomialReductionListCopyNondegenerate.result rubi04_05_11Rule017XPowerTimesPowerOfSecOfBinomialTimesSinOfBinomialReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_05_11Rule017XPowerTimesPowerOfSecOfBinomialTimesSinOfBinomialReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨k, hk⟩, -, -, ⟨hb, hn⟩, hp⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  have hb1 : ∀ᶠ x in 𝓝 t, P.powDefined x m := by tauto
  have hb2 : ∀ᶠ x in 𝓝 t, P.powDefined x k := by tauto
  have hb3 : ∀ᶠ x in 𝓝 t, I.fnDefined .sec (a + b * P.pow x k) := by tauto
  have hb4 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn .sec (a + b * P.pow x k)) p := by tauto
  have hb5 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + -k) :=
    hb1.mono fun x h => by simpa using K.defined_add_int (-k) h
  have hb6 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + -k + 1) := hb5.mono fun x h => K.defined_add_one h
  have hb7 := hb4.mono fun x h => K.defined_add_neg_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have ht := K.ne_zero _ _ hb1.self_of_nhds
  have h40 := K.ne_zero _ _ hb4.self_of_nhds
  have h0 : I.cos (a + b * P.pow t k) ≠ 0 := fun h => h40 (by simp [tri.2.1, h])
  have hd := (Toolkit.hasDerivAt_fieldInterpretation_sec_linear trig tri.2.1 a b (P.pow t k) h0).comp t
    (K.hasDerivAt_pow_div hb2.self_of_nhds)
  refine ((((K.hasDerivAt_pow_div hb6.self_of_nhds).mul (K.hasDerivAt_comp_div
    (f := fun v => I.fn .sec (a + b * P.pow v k)) hb7.self_of_nhds hd)).mul_const _).add
      (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_neg_one _ h40, K.pow_add_one _ ht, K.pow_eq_pow_mul_zpow (p := m) (-k) ht (by push_cast; ring)]
  generalize P.pow (I.fn .sec (a + b * P.pow t k)) p = W
  have h3 := zpow_ne_zero k ht
  simp only [K.pow_int, tri.1, tri.2.1, tri.2.2.1, cot, zpow_neg] at *
  generalize t ^ k = T at *
  generalize hz : a + b * T = z at *
  field_simp
  ring

theorem rubi04_05_11Rule017XPowerTimesPowerOfSecOfBinomialTimesSinOfBinomialReductionListCopyNondegenerate_holds_real : rubi04_05_11Rule017XPowerTimesPowerOfSecOfBinomialTimesSinOfBinomialReductionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi04_05_11Rule017XPowerTimesPowerOfSecOfBinomialTimesSinOfBinomialReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives Toolkit.real_trig_quotients Toolkit.real_sin_ne_zero_of_csc_defined
    Toolkit.real_cot_eq_cos_mul_inv_sin

theorem rubi04_05_11Rule017XPowerTimesPowerOfSecOfBinomialTimesSinOfBinomialReductionListCopyNondegenerate_holds_off_all_cuts : rubi04_05_11Rule017XPowerTimesPowerOfSecOfBinomialTimesSinOfBinomialReductionListCopyNondegenerate.HoldsOffAllCuts .complex :=
  rubi04_05_11Rule017XPowerTimesPowerOfSecOfBinomialTimesSinOfBinomialReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives
    Toolkit.complex_trig_quotients Toolkit.complex_sin_ne_zero_of_csc_defined Toolkit.complex_cot_eq_cos_mul_inv_sin

theorem rubi04_05_11Rule017XPowerTimesPowerOfSecOfBinomialTimesSinOfBinomialReductionListCopyNondegenerate_holds_complex : rubi04_05_11Rule017XPowerTimesPowerOfSecOfBinomialTimesSinOfBinomialReductionListCopyNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_05_11Rule017XPowerTimesPowerOfSecOfBinomialTimesSinOfBinomialReductionListCopyNondegenerate_holds_off_all_cuts

omit [CharZero 𝕜] in
/-- 4.5.11 #18: lowering `p` by 1. -/
theorem rubi04_05_11Rule018XPowerTimesPowerOfCscOfBinomialTimesCosOfBinomialReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0)
    (cscne : ∀ z, I.fnDefined .csc z → I.sin z ≠ 0)
    (cot : ∀ z, I.fn .cot z = I.cos z * (I.sin z)⁻¹) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_11Rule018XPowerTimesPowerOfCscOfBinomialTimesCosOfBinomialReductionNondegenerate.conditions
      rubi04_05_11Rule018XPowerTimesPowerOfCscOfBinomialTimesCosOfBinomialReductionNondegenerate.body
      rubi04_05_11Rule018XPowerTimesPowerOfCscOfBinomialTimesCosOfBinomialReductionNondegenerate.result rubi04_05_11Rule018XPowerTimesPowerOfCscOfBinomialTimesCosOfBinomialReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_05_11Rule018XPowerTimesPowerOfCscOfBinomialTimesCosOfBinomialReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨k, hk⟩, -, -, ⟨hb, hn⟩, hp⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  have hb1 : ∀ᶠ x in 𝓝 t, P.powDefined x m := by tauto
  have hb2 : ∀ᶠ x in 𝓝 t, P.powDefined x k := by tauto
  have hb3 : ∀ᶠ x in 𝓝 t, I.fnDefined .csc (a + b * P.pow x k) := by tauto
  have hb4 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn .csc (a + b * P.pow x k)) p := by tauto
  have hb5 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + -k) :=
    hb1.mono fun x h => by simpa using K.defined_add_int (-k) h
  have hb6 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + -k + 1) := hb5.mono fun x h => K.defined_add_one h
  have hb7 := hb4.mono fun x h => K.defined_add_neg_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have ht := K.ne_zero _ _ hb1.self_of_nhds
  have h40 := K.ne_zero _ _ hb4.self_of_nhds
  have h0 : I.sin (a + b * P.pow t k) ≠ 0 := fun h => h40 (by simp [tri.2.2.1, h])
  have hd := (Toolkit.hasDerivAt_fieldInterpretation_csc_linear trig tri.2.2.1 a b (P.pow t k) h0).comp t
    (K.hasDerivAt_pow_div hb2.self_of_nhds)
  refine ((((K.hasDerivAt_pow_div hb6.self_of_nhds).mul (K.hasDerivAt_comp_div
    (f := fun v => I.fn .csc (a + b * P.pow v k)) hb7.self_of_nhds hd)).mul_const _).neg.add
      (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_neg_one _ h40, K.pow_add_one _ ht, K.pow_eq_pow_mul_zpow (p := m) (-k) ht (by push_cast; ring)]
  generalize P.pow (I.fn .csc (a + b * P.pow t k)) p = W
  have h3 := zpow_ne_zero k ht
  simp only [K.pow_int, tri.1, tri.2.1, tri.2.2.1, cot, zpow_neg] at *
  generalize t ^ k = T at *
  generalize hz : a + b * T = z at *
  field_simp
  ring

theorem rubi04_05_11Rule018XPowerTimesPowerOfCscOfBinomialTimesCosOfBinomialReductionNondegenerate_holds_real : rubi04_05_11Rule018XPowerTimesPowerOfCscOfBinomialTimesCosOfBinomialReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_05_11Rule018XPowerTimesPowerOfCscOfBinomialTimesCosOfBinomialReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives Toolkit.real_trig_quotients Toolkit.real_sin_ne_zero_of_csc_defined
    Toolkit.real_cot_eq_cos_mul_inv_sin

theorem rubi04_05_11Rule018XPowerTimesPowerOfCscOfBinomialTimesCosOfBinomialReductionNondegenerate_holds_off_all_cuts : rubi04_05_11Rule018XPowerTimesPowerOfCscOfBinomialTimesCosOfBinomialReductionNondegenerate.HoldsOffAllCuts .complex :=
  rubi04_05_11Rule018XPowerTimesPowerOfCscOfBinomialTimesCosOfBinomialReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives
    Toolkit.complex_trig_quotients Toolkit.complex_sin_ne_zero_of_csc_defined Toolkit.complex_cot_eq_cos_mul_inv_sin

theorem rubi04_05_11Rule018XPowerTimesPowerOfCscOfBinomialTimesCosOfBinomialReductionNondegenerate_holds_complex : rubi04_05_11Rule018XPowerTimesPowerOfCscOfBinomialTimesCosOfBinomialReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_05_11Rule018XPowerTimesPowerOfCscOfBinomialTimesCosOfBinomialReductionNondegenerate_holds_off_all_cuts

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rubi04_05_11Rule003PowerOfLinearInSecOfBinomialUnevaluated_holds_real : rubi04_05_11Rule003PowerOfLinearInSecOfBinomialUnevaluated.HoldsForAllExponents .real :=
  reductionHoldsForAllExponents_self (by decide)

theorem rubi04_05_11Rule003PowerOfLinearInSecOfBinomialUnevaluated_holds_complex : rubi04_05_11Rule003PowerOfLinearInSecOfBinomialUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  reductionHoldsForAllExponents_self (by decide)

theorem rubi04_05_11Rule012XPowerTimesPowerOfLinearInCscOfBinomialUnevaluated_holds_real : rubi04_05_11Rule012XPowerTimesPowerOfLinearInCscOfBinomialUnevaluated.HoldsForAllExponents .real :=
  reductionHoldsForAllExponents_self (by decide)

theorem rubi04_05_11Rule012XPowerTimesPowerOfLinearInCscOfBinomialUnevaluated_holds_complex : rubi04_05_11Rule012XPowerTimesPowerOfLinearInCscOfBinomialUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  reductionHoldsForAllExponents_self (by decide)

end

/-! Rules that only undo a linear substitution. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi04_05_11Rule005PowerOfLinearInSecOfBinomialInLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi04_05_11Rule005PowerOfLinearInSecOfBinomialInLinearSubstitution .real :=
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.real "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 1) rfl)

theorem rubi04_05_11Rule005PowerOfLinearInSecOfBinomialInLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi04_05_11Rule005PowerOfLinearInSecOfBinomialInLinearSubstitution .complex := .of_off_all_cuts (by decide) <|
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.complex "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 1) rfl)

theorem rubi04_05_11Rule006PowerOfLinearInCscOfBinomialInLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi04_05_11Rule006PowerOfLinearInCscOfBinomialInLinearSubstitution .real :=
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.real "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 1) rfl)

theorem rubi04_05_11Rule006PowerOfLinearInCscOfBinomialInLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi04_05_11Rule006PowerOfLinearInCscOfBinomialInLinearSubstitution .complex := .of_off_all_cuts (by decide) <|
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.complex "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 1) rfl)

end

/-! Rules whose substitution is `y = x ^ n`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi04_05_11Rule009XPowerTimesPowerOfLinearInSecOfBinomialSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi04_05_11Rule009XPowerTimesPowerOfLinearInSecOfBinomialSubstitution.x rubi04_05_11Rule009XPowerTimesPowerOfLinearInSecOfBinomialSubstitution.conditions rubi04_05_11Rule009XPowerTimesPowerOfLinearInSecOfBinomialSubstitution.body rubi04_05_11Rule009XPowerTimesPowerOfLinearInSecOfBinomialSubstitution.result
      rubi04_05_11Rule009XPowerTimesPowerOfLinearInSecOfBinomialSubstitution.integrals rubi04_05_11Rule009XPowerTimesPowerOfLinearInSecOfBinomialSubstitution.substs :=
  substitutionHoldsForAllExponents_power K A "n" (by decide) (fun _ hc => env_ne_zero_of_condition_ne_zero (hc _
  (List.mem_of_getElem? (i := 6) rfl)))
    fun env hc hn v hv => .mul_right (.pow_of_power_substitution K A hv (hc _ (List.mem_of_getElem? (i := 0) rfl)) hn)
    (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _ (.app2 _ (.var rfl) (.app2 _ (.var rfl)
    .pow_eq_var_of_power_substitution))))) (.var rfl) (by decide))

theorem rubi04_05_11Rule009XPowerTimesPowerOfLinearInSecOfBinomialSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi04_05_11Rule009XPowerTimesPowerOfLinearInSecOfBinomialSubstitution .real :=
  rubi04_05_11Rule009XPowerTimesPowerOfLinearInSecOfBinomialSubstitution_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi04_05_11Rule009XPowerTimesPowerOfLinearInSecOfBinomialSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi04_05_11Rule009XPowerTimesPowerOfLinearInSecOfBinomialSubstitution .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_11Rule009XPowerTimesPowerOfLinearInSecOfBinomialSubstitution_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex

theorem rubi04_05_11Rule010XPowerTimesPowerOfLinearInCscOfBinomialSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi04_05_11Rule010XPowerTimesPowerOfLinearInCscOfBinomialSubstitution.x rubi04_05_11Rule010XPowerTimesPowerOfLinearInCscOfBinomialSubstitution.conditions rubi04_05_11Rule010XPowerTimesPowerOfLinearInCscOfBinomialSubstitution.body rubi04_05_11Rule010XPowerTimesPowerOfLinearInCscOfBinomialSubstitution.result
      rubi04_05_11Rule010XPowerTimesPowerOfLinearInCscOfBinomialSubstitution.integrals rubi04_05_11Rule010XPowerTimesPowerOfLinearInCscOfBinomialSubstitution.substs :=
  substitutionHoldsForAllExponents_power K A "n" (by decide) (fun _ hc => env_ne_zero_of_condition_ne_zero (hc _
  (List.mem_of_getElem? (i := 6) rfl)))
    fun env hc hn v hv => .mul_right (.pow_of_power_substitution K A hv (hc _ (List.mem_of_getElem? (i := 0) rfl)) hn)
    (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _ (.app2 _ (.var rfl) (.app2 _ (.var rfl)
    .pow_eq_var_of_power_substitution))))) (.var rfl) (by decide))

theorem rubi04_05_11Rule010XPowerTimesPowerOfLinearInCscOfBinomialSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi04_05_11Rule010XPowerTimesPowerOfLinearInCscOfBinomialSubstitution .real :=
  rubi04_05_11Rule010XPowerTimesPowerOfLinearInCscOfBinomialSubstitution_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi04_05_11Rule010XPowerTimesPowerOfLinearInCscOfBinomialSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi04_05_11Rule010XPowerTimesPowerOfLinearInCscOfBinomialSubstitution .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_11Rule010XPowerTimesPowerOfLinearInCscOfBinomialSubstitution_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_05_11Rule017XPowerTimesPowerOfSecOfBinomialTimesSinOfBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_11Rule017XPowerTimesPowerOfSecOfBinomialTimesSinOfBinomialReduction.conditions rubi04_05_11Rule017XPowerTimesPowerOfSecOfBinomialTimesSinOfBinomialReduction.body rubi04_05_11Rule017XPowerTimesPowerOfSecOfBinomialTimesSinOfBinomialReduction.result rubi04_05_11Rule017XPowerTimesPowerOfSecOfBinomialTimesSinOfBinomialReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_05_11Rule017XPowerTimesPowerOfSecOfBinomialTimesSinOfBinomialReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_11Rule017XPowerTimesPowerOfSecOfBinomialTimesSinOfBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, Ho1, H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨⟨H6, ⟨H7, H8⟩, H9⟩, H10⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H10)
      (by push_cast; ring) (rfl)
  have hz1 : x ^ (1 - k1) = (x ^ k1)⁻¹ * x := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H6) (-1) 1
      (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb1 : x ^ (1 - k1) = (x ^ k1)⁻¹ * x := hz1
  have hp2 := L.shift (v := x) (e := m + -1 * (k1 : 𝕜) + 1) (r := P.pow x m * ((x ^ k1)⁻¹ * x)) 1
      (1 - k1) H6 rfl
      (by push_cast; ring) (by
          rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hz2 : x ^ (-k1) = (x ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H6) (-1) 0 (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb2 : x ^ (-k1) = (x ^ k1)⁻¹ := hz2
  have hp3 := L.shift (v := x) (e := m + -1 * (k1 : 𝕜) + 1 + -1) (r := P.pow x m * (x ^ k1)⁻¹) 1
      (-k1) H6 rfl
      (by push_cast; ring) (by
          rw [hb2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hz3 : x ^ (k1 - 1) = x ^ k1 * x⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H6) 1 (-1)
      (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜) + -1) (r := x ^ k1 * x⁻¹) (k1 - 1)
      ((L.pow.ne_zero _ _ H6))
      (by push_cast; ring) (hz3)
  have hp5 := L.shift (v := x) (e := m + -1 * (k1 : 𝕜)) (r := P.pow x m * (x ^ k1)⁻¹) 1 (-k1) H6 rfl
      (by push_cast; ring) (by
          rw [hb2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true] at H8 H9 ⊢
  have hp6 := L.shift (v := I.fn .sec (a + b * x ^ k1)) (e := p + -1 * 1) (r := P.pow (I.fn .sec
      (a + b * x ^ k1)) p * (I.fn .sec (a + b * x ^ k1))⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp7 := L.shift (v := I.fn .sec (a + b * x ^ k1)) (e := p + -1 * 1 + -1) (r := P.pow
      (I.fn .sec (a + b * x ^ k1)) p * (I.fn .sec (a + b * x ^ k1) ^ 2)⁻¹) 1 (-2) H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp6.2, hp7.2, and_true]
  have hn1 : b * (k1 : 𝕜) * (p + -1 * 1) ≠ 0 := by
    rw [show b * (k1 : 𝕜) * (p + -1 * 1) = (p - 1) * b * (k1 : 𝕜) by ring]
    exact mul_ne_zero (mul_ne_zero ((sub_ne_zero.2 H1)) (H3)) (H4)
  refine ⟨⟨hp5.1, ⟨hp1.1, H8⟩, hp6.1⟩, ⟨⟨⟨⟨hp2.1, ⟨hp1.1, H8⟩, hp6.1⟩, hn1⟩, hn1⟩,
      fun _ => FunctionHasDerivativeAt.sec L.fn H8 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (I.fn .sec (a + b * x ^ k1)) p * P.pow x m) / I.fn .sec
      (a + b * x ^ k1)) (L.fn.tan_eq_sin_mul_sec (a + b * x ^ k1)) ?_
  have hx1 : x ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H6))
  have hx2 : I.fn .sec (a + b * x ^ k1) ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hx3 : x ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hn2 : p + -1 * 1 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  generalize P.pow x m = X1 at *
  generalize x ^ k1 = X2 at *
  generalize I.fn .sec (a + b * X2) = X3 at *
  generalize P.pow X3 p = X4 at *
  generalize I.sin (a + b * X2) = X5 at *
  generalize I.tan (a + b * X2) = X6 at *
  generalize eD1 : p + -1 * 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_05_11Rule017XPowerTimesPowerOfSecOfBinomialTimesSinOfBinomialReduction_holds_real : rubi04_05_11Rule017XPowerTimesPowerOfSecOfBinomialTimesSinOfBinomialReduction.HoldsForAllExponents .real := rubi04_05_11Rule017XPowerTimesPowerOfSecOfBinomialTimesSinOfBinomialReduction_holds_of_laws InterpretationLaws.real

theorem rubi04_05_11Rule017XPowerTimesPowerOfSecOfBinomialTimesSinOfBinomialReduction_holds_complex : rubi04_05_11Rule017XPowerTimesPowerOfSecOfBinomialTimesSinOfBinomialReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_05_11Rule017XPowerTimesPowerOfSecOfBinomialTimesSinOfBinomialReduction_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_05_11Rule017XPowerTimesPowerOfSecOfBinomialTimesSinOfBinomialReductionListCopy_holds_complex : rubi04_05_11Rule017XPowerTimesPowerOfSecOfBinomialTimesSinOfBinomialReductionListCopy.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_05_11Rule017XPowerTimesPowerOfSecOfBinomialTimesSinOfBinomialReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.int 0))]
    (by simp [rubi04_05_11Rule017XPowerTimesPowerOfSecOfBinomialTimesSinOfBinomialReductionListCopy, rubi04_05_11Rule017XPowerTimesPowerOfSecOfBinomialTimesSinOfBinomialReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "n")) (by simp [rubi04_05_11Rule017XPowerTimesPowerOfSecOfBinomialTimesSinOfBinomialReductionListCopy])
      have h1 := h (.ge (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 0)) (by simp [rubi04_05_11Rule017XPowerTimesPowerOfSecOfBinomialTimesSinOfBinomialReductionListCopy])
      have h2 := h (.ne (.var "p") (.int 1)) (by simp [rubi04_05_11Rule017XPowerTimesPowerOfSecOfBinomialTimesSinOfBinomialReductionListCopy])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_05_11Rule017XPowerTimesPowerOfSecOfBinomialTimesSinOfBinomialReductionListCopy])
      have h4 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_05_11Rule017XPowerTimesPowerOfSecOfBinomialTimesSinOfBinomialReductionListCopy])
      have h5 := h (.ne (.var "p") (.int 0)) (by simp [rubi04_05_11Rule017XPowerTimesPowerOfSecOfBinomialTimesSinOfBinomialReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_05_11Rule017XPowerTimesPowerOfSecOfBinomialTimesSinOfBinomialReductionListCopyNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_05_11Rule017XPowerTimesPowerOfSecOfBinomialTimesSinOfBinomialReductionListCopy_holds_real : rubi04_05_11Rule017XPowerTimesPowerOfSecOfBinomialTimesSinOfBinomialReductionListCopy.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_05_11Rule017XPowerTimesPowerOfSecOfBinomialTimesSinOfBinomialReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.int 0))]
    (by simp [rubi04_05_11Rule017XPowerTimesPowerOfSecOfBinomialTimesSinOfBinomialReductionListCopy, rubi04_05_11Rule017XPowerTimesPowerOfSecOfBinomialTimesSinOfBinomialReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "n")) (by simp [rubi04_05_11Rule017XPowerTimesPowerOfSecOfBinomialTimesSinOfBinomialReductionListCopy])
      have h1 := h (.ge (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 0)) (by simp [rubi04_05_11Rule017XPowerTimesPowerOfSecOfBinomialTimesSinOfBinomialReductionListCopy])
      have h2 := h (.ne (.var "p") (.int 1)) (by simp [rubi04_05_11Rule017XPowerTimesPowerOfSecOfBinomialTimesSinOfBinomialReductionListCopy])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_05_11Rule017XPowerTimesPowerOfSecOfBinomialTimesSinOfBinomialReductionListCopy])
      have h4 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_05_11Rule017XPowerTimesPowerOfSecOfBinomialTimesSinOfBinomialReductionListCopy])
      have h5 := h (.ne (.var "p") (.int 0)) (by simp [rubi04_05_11Rule017XPowerTimesPowerOfSecOfBinomialTimesSinOfBinomialReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_05_11Rule017XPowerTimesPowerOfSecOfBinomialTimesSinOfBinomialReductionListCopyNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_05_11Rule017XPowerTimesPowerOfSecOfBinomialTimesSinOfBinomialReductionListCopy_holds_real_integer_exponents : rubi04_05_11Rule017XPowerTimesPowerOfSecOfBinomialTimesSinOfBinomialReductionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_05_11Rule017XPowerTimesPowerOfSecOfBinomialTimesSinOfBinomialReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.int 0))]
    (by simp [rubi04_05_11Rule017XPowerTimesPowerOfSecOfBinomialTimesSinOfBinomialReductionListCopy, rubi04_05_11Rule017XPowerTimesPowerOfSecOfBinomialTimesSinOfBinomialReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "n")) (by simp [rubi04_05_11Rule017XPowerTimesPowerOfSecOfBinomialTimesSinOfBinomialReductionListCopy])
      have h1 := h (.ge (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 0)) (by simp [rubi04_05_11Rule017XPowerTimesPowerOfSecOfBinomialTimesSinOfBinomialReductionListCopy])
      have h2 := h (.ne (.var "p") (.int 1)) (by simp [rubi04_05_11Rule017XPowerTimesPowerOfSecOfBinomialTimesSinOfBinomialReductionListCopy])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_05_11Rule017XPowerTimesPowerOfSecOfBinomialTimesSinOfBinomialReductionListCopy])
      have h4 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_05_11Rule017XPowerTimesPowerOfSecOfBinomialTimesSinOfBinomialReductionListCopy])
      have h5 := h (.ne (.var "p") (.int 0)) (by simp [rubi04_05_11Rule017XPowerTimesPowerOfSecOfBinomialTimesSinOfBinomialReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_05_11Rule017XPowerTimesPowerOfSecOfBinomialTimesSinOfBinomialReductionListCopyNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_05_11Rule018XPowerTimesPowerOfCscOfBinomialTimesCosOfBinomialReduction_holds_complex : rubi04_05_11Rule018XPowerTimesPowerOfCscOfBinomialTimesCosOfBinomialReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_05_11Rule018XPowerTimesPowerOfCscOfBinomialTimesCosOfBinomialReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.int 0))]
    (by simp [rubi04_05_11Rule018XPowerTimesPowerOfCscOfBinomialTimesCosOfBinomialReduction, rubi04_05_11Rule018XPowerTimesPowerOfCscOfBinomialTimesCosOfBinomialReductionNondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "n")) (by simp [rubi04_05_11Rule018XPowerTimesPowerOfCscOfBinomialTimesCosOfBinomialReduction])
      have h1 := h (.ge (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 0)) (by simp [rubi04_05_11Rule018XPowerTimesPowerOfCscOfBinomialTimesCosOfBinomialReduction])
      have h2 := h (.ne (.var "p") (.int 1)) (by simp [rubi04_05_11Rule018XPowerTimesPowerOfCscOfBinomialTimesCosOfBinomialReduction])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_05_11Rule018XPowerTimesPowerOfCscOfBinomialTimesCosOfBinomialReduction])
      have h4 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_05_11Rule018XPowerTimesPowerOfCscOfBinomialTimesCosOfBinomialReduction])
      have h5 := h (.ne (.var "p") (.int 0)) (by simp [rubi04_05_11Rule018XPowerTimesPowerOfCscOfBinomialTimesCosOfBinomialReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_05_11Rule018XPowerTimesPowerOfCscOfBinomialTimesCosOfBinomialReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_05_11Rule018XPowerTimesPowerOfCscOfBinomialTimesCosOfBinomialReduction_holds_real : rubi04_05_11Rule018XPowerTimesPowerOfCscOfBinomialTimesCosOfBinomialReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_05_11Rule018XPowerTimesPowerOfCscOfBinomialTimesCosOfBinomialReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.int 0))]
    (by simp [rubi04_05_11Rule018XPowerTimesPowerOfCscOfBinomialTimesCosOfBinomialReduction, rubi04_05_11Rule018XPowerTimesPowerOfCscOfBinomialTimesCosOfBinomialReductionNondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "n")) (by simp [rubi04_05_11Rule018XPowerTimesPowerOfCscOfBinomialTimesCosOfBinomialReduction])
      have h1 := h (.ge (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 0)) (by simp [rubi04_05_11Rule018XPowerTimesPowerOfCscOfBinomialTimesCosOfBinomialReduction])
      have h2 := h (.ne (.var "p") (.int 1)) (by simp [rubi04_05_11Rule018XPowerTimesPowerOfCscOfBinomialTimesCosOfBinomialReduction])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_05_11Rule018XPowerTimesPowerOfCscOfBinomialTimesCosOfBinomialReduction])
      have h4 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_05_11Rule018XPowerTimesPowerOfCscOfBinomialTimesCosOfBinomialReduction])
      have h5 := h (.ne (.var "p") (.int 0)) (by simp [rubi04_05_11Rule018XPowerTimesPowerOfCscOfBinomialTimesCosOfBinomialReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_05_11Rule018XPowerTimesPowerOfCscOfBinomialTimesCosOfBinomialReductionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_05_11Rule018XPowerTimesPowerOfCscOfBinomialTimesCosOfBinomialReduction_holds_real_integer_exponents : rubi04_05_11Rule018XPowerTimesPowerOfCscOfBinomialTimesCosOfBinomialReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_05_11Rule018XPowerTimesPowerOfCscOfBinomialTimesCosOfBinomialReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.int 0))]
    (by simp [rubi04_05_11Rule018XPowerTimesPowerOfCscOfBinomialTimesCosOfBinomialReduction, rubi04_05_11Rule018XPowerTimesPowerOfCscOfBinomialTimesCosOfBinomialReductionNondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "n")) (by simp [rubi04_05_11Rule018XPowerTimesPowerOfCscOfBinomialTimesCosOfBinomialReduction])
      have h1 := h (.ge (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 0)) (by simp [rubi04_05_11Rule018XPowerTimesPowerOfCscOfBinomialTimesCosOfBinomialReduction])
      have h2 := h (.ne (.var "p") (.int 1)) (by simp [rubi04_05_11Rule018XPowerTimesPowerOfCscOfBinomialTimesCosOfBinomialReduction])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_05_11Rule018XPowerTimesPowerOfCscOfBinomialTimesCosOfBinomialReduction])
      have h4 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_05_11Rule018XPowerTimesPowerOfCscOfBinomialTimesCosOfBinomialReduction])
      have h5 := h (.ne (.var "p") (.int 0)) (by simp [rubi04_05_11Rule018XPowerTimesPowerOfCscOfBinomialTimesCosOfBinomialReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_05_11Rule018XPowerTimesPowerOfCscOfBinomialTimesCosOfBinomialReductionNondegenerate_holds_real_integer_exponents
