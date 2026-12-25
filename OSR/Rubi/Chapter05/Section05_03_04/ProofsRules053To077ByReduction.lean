module

public import OSR.Rubi.Chapter05.Section05_03_04.StatedRules001To161
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.IntegrationFindings
import OSR.LinearCombinationOfIntegrals
import OSR.Toolkit.BranchCutShapes
import OSR.Toolkit.General
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.OffLogLaws
import OSR.Toolkit.Syntax
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 5.3.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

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
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "invSimp" simpArgs (location)? : tactic
macro_rules
| `(tactic| invSimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
local macro "underGuard" : tactic =>
  `(tactic| first | assumption | omega | (intro h; exfalso; omega) |
    (solve | positivity) | grind -ring (ematch := 0))
attribute [local simp] _root_.OSR.Toolkit.intValue_real_intCast _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_add_one _root_.OSR.Toolkit.intValue_real_add_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_neg_two
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_two
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_neg_one_add_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_one_add_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_two_add_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_two_add_neg_one

theorem Section05_03_04.intValue_neg_one_add_neg_one : intValue? (-1 + -1 : ℝ) = some (-2) := (intValue?_eq_some_iff _ _).2 (by norm_num)

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi05_03_04Rule070XTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredReduction with non-degeneracy conditions (numerically checked) -/
def rubi05_03_04Rule070XTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredReductionNondegenerate : CalculusRule where
  id := "integration.rubi05_03_04Rule070XTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredReductionNondegenerate"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:62"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (.pow (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.int 2)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "e")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.var "p") (.int 2))) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.pow (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.var "p") (.int 2))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.int 2)))) (.pow (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "p"]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .gt (.int (-1)) (.var "p"),
    .ne (.var "p") (.int (-2)),
    .ne (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.var "p") (.int 2))) (.int 0)]
  priority := 15609
  description := "RUBI 5.3.4 #62"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:62" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#62"

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "invSimp" simpArgs (location)? : tactic
macro_rules
| `(tactic| invSimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
local macro "underGuard" : tactic =>
  `(tactic| first | assumption | omega | (intro h; exfalso; omega) |
    (solve | positivity) | grind -ring (ematch := 0))
attribute [local simp] _root_.OSR.Toolkit.intValue_real_intCast _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_add_one _root_.OSR.Toolkit.intValue_real_add_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_neg_two
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_two
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_neg_one_add_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_one_add_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_two_add_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_two_add_neg_one
attribute [local simp] _root_.OSR.Rubi.Section05_03_04.intValue_neg_one_add_neg_one

set_option maxHeartbeats 2000000 in
theorem rubi05_03_04Rule070XTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredReductionNondegenerate_holds_real_integer_exponents : rubi05_03_04Rule070XTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredReductionNondegenerate.Holds .real := by
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.real rubi05_03_04Rule070XTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredReductionNondegenerate.body (leftSummandOrSelf rubi05_03_04Rule070XTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredReductionNondegenerate.result)
    ((rubi05_03_04Rule070XTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredReductionNondegenerate.integrals[0]!).2) (leftFactorOfRightSummandOrOne rubi05_03_04Rule070XTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredReductionNondegenerate.result)
    (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hp : intValue? (env "p") with _ | kp
  · have hh := hF.self_of_nhds
    invSimp [rubi05_03_04Rule070XTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredReductionNondegenerate, Defined, eval, FieldInterpretation.real, hp] at hh
  have ep := (intValue?_eq_some_iff _ _).1 hp
  have g0 := hcs _ List.mem_cons_self
  invSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, ep] at g0
  have g1 := hcs _ (List.mem_cons_of_mem _ List.mem_cons_self)
  invSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, ep] at g1
  have g2 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  invSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, ep] at g2
  have g3 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  invSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, ep] at g3
  have hDom := hF.self_of_nhds
  invSimp [rubi05_03_04Rule070XTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredReductionNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, FieldInterpretation.real, DerivativeLaws.real, Real.sqrt_eq_zero', ep] at hDom
  repeat' casesm* _ ∧ _
  clear hcs hF
  have hfact : env "d"+env "e"*t^2 = env "d"*(1+(env "c")^2*t^2) := by rw [g0]; ring
  have hD : 1+(env "c")^2*t^2≠0 := by positivity
  have hD' : 1+(env "c"*t)^2≠0 := by positivity
  have hk : kp< -1 := by exact_mod_cast g1
  have hV : (env "a"+env "b"*Real.arctan (t⁻¹*(env "c")⁻¹))≠0 := by
    apply (show kp<0 → _ by assumption); omega
  have hQ : env "d"+env "e"*t^2≠0 := by assumption
  have hc : env "c"≠0 := by assumption
  have ht : t≠0 := by assumption
  have hd : env "d"≠0 := by intro hz; rw [hfact,hz,zero_mul] at hQ; exact hQ rfl
  have he : env "e"≠0 := by rw [g0]; exact mul_ne_zero (pow_ne_zero _ hc) hd
  have hDI : 1+(t⁻¹*(env "c")⁻¹)^2≠0 := by positivity
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals invSimp [rubi05_03_04Rule070XTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredReductionNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, FieldInterpretation.real, DerivativeLaws.real, Real.sqrt_eq_zero', ep]
  case refine_6 =>
    have h1 := real_zpow_add_one_of_neg_imp_ne_zero (x:=env "a"+env "b"*Real.arctan (t⁻¹*(env "c")⁻¹)) (m:=kp) (fun _ => hV)
    have h2 : (env "a"+env "b"*Real.arctan (t⁻¹*(env "c")⁻¹))^(kp+2) =
        (env "a"+env "b"*Real.arctan (t⁻¹*(env "c")⁻¹))^(kp+1)*(env "a"+env "b"*Real.arctan (t⁻¹*(env "c")⁻¹)) := by
      convert real_zpow_add_one_of_neg_imp_ne_zero (m:=kp+1) (fun _ => hV) using 2; omega
    rw [h2, h1]
    generalize (env "a"+env "b"*Real.arctan (t⁻¹*(env "c")⁻¹))^kp=U
    generalize (env "a"+env "b"*Real.arctan (t⁻¹*(env "c")⁻¹))=V
    have hJ : 1+t^2*(env "c")^2≠0 := by positivity
    field_simp [*]
    rw [g0]
    ring
  all_goals (repeat' apply And.intro) <;> underGuard

end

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
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi05_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReduction with non-degeneracy conditions (numerically checked) -/
def rubi05_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionNondegenerate : CalculusRule where
  id := "integration.rubi05_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionNondegenerate"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:60"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "p")) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))))]
  independent := ["a", "b", "c", "d", "e", "q", "p"]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .gt (.var "p") (.int 0),
    .ne (.var "q") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "q") (.int 1))) (.int 0)]
  priority := 15602
  description := "RUBI 5.3.4 #60"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:60" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#60"

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology

set_option maxHeartbeats 1750000 in
theorem rubi05_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionNondegenerate_holds_real_integer_exponents : rubi05_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionNondegenerate.Holds .real := by
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.real rubi05_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionNondegenerate.body (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (rubi05_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionNondegenerate.integrals[0]!).2 (.app2 .mul (.app2 .mul (.var "b") (.var "p")) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hp : intValue? (env "p") with _ | p
  · have h := hF.self_of_nhds
    simp [rubi05_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionNondegenerate, FieldInterpretation.real, Defined, eval, hp] at h
  have ep := (intValue?_eq_some_iff _ _).mp hp
  rcases hq : intValue? (env "q") with _ | q
  · have h := hF.self_of_nhds
    simp [rubi05_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionNondegenerate, FieldInterpretation.real, Defined, eval, hq] at h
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
  have guard0 := hcs (rubi05_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionNondegenerate.conditions[0]!) (by simp [rubi05_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionNondegenerate])
  norm_num [rubi05_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, ep, eq, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13] at guard0
  have guard1 := hcs (rubi05_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionNondegenerate.conditions[1]!) (by simp [rubi05_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionNondegenerate])
  norm_num [rubi05_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, ep, eq, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13] at guard1
  have bound1 : 0 < p := by nextBound guard1
  have guard2 := hcs (rubi05_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionNondegenerate.conditions[2]!) (by simp [rubi05_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionNondegenerate])
  norm_num [rubi05_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, ep, eq, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13] at guard2
  have guard3 := hcs (rubi05_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionNondegenerate.conditions[3]!) (by simp [rubi05_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionNondegenerate])
  norm_num [rubi05_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, ep, eq, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13] at guard3
  have intGuard2 : (q : ℤ) ≠ -1 := by exact_mod_cast guard2
  have invDenom : 1+(t⁻¹*(env "c")⁻¹)^2 ≠ 0 := by positivity
  have h0 := hF.self_of_nhds
  norm_num [rubi05_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionNondegenerate, Defined, eval, FieldInterpretation.real, ep, eq, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13] at h0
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
  all_goals norm_num [rubi05_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionNondegenerate, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, DerivativeLaws.real, FieldInterpretation.real, ep, eq, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13]
  all_goals try solve | grind -ring (splits := 5)
  have dom0 : (env "d" + (env "e" * (t^2))) ≠ 0 ∨ 0 ≤ q := by nextDom
  have power0_1 : (env "d" + (env "e" * (t^2)))^(q + (1)) = (env "d" + (env "e" * (t^2)))^q * (env "d" + (env "e" * (t^2)))^1 := by
    exact (congrArg (fun exponent : ℤ => (env "d" + (env "e" * (t^2)))^exponent)
      (show (q + (1)) = q+(1:ℕ) by omega)).trans (zpow_add_int (env "d" + (env "e" * (t^2))) q 1 dom0)
  try simp only [power0_1]
  generalize (env "d" + (env "e" * (t^2)))^q = W0
  have dom1 : (env "a" + (env "b" * (Real.arctan (t⁻¹ * (env "c")⁻¹)))) ≠ 0 ∨ 0 ≤ (p + (-1)) := by nextDom
  have power1_1 : (env "a" + (env "b" * (Real.arctan (t⁻¹ * (env "c")⁻¹))))^p = (env "a" + (env "b" * (Real.arctan (t⁻¹ * (env "c")⁻¹))))^(p + (-1)) * (env "a" + (env "b" * (Real.arctan (t⁻¹ * (env "c")⁻¹))))^1 := by
    exact (congrArg (fun exponent : ℤ => (env "a" + (env "b" * (Real.arctan (t⁻¹ * (env "c")⁻¹))))^exponent)
      (show p = (p + (-1))+(1:ℕ) by omega)).trans (zpow_add_int (env "a" + (env "b" * (Real.arctan (t⁻¹ * (env "c")⁻¹)))) (p + (-1)) 1 dom1)
  try simp only [power1_1]
  generalize (env "a" + (env "b" * (Real.arctan (t⁻¹ * (env "c")⁻¹))))^(p + (-1)) = W1
  field_simp [*]
  grobner

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi05_03_04Rule071XSquaredTimesQuadraticBinomialPowerTimesLinearInArctanReductionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi05_03_04Rule071XSquaredTimesQuadraticBinomialPowerTimesLinearInArctanReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi05_03_04Rule071XSquaredTimesQuadraticBinomialPowerTimesLinearInArctanReductionListCopyNondegenerate"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:63"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.int 2)) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 4) (.pow (.var "c") (.int 3))) (.var "d")) (.pow (.app2 .add (.var "q") (.int 1)) (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x")))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.pow (.var "c") (.int 2))) (.var "d")) (.app2 .add (.var "q") (.int 1))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.pow (.var "c") (.int 2))) (.var "d")) (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x")))))))]
  independent := ["a", "b", "c", "d", "e", "q"]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .gt (.int (-1)) (.var "q"),
    .ne (.var "q") (.app2 .mul (.int (-5)) (.pow (.int 2) (.int (-1)))),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 4) (.pow (.var "c") (.int 3))) (.var "d")) (.pow (.app2 .add (.var "q") (.int 1)) (.int 2))) (.int 0)]
  priority := 9701
  description := "RUBI 5.3.4 #63"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:63" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#63"

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology

set_option maxHeartbeats 1750000 in
theorem rubi05_03_04Rule071XSquaredTimesQuadraticBinomialPowerTimesLinearInArctanReductionListCopyNondegenerate_holds_real_integer_exponents : rubi05_03_04Rule071XSquaredTimesQuadraticBinomialPowerTimesLinearInArctanReductionListCopyNondegenerate.Holds .real := by
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.real rubi05_03_04Rule071XSquaredTimesQuadraticBinomialPowerTimesLinearInArctanReductionListCopyNondegenerate.body (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 4) (.pow (.var "c") (.int 3))) (.var "d")) (.pow (.app2 .add (.var "q") (.int 1)) (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x")))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.pow (.var "c") (.int 2))) (.var "d")) (.app2 .add (.var "q") (.int 1))) (.int (-1))))) (rubi05_03_04Rule071XSquaredTimesQuadraticBinomialPowerTimesLinearInArctanReductionListCopyNondegenerate.integrals[0]!).2 (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.pow (.var "c") (.int 2))) (.var "d")) (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hq : intValue? (env "q") with _ | q
  · have h := hF.self_of_nhds
    simp [rubi05_03_04Rule071XSquaredTimesQuadraticBinomialPowerTimesLinearInArctanReductionListCopyNondegenerate, FieldInterpretation.real, Defined, eval, hq] at h
  have eq := (intValue?_eq_some_iff _ _).mp hq
  have idx0 : intValue? ((((q:ℝ) + 1) + -1) : ℝ) = some (q) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx1 : intValue? (((q:ℝ) + 1) : ℝ) = some (q + 1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx2 : intValue? ((-1 + -1) : ℝ) = some (-2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx3 : intValue? ((2 + -1) : ℝ) = some (1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx4 : intValue? ((3 + -1) : ℝ) = some (2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx5 : intValue? ((q:ℝ) : ℝ) = some (q) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx6 : intValue? (-1 : ℝ) = some (-1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx7 : intValue? (-2 : ℝ) = some (-2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx8 : intValue? (0 : ℝ) = some (0) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx9 : intValue? (1 : ℝ) = some (1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx10 : intValue? (2 : ℝ) = some (2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx11 : intValue? (3 : ℝ) = some (3) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  nextNorm at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10 idx11
  have guard0 := hcs (rubi05_03_04Rule071XSquaredTimesQuadraticBinomialPowerTimesLinearInArctanReductionListCopyNondegenerate.conditions[0]!) (by simp [rubi05_03_04Rule071XSquaredTimesQuadraticBinomialPowerTimesLinearInArctanReductionListCopyNondegenerate])
  norm_num [rubi05_03_04Rule071XSquaredTimesQuadraticBinomialPowerTimesLinearInArctanReductionListCopyNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, eq, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11] at guard0
  have guard1 := hcs (rubi05_03_04Rule071XSquaredTimesQuadraticBinomialPowerTimesLinearInArctanReductionListCopyNondegenerate.conditions[1]!) (by simp [rubi05_03_04Rule071XSquaredTimesQuadraticBinomialPowerTimesLinearInArctanReductionListCopyNondegenerate])
  norm_num [rubi05_03_04Rule071XSquaredTimesQuadraticBinomialPowerTimesLinearInArctanReductionListCopyNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, eq, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11] at guard1
  have bound1 : q < -1 := by nextBound guard1
  have guard2 := hcs (rubi05_03_04Rule071XSquaredTimesQuadraticBinomialPowerTimesLinearInArctanReductionListCopyNondegenerate.conditions[2]!) (by simp [rubi05_03_04Rule071XSquaredTimesQuadraticBinomialPowerTimesLinearInArctanReductionListCopyNondegenerate])
  norm_num [rubi05_03_04Rule071XSquaredTimesQuadraticBinomialPowerTimesLinearInArctanReductionListCopyNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, eq, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11] at guard2
  have guard3 := hcs (rubi05_03_04Rule071XSquaredTimesQuadraticBinomialPowerTimesLinearInArctanReductionListCopyNondegenerate.conditions[3]!) (by simp [rubi05_03_04Rule071XSquaredTimesQuadraticBinomialPowerTimesLinearInArctanReductionListCopyNondegenerate])
  norm_num [rubi05_03_04Rule071XSquaredTimesQuadraticBinomialPowerTimesLinearInArctanReductionListCopyNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, eq, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11] at guard3
  have h0 := hF.self_of_nhds
  norm_num [rubi05_03_04Rule071XSquaredTimesQuadraticBinomialPowerTimesLinearInArctanReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, eq, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11] at h0
  have denomin : 1 + (env "c" * t)^2 ≠ 0 := by positivity
  have denomin' : 1 + (env "c")^2 * t^2 ≠ 0 := by positivity
  have denomInv : 1 + ((env "c" * t)⁻¹)^2 ≠ 0 := by positivity
  have factorQ : (env "d" + env "e"*t^2) = env "d"*(1+(env "c"*t)^2) := by rw [guard0]; ring
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rubi05_03_04Rule071XSquaredTimesQuadraticBinomialPowerTimesLinearInArctanReductionListCopyNondegenerate, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, DerivativeLaws.real, FieldInterpretation.real, eq, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11]
  all_goals try solve | grind -ring (splits := 5)
  have dom0 : (env "d" + (env "e" * (t^2))) ≠ 0 ∨ 0 ≤ q := by nextDom
  have power0_1 : (env "d" + (env "e" * (t^2)))^(q + (1)) = (env "d" + (env "e" * (t^2)))^q * (env "d" + (env "e" * (t^2)))^1 := by
    exact (congrArg (fun exponent : ℤ => (env "d" + (env "e" * (t^2)))^exponent)
      (show (q + (1)) = q+(1:ℕ) by omega)).trans (zpow_add_int (env "d" + (env "e" * (t^2))) q 1 dom0)
  try simp only [power0_1]
  generalize (env "d" + (env "e" * (t^2)))^q = W0
  field_simp [*]
  grobner

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi05_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanReduction with non-degeneracy conditions (numerically checked) -/
def rubi05_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanReductionNondegenerate : CalculusRule where
  id := "integration.rubi05_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanReductionNondegenerate"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:67"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.pow (.var "m") (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x")))))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "m")) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "f") (.int 2)) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "m")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x")))))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "q"]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 2)) (.int 0),
    .gt (.int (-1)) (.var "q"),
    .ne (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.pow (.var "m") (.int 2))) (.int 0)]
  priority := 9703
  description := "RUBI 5.3.4 #67"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:67" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#67"

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology

set_option maxHeartbeats 1750000 in
theorem rubi05_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanReductionNondegenerate_holds_real_integer_exponents : rubi05_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanReductionNondegenerate.Holds .real := by
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.real rubi05_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanReductionNondegenerate.body (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.pow (.var "m") (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x")))))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "m")) (.int (-1))))) (rubi05_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanReductionNondegenerate.integrals[0]!).2 (.app2 .mul (.app2 .mul (.pow (.var "f") (.int 2)) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "m")) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | m
  · have h := hF.self_of_nhds
    simp [rubi05_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanReductionNondegenerate, FieldInterpretation.real, Defined, eval, hm] at h
  have em := (intValue?_eq_some_iff _ _).mp hm
  rcases hq : intValue? (env "q") with _ | q
  · have h := hF.self_of_nhds
    simp [rubi05_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanReductionNondegenerate, FieldInterpretation.real, Defined, eval, hq] at h
  have eq := (intValue?_eq_some_iff _ _).mp hq
  have idx0 : intValue? ((((m:ℝ) + (-1*1)) + -1) : ℝ) = some (m - 2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx1 : intValue? ((((q:ℝ) + 1) + -1) : ℝ) = some (q) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx2 : intValue? (((m:ℝ) + (-1*1)) : ℝ) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx3 : intValue? (((m:ℝ) + (-1*2)) : ℝ) = some (m - 2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx4 : intValue? (((m:ℝ) + -1) : ℝ) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx5 : intValue? (((q:ℝ) + 1) : ℝ) = some (q + 1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx6 : intValue? ((-1 + -1) : ℝ) = some (-2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx7 : intValue? ((2 + -1) : ℝ) = some (1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx8 : intValue? ((m:ℝ) : ℝ) = some (m) :=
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
  have guard0 := hcs (rubi05_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanReductionNondegenerate.conditions[0]!) (by simp [rubi05_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanReductionNondegenerate])
  norm_num [rubi05_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, eq, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15] at guard0
  have guard1 := hcs (rubi05_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanReductionNondegenerate.conditions[1]!) (by simp [rubi05_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanReductionNondegenerate])
  norm_num [rubi05_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, eq, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15] at guard1
  have guard2 := hcs (rubi05_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanReductionNondegenerate.conditions[2]!) (by simp [rubi05_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanReductionNondegenerate])
  norm_num [rubi05_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, eq, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15] at guard2
  have bound2 : q < -1 := by nextBound guard2
  have guard3 := hcs (rubi05_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanReductionNondegenerate.conditions[3]!) (by simp [rubi05_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanReductionNondegenerate])
  norm_num [rubi05_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, eq, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15] at guard3
  have intGuard1 : (m + 2*q + 2 : ℤ) = 0 := by exact_mod_cast guard1
  have h0 := hF.self_of_nhds
  norm_num [rubi05_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanReductionNondegenerate, Defined, eval, FieldInterpretation.real, em, eq, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15] at h0
  have denomin : 1 + (env "c" * t)^2 ≠ 0 := by positivity
  have denomin' : 1 + (env "c")^2 * t^2 ≠ 0 := by positivity
  have denomInv : 1 + ((env "c" * t)⁻¹)^2 ≠ 0 := by positivity
  have factorQ : (env "d" + env "e"*t^2) = env "d"*(1+(env "c"*t)^2) := by rw [guard0]; ring
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rubi05_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanReductionNondegenerate, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, DerivativeLaws.real, FieldInterpretation.real, em, eq, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15]
  all_goals try solve | grind -ring (splits := 5)
  have dom0 : (env "f" * t) ≠ 0 ∨ 0 ≤ (m + (-2)) := by nextDom
  have power0_1 : (env "f" * t)^(m + (-1)) = (env "f" * t)^(m + (-2)) * (env "f" * t)^1 := by
    exact (congrArg (fun exponent : ℤ => (env "f" * t)^exponent)
      (show (m + (-1)) = (m + (-2))+(1:ℕ) by omega)).trans (zpow_add_int (env "f" * t) (m + (-2)) 1 dom0)
  have power0_2 : (env "f" * t)^m = (env "f" * t)^(m + (-2)) * (env "f" * t)^2 := by
    exact (congrArg (fun exponent : ℤ => (env "f" * t)^exponent)
      (show m = (m + (-2))+(2:ℕ) by omega)).trans (zpow_add_int (env "f" * t) (m + (-2)) 2 dom0)
  try simp only [power0_1, power0_2]
  generalize (env "f" * t)^(m + (-2)) = W0
  have dom1 : (env "d" + (env "e" * (t^2))) ≠ 0 ∨ 0 ≤ q := by nextDom
  have power1_1 : (env "d" + (env "e" * (t^2)))^(q + (1)) = (env "d" + (env "e" * (t^2)))^q * (env "d" + (env "e" * (t^2)))^1 := by
    exact (congrArg (fun exponent : ℤ => (env "d" + (env "e" * (t^2)))^exponent)
      (show (q + (1)) = q+(1:ℕ) by omega)).trans (zpow_add_int (env "d" + (env "e" * (t^2))) q 1 dom1)
  try simp only [power1_1]
  generalize (env "d" + (env "e" * (t^2)))^q = W1
  field_simp [*]
  grobner

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi05_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi05_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi05_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:69"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p")))
  result := (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "p")) (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.pow (.var "m") (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "m")) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.var "p")) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.pow (.var "m") (.int 2)) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "f") (.int 2)) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "m")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 2)))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "p", "q"]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 2)) (.int 0),
    .gt (.int (-1)) (.var "q"),
    .gt (.var "p") (.int 1),
    .ne (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.pow (.var "m") (.int 2))) (.int 0)]
  priority := 9704
  description := "RUBI 5.3.4 #69"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:69" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#69"

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology

set_option maxHeartbeats 1750000 in
theorem rubi05_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate_holds_real_integer_exponents : rubi05_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate.Holds .real := by
  refine two_integral_reduction_holds_on_open DerivativeLaws.real rubi05_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate.body (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "p")) (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.pow (.var "m") (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "m")) (.int (-1))))) (rubi05_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate.integrals[0]!).2 (rubi05_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate.integrals[1]!).2 (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.var "p")) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.pow (.var "m") (.int 2)) (.int (-1)))) (.app2 .mul (.app2 .mul (.pow (.var "f") (.int 2)) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "m")) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | m
  · have h := hF.self_of_nhds
    simp [rubi05_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate, FieldInterpretation.real, Defined, eval, hm] at h
  have em := (intValue?_eq_some_iff _ _).mp hm
  rcases hp : intValue? (env "p") with _ | p
  · have h := hF.self_of_nhds
    simp [rubi05_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate, FieldInterpretation.real, Defined, eval, hp] at h
  have ep := (intValue?_eq_some_iff _ _).mp hp
  rcases hq : intValue? (env "q") with _ | q
  · have h := hF.self_of_nhds
    simp [rubi05_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate, FieldInterpretation.real, Defined, eval, hq] at h
  have eq := (intValue?_eq_some_iff _ _).mp hq
  have idx0 : intValue? ((((m:ℝ) + (-1*1)) + -1) : ℝ) = some (m - 2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx1 : intValue? ((((p:ℝ) + (-1*1)) + -1) : ℝ) = some (p - 2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx2 : intValue? ((((q:ℝ) + 1) + -1) : ℝ) = some (q) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx3 : intValue? (((m:ℝ) + (-1*1)) : ℝ) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx4 : intValue? (((m:ℝ) + (-1*2)) : ℝ) = some (m - 2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx5 : intValue? (((m:ℝ) + -1) : ℝ) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx6 : intValue? (((p:ℝ) + (-1*1)) : ℝ) = some (p - 1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx7 : intValue? (((p:ℝ) + (-1*2)) : ℝ) = some (p - 2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx8 : intValue? (((p:ℝ) + -1) : ℝ) = some (p - 1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx9 : intValue? (((q:ℝ) + 1) : ℝ) = some (q + 1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx10 : intValue? ((-1 + -1) : ℝ) = some (-2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx11 : intValue? ((2 + -1) : ℝ) = some (1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx12 : intValue? ((m:ℝ) : ℝ) = some (m) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx13 : intValue? ((p:ℝ) : ℝ) = some (p) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx14 : intValue? ((q:ℝ) : ℝ) = some (q) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx15 : intValue? (-1 : ℝ) = some (-1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx16 : intValue? (-2 : ℝ) = some (-2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx17 : intValue? (0 : ℝ) = some (0) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx18 : intValue? (1 : ℝ) = some (1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx19 : intValue? (2 : ℝ) = some (2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx20 : intValue? (3 : ℝ) = some (3) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  nextNorm at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10 idx11 idx12 idx13 idx14 idx15 idx16 idx17 idx18 idx19 idx20
  nextSub at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10 idx11 idx12 idx13 idx14 idx15 idx16 idx17 idx18 idx19 idx20
  have guard0 := hcs (rubi05_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate.conditions[0]!) (by simp [rubi05_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate])
  norm_num [rubi05_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, ep, eq, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15, idx16, idx17, idx18, idx19, idx20] at guard0
  have guard1 := hcs (rubi05_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate.conditions[1]!) (by simp [rubi05_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate])
  norm_num [rubi05_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, ep, eq, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15, idx16, idx17, idx18, idx19, idx20] at guard1
  have guard2 := hcs (rubi05_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate.conditions[2]!) (by simp [rubi05_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate])
  norm_num [rubi05_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, ep, eq, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15, idx16, idx17, idx18, idx19, idx20] at guard2
  have bound2 : q < -1 := by nextBound guard2
  have guard3 := hcs (rubi05_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate.conditions[3]!) (by simp [rubi05_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate])
  norm_num [rubi05_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, ep, eq, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15, idx16, idx17, idx18, idx19, idx20] at guard3
  have bound3 : 1 < p := by nextBound guard3
  have guard4 := hcs (rubi05_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate.conditions[4]!) (by simp [rubi05_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate])
  norm_num [rubi05_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, ep, eq, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15, idx16, idx17, idx18, idx19, idx20] at guard4
  have intGuard1 : (m + 2*q + 2 : ℤ) = 0 := by exact_mod_cast guard1
  have h0 := hF.self_of_nhds
  norm_num [rubi05_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, em, ep, eq, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15, idx16, idx17, idx18, idx19, idx20] at h0
  have denomin : 1 + (env "c" * t)^2 ≠ 0 := by positivity
  have denomin' : 1 + (env "c")^2 * t^2 ≠ 0 := by positivity
  have denomInv : 1 + ((env "c" * t)⁻¹)^2 ≠ 0 := by positivity
  have factorQ : (env "d" + env "e"*t^2) = env "d"*(1+(env "c"*t)^2) := by rw [guard0]; ring
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rubi05_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, DerivativeLaws.real, FieldInterpretation.real, em, ep, eq, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15, idx16, idx17, idx18, idx19, idx20]
  all_goals try solve | grind -ring (splits := 5)
  have dom0 : (env "f" * t) ≠ 0 ∨ 0 ≤ (m + (-2)) := by nextDom
  have power0_1 : (env "f" * t)^(m + (-1)) = (env "f" * t)^(m + (-2)) * (env "f" * t)^1 := by
    exact (congrArg (fun exponent : ℤ => (env "f" * t)^exponent)
      (show (m + (-1)) = (m + (-2))+(1:ℕ) by omega)).trans (zpow_add_int (env "f" * t) (m + (-2)) 1 dom0)
  have power0_2 : (env "f" * t)^m = (env "f" * t)^(m + (-2)) * (env "f" * t)^2 := by
    exact (congrArg (fun exponent : ℤ => (env "f" * t)^exponent)
      (show m = (m + (-2))+(2:ℕ) by omega)).trans (zpow_add_int (env "f" * t) (m + (-2)) 2 dom0)
  try simp only [power0_1, power0_2]
  generalize (env "f" * t)^(m + (-2)) = W0
  have dom1 : (env "d" + (env "e" * (t^2))) ≠ 0 ∨ 0 ≤ q := by nextDom
  have power1_1 : (env "d" + (env "e" * (t^2)))^(q + (1)) = (env "d" + (env "e" * (t^2)))^q * (env "d" + (env "e" * (t^2)))^1 := by
    exact (congrArg (fun exponent : ℤ => (env "d" + (env "e" * (t^2)))^exponent)
      (show (q + (1)) = q+(1:ℕ) by omega)).trans (zpow_add_int (env "d" + (env "e" * (t^2))) q 1 dom1)
  try simp only [power1_1]
  generalize (env "d" + (env "e" * (t^2)))^q = W1
  have dom2 : (env "a" + (env "b" * (Real.arctan (env "c" * t)))) ≠ 0 ∨ 0 ≤ (p + (-2)) := by nextDom
  have power2_1 : (env "a" + (env "b" * (Real.arctan (env "c" * t))))^(p + (-1)) = (env "a" + (env "b" * (Real.arctan (env "c" * t))))^(p + (-2)) * (env "a" + (env "b" * (Real.arctan (env "c" * t))))^1 := by
    exact (congrArg (fun exponent : ℤ => (env "a" + (env "b" * (Real.arctan (env "c" * t))))^exponent)
      (show (p + (-1)) = (p + (-2))+(1:ℕ) by omega)).trans (zpow_add_int (env "a" + (env "b" * (Real.arctan (env "c" * t)))) (p + (-2)) 1 dom2)
  have power2_2 : (env "a" + (env "b" * (Real.arctan (env "c" * t))))^p = (env "a" + (env "b" * (Real.arctan (env "c" * t))))^(p + (-2)) * (env "a" + (env "b" * (Real.arctan (env "c" * t))))^2 := by
    exact (congrArg (fun exponent : ℤ => (env "a" + (env "b" * (Real.arctan (env "c" * t))))^exponent)
      (show p = (p + (-2))+(2:ℕ) by omega)).trans (zpow_add_int (env "a" + (env "b" * (Real.arctan (env "c" * t)))) (p + (-2)) 2 dom2)
  try simp only [power2_1, power2_2]
  generalize (env "a" + (env "b" * (Real.arctan (env "c" * t))))^(p + (-2)) = W2
  field_simp [*]
  grobner

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionListCopyNondegenerate"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:45"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "f") (.int 2)) (.pow (.var "e") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "f") (.int 2))) (.pow (.var "e") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p")))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "p"]
  conditions := [.gt (.var "p") (.int 0),
    .gt (.var "m") (.int 1),
    .ne (.var "e") (.int 0)]
  priority := 9631
  description := "RUBI 5.3.4 #45"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:45" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#45"

/-- integration.rubi05_03_04Rule054XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansion with non-degeneracy conditions (numerically checked) -/
def rubi05_03_04Rule054XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansionNondegenerate : CalculusRule where
  id := "integration.rubi05_03_04Rule054XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansionNondegenerate"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:46"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "f") (.int 2)) (.pow (.var "e") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "f") (.int 2))) (.pow (.var "e") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "p"]
  conditions := [.gt (.var "p") (.int 0),
    .gt (.var "m") (.int 1),
    .ne (.var "e") (.int 0)]
  priority := 15608
  description := "RUBI 5.3.4 #46"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:46" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#46"

/-- integration.rubi05_03_04Rule055XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansion with non-degeneracy conditions (numerically checked) -/
def rubi05_03_04Rule055XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionNondegenerate : CalculusRule where
  id := "integration.rubi05_03_04Rule055XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionNondegenerate"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:47"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.app2 .mul (.var "d") (.pow (.var "f") (.int 2))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p")))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int 2))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "p"]
  conditions := [.gt (.var "p") (.int 0),
    .gt (.int (-1)) (.var "m"),
    .ne (.var "d") (.int 0)]
  priority := 9632
  description := "RUBI 5.3.4 #47"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:47" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#47"

/-- integration.rubi05_03_04Rule056XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansion with non-degeneracy conditions (numerically checked) -/
def rubi05_03_04Rule056XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansionNondegenerate : CalculusRule where
  id := "integration.rubi05_03_04Rule056XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansionNondegenerate"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:48"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.app2 .mul (.var "d") (.pow (.var "f") (.int 2))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int 2))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "p"]
  conditions := [.gt (.var "p") (.int 0),
    .gt (.int (-1)) (.var "m"),
    .ne (.var "d") (.int 0)]
  priority := 15622
  description := "RUBI 5.3.4 #48"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:48" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#48"

/-- integration.rubi05_03_04Rule073XSquaredTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredReduction with non-degeneracy conditions (numerically checked) -/
def rubi05_03_04Rule073XSquaredTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredReductionNondegenerate : CalculusRule where
  id := "integration.rubi05_03_04Rule073XSquaredTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredReductionNondegenerate"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:65"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.int 2)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.pow (.var "c") (.int 3))) (.pow (.var "d") (.int 2))) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.pow (.var "c") (.int 2))) (.var "d")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "p")) (.pow (.app2 .mul (.int 2) (.var "c")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "p"]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .gt (.var "p") (.int 0),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.pow (.var "c") (.int 3))) (.pow (.var "d") (.int 2))) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 9702
  description := "RUBI 5.3.4 #65"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:65" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#65"

/-- integration.rubi05_03_04Rule074XSquaredTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredReduction with non-degeneracy conditions (numerically checked) -/
def rubi05_03_04Rule074XSquaredTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredReductionNondegenerate : CalculusRule where
  id := "integration.rubi05_03_04Rule074XSquaredTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredReductionNondegenerate"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:66"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.int 2)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (.pow (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.pow (.var "c") (.int 3))) (.pow (.var "d") (.int 2))) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.pow (.var "c") (.int 2))) (.var "d")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "p")) (.pow (.app2 .mul (.int 2) (.var "c")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "p"]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .gt (.var "p") (.int 0),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.pow (.var "c") (.int 3))) (.pow (.var "d") (.int 2))) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 15617
  description := "RUBI 5.3.4 #66"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:66" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#66"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.Toolkit OSR.SymbolicDerivative Filter Topology

set_option maxHeartbeats 1000000 in
/-- RUBI rubi05_03_04Rule073XSquaredTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredReductionNondegenerate: explicit term by the symbolic derivative. -/
theorem rubi05_03_04Rule073XSquaredTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredReductionNondegenerate_holds_real_integer_exponents : rubi05_03_04Rule073XSquaredTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi05_03_04Rule073XSquaredTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredReductionNondegenerate.conditions rubi05_03_04Rule073XSquaredTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredReductionNondegenerate.body rubi05_03_04Rule073XSquaredTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredReductionNondegenerate.result rubi05_03_04Rule073XSquaredTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredReductionNondegenerate.integrals
  have hm1 : FieldInterpretation.real.toInt? (-1 : ℝ) = some (-1) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real (-1)
  have hm2 : FieldInterpretation.real.toInt? (-2 : ℝ) = some (-2) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real (-2)
  have h2 : FieldInterpretation.real.toInt? (2 : ℝ) = some 2 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real 2
  have hm11 : FieldInterpretation.real.toInt? (-1 + -1 : ℝ) = some (-2) := by
    rw [show (-1 + -1 : ℝ) = -2 by norm_num]; exact hm2
  have hn1 : FieldInterpretation.real.toInt? (1 : ℝ) = some 1 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real 1
  have hn3 : FieldInterpretation.real.toInt? (3 : ℝ) = some 3 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real 3
  have hn21 : FieldInterpretation.real.toInt? (2 + -1 : ℝ) = some 1 := by rw [show (2 + -1 : ℝ) = 1 by norm_num]; exact hn1
  have hn31 : FieldInterpretation.real.toInt? (3 + -1 : ℝ) = some 2 := by rw [show (3 + -1 : ℝ) = 2 by norm_num]; exact h2
  have hn32 : FieldInterpretation.real.toInt? (3 + -2 : ℝ) = some 1 := by rw [show (3 + -2 : ℝ) = 1 by norm_num]; exact hn1
  have hn10 : FieldInterpretation.real.toInt? (1 + -1 : ℝ) = some 0 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real 0
  have dln : ∀ z : ℝ, FieldInterpretation.real.lnDefined z ↔ 0 < z := fun _ => Iff.rfl
  have dtan : ∀ z : ℝ, FieldInterpretation.real.tanDefined z ↔ Real.cos z ≠ 0 := fun _ => Iff.rfl
  have dasin : ∀ z : ℝ, FieldInterpretation.real.fnDefined .arcsin z ↔ -1 ≤ z ∧ z ≤ 1 := fun _ => Iff.rfl
  have dacos : ∀ z : ℝ, FieldInterpretation.real.fnDefined .arccos z ↔ -1 ≤ z ∧ z ≤ 1 := fun _ => Iff.rfl
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.real _ (.app2 .add (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.pow (.var "c") (.int 3))) (.pow (.var "d") (.int 2))) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.pow (.var "c") (.int 2))) (.var "d")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))) (.int (-1))))) (rubi05_03_04Rule073XSquaredTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredReductionNondegenerate.integrals.head!.2) (.app2 .mul (.app2 .mul (.var "b") (.var "p")) (.pow (.app2 .mul (.int 2) (.var "c")) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hkp : FieldInterpretation.real.toInt? (env "p") with _ | kp
  · exfalso
    have h0 := hF.self_of_nhds
    simp [rubi05_03_04Rule073XSquaredTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredReductionNondegenerate, Defined, eval, hkp, hm1, h2] at h0
  have hep : env "p" = (kp : ℝ) := (FieldInterpretation.real.toInt?_eq _ _).1 hkp
  have hop1 : FieldInterpretation.real.toInt? ((-1 : ℝ) + (kp : ℝ)) = some (-1 + kp) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqp1 : FieldInterpretation.real.toInt? ((kp : ℝ) + (-1 : ℝ)) = some (kp + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hop2 : FieldInterpretation.real.toInt? ((1 : ℝ) + (kp : ℝ)) = some (1 + kp) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqp2 : FieldInterpretation.real.toInt? ((kp : ℝ) + (1 : ℝ)) = some (kp + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hop3 : FieldInterpretation.real.toInt? ((-2 : ℝ) + (kp : ℝ)) = some (-2 + kp) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqp3 : FieldInterpretation.real.toInt? ((kp : ℝ) + (-2 : ℝ)) = some (kp + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hop4 : FieldInterpretation.real.toInt? ((2 : ℝ) + (kp : ℝ)) = some (2 + kp) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqp4 : FieldInterpretation.real.toInt? ((kp : ℝ) + (2 : ℝ)) = some (kp + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hsp1 : FieldInterpretation.real.toInt? ((kp : ℝ) - 1) = some (kp - 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hsp2 : FieldInterpretation.real.toInt? ((kp : ℝ) - 2) = some (kp - 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp00 : FieldInterpretation.real.toInt? ((kp : ℝ) + -2 + -2) = some (kp + -2 + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp01 : FieldInterpretation.real.toInt? ((kp : ℝ) + -2 + -1) = some (kp + -2 + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp02 : FieldInterpretation.real.toInt? ((kp : ℝ) + -2 + 1) = some (kp + -2 + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp03 : FieldInterpretation.real.toInt? ((kp : ℝ) + -2 + 2) = some (kp + -2 + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp10 : FieldInterpretation.real.toInt? ((kp : ℝ) + -1 + -2) = some (kp + -1 + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp11 : FieldInterpretation.real.toInt? ((kp : ℝ) + -1 + -1) = some (kp + -1 + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp12 : FieldInterpretation.real.toInt? ((kp : ℝ) + -1 + 1) = some (kp + -1 + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp13 : FieldInterpretation.real.toInt? ((kp : ℝ) + -1 + 2) = some (kp + -1 + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp20 : FieldInterpretation.real.toInt? ((kp : ℝ) + 1 + -2) = some (kp + 1 + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp21 : FieldInterpretation.real.toInt? ((kp : ℝ) + 1 + -1) = some (kp + 1 + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp22 : FieldInterpretation.real.toInt? ((kp : ℝ) + 1 + 1) = some (kp + 1 + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp23 : FieldInterpretation.real.toInt? ((kp : ℝ) + 1 + 2) = some (kp + 1 + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp30 : FieldInterpretation.real.toInt? ((kp : ℝ) + 2 + -2) = some (kp + 2 + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp31 : FieldInterpretation.real.toInt? ((kp : ℝ) + 2 + -1) = some (kp + 2 + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp32 : FieldInterpretation.real.toInt? ((kp : ℝ) + 2 + 1) = some (kp + 2 + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp33 : FieldInterpretation.real.toInt? ((kp : ℝ) + 2 + 2) = some (kp + 2 + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hkpp1 : FieldInterpretation.real.toInt? (env "p" + 1) = some (kp + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkp]; push_cast; ring)
  have hkpp2 : FieldInterpretation.real.toInt? (env "p" + 2) = some (kp + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkp]; push_cast; ring)
  have hkpm1 : FieldInterpretation.real.toInt? (env "p" + -1) = some (kp + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkp]; push_cast; ring)
  have hkpm2 : FieldInterpretation.real.toInt? (env "p" + -2) = some (kp + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkp]; push_cast; ring)
  have hbp0gt : 0 < kp := by
    have h := hcs (.gt (.var "p") (.int 0)) (by simp [rubi05_03_04Rule073XSquaredTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredReductionNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, hep] at h
    exact_mod_cast h
  have h0 := hF.self_of_nhds
  simp [rubi05_03_04Rule073XSquaredTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredReductionNondegenerate, Defined, eval, hm1, h2, hep, FieldInterpretation.toInt?_cast] at h0
  try casesm* _ ∧ _
  have hc0 := hcs (.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d"))) (by simp [rubi05_03_04Rule073XSquaredTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredReductionNondegenerate])
  simp [Condition.Holds, Defined, eval, h2] at hc0
  have hc2 := hcs (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.pow (.var "c") (.int 3))) (.pow (.var "d") (.int 2))) (.app2 .add (.var "p") (.int 1))) (.int 0)) (by simp [rubi05_03_04Rule073XSquaredTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredReductionNondegenerate])
  simp [Condition.Holds, Defined, eval, h2, hn3] at hc2
  try simp only [hep] at hc0 hc2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Defined, eval, hm1, hc2]
  · simp [DerivativeLaws.real, eval, IsDifferentiable, Expr.varList, hm1, h2, hc0, hc2, hep, hqp2, FieldInterpretation.toInt?_cast]
    rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : ¬ kp < -2 := by omega); (try have : ¬ kp + -2 < 0 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : ¬ kp < -1 := by omega); (try have : ¬ kp + -1 < 0 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : ¬ kp < 0 := by omega); (try have : ¬ kp + 0 < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : ¬ kp < 1 := by omega); (try have : ¬ kp + 1 < 0 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega); (try have : ¬ kp < 2 := by omega); (try have : ¬ kp + 2 < 0 := by omega)) <;> simp_all
  · simp [Defined, eval, hm1, h2, hc0, hc2, hep, hqp2, FieldInterpretation.toInt?_cast]
    rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : ¬ kp < -2 := by omega); (try have : ¬ kp + -2 < 0 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : ¬ kp < -1 := by omega); (try have : ¬ kp + -1 < 0 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : ¬ kp < 0 := by omega); (try have : ¬ kp + 0 < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : ¬ kp < 1 := by omega); (try have : ¬ kp + 1 < 0 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega); (try have : ¬ kp < 2 := by omega); (try have : ¬ kp + 2 < 0 := by omega)) <;> simp_all
  · simp [DerivativeLaws.real, rubi05_03_04Rule073XSquaredTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredReductionNondegenerate, eval, IsDifferentiable, Expr.varList, hm1, h2, hc0, hep, hqp1]
    rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : ¬ kp < -2 := by omega); (try have : ¬ kp + -2 < 0 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : ¬ kp < -1 := by omega); (try have : ¬ kp + -1 < 0 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : ¬ kp < 0 := by omega); (try have : ¬ kp + 0 < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : ¬ kp < 1 := by omega); (try have : ¬ kp + 1 < 0 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega); (try have : ¬ kp < 2 := by omega); (try have : ¬ kp + 2 < 0 := by omega)) <;> simp_all
  · simp [rubi05_03_04Rule073XSquaredTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredReductionNondegenerate, Defined, eval, hm1, h2, hc0, hep, hqp1]
    rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : ¬ kp < -2 := by omega); (try have : ¬ kp + -2 < 0 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : ¬ kp < -1 := by omega); (try have : ¬ kp + -1 < 0 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : ¬ kp < 0 := by omega); (try have : ¬ kp + 0 < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : ¬ kp < 1 := by omega); (try have : ¬ kp + 1 < 0 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega); (try have : ¬ kp < 2 := by omega); (try have : ¬ kp + 2 < 0 := by omega)) <;> simp_all
  · simp [rubi05_03_04Rule073XSquaredTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredReductionNondegenerate, eval, derivativeExpr, hm1, h2, hm11, hn3, hn21, hn31, hc0, hep, hqp1, hqp2, FieldInterpretation.toInt?_cast]
    try have hqpp00 : (kp : ℝ) ≠ 0 := by exact_mod_cast (show kp ≠ 0 by omega)
    try have hqpp10 : (kp : ℝ) + 1 ≠ 0 := by exact_mod_cast (show kp + 1 ≠ 0 by omega)
    try have hqpp20 : (kp : ℝ) + 2 ≠ 0 := by exact_mod_cast (show kp + 2 ≠ 0 by omega)
    try have hqpp30 : (kp : ℝ) + 3 ≠ 0 := by exact_mod_cast (show kp + 3 ≠ 0 by omega)
    try casesm* _ ∧ _
    field_simp
    ring1

set_option maxHeartbeats 1000000 in
/-- RUBI rubi05_03_04Rule074XSquaredTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredReductionNondegenerate: explicit term by the symbolic derivative. -/
theorem rubi05_03_04Rule074XSquaredTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredReductionNondegenerate_holds_real_integer_exponents : rubi05_03_04Rule074XSquaredTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi05_03_04Rule074XSquaredTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredReductionNondegenerate.conditions rubi05_03_04Rule074XSquaredTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredReductionNondegenerate.body rubi05_03_04Rule074XSquaredTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredReductionNondegenerate.result rubi05_03_04Rule074XSquaredTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredReductionNondegenerate.integrals
  have hm1 : FieldInterpretation.real.toInt? (-1 : ℝ) = some (-1) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real (-1)
  have hm2 : FieldInterpretation.real.toInt? (-2 : ℝ) = some (-2) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real (-2)
  have h2 : FieldInterpretation.real.toInt? (2 : ℝ) = some 2 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real 2
  have hm11 : FieldInterpretation.real.toInt? (-1 + -1 : ℝ) = some (-2) := by
    rw [show (-1 + -1 : ℝ) = -2 by norm_num]; exact hm2
  have hn1 : FieldInterpretation.real.toInt? (1 : ℝ) = some 1 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real 1
  have hn3 : FieldInterpretation.real.toInt? (3 : ℝ) = some 3 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real 3
  have hn21 : FieldInterpretation.real.toInt? (2 + -1 : ℝ) = some 1 := by rw [show (2 + -1 : ℝ) = 1 by norm_num]; exact hn1
  have hn31 : FieldInterpretation.real.toInt? (3 + -1 : ℝ) = some 2 := by rw [show (3 + -1 : ℝ) = 2 by norm_num]; exact h2
  have hn32 : FieldInterpretation.real.toInt? (3 + -2 : ℝ) = some 1 := by rw [show (3 + -2 : ℝ) = 1 by norm_num]; exact hn1
  have hn10 : FieldInterpretation.real.toInt? (1 + -1 : ℝ) = some 0 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real 0
  have dln : ∀ z : ℝ, FieldInterpretation.real.lnDefined z ↔ 0 < z := fun _ => Iff.rfl
  have dtan : ∀ z : ℝ, FieldInterpretation.real.tanDefined z ↔ Real.cos z ≠ 0 := fun _ => Iff.rfl
  have dasin : ∀ z : ℝ, FieldInterpretation.real.fnDefined .arcsin z ↔ -1 ≤ z ∧ z ≤ 1 := fun _ => Iff.rfl
  have dacos : ∀ z : ℝ, FieldInterpretation.real.fnDefined .arccos z ↔ -1 ≤ z ∧ z ≤ 1 := fun _ => Iff.rfl
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.real _ (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.pow (.var "c") (.int 3))) (.pow (.var "d") (.int 2))) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.pow (.var "c") (.int 2))) (.var "d")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))) (.int (-1))))) (rubi05_03_04Rule074XSquaredTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredReductionNondegenerate.integrals.head!.2) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "p")) (.pow (.app2 .mul (.int 2) (.var "c")) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hkp : FieldInterpretation.real.toInt? (env "p") with _ | kp
  · exfalso
    have h0 := hF.self_of_nhds
    simp [rubi05_03_04Rule074XSquaredTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredReductionNondegenerate, Defined, eval, hkp, hm1, h2] at h0
  have hep : env "p" = (kp : ℝ) := (FieldInterpretation.real.toInt?_eq _ _).1 hkp
  have hop1 : FieldInterpretation.real.toInt? ((-1 : ℝ) + (kp : ℝ)) = some (-1 + kp) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqp1 : FieldInterpretation.real.toInt? ((kp : ℝ) + (-1 : ℝ)) = some (kp + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hop2 : FieldInterpretation.real.toInt? ((1 : ℝ) + (kp : ℝ)) = some (1 + kp) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqp2 : FieldInterpretation.real.toInt? ((kp : ℝ) + (1 : ℝ)) = some (kp + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hop3 : FieldInterpretation.real.toInt? ((-2 : ℝ) + (kp : ℝ)) = some (-2 + kp) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqp3 : FieldInterpretation.real.toInt? ((kp : ℝ) + (-2 : ℝ)) = some (kp + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hop4 : FieldInterpretation.real.toInt? ((2 : ℝ) + (kp : ℝ)) = some (2 + kp) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqp4 : FieldInterpretation.real.toInt? ((kp : ℝ) + (2 : ℝ)) = some (kp + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hsp1 : FieldInterpretation.real.toInt? ((kp : ℝ) - 1) = some (kp - 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hsp2 : FieldInterpretation.real.toInt? ((kp : ℝ) - 2) = some (kp - 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp00 : FieldInterpretation.real.toInt? ((kp : ℝ) + -2 + -2) = some (kp + -2 + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp01 : FieldInterpretation.real.toInt? ((kp : ℝ) + -2 + -1) = some (kp + -2 + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp02 : FieldInterpretation.real.toInt? ((kp : ℝ) + -2 + 1) = some (kp + -2 + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp03 : FieldInterpretation.real.toInt? ((kp : ℝ) + -2 + 2) = some (kp + -2 + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp10 : FieldInterpretation.real.toInt? ((kp : ℝ) + -1 + -2) = some (kp + -1 + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp11 : FieldInterpretation.real.toInt? ((kp : ℝ) + -1 + -1) = some (kp + -1 + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp12 : FieldInterpretation.real.toInt? ((kp : ℝ) + -1 + 1) = some (kp + -1 + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp13 : FieldInterpretation.real.toInt? ((kp : ℝ) + -1 + 2) = some (kp + -1 + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp20 : FieldInterpretation.real.toInt? ((kp : ℝ) + 1 + -2) = some (kp + 1 + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp21 : FieldInterpretation.real.toInt? ((kp : ℝ) + 1 + -1) = some (kp + 1 + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp22 : FieldInterpretation.real.toInt? ((kp : ℝ) + 1 + 1) = some (kp + 1 + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp23 : FieldInterpretation.real.toInt? ((kp : ℝ) + 1 + 2) = some (kp + 1 + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp30 : FieldInterpretation.real.toInt? ((kp : ℝ) + 2 + -2) = some (kp + 2 + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp31 : FieldInterpretation.real.toInt? ((kp : ℝ) + 2 + -1) = some (kp + 2 + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp32 : FieldInterpretation.real.toInt? ((kp : ℝ) + 2 + 1) = some (kp + 2 + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp33 : FieldInterpretation.real.toInt? ((kp : ℝ) + 2 + 2) = some (kp + 2 + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hkpp1 : FieldInterpretation.real.toInt? (env "p" + 1) = some (kp + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkp]; push_cast; ring)
  have hkpp2 : FieldInterpretation.real.toInt? (env "p" + 2) = some (kp + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkp]; push_cast; ring)
  have hkpm1 : FieldInterpretation.real.toInt? (env "p" + -1) = some (kp + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkp]; push_cast; ring)
  have hkpm2 : FieldInterpretation.real.toInt? (env "p" + -2) = some (kp + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkp]; push_cast; ring)
  have hbp0gt : 0 < kp := by
    have h := hcs (.gt (.var "p") (.int 0)) (by simp [rubi05_03_04Rule074XSquaredTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredReductionNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, hep] at h
    exact_mod_cast h
  have h0 := hF.self_of_nhds
  simp [rubi05_03_04Rule074XSquaredTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredReductionNondegenerate, Defined, eval, hm1, h2, hep, FieldInterpretation.toInt?_cast] at h0
  try casesm* _ ∧ _
  have hc0 := hcs (.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d"))) (by simp [rubi05_03_04Rule074XSquaredTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredReductionNondegenerate])
  simp [Condition.Holds, Defined, eval, h2] at hc0
  have hc2 := hcs (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.pow (.var "c") (.int 3))) (.pow (.var "d") (.int 2))) (.app2 .add (.var "p") (.int 1))) (.int 0)) (by simp [rubi05_03_04Rule074XSquaredTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredReductionNondegenerate])
  simp [Condition.Holds, Defined, eval, h2, hn3] at hc2
  try simp only [hep] at hc0 hc2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Defined, eval, hm1, hc2]
  · simp [DerivativeLaws.real, eval, IsDifferentiable, Expr.varList, hm1, h2, hc0, hc2, hep, hqp2, FieldInterpretation.toInt?_cast]
    rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : ¬ kp < -2 := by omega); (try have : ¬ kp + -2 < 0 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : ¬ kp < -1 := by omega); (try have : ¬ kp + -1 < 0 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : ¬ kp < 0 := by omega); (try have : ¬ kp + 0 < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : ¬ kp < 1 := by omega); (try have : ¬ kp + 1 < 0 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega); (try have : ¬ kp < 2 := by omega); (try have : ¬ kp + 2 < 0 := by omega)) <;> simp_all
  · simp [Defined, eval, hm1, h2, hc0, hc2, hep, hqp2, FieldInterpretation.toInt?_cast]
    rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : ¬ kp < -2 := by omega); (try have : ¬ kp + -2 < 0 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : ¬ kp < -1 := by omega); (try have : ¬ kp + -1 < 0 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : ¬ kp < 0 := by omega); (try have : ¬ kp + 0 < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : ¬ kp < 1 := by omega); (try have : ¬ kp + 1 < 0 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega); (try have : ¬ kp < 2 := by omega); (try have : ¬ kp + 2 < 0 := by omega)) <;> simp_all
  · simp [DerivativeLaws.real, rubi05_03_04Rule074XSquaredTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredReductionNondegenerate, eval, IsDifferentiable, Expr.varList, hm1, h2, hc0, hc2, hep, hqp1]
    rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : ¬ kp < -2 := by omega); (try have : ¬ kp + -2 < 0 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : ¬ kp < -1 := by omega); (try have : ¬ kp + -1 < 0 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : ¬ kp < 0 := by omega); (try have : ¬ kp + 0 < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : ¬ kp < 1 := by omega); (try have : ¬ kp + 1 < 0 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega); (try have : ¬ kp < 2 := by omega); (try have : ¬ kp + 2 < 0 := by omega)) <;> simp_all
  · simp [rubi05_03_04Rule074XSquaredTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredReductionNondegenerate, Defined, eval, hm1, h2, hc0, hc2, hep, hqp1]
    rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : ¬ kp < -2 := by omega); (try have : ¬ kp + -2 < 0 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : ¬ kp < -1 := by omega); (try have : ¬ kp + -1 < 0 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : ¬ kp < 0 := by omega); (try have : ¬ kp + 0 < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : ¬ kp < 1 := by omega); (try have : ¬ kp + 1 < 0 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega); (try have : ¬ kp < 2 := by omega); (try have : ¬ kp + 2 < 0 := by omega)) <;> simp_all
  · simp [rubi05_03_04Rule074XSquaredTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredReductionNondegenerate, eval, derivativeExpr, hm1, h2, hm11, hn3, hn21, hn31, hc0, hep, hqp1, hqp2, FieldInterpretation.toInt?_cast]
    try have hqpp00 : (kp : ℝ) ≠ 0 := by exact_mod_cast (show kp ≠ 0 by omega)
    try have hqpp10 : (kp : ℝ) + 1 ≠ 0 := by exact_mod_cast (show kp + 1 ≠ 0 by omega)
    try have hqpp20 : (kp : ℝ) + 2 ≠ 0 := by exact_mod_cast (show kp + 2 ≠ 0 by omega)
    try have hqpp30 : (kp : ℝ) + 3 ≠ 0 := by exact_mod_cast (show kp + 3 ≠ 0 by omega)
    try casesm* _ ∧ _
    field_simp
    ring1

end

section
open OSR OSR.Calculus OSR.Toolkit OSR.SymbolicDerivative Filter Topology

set_option maxHeartbeats 1000000 in
/-- RUBI rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionListCopyNondegenerate: explicit term by the symbolic derivative. -/
theorem rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionListCopyNondegenerate_holds_real_integer_exponents : rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionListCopyNondegenerate.conditions rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionListCopyNondegenerate.body rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionListCopyNondegenerate.result rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionListCopyNondegenerate.integrals
  have hm1 : FieldInterpretation.real.toInt? (-1 : ℝ) = some (-1) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real (-1)
  have hm2 : FieldInterpretation.real.toInt? (-2 : ℝ) = some (-2) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real (-2)
  have h2 : FieldInterpretation.real.toInt? (2 : ℝ) = some 2 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real 2
  have hm11 : FieldInterpretation.real.toInt? (-1 + -1 : ℝ) = some (-2) := by
    rw [show (-1 + -1 : ℝ) = -2 by norm_num]; exact hm2
  have hn1 : FieldInterpretation.real.toInt? (1 : ℝ) = some 1 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real 1
  have hn3 : FieldInterpretation.real.toInt? (3 : ℝ) = some 3 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real 3
  have hn21 : FieldInterpretation.real.toInt? (2 + -1 : ℝ) = some 1 := by rw [show (2 + -1 : ℝ) = 1 by norm_num]; exact hn1
  have hn31 : FieldInterpretation.real.toInt? (3 + -1 : ℝ) = some 2 := by rw [show (3 + -1 : ℝ) = 2 by norm_num]; exact h2
  have hn32 : FieldInterpretation.real.toInt? (3 + -2 : ℝ) = some 1 := by rw [show (3 + -2 : ℝ) = 1 by norm_num]; exact hn1
  have hn10 : FieldInterpretation.real.toInt? (1 + -1 : ℝ) = some 0 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real 0
  have dln : ∀ z : ℝ, FieldInterpretation.real.lnDefined z ↔ 0 < z := fun _ => Iff.rfl
  have dtan : ∀ z : ℝ, FieldInterpretation.real.tanDefined z ↔ Real.cos z ≠ 0 := fun _ => Iff.rfl
  have dasin : ∀ z : ℝ, FieldInterpretation.real.fnDefined .arcsin z ↔ -1 ≤ z ∧ z ≤ 1 := fun _ => Iff.rfl
  have dacos : ∀ z : ℝ, FieldInterpretation.real.fnDefined .arccos z ↔ -1 ≤ z ∧ z ≤ 1 := fun _ => Iff.rfl
  refine SymbolicDerivative.two_integral_expansion_holds_of_pointwise_eq DerivativeLaws.real _ ((rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionListCopyNondegenerate.integrals[0]!).2) ((rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionListCopyNondegenerate.integrals[1]!).2) (.app2 .mul (.pow (.var "f") (.int 2)) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "f") (.int 2))) (.pow (.var "e") (.int (-1)))) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hkm : FieldInterpretation.real.toInt? (env "m") with _ | km
  · exfalso
    have h0 := hF.self_of_nhds
    simp [rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionListCopyNondegenerate, Defined, eval, hkm, hm1, h2] at h0
  have hem : env "m" = (km : ℝ) := (FieldInterpretation.real.toInt?_eq _ _).1 hkm
  have hom1 : FieldInterpretation.real.toInt? ((-1 : ℝ) + (km : ℝ)) = some (-1 + km) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm1 : FieldInterpretation.real.toInt? ((km : ℝ) + (-1 : ℝ)) = some (km + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hom2 : FieldInterpretation.real.toInt? ((1 : ℝ) + (km : ℝ)) = some (1 + km) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm2 : FieldInterpretation.real.toInt? ((km : ℝ) + (1 : ℝ)) = some (km + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hom3 : FieldInterpretation.real.toInt? ((-2 : ℝ) + (km : ℝ)) = some (-2 + km) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm3 : FieldInterpretation.real.toInt? ((km : ℝ) + (-2 : ℝ)) = some (km + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hom4 : FieldInterpretation.real.toInt? ((2 : ℝ) + (km : ℝ)) = some (2 + km) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm4 : FieldInterpretation.real.toInt? ((km : ℝ) + (2 : ℝ)) = some (km + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hsm1 : FieldInterpretation.real.toInt? ((km : ℝ) - 1) = some (km - 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hsm2 : FieldInterpretation.real.toInt? ((km : ℝ) - 2) = some (km - 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm00 : FieldInterpretation.real.toInt? ((km : ℝ) + -2 + -2) = some (km + -2 + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm01 : FieldInterpretation.real.toInt? ((km : ℝ) + -2 + -1) = some (km + -2 + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm02 : FieldInterpretation.real.toInt? ((km : ℝ) + -2 + 1) = some (km + -2 + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm03 : FieldInterpretation.real.toInt? ((km : ℝ) + -2 + 2) = some (km + -2 + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm10 : FieldInterpretation.real.toInt? ((km : ℝ) + -1 + -2) = some (km + -1 + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm11 : FieldInterpretation.real.toInt? ((km : ℝ) + -1 + -1) = some (km + -1 + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm12 : FieldInterpretation.real.toInt? ((km : ℝ) + -1 + 1) = some (km + -1 + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm13 : FieldInterpretation.real.toInt? ((km : ℝ) + -1 + 2) = some (km + -1 + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm20 : FieldInterpretation.real.toInt? ((km : ℝ) + 1 + -2) = some (km + 1 + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm21 : FieldInterpretation.real.toInt? ((km : ℝ) + 1 + -1) = some (km + 1 + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm22 : FieldInterpretation.real.toInt? ((km : ℝ) + 1 + 1) = some (km + 1 + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm23 : FieldInterpretation.real.toInt? ((km : ℝ) + 1 + 2) = some (km + 1 + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm30 : FieldInterpretation.real.toInt? ((km : ℝ) + 2 + -2) = some (km + 2 + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm31 : FieldInterpretation.real.toInt? ((km : ℝ) + 2 + -1) = some (km + 2 + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm32 : FieldInterpretation.real.toInt? ((km : ℝ) + 2 + 1) = some (km + 2 + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm33 : FieldInterpretation.real.toInt? ((km : ℝ) + 2 + 2) = some (km + 2 + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hkmp1 : FieldInterpretation.real.toInt? (env "m" + 1) = some (km + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkm]; push_cast; ring)
  have hkmp2 : FieldInterpretation.real.toInt? (env "m" + 2) = some (km + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkm]; push_cast; ring)
  have hkmm1 : FieldInterpretation.real.toInt? (env "m" + -1) = some (km + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkm]; push_cast; ring)
  have hkmm2 : FieldInterpretation.real.toInt? (env "m" + -2) = some (km + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkm]; push_cast; ring)
  rcases hkp : FieldInterpretation.real.toInt? (env "p") with _ | kp
  · exfalso
    have h0 := hF.self_of_nhds
    simp [rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionListCopyNondegenerate, Defined, eval, hkp, hm1, h2] at h0
  have hep : env "p" = (kp : ℝ) := (FieldInterpretation.real.toInt?_eq _ _).1 hkp
  have hop1 : FieldInterpretation.real.toInt? ((-1 : ℝ) + (kp : ℝ)) = some (-1 + kp) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqp1 : FieldInterpretation.real.toInt? ((kp : ℝ) + (-1 : ℝ)) = some (kp + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hop2 : FieldInterpretation.real.toInt? ((1 : ℝ) + (kp : ℝ)) = some (1 + kp) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqp2 : FieldInterpretation.real.toInt? ((kp : ℝ) + (1 : ℝ)) = some (kp + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hop3 : FieldInterpretation.real.toInt? ((-2 : ℝ) + (kp : ℝ)) = some (-2 + kp) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqp3 : FieldInterpretation.real.toInt? ((kp : ℝ) + (-2 : ℝ)) = some (kp + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hop4 : FieldInterpretation.real.toInt? ((2 : ℝ) + (kp : ℝ)) = some (2 + kp) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqp4 : FieldInterpretation.real.toInt? ((kp : ℝ) + (2 : ℝ)) = some (kp + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hsp1 : FieldInterpretation.real.toInt? ((kp : ℝ) - 1) = some (kp - 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hsp2 : FieldInterpretation.real.toInt? ((kp : ℝ) - 2) = some (kp - 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp00 : FieldInterpretation.real.toInt? ((kp : ℝ) + -2 + -2) = some (kp + -2 + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp01 : FieldInterpretation.real.toInt? ((kp : ℝ) + -2 + -1) = some (kp + -2 + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp02 : FieldInterpretation.real.toInt? ((kp : ℝ) + -2 + 1) = some (kp + -2 + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp03 : FieldInterpretation.real.toInt? ((kp : ℝ) + -2 + 2) = some (kp + -2 + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp10 : FieldInterpretation.real.toInt? ((kp : ℝ) + -1 + -2) = some (kp + -1 + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp11 : FieldInterpretation.real.toInt? ((kp : ℝ) + -1 + -1) = some (kp + -1 + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp12 : FieldInterpretation.real.toInt? ((kp : ℝ) + -1 + 1) = some (kp + -1 + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp13 : FieldInterpretation.real.toInt? ((kp : ℝ) + -1 + 2) = some (kp + -1 + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp20 : FieldInterpretation.real.toInt? ((kp : ℝ) + 1 + -2) = some (kp + 1 + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp21 : FieldInterpretation.real.toInt? ((kp : ℝ) + 1 + -1) = some (kp + 1 + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp22 : FieldInterpretation.real.toInt? ((kp : ℝ) + 1 + 1) = some (kp + 1 + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp23 : FieldInterpretation.real.toInt? ((kp : ℝ) + 1 + 2) = some (kp + 1 + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp30 : FieldInterpretation.real.toInt? ((kp : ℝ) + 2 + -2) = some (kp + 2 + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp31 : FieldInterpretation.real.toInt? ((kp : ℝ) + 2 + -1) = some (kp + 2 + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp32 : FieldInterpretation.real.toInt? ((kp : ℝ) + 2 + 1) = some (kp + 2 + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp33 : FieldInterpretation.real.toInt? ((kp : ℝ) + 2 + 2) = some (kp + 2 + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hkpp1 : FieldInterpretation.real.toInt? (env "p" + 1) = some (kp + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkp]; push_cast; ring)
  have hkpp2 : FieldInterpretation.real.toInt? (env "p" + 2) = some (kp + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkp]; push_cast; ring)
  have hkpm1 : FieldInterpretation.real.toInt? (env "p" + -1) = some (kp + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkp]; push_cast; ring)
  have hkpm2 : FieldInterpretation.real.toInt? (env "p" + -2) = some (kp + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkp]; push_cast; ring)
  have hbp0gt : 0 < kp := by
    have h := hcs (.gt (.var "p") (.int 0)) (by simp [rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionListCopyNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, hep] at h
    exact_mod_cast h
  have hbm1gt : 1 < km := by
    have h := hcs (.gt (.var "m") (.int 1)) (by simp [rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionListCopyNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, hem] at h
    exact_mod_cast h
  have h0 := hF.self_of_nhds
  simp [rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionListCopyNondegenerate, Defined, eval, hm1, h2, hem, hep, FieldInterpretation.toInt?_cast] at h0
  try casesm* _ ∧ _
  have hc2 := hcs (.ne (.var "e") (.int 0)) (by simp [rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionListCopyNondegenerate])
  simp [Condition.Holds, Defined, eval] at hc2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Defined, eval, hm1, h2, hc2]
  · simp [Defined, eval, hm1, h2, hc2]
  · simp [DerivativeLaws.real, rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionListCopyNondegenerate, eval, IsDifferentiable, Expr.varList, hem, hqm3, hep, FieldInterpretation.toInt?_cast]
    rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega); (try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : ¬ kp < -2 := by omega); (try have : ¬ kp + -2 < 0 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : ¬ kp < -1 := by omega); (try have : ¬ kp + -1 < 0 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : ¬ kp < 0 := by omega); (try have : ¬ kp + 0 < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : ¬ kp < 1 := by omega); (try have : ¬ kp + 1 < 0 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega); (try have : ¬ kp < 2 := by omega); (try have : ¬ kp + 2 < 0 := by omega)) <;> simp_all
  · simp [rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionListCopyNondegenerate, Defined, eval, hem, hqm3, hep, FieldInterpretation.toInt?_cast]
    simp_all
  · simp [DerivativeLaws.real, rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionListCopyNondegenerate, eval, IsDifferentiable, Expr.varList, hm1, h2, hem, hqm3, hep, FieldInterpretation.toInt?_cast]
    rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega); (try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : ¬ kp < -2 := by omega); (try have : ¬ kp + -2 < 0 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : ¬ kp < -1 := by omega); (try have : ¬ kp + -1 < 0 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : ¬ kp < 0 := by omega); (try have : ¬ kp + 0 < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : ¬ kp < 1 := by omega); (try have : ¬ kp + 1 < 0 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega); (try have : ¬ kp < 2 := by omega); (try have : ¬ kp + 2 < 0 := by omega)) <;> simp_all
  · simp [rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionListCopyNondegenerate, Defined, eval, hm1, h2, hem, hqm3, hep, FieldInterpretation.toInt?_cast]
    simp_all
  · simp [rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionListCopyNondegenerate, eval, hm1, h2, hem, hqm3, hep, FieldInterpretation.toInt?_cast]
    try have hqmm10 : (km : ℝ) - 1 ≠ 0 := by exact_mod_cast (show km - 1 ≠ 0 by omega)
    try have hqmp00 : (km : ℝ) ≠ 0 := by exact_mod_cast (show km ≠ 0 by omega)
    try have hqmp10 : (km : ℝ) + 1 ≠ 0 := by exact_mod_cast (show km + 1 ≠ 0 by omega)
    try have hqmp20 : (km : ℝ) + 2 ≠ 0 := by exact_mod_cast (show km + 2 ≠ 0 by omega)
    try have hqmp30 : (km : ℝ) + 3 ≠ 0 := by exact_mod_cast (show km + 3 ≠ 0 by omega)
    try have hqpp00 : (kp : ℝ) ≠ 0 := by exact_mod_cast (show kp ≠ 0 by omega)
    try have hqpp10 : (kp : ℝ) + 1 ≠ 0 := by exact_mod_cast (show kp + 1 ≠ 0 by omega)
    try have hqpp20 : (kp : ℝ) + 2 ≠ 0 := by exact_mod_cast (show kp + 2 ≠ 0 by omega)
    try have hqpp30 : (kp : ℝ) + 3 ≠ 0 := by exact_mod_cast (show kp + 3 ≠ 0 by omega)
    have hz1 : (env "f" * t) ≠ 0 ∨ 0 ≤ km + -2 := by
      exact Or.inr (by omega)
    try rw [show (env "f" * t) ^ (km) = (env "f" * t) ^ (km + -2) * (env "f" * t) ^ 2 from by
      have := zpow_add_natCast_of_division_ring ((env "f" * t)) (km + -2) 2 hz1
      rwa [show km + -2 + ((2 : ℕ) : ℤ) = km by push_cast; ring] at this]
    try generalize (env "f" * t) ^ (km + -2) = P1
    field_simp
    grind

set_option maxHeartbeats 1000000 in
/-- RUBI rubi05_03_04Rule054XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansionNondegenerate: explicit term by the symbolic derivative. -/
theorem rubi05_03_04Rule054XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansionNondegenerate_holds_real_integer_exponents : rubi05_03_04Rule054XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi05_03_04Rule054XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansionNondegenerate.conditions rubi05_03_04Rule054XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansionNondegenerate.body rubi05_03_04Rule054XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansionNondegenerate.result rubi05_03_04Rule054XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansionNondegenerate.integrals
  have hm1 : FieldInterpretation.real.toInt? (-1 : ℝ) = some (-1) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real (-1)
  have hm2 : FieldInterpretation.real.toInt? (-2 : ℝ) = some (-2) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real (-2)
  have h2 : FieldInterpretation.real.toInt? (2 : ℝ) = some 2 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real 2
  have hm11 : FieldInterpretation.real.toInt? (-1 + -1 : ℝ) = some (-2) := by
    rw [show (-1 + -1 : ℝ) = -2 by norm_num]; exact hm2
  have hn1 : FieldInterpretation.real.toInt? (1 : ℝ) = some 1 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real 1
  have hn3 : FieldInterpretation.real.toInt? (3 : ℝ) = some 3 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real 3
  have hn21 : FieldInterpretation.real.toInt? (2 + -1 : ℝ) = some 1 := by rw [show (2 + -1 : ℝ) = 1 by norm_num]; exact hn1
  have hn31 : FieldInterpretation.real.toInt? (3 + -1 : ℝ) = some 2 := by rw [show (3 + -1 : ℝ) = 2 by norm_num]; exact h2
  have hn32 : FieldInterpretation.real.toInt? (3 + -2 : ℝ) = some 1 := by rw [show (3 + -2 : ℝ) = 1 by norm_num]; exact hn1
  have hn10 : FieldInterpretation.real.toInt? (1 + -1 : ℝ) = some 0 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real 0
  have dln : ∀ z : ℝ, FieldInterpretation.real.lnDefined z ↔ 0 < z := fun _ => Iff.rfl
  have dtan : ∀ z : ℝ, FieldInterpretation.real.tanDefined z ↔ Real.cos z ≠ 0 := fun _ => Iff.rfl
  have dasin : ∀ z : ℝ, FieldInterpretation.real.fnDefined .arcsin z ↔ -1 ≤ z ∧ z ≤ 1 := fun _ => Iff.rfl
  have dacos : ∀ z : ℝ, FieldInterpretation.real.fnDefined .arccos z ↔ -1 ≤ z ∧ z ≤ 1 := fun _ => Iff.rfl
  refine SymbolicDerivative.two_integral_expansion_holds_of_pointwise_eq DerivativeLaws.real _ ((rubi05_03_04Rule054XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansionNondegenerate.integrals[0]!).2) ((rubi05_03_04Rule054XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansionNondegenerate.integrals[1]!).2) (.app2 .mul (.pow (.var "f") (.int 2)) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "f") (.int 2))) (.pow (.var "e") (.int (-1)))) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hkm : FieldInterpretation.real.toInt? (env "m") with _ | km
  · exfalso
    have h0 := hF.self_of_nhds
    simp [rubi05_03_04Rule054XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansionNondegenerate, Defined, eval, hkm, hm1, h2] at h0
  have hem : env "m" = (km : ℝ) := (FieldInterpretation.real.toInt?_eq _ _).1 hkm
  have hom1 : FieldInterpretation.real.toInt? ((-1 : ℝ) + (km : ℝ)) = some (-1 + km) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm1 : FieldInterpretation.real.toInt? ((km : ℝ) + (-1 : ℝ)) = some (km + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hom2 : FieldInterpretation.real.toInt? ((1 : ℝ) + (km : ℝ)) = some (1 + km) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm2 : FieldInterpretation.real.toInt? ((km : ℝ) + (1 : ℝ)) = some (km + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hom3 : FieldInterpretation.real.toInt? ((-2 : ℝ) + (km : ℝ)) = some (-2 + km) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm3 : FieldInterpretation.real.toInt? ((km : ℝ) + (-2 : ℝ)) = some (km + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hom4 : FieldInterpretation.real.toInt? ((2 : ℝ) + (km : ℝ)) = some (2 + km) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm4 : FieldInterpretation.real.toInt? ((km : ℝ) + (2 : ℝ)) = some (km + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hsm1 : FieldInterpretation.real.toInt? ((km : ℝ) - 1) = some (km - 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hsm2 : FieldInterpretation.real.toInt? ((km : ℝ) - 2) = some (km - 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm00 : FieldInterpretation.real.toInt? ((km : ℝ) + -2 + -2) = some (km + -2 + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm01 : FieldInterpretation.real.toInt? ((km : ℝ) + -2 + -1) = some (km + -2 + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm02 : FieldInterpretation.real.toInt? ((km : ℝ) + -2 + 1) = some (km + -2 + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm03 : FieldInterpretation.real.toInt? ((km : ℝ) + -2 + 2) = some (km + -2 + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm10 : FieldInterpretation.real.toInt? ((km : ℝ) + -1 + -2) = some (km + -1 + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm11 : FieldInterpretation.real.toInt? ((km : ℝ) + -1 + -1) = some (km + -1 + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm12 : FieldInterpretation.real.toInt? ((km : ℝ) + -1 + 1) = some (km + -1 + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm13 : FieldInterpretation.real.toInt? ((km : ℝ) + -1 + 2) = some (km + -1 + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm20 : FieldInterpretation.real.toInt? ((km : ℝ) + 1 + -2) = some (km + 1 + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm21 : FieldInterpretation.real.toInt? ((km : ℝ) + 1 + -1) = some (km + 1 + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm22 : FieldInterpretation.real.toInt? ((km : ℝ) + 1 + 1) = some (km + 1 + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm23 : FieldInterpretation.real.toInt? ((km : ℝ) + 1 + 2) = some (km + 1 + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm30 : FieldInterpretation.real.toInt? ((km : ℝ) + 2 + -2) = some (km + 2 + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm31 : FieldInterpretation.real.toInt? ((km : ℝ) + 2 + -1) = some (km + 2 + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm32 : FieldInterpretation.real.toInt? ((km : ℝ) + 2 + 1) = some (km + 2 + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm33 : FieldInterpretation.real.toInt? ((km : ℝ) + 2 + 2) = some (km + 2 + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hkmp1 : FieldInterpretation.real.toInt? (env "m" + 1) = some (km + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkm]; push_cast; ring)
  have hkmp2 : FieldInterpretation.real.toInt? (env "m" + 2) = some (km + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkm]; push_cast; ring)
  have hkmm1 : FieldInterpretation.real.toInt? (env "m" + -1) = some (km + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkm]; push_cast; ring)
  have hkmm2 : FieldInterpretation.real.toInt? (env "m" + -2) = some (km + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkm]; push_cast; ring)
  rcases hkp : FieldInterpretation.real.toInt? (env "p") with _ | kp
  · exfalso
    have h0 := hF.self_of_nhds
    simp [rubi05_03_04Rule054XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansionNondegenerate, Defined, eval, hkp, hm1, h2] at h0
  have hep : env "p" = (kp : ℝ) := (FieldInterpretation.real.toInt?_eq _ _).1 hkp
  have hop1 : FieldInterpretation.real.toInt? ((-1 : ℝ) + (kp : ℝ)) = some (-1 + kp) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqp1 : FieldInterpretation.real.toInt? ((kp : ℝ) + (-1 : ℝ)) = some (kp + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hop2 : FieldInterpretation.real.toInt? ((1 : ℝ) + (kp : ℝ)) = some (1 + kp) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqp2 : FieldInterpretation.real.toInt? ((kp : ℝ) + (1 : ℝ)) = some (kp + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hop3 : FieldInterpretation.real.toInt? ((-2 : ℝ) + (kp : ℝ)) = some (-2 + kp) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqp3 : FieldInterpretation.real.toInt? ((kp : ℝ) + (-2 : ℝ)) = some (kp + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hop4 : FieldInterpretation.real.toInt? ((2 : ℝ) + (kp : ℝ)) = some (2 + kp) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqp4 : FieldInterpretation.real.toInt? ((kp : ℝ) + (2 : ℝ)) = some (kp + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hsp1 : FieldInterpretation.real.toInt? ((kp : ℝ) - 1) = some (kp - 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hsp2 : FieldInterpretation.real.toInt? ((kp : ℝ) - 2) = some (kp - 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp00 : FieldInterpretation.real.toInt? ((kp : ℝ) + -2 + -2) = some (kp + -2 + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp01 : FieldInterpretation.real.toInt? ((kp : ℝ) + -2 + -1) = some (kp + -2 + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp02 : FieldInterpretation.real.toInt? ((kp : ℝ) + -2 + 1) = some (kp + -2 + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp03 : FieldInterpretation.real.toInt? ((kp : ℝ) + -2 + 2) = some (kp + -2 + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp10 : FieldInterpretation.real.toInt? ((kp : ℝ) + -1 + -2) = some (kp + -1 + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp11 : FieldInterpretation.real.toInt? ((kp : ℝ) + -1 + -1) = some (kp + -1 + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp12 : FieldInterpretation.real.toInt? ((kp : ℝ) + -1 + 1) = some (kp + -1 + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp13 : FieldInterpretation.real.toInt? ((kp : ℝ) + -1 + 2) = some (kp + -1 + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp20 : FieldInterpretation.real.toInt? ((kp : ℝ) + 1 + -2) = some (kp + 1 + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp21 : FieldInterpretation.real.toInt? ((kp : ℝ) + 1 + -1) = some (kp + 1 + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp22 : FieldInterpretation.real.toInt? ((kp : ℝ) + 1 + 1) = some (kp + 1 + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp23 : FieldInterpretation.real.toInt? ((kp : ℝ) + 1 + 2) = some (kp + 1 + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp30 : FieldInterpretation.real.toInt? ((kp : ℝ) + 2 + -2) = some (kp + 2 + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp31 : FieldInterpretation.real.toInt? ((kp : ℝ) + 2 + -1) = some (kp + 2 + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp32 : FieldInterpretation.real.toInt? ((kp : ℝ) + 2 + 1) = some (kp + 2 + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp33 : FieldInterpretation.real.toInt? ((kp : ℝ) + 2 + 2) = some (kp + 2 + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hkpp1 : FieldInterpretation.real.toInt? (env "p" + 1) = some (kp + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkp]; push_cast; ring)
  have hkpp2 : FieldInterpretation.real.toInt? (env "p" + 2) = some (kp + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkp]; push_cast; ring)
  have hkpm1 : FieldInterpretation.real.toInt? (env "p" + -1) = some (kp + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkp]; push_cast; ring)
  have hkpm2 : FieldInterpretation.real.toInt? (env "p" + -2) = some (kp + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkp]; push_cast; ring)
  have hbp0gt : 0 < kp := by
    have h := hcs (.gt (.var "p") (.int 0)) (by simp [rubi05_03_04Rule054XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansionNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, hep] at h
    exact_mod_cast h
  have hbm1gt : 1 < km := by
    have h := hcs (.gt (.var "m") (.int 1)) (by simp [rubi05_03_04Rule054XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansionNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, hem] at h
    exact_mod_cast h
  have h0 := hF.self_of_nhds
  simp [rubi05_03_04Rule054XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansionNondegenerate, Defined, eval, hm1, h2, hem, hep, FieldInterpretation.toInt?_cast] at h0
  try casesm* _ ∧ _
  have hc2 := hcs (.ne (.var "e") (.int 0)) (by simp [rubi05_03_04Rule054XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansionNondegenerate])
  simp [Condition.Holds, Defined, eval] at hc2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Defined, eval, hm1, h2, hc2]
  · simp [Defined, eval, hm1, h2, hc2]
  · simp [DerivativeLaws.real, rubi05_03_04Rule054XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansionNondegenerate, eval, IsDifferentiable, Expr.varList, hm1, hem, hqm3, hep, FieldInterpretation.toInt?_cast]
    rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega); (try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : ¬ kp < -2 := by omega); (try have : ¬ kp + -2 < 0 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : ¬ kp < -1 := by omega); (try have : ¬ kp + -1 < 0 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : ¬ kp < 0 := by omega); (try have : ¬ kp + 0 < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : ¬ kp < 1 := by omega); (try have : ¬ kp + 1 < 0 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega); (try have : ¬ kp < 2 := by omega); (try have : ¬ kp + 2 < 0 := by omega)) <;> simp_all
  · simp [rubi05_03_04Rule054XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansionNondegenerate, Defined, eval, hm1, hem, hqm3, hep, FieldInterpretation.toInt?_cast]
    simp_all
  · simp [DerivativeLaws.real, rubi05_03_04Rule054XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansionNondegenerate, eval, IsDifferentiable, Expr.varList, hm1, h2, hem, hqm3, hep, FieldInterpretation.toInt?_cast]
    rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega); (try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : ¬ kp < -2 := by omega); (try have : ¬ kp + -2 < 0 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : ¬ kp < -1 := by omega); (try have : ¬ kp + -1 < 0 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : ¬ kp < 0 := by omega); (try have : ¬ kp + 0 < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : ¬ kp < 1 := by omega); (try have : ¬ kp + 1 < 0 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega); (try have : ¬ kp < 2 := by omega); (try have : ¬ kp + 2 < 0 := by omega)) <;> simp_all
  · simp [rubi05_03_04Rule054XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansionNondegenerate, Defined, eval, hm1, h2, hem, hqm3, hep, FieldInterpretation.toInt?_cast]
    simp_all
  · simp [rubi05_03_04Rule054XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansionNondegenerate, eval, hm1, h2, hem, hqm3, hep, FieldInterpretation.toInt?_cast]
    try have hqmm10 : (km : ℝ) - 1 ≠ 0 := by exact_mod_cast (show km - 1 ≠ 0 by omega)
    try have hqmp00 : (km : ℝ) ≠ 0 := by exact_mod_cast (show km ≠ 0 by omega)
    try have hqmp10 : (km : ℝ) + 1 ≠ 0 := by exact_mod_cast (show km + 1 ≠ 0 by omega)
    try have hqmp20 : (km : ℝ) + 2 ≠ 0 := by exact_mod_cast (show km + 2 ≠ 0 by omega)
    try have hqmp30 : (km : ℝ) + 3 ≠ 0 := by exact_mod_cast (show km + 3 ≠ 0 by omega)
    try have hqpp00 : (kp : ℝ) ≠ 0 := by exact_mod_cast (show kp ≠ 0 by omega)
    try have hqpp10 : (kp : ℝ) + 1 ≠ 0 := by exact_mod_cast (show kp + 1 ≠ 0 by omega)
    try have hqpp20 : (kp : ℝ) + 2 ≠ 0 := by exact_mod_cast (show kp + 2 ≠ 0 by omega)
    try have hqpp30 : (kp : ℝ) + 3 ≠ 0 := by exact_mod_cast (show kp + 3 ≠ 0 by omega)
    have hz1 : (env "f" * t) ≠ 0 ∨ 0 ≤ km + -2 := by
      exact Or.inr (by omega)
    try rw [show (env "f" * t) ^ (km) = (env "f" * t) ^ (km + -2) * (env "f" * t) ^ 2 from by
      have := zpow_add_natCast_of_division_ring ((env "f" * t)) (km + -2) 2 hz1
      rwa [show km + -2 + ((2 : ℕ) : ℤ) = km by push_cast; ring] at this]
    try generalize (env "f" * t) ^ (km + -2) = P1
    field_simp
    grind

set_option maxHeartbeats 1000000 in
/-- RUBI rubi05_03_04Rule055XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionNondegenerate: explicit term by the symbolic derivative. -/
theorem rubi05_03_04Rule055XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionNondegenerate_holds_real_integer_exponents : rubi05_03_04Rule055XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi05_03_04Rule055XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionNondegenerate.conditions rubi05_03_04Rule055XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionNondegenerate.body rubi05_03_04Rule055XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionNondegenerate.result rubi05_03_04Rule055XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionNondegenerate.integrals
  have hm1 : FieldInterpretation.real.toInt? (-1 : ℝ) = some (-1) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real (-1)
  have hm2 : FieldInterpretation.real.toInt? (-2 : ℝ) = some (-2) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real (-2)
  have h2 : FieldInterpretation.real.toInt? (2 : ℝ) = some 2 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real 2
  have hm11 : FieldInterpretation.real.toInt? (-1 + -1 : ℝ) = some (-2) := by
    rw [show (-1 + -1 : ℝ) = -2 by norm_num]; exact hm2
  have hn1 : FieldInterpretation.real.toInt? (1 : ℝ) = some 1 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real 1
  have hn3 : FieldInterpretation.real.toInt? (3 : ℝ) = some 3 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real 3
  have hn21 : FieldInterpretation.real.toInt? (2 + -1 : ℝ) = some 1 := by rw [show (2 + -1 : ℝ) = 1 by norm_num]; exact hn1
  have hn31 : FieldInterpretation.real.toInt? (3 + -1 : ℝ) = some 2 := by rw [show (3 + -1 : ℝ) = 2 by norm_num]; exact h2
  have hn32 : FieldInterpretation.real.toInt? (3 + -2 : ℝ) = some 1 := by rw [show (3 + -2 : ℝ) = 1 by norm_num]; exact hn1
  have hn10 : FieldInterpretation.real.toInt? (1 + -1 : ℝ) = some 0 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real 0
  have dln : ∀ z : ℝ, FieldInterpretation.real.lnDefined z ↔ 0 < z := fun _ => Iff.rfl
  have dtan : ∀ z : ℝ, FieldInterpretation.real.tanDefined z ↔ Real.cos z ≠ 0 := fun _ => Iff.rfl
  have dasin : ∀ z : ℝ, FieldInterpretation.real.fnDefined .arcsin z ↔ -1 ≤ z ∧ z ≤ 1 := fun _ => Iff.rfl
  have dacos : ∀ z : ℝ, FieldInterpretation.real.fnDefined .arccos z ↔ -1 ≤ z ∧ z ≤ 1 := fun _ => Iff.rfl
  refine SymbolicDerivative.two_integral_expansion_holds_of_pointwise_eq DerivativeLaws.real _ ((rubi05_03_04Rule055XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionNondegenerate.integrals[0]!).2) ((rubi05_03_04Rule055XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionNondegenerate.integrals[1]!).2) (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.app2 .mul (.var "d") (.pow (.var "f") (.int 2))) (.int (-1)))) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hkm : FieldInterpretation.real.toInt? (env "m") with _ | km
  · exfalso
    have h0 := hF.self_of_nhds
    simp [rubi05_03_04Rule055XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionNondegenerate, Defined, eval, hkm, hm1, h2] at h0
  have hem : env "m" = (km : ℝ) := (FieldInterpretation.real.toInt?_eq _ _).1 hkm
  have hom1 : FieldInterpretation.real.toInt? ((-1 : ℝ) + (km : ℝ)) = some (-1 + km) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm1 : FieldInterpretation.real.toInt? ((km : ℝ) + (-1 : ℝ)) = some (km + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hom2 : FieldInterpretation.real.toInt? ((1 : ℝ) + (km : ℝ)) = some (1 + km) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm2 : FieldInterpretation.real.toInt? ((km : ℝ) + (1 : ℝ)) = some (km + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hom3 : FieldInterpretation.real.toInt? ((-2 : ℝ) + (km : ℝ)) = some (-2 + km) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm3 : FieldInterpretation.real.toInt? ((km : ℝ) + (-2 : ℝ)) = some (km + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hom4 : FieldInterpretation.real.toInt? ((2 : ℝ) + (km : ℝ)) = some (2 + km) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm4 : FieldInterpretation.real.toInt? ((km : ℝ) + (2 : ℝ)) = some (km + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hsm1 : FieldInterpretation.real.toInt? ((km : ℝ) - 1) = some (km - 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hsm2 : FieldInterpretation.real.toInt? ((km : ℝ) - 2) = some (km - 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm00 : FieldInterpretation.real.toInt? ((km : ℝ) + -2 + -2) = some (km + -2 + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm01 : FieldInterpretation.real.toInt? ((km : ℝ) + -2 + -1) = some (km + -2 + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm02 : FieldInterpretation.real.toInt? ((km : ℝ) + -2 + 1) = some (km + -2 + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm03 : FieldInterpretation.real.toInt? ((km : ℝ) + -2 + 2) = some (km + -2 + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm10 : FieldInterpretation.real.toInt? ((km : ℝ) + -1 + -2) = some (km + -1 + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm11 : FieldInterpretation.real.toInt? ((km : ℝ) + -1 + -1) = some (km + -1 + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm12 : FieldInterpretation.real.toInt? ((km : ℝ) + -1 + 1) = some (km + -1 + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm13 : FieldInterpretation.real.toInt? ((km : ℝ) + -1 + 2) = some (km + -1 + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm20 : FieldInterpretation.real.toInt? ((km : ℝ) + 1 + -2) = some (km + 1 + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm21 : FieldInterpretation.real.toInt? ((km : ℝ) + 1 + -1) = some (km + 1 + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm22 : FieldInterpretation.real.toInt? ((km : ℝ) + 1 + 1) = some (km + 1 + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm23 : FieldInterpretation.real.toInt? ((km : ℝ) + 1 + 2) = some (km + 1 + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm30 : FieldInterpretation.real.toInt? ((km : ℝ) + 2 + -2) = some (km + 2 + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm31 : FieldInterpretation.real.toInt? ((km : ℝ) + 2 + -1) = some (km + 2 + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm32 : FieldInterpretation.real.toInt? ((km : ℝ) + 2 + 1) = some (km + 2 + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm33 : FieldInterpretation.real.toInt? ((km : ℝ) + 2 + 2) = some (km + 2 + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hkmp1 : FieldInterpretation.real.toInt? (env "m" + 1) = some (km + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkm]; push_cast; ring)
  have hkmp2 : FieldInterpretation.real.toInt? (env "m" + 2) = some (km + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkm]; push_cast; ring)
  have hkmm1 : FieldInterpretation.real.toInt? (env "m" + -1) = some (km + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkm]; push_cast; ring)
  have hkmm2 : FieldInterpretation.real.toInt? (env "m" + -2) = some (km + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkm]; push_cast; ring)
  rcases hkp : FieldInterpretation.real.toInt? (env "p") with _ | kp
  · exfalso
    have h0 := hF.self_of_nhds
    simp [rubi05_03_04Rule055XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionNondegenerate, Defined, eval, hkp, hm1, h2] at h0
  have hep : env "p" = (kp : ℝ) := (FieldInterpretation.real.toInt?_eq _ _).1 hkp
  have hop1 : FieldInterpretation.real.toInt? ((-1 : ℝ) + (kp : ℝ)) = some (-1 + kp) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqp1 : FieldInterpretation.real.toInt? ((kp : ℝ) + (-1 : ℝ)) = some (kp + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hop2 : FieldInterpretation.real.toInt? ((1 : ℝ) + (kp : ℝ)) = some (1 + kp) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqp2 : FieldInterpretation.real.toInt? ((kp : ℝ) + (1 : ℝ)) = some (kp + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hop3 : FieldInterpretation.real.toInt? ((-2 : ℝ) + (kp : ℝ)) = some (-2 + kp) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqp3 : FieldInterpretation.real.toInt? ((kp : ℝ) + (-2 : ℝ)) = some (kp + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hop4 : FieldInterpretation.real.toInt? ((2 : ℝ) + (kp : ℝ)) = some (2 + kp) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqp4 : FieldInterpretation.real.toInt? ((kp : ℝ) + (2 : ℝ)) = some (kp + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hsp1 : FieldInterpretation.real.toInt? ((kp : ℝ) - 1) = some (kp - 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hsp2 : FieldInterpretation.real.toInt? ((kp : ℝ) - 2) = some (kp - 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp00 : FieldInterpretation.real.toInt? ((kp : ℝ) + -2 + -2) = some (kp + -2 + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp01 : FieldInterpretation.real.toInt? ((kp : ℝ) + -2 + -1) = some (kp + -2 + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp02 : FieldInterpretation.real.toInt? ((kp : ℝ) + -2 + 1) = some (kp + -2 + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp03 : FieldInterpretation.real.toInt? ((kp : ℝ) + -2 + 2) = some (kp + -2 + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp10 : FieldInterpretation.real.toInt? ((kp : ℝ) + -1 + -2) = some (kp + -1 + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp11 : FieldInterpretation.real.toInt? ((kp : ℝ) + -1 + -1) = some (kp + -1 + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp12 : FieldInterpretation.real.toInt? ((kp : ℝ) + -1 + 1) = some (kp + -1 + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp13 : FieldInterpretation.real.toInt? ((kp : ℝ) + -1 + 2) = some (kp + -1 + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp20 : FieldInterpretation.real.toInt? ((kp : ℝ) + 1 + -2) = some (kp + 1 + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp21 : FieldInterpretation.real.toInt? ((kp : ℝ) + 1 + -1) = some (kp + 1 + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp22 : FieldInterpretation.real.toInt? ((kp : ℝ) + 1 + 1) = some (kp + 1 + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp23 : FieldInterpretation.real.toInt? ((kp : ℝ) + 1 + 2) = some (kp + 1 + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp30 : FieldInterpretation.real.toInt? ((kp : ℝ) + 2 + -2) = some (kp + 2 + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp31 : FieldInterpretation.real.toInt? ((kp : ℝ) + 2 + -1) = some (kp + 2 + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp32 : FieldInterpretation.real.toInt? ((kp : ℝ) + 2 + 1) = some (kp + 2 + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp33 : FieldInterpretation.real.toInt? ((kp : ℝ) + 2 + 2) = some (kp + 2 + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hkpp1 : FieldInterpretation.real.toInt? (env "p" + 1) = some (kp + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkp]; push_cast; ring)
  have hkpp2 : FieldInterpretation.real.toInt? (env "p" + 2) = some (kp + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkp]; push_cast; ring)
  have hkpm1 : FieldInterpretation.real.toInt? (env "p" + -1) = some (kp + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkp]; push_cast; ring)
  have hkpm2 : FieldInterpretation.real.toInt? (env "p" + -2) = some (kp + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkp]; push_cast; ring)
  have hbp0gt : 0 < kp := by
    have h := hcs (.gt (.var "p") (.int 0)) (by simp [rubi05_03_04Rule055XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, hep] at h
    exact_mod_cast h
  have hbm1gt : km < -1 := by
    have h := hcs (.gt (.int (-1)) (.var "m")) (by simp [rubi05_03_04Rule055XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, hem] at h
    exact_mod_cast h
  have h0 := hF.self_of_nhds
  simp [rubi05_03_04Rule055XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionNondegenerate, Defined, eval, hm1, h2, hem, hep, FieldInterpretation.toInt?_cast] at h0
  try casesm* _ ∧ _
  have hc2 := hcs (.ne (.var "d") (.int 0)) (by simp [rubi05_03_04Rule055XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionNondegenerate])
  simp [Condition.Holds, Defined, eval] at hc2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Defined, eval, hm1, hc2]
  · simp [Defined, eval, hm1, h2, hc2]
    rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega); (try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : ¬ kp < -2 := by omega); (try have : ¬ kp + -2 < 0 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : ¬ kp < -1 := by omega); (try have : ¬ kp + -1 < 0 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : ¬ kp < 0 := by omega); (try have : ¬ kp + 0 < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : ¬ kp < 1 := by omega); (try have : ¬ kp + 1 < 0 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega); (try have : ¬ kp < 2 := by omega); (try have : ¬ kp + 2 < 0 := by omega)) <;> simp_all
  · simp [DerivativeLaws.real, rubi05_03_04Rule055XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionNondegenerate, eval, IsDifferentiable, Expr.varList, hem, hep, FieldInterpretation.toInt?_cast]
    rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega); (try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : ¬ kp < -2 := by omega); (try have : ¬ kp + -2 < 0 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : ¬ kp < -1 := by omega); (try have : ¬ kp + -1 < 0 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : ¬ kp < 0 := by omega); (try have : ¬ kp + 0 < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : ¬ kp < 1 := by omega); (try have : ¬ kp + 1 < 0 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega); (try have : ¬ kp < 2 := by omega); (try have : ¬ kp + 2 < 0 := by omega)) <;> simp_all
  · simp [rubi05_03_04Rule055XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionNondegenerate, Defined, eval, hem, hep, FieldInterpretation.toInt?_cast]
    simp_all
  · simp [DerivativeLaws.real, rubi05_03_04Rule055XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionNondegenerate, eval, IsDifferentiable, Expr.varList, hm1, h2, hem, hqm4, hep, FieldInterpretation.toInt?_cast]
    rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega); (try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : ¬ kp < -2 := by omega); (try have : ¬ kp + -2 < 0 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : ¬ kp < -1 := by omega); (try have : ¬ kp + -1 < 0 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : ¬ kp < 0 := by omega); (try have : ¬ kp + 0 < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : ¬ kp < 1 := by omega); (try have : ¬ kp + 1 < 0 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega); (try have : ¬ kp < 2 := by omega); (try have : ¬ kp + 2 < 0 := by omega)) <;> simp_all
  · simp [rubi05_03_04Rule055XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionNondegenerate, Defined, eval, hm1, h2, hem, hqm4, hep, FieldInterpretation.toInt?_cast]
    rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega); (try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : ¬ kp < -2 := by omega); (try have : ¬ kp + -2 < 0 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : ¬ kp < -1 := by omega); (try have : ¬ kp + -1 < 0 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : ¬ kp < 0 := by omega); (try have : ¬ kp + 0 < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : ¬ kp < 1 := by omega); (try have : ¬ kp + 1 < 0 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega); (try have : ¬ kp < 2 := by omega); (try have : ¬ kp + 2 < 0 := by omega)) <;> simp_all
  · simp [rubi05_03_04Rule055XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionNondegenerate, eval, hm1, h2, hem, hqm4, hep, FieldInterpretation.toInt?_cast]
    try have hqmm30 : (km : ℝ) - 3 ≠ 0 := by exact_mod_cast (show km - 3 ≠ 0 by omega)
    try have hqmm20 : (km : ℝ) - 2 ≠ 0 := by exact_mod_cast (show km - 2 ≠ 0 by omega)
    try have hqmm10 : (km : ℝ) - 1 ≠ 0 := by exact_mod_cast (show km - 1 ≠ 0 by omega)
    try have hqmp00 : (km : ℝ) ≠ 0 := by exact_mod_cast (show km ≠ 0 by omega)
    try have hqmp10 : (km : ℝ) + 1 ≠ 0 := by exact_mod_cast (show km + 1 ≠ 0 by omega)
    try have hqpp00 : (kp : ℝ) ≠ 0 := by exact_mod_cast (show kp ≠ 0 by omega)
    try have hqpp10 : (kp : ℝ) + 1 ≠ 0 := by exact_mod_cast (show kp + 1 ≠ 0 by omega)
    try have hqpp20 : (kp : ℝ) + 2 ≠ 0 := by exact_mod_cast (show kp + 2 ≠ 0 by omega)
    try have hqpp30 : (kp : ℝ) + 3 ≠ 0 := by exact_mod_cast (show kp + 3 ≠ 0 by omega)
    have hz1 : (env "f" * t) ≠ 0 ∨ 0 ≤ km := by
      rcases lt_or_ge (km) 0 with hzz | hzz
      · left; simp_all
      · exact Or.inr hzz
    try rw [show (env "f" * t) ^ (km + 2) = (env "f" * t) ^ (km) * (env "f" * t) ^ 2 from by
      have := zpow_add_natCast_of_division_ring ((env "f" * t)) (km) 2 hz1
      rwa [show km + ((2 : ℕ) : ℤ) = km + 2 by push_cast; ring] at this]
    try generalize (env "f" * t) ^ (km) = P1
    field_simp
    grind

set_option maxHeartbeats 1000000 in
/-- RUBI rubi05_03_04Rule056XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansionNondegenerate: explicit term by the symbolic derivative. -/
theorem rubi05_03_04Rule056XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansionNondegenerate_holds_real_integer_exponents : rubi05_03_04Rule056XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi05_03_04Rule056XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansionNondegenerate.conditions rubi05_03_04Rule056XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansionNondegenerate.body rubi05_03_04Rule056XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansionNondegenerate.result rubi05_03_04Rule056XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansionNondegenerate.integrals
  have hm1 : FieldInterpretation.real.toInt? (-1 : ℝ) = some (-1) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real (-1)
  have hm2 : FieldInterpretation.real.toInt? (-2 : ℝ) = some (-2) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real (-2)
  have h2 : FieldInterpretation.real.toInt? (2 : ℝ) = some 2 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real 2
  have hm11 : FieldInterpretation.real.toInt? (-1 + -1 : ℝ) = some (-2) := by
    rw [show (-1 + -1 : ℝ) = -2 by norm_num]; exact hm2
  have hn1 : FieldInterpretation.real.toInt? (1 : ℝ) = some 1 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real 1
  have hn3 : FieldInterpretation.real.toInt? (3 : ℝ) = some 3 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real 3
  have hn21 : FieldInterpretation.real.toInt? (2 + -1 : ℝ) = some 1 := by rw [show (2 + -1 : ℝ) = 1 by norm_num]; exact hn1
  have hn31 : FieldInterpretation.real.toInt? (3 + -1 : ℝ) = some 2 := by rw [show (3 + -1 : ℝ) = 2 by norm_num]; exact h2
  have hn32 : FieldInterpretation.real.toInt? (3 + -2 : ℝ) = some 1 := by rw [show (3 + -2 : ℝ) = 1 by norm_num]; exact hn1
  have hn10 : FieldInterpretation.real.toInt? (1 + -1 : ℝ) = some 0 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real 0
  have dln : ∀ z : ℝ, FieldInterpretation.real.lnDefined z ↔ 0 < z := fun _ => Iff.rfl
  have dtan : ∀ z : ℝ, FieldInterpretation.real.tanDefined z ↔ Real.cos z ≠ 0 := fun _ => Iff.rfl
  have dasin : ∀ z : ℝ, FieldInterpretation.real.fnDefined .arcsin z ↔ -1 ≤ z ∧ z ≤ 1 := fun _ => Iff.rfl
  have dacos : ∀ z : ℝ, FieldInterpretation.real.fnDefined .arccos z ↔ -1 ≤ z ∧ z ≤ 1 := fun _ => Iff.rfl
  refine SymbolicDerivative.two_integral_expansion_holds_of_pointwise_eq DerivativeLaws.real _ ((rubi05_03_04Rule056XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansionNondegenerate.integrals[0]!).2) ((rubi05_03_04Rule056XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansionNondegenerate.integrals[1]!).2) (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.app2 .mul (.var "d") (.pow (.var "f") (.int 2))) (.int (-1)))) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hkm : FieldInterpretation.real.toInt? (env "m") with _ | km
  · exfalso
    have h0 := hF.self_of_nhds
    simp [rubi05_03_04Rule056XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansionNondegenerate, Defined, eval, hkm, hm1, h2] at h0
  have hem : env "m" = (km : ℝ) := (FieldInterpretation.real.toInt?_eq _ _).1 hkm
  have hom1 : FieldInterpretation.real.toInt? ((-1 : ℝ) + (km : ℝ)) = some (-1 + km) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm1 : FieldInterpretation.real.toInt? ((km : ℝ) + (-1 : ℝ)) = some (km + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hom2 : FieldInterpretation.real.toInt? ((1 : ℝ) + (km : ℝ)) = some (1 + km) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm2 : FieldInterpretation.real.toInt? ((km : ℝ) + (1 : ℝ)) = some (km + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hom3 : FieldInterpretation.real.toInt? ((-2 : ℝ) + (km : ℝ)) = some (-2 + km) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm3 : FieldInterpretation.real.toInt? ((km : ℝ) + (-2 : ℝ)) = some (km + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hom4 : FieldInterpretation.real.toInt? ((2 : ℝ) + (km : ℝ)) = some (2 + km) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm4 : FieldInterpretation.real.toInt? ((km : ℝ) + (2 : ℝ)) = some (km + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hsm1 : FieldInterpretation.real.toInt? ((km : ℝ) - 1) = some (km - 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hsm2 : FieldInterpretation.real.toInt? ((km : ℝ) - 2) = some (km - 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm00 : FieldInterpretation.real.toInt? ((km : ℝ) + -2 + -2) = some (km + -2 + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm01 : FieldInterpretation.real.toInt? ((km : ℝ) + -2 + -1) = some (km + -2 + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm02 : FieldInterpretation.real.toInt? ((km : ℝ) + -2 + 1) = some (km + -2 + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm03 : FieldInterpretation.real.toInt? ((km : ℝ) + -2 + 2) = some (km + -2 + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm10 : FieldInterpretation.real.toInt? ((km : ℝ) + -1 + -2) = some (km + -1 + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm11 : FieldInterpretation.real.toInt? ((km : ℝ) + -1 + -1) = some (km + -1 + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm12 : FieldInterpretation.real.toInt? ((km : ℝ) + -1 + 1) = some (km + -1 + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm13 : FieldInterpretation.real.toInt? ((km : ℝ) + -1 + 2) = some (km + -1 + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm20 : FieldInterpretation.real.toInt? ((km : ℝ) + 1 + -2) = some (km + 1 + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm21 : FieldInterpretation.real.toInt? ((km : ℝ) + 1 + -1) = some (km + 1 + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm22 : FieldInterpretation.real.toInt? ((km : ℝ) + 1 + 1) = some (km + 1 + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm23 : FieldInterpretation.real.toInt? ((km : ℝ) + 1 + 2) = some (km + 1 + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm30 : FieldInterpretation.real.toInt? ((km : ℝ) + 2 + -2) = some (km + 2 + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm31 : FieldInterpretation.real.toInt? ((km : ℝ) + 2 + -1) = some (km + 2 + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm32 : FieldInterpretation.real.toInt? ((km : ℝ) + 2 + 1) = some (km + 2 + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm33 : FieldInterpretation.real.toInt? ((km : ℝ) + 2 + 2) = some (km + 2 + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hkmp1 : FieldInterpretation.real.toInt? (env "m" + 1) = some (km + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkm]; push_cast; ring)
  have hkmp2 : FieldInterpretation.real.toInt? (env "m" + 2) = some (km + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkm]; push_cast; ring)
  have hkmm1 : FieldInterpretation.real.toInt? (env "m" + -1) = some (km + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkm]; push_cast; ring)
  have hkmm2 : FieldInterpretation.real.toInt? (env "m" + -2) = some (km + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkm]; push_cast; ring)
  rcases hkp : FieldInterpretation.real.toInt? (env "p") with _ | kp
  · exfalso
    have h0 := hF.self_of_nhds
    simp [rubi05_03_04Rule056XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansionNondegenerate, Defined, eval, hkp, hm1, h2] at h0
  have hep : env "p" = (kp : ℝ) := (FieldInterpretation.real.toInt?_eq _ _).1 hkp
  have hop1 : FieldInterpretation.real.toInt? ((-1 : ℝ) + (kp : ℝ)) = some (-1 + kp) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqp1 : FieldInterpretation.real.toInt? ((kp : ℝ) + (-1 : ℝ)) = some (kp + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hop2 : FieldInterpretation.real.toInt? ((1 : ℝ) + (kp : ℝ)) = some (1 + kp) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqp2 : FieldInterpretation.real.toInt? ((kp : ℝ) + (1 : ℝ)) = some (kp + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hop3 : FieldInterpretation.real.toInt? ((-2 : ℝ) + (kp : ℝ)) = some (-2 + kp) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqp3 : FieldInterpretation.real.toInt? ((kp : ℝ) + (-2 : ℝ)) = some (kp + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hop4 : FieldInterpretation.real.toInt? ((2 : ℝ) + (kp : ℝ)) = some (2 + kp) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqp4 : FieldInterpretation.real.toInt? ((kp : ℝ) + (2 : ℝ)) = some (kp + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hsp1 : FieldInterpretation.real.toInt? ((kp : ℝ) - 1) = some (kp - 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hsp2 : FieldInterpretation.real.toInt? ((kp : ℝ) - 2) = some (kp - 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp00 : FieldInterpretation.real.toInt? ((kp : ℝ) + -2 + -2) = some (kp + -2 + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp01 : FieldInterpretation.real.toInt? ((kp : ℝ) + -2 + -1) = some (kp + -2 + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp02 : FieldInterpretation.real.toInt? ((kp : ℝ) + -2 + 1) = some (kp + -2 + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp03 : FieldInterpretation.real.toInt? ((kp : ℝ) + -2 + 2) = some (kp + -2 + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp10 : FieldInterpretation.real.toInt? ((kp : ℝ) + -1 + -2) = some (kp + -1 + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp11 : FieldInterpretation.real.toInt? ((kp : ℝ) + -1 + -1) = some (kp + -1 + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp12 : FieldInterpretation.real.toInt? ((kp : ℝ) + -1 + 1) = some (kp + -1 + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp13 : FieldInterpretation.real.toInt? ((kp : ℝ) + -1 + 2) = some (kp + -1 + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp20 : FieldInterpretation.real.toInt? ((kp : ℝ) + 1 + -2) = some (kp + 1 + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp21 : FieldInterpretation.real.toInt? ((kp : ℝ) + 1 + -1) = some (kp + 1 + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp22 : FieldInterpretation.real.toInt? ((kp : ℝ) + 1 + 1) = some (kp + 1 + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp23 : FieldInterpretation.real.toInt? ((kp : ℝ) + 1 + 2) = some (kp + 1 + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp30 : FieldInterpretation.real.toInt? ((kp : ℝ) + 2 + -2) = some (kp + 2 + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp31 : FieldInterpretation.real.toInt? ((kp : ℝ) + 2 + -1) = some (kp + 2 + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp32 : FieldInterpretation.real.toInt? ((kp : ℝ) + 2 + 1) = some (kp + 2 + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp33 : FieldInterpretation.real.toInt? ((kp : ℝ) + 2 + 2) = some (kp + 2 + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hkpp1 : FieldInterpretation.real.toInt? (env "p" + 1) = some (kp + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkp]; push_cast; ring)
  have hkpp2 : FieldInterpretation.real.toInt? (env "p" + 2) = some (kp + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkp]; push_cast; ring)
  have hkpm1 : FieldInterpretation.real.toInt? (env "p" + -1) = some (kp + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkp]; push_cast; ring)
  have hkpm2 : FieldInterpretation.real.toInt? (env "p" + -2) = some (kp + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkp]; push_cast; ring)
  have hbp0gt : 0 < kp := by
    have h := hcs (.gt (.var "p") (.int 0)) (by simp [rubi05_03_04Rule056XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansionNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, hep] at h
    exact_mod_cast h
  have hbm1gt : km < -1 := by
    have h := hcs (.gt (.int (-1)) (.var "m")) (by simp [rubi05_03_04Rule056XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansionNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, hem] at h
    exact_mod_cast h
  have h0 := hF.self_of_nhds
  simp [rubi05_03_04Rule056XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansionNondegenerate, Defined, eval, hm1, h2, hem, hep, FieldInterpretation.toInt?_cast] at h0
  try casesm* _ ∧ _
  have hc2 := hcs (.ne (.var "d") (.int 0)) (by simp [rubi05_03_04Rule056XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansionNondegenerate])
  simp [Condition.Holds, Defined, eval] at hc2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Defined, eval, hm1, hc2]
  · simp [Defined, eval, hm1, h2, hc2]
    rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega); (try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : ¬ kp < -2 := by omega); (try have : ¬ kp + -2 < 0 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : ¬ kp < -1 := by omega); (try have : ¬ kp + -1 < 0 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : ¬ kp < 0 := by omega); (try have : ¬ kp + 0 < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : ¬ kp < 1 := by omega); (try have : ¬ kp + 1 < 0 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega); (try have : ¬ kp < 2 := by omega); (try have : ¬ kp + 2 < 0 := by omega)) <;> simp_all
  · simp [DerivativeLaws.real, rubi05_03_04Rule056XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansionNondegenerate, eval, IsDifferentiable, Expr.varList, hm1, hem, hep, FieldInterpretation.toInt?_cast]
    rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega); (try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : ¬ kp < -2 := by omega); (try have : ¬ kp + -2 < 0 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : ¬ kp < -1 := by omega); (try have : ¬ kp + -1 < 0 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : ¬ kp < 0 := by omega); (try have : ¬ kp + 0 < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : ¬ kp < 1 := by omega); (try have : ¬ kp + 1 < 0 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega); (try have : ¬ kp < 2 := by omega); (try have : ¬ kp + 2 < 0 := by omega)) <;> simp_all
  · simp [rubi05_03_04Rule056XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansionNondegenerate, Defined, eval, hm1, hem, hep, FieldInterpretation.toInt?_cast]
    simp_all
  · simp [DerivativeLaws.real, rubi05_03_04Rule056XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansionNondegenerate, eval, IsDifferentiable, Expr.varList, hm1, h2, hem, hqm4, hep, FieldInterpretation.toInt?_cast]
    rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega); (try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : ¬ kp < -2 := by omega); (try have : ¬ kp + -2 < 0 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : ¬ kp < -1 := by omega); (try have : ¬ kp + -1 < 0 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : ¬ kp < 0 := by omega); (try have : ¬ kp + 0 < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : ¬ kp < 1 := by omega); (try have : ¬ kp + 1 < 0 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega); (try have : ¬ kp < 2 := by omega); (try have : ¬ kp + 2 < 0 := by omega)) <;> simp_all
  · simp [rubi05_03_04Rule056XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansionNondegenerate, Defined, eval, hm1, h2, hem, hqm4, hep, FieldInterpretation.toInt?_cast]
    rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega); (try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : ¬ kp < -2 := by omega); (try have : ¬ kp + -2 < 0 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : ¬ kp < -1 := by omega); (try have : ¬ kp + -1 < 0 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : ¬ kp < 0 := by omega); (try have : ¬ kp + 0 < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : ¬ kp < 1 := by omega); (try have : ¬ kp + 1 < 0 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega); (try have : ¬ kp < 2 := by omega); (try have : ¬ kp + 2 < 0 := by omega)) <;> simp_all
  · simp [rubi05_03_04Rule056XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansionNondegenerate, eval, hm1, h2, hem, hqm4, hep, FieldInterpretation.toInt?_cast]
    try have hqmm30 : (km : ℝ) - 3 ≠ 0 := by exact_mod_cast (show km - 3 ≠ 0 by omega)
    try have hqmm20 : (km : ℝ) - 2 ≠ 0 := by exact_mod_cast (show km - 2 ≠ 0 by omega)
    try have hqmm10 : (km : ℝ) - 1 ≠ 0 := by exact_mod_cast (show km - 1 ≠ 0 by omega)
    try have hqmp00 : (km : ℝ) ≠ 0 := by exact_mod_cast (show km ≠ 0 by omega)
    try have hqmp10 : (km : ℝ) + 1 ≠ 0 := by exact_mod_cast (show km + 1 ≠ 0 by omega)
    try have hqpp00 : (kp : ℝ) ≠ 0 := by exact_mod_cast (show kp ≠ 0 by omega)
    try have hqpp10 : (kp : ℝ) + 1 ≠ 0 := by exact_mod_cast (show kp + 1 ≠ 0 by omega)
    try have hqpp20 : (kp : ℝ) + 2 ≠ 0 := by exact_mod_cast (show kp + 2 ≠ 0 by omega)
    try have hqpp30 : (kp : ℝ) + 3 ≠ 0 := by exact_mod_cast (show kp + 3 ≠ 0 by omega)
    have hz1 : (env "f" * t) ≠ 0 ∨ 0 ≤ km := by
      rcases lt_or_ge (km) 0 with hzz | hzz
      · left; simp_all
      · exact Or.inr hzz
    try rw [show (env "f" * t) ^ (km + 2) = (env "f" * t) ^ (km) * (env "f" * t) ^ 2 from by
      have := zpow_add_natCast_of_division_ring ((env "f" * t)) (km) 2 hz1
      rwa [show km + ((2 : ℕ) : ℤ) = km + 2 by push_cast; ring] at this]
    try generalize (env "f" * t) ^ (km) = P1
    field_simp
    grind

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology

theorem Section05_03_04.zpow_eq_zpow_sub_two_mul_sq (s : ℂ) (m : ℤ) (hm : 1 < m) :
    s ^ m = s ^ (m + -2) * s ^ 2 := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, m = (n : ℤ) + 2 := ⟨(m - 2).toNat, by omega⟩
  rw [show m + -2 = (n : ℤ) by omega, show m = ((n + 2 : ℕ) : ℤ) by omega]
  rw [zpow_natCast, zpow_natCast, pow_add]

theorem rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionListCopyNondegenerate_holds_complex_integer_exponents : rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionListCopyNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionListCopyNondegenerate.conditions
    rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionListCopyNondegenerate.body rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionListCopyNondegenerate.result rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionListCopyNondegenerate.integrals
  have hneg : FieldInterpretation.complex.toInt? (-1 : ℂ) = some (-1) := by
    simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex (-1)
  have htwo : FieldInterpretation.complex.toInt? (2 : ℂ) = some 2 := by
    simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex 2
  refine SymbolicDerivative.two_integral_expansion_holds_with_definedness (I := FieldInterpretation.complex) _
    ((rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionListCopyNondegenerate.integrals[0]!).2) ((rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionListCopyNondegenerate.integrals[1]!).2)
    (.app2 .mul (.pow (.var "f") (.int 2)) (.pow (.var "e") (.int (-1))))
    (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d"))
      (.pow (.var "f") (.int 2))) (.pow (.var "e") (.int (-1))))
    (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hkm : FieldInterpretation.complex.toInt? (env "m") with _ | km
  · have h := hF.self_of_nhds
    simp [rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionListCopyNondegenerate, Defined, eval, hkm] at h
  rcases hkp : FieldInterpretation.complex.toInt? (env "p") with _ | kp
  · have h := hF.self_of_nhds
    simp [rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionListCopyNondegenerate, Defined, eval, hkp] at h
  have hem := (FieldInterpretation.complex.toInt?_eq _ _).mp hkm
  have hep := (FieldInterpretation.complex.toInt?_eq _ _).mp hkp
  have hm : 1 < km := by
    have h := hcs (.gt (.var "m") (.int 1)) (by simp [rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionListCopyNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex, hem] at h
    exact_mod_cast h
  have hp : 0 < kp := by
    have h := hcs (.gt (.var "p") (.int 0)) (by simp [rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionListCopyNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex, hep] at h
    exact_mod_cast h
  have he := hcs (.ne (.var "e") (.int 0)) (by simp [rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionListCopyNondegenerate])
  simp [Condition.Holds, Defined, eval] at he
  have hshift : FieldInterpretation.complex.toInt? (env "m" + -2) = some (km + -2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).mpr (by rw [hem]; push_cast; ring)
  have hmn : ¬ km < 0 := by omega
  have hpn : ¬ kp < 0 := by omega
  have hsn : ¬ km + -2 < 0 := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [Defined, eval, hneg, htwo, he]
  · simp [Defined, eval, hneg, htwo, he]
  · filter_upwards [hF] with v hv
    simp [rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionListCopyNondegenerate, Defined, eval, hneg, htwo, hkm, hkp, hmn, hpn] at hv
    simp [rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionListCopyNondegenerate, Defined, eval, hshift, hkp, hsn, hpn]
    exact hv.1
  · filter_upwards [hF] with v hv
    simp [rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionListCopyNondegenerate, Defined, eval, hneg, htwo, hkm, hkp, hmn, hpn] at hv
    simp [rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionListCopyNondegenerate, Defined, eval, hneg, htwo, hshift, hkp, hsn, hpn]
    tauto
  · have h := hF.self_of_nhds
    simp [rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionListCopyNondegenerate, Defined, eval, hneg, htwo, hkm, hkp, hmn, hpn] at h
    simp [rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionListCopyNondegenerate, eval, hneg, htwo, hkm, hkp, hshift]
    rw [Section05_03_04.zpow_eq_zpow_sub_two_mul_sq _ _ hm]
    generalize (env "f" * t) ^ (km + -2) = u
    generalize (env "a" + env "b" * FieldInterpretation.complex.arctan (env "c" * t)) ^ kp = v
    have hQ := mul_inv_cancel₀ h.2
    have hE := mul_inv_cancel₀ he
    linear_combination (env "f" ^ 2 * u * v * (env "e")⁻¹) * hQ
      - (env "f" ^ 2 * u * v * t ^ 2 * (env "d" + env "e" * t ^ 2)⁻¹) * hE

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 5.3.4 #65: lowering `p` by 1. -/
theorem rubi05_03_04Rule073XSquaredTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (atc : ArctanDerivativeLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule073XSquaredTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredReductionNondegenerate.conditions
      rubi05_03_04Rule073XSquaredTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredReductionNondegenerate.body rubi05_03_04Rule073XSquaredTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredReductionNondegenerate.result
      rubi05_03_04Rule073XSquaredTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi05_03_04Rule073XSquaredTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e3 (x : 𝕜) : P.pow x 3 = x ^ 3 := by exact_mod_cast K.pow_int x 3
  simp only [e3] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨he1, ho1, ⟨⟨hn1, hn2⟩, hn3⟩, hn4⟩ := hcs
  subst he1
  have ho1n := oc.ne _ _ ho1
  have hbai : ∀ᶠ x in 𝓝 t, ¬1 + (c * x) ^ 2 = 0 ∨ P.powDefined (1 + (c * x) ^ 2) (-1) :=
    hba.mono fun x h => Or.inl (atc.ne _ h)
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbc.self_of_nhds
  have hbai0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbai.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.arctan (c * x)) (p + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.arctan (c * x)) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬c = 0 := by grind
  have hg2 : ¬d = 0 := by grind
  have hdi1 : ∀ᶠ x in 𝓝 t, (¬c ^ 2 = 0 ∧ ¬d = 0) ∧ ¬d + (c ^ 2 * d) * x ^ 2 = 0 ∨ P.powDefined
    (2 * c ^ 2 * d * (d + c ^ 2 * d * x ^ 2)) (-1) := by
    filter_upwards [hba, hbb, hbc, hbai] with x hba hbb hbc hbai
    have hbb0 := K.ne_zero _ _ hbb
    have hbc0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbc
    have hbc1 : d + c ^ 2 * d * x ^ 2 ≠ 0 := fun h => hbc0 (by rw [h]; simp)
    have hbai0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbai
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => a + b * I.arctan (c * v)) hd2.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * v) (atc.arctan _ hba.self_of_nhds)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _)).mul_const _).fun_add
    ((((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.arctan (c * v))
    hbb.self_of_nhds (((hasDerivAt_fun_comp (f := fun v => c * v) (atc.arctan _ hba.self_of_nhds)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).fun_mul
    ((((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _).const_mul _).fun_inv
    (by grind))).fun_neg)).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.arctan (c * t)) (p + (-1)) = P.pow (a + b * I.arctan (c * t)) p /
    (a + b * I.arctan (c * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (a + b * I.arctan (c * t)) (p + 1) = P.pow (a + b * I.arctan (c * t)) p *
    (a + b * I.arctan (c * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hbai hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * I.arctan (c * t)) (p + (-1)) = W1 at *
  generalize P.pow (a + b * I.arctan (c * t)) (p + 1) = W2 at *
  generalize P.pow (a + b * I.arctan (c * t)) p = W3 at *
  generalize I.arctan (c * t) = z1 at *
  have hfa1 : d + c ^ 2 * d * t ^ 2 = d * (1 + c ^ 2 * t ^ 2) := by ring
  have hfa2 : 1 + (c * t) ^ 2 = 1 + c ^ 2 * t ^ 2 := by ring
  simp only [hfa1, hfa2] at *
  generalize hzW : 1 + c ^ 2 * t ^ 2 = zW at *
  generalize hz2 : a + b * z1 = z2 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi05_03_04Rule073XSquaredTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredReductionNondegenerate_holds_real : rubi05_03_04Rule073XSquaredTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredReductionNondegenerate.HoldsForAllExponents .real :=
  rubi05_03_04Rule073XSquaredTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real ArctanDerivativeLaws.real StrictOrderLaws.real

/-- 5.3.4 #66: lowering `p` by 1. -/
theorem rubi05_03_04Rule074XSquaredTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (atc : ArctanDerivativeLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule074XSquaredTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredReductionNondegenerate.conditions
      rubi05_03_04Rule074XSquaredTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredReductionNondegenerate.body rubi05_03_04Rule074XSquaredTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredReductionNondegenerate.result
      rubi05_03_04Rule074XSquaredTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi05_03_04Rule074XSquaredTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e3 (x : 𝕜) : P.pow x 3 = x ^ 3 := by exact_mod_cast K.pow_int x 3
  simp only [e3] at *
  obtain ⟨⟨⟨hba, hbb⟩, hbc⟩, hbd⟩ := hF
  obtain ⟨he1, ho1, ⟨⟨hn1, hn2⟩, hn3⟩, hn4⟩ := hcs
  subst he1
  have ho1n := oc.ne _ _ ho1
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (c * x)⁻¹ ^ 2 = 0 ∨ P.powDefined (1 + (c * x)⁻¹ ^ 2) (-1) :=
    hbb.mono fun x h => Or.inl (atc.ne _ h)
  obtain ⟨hbaa0, hbab0⟩ :=
    hba.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbd.self_of_nhds
  have hbbi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.arctan ((c * x)⁻¹)) (p + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.arctan ((c * x)⁻¹)) (p + 1) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬c = 0 := by grind
  have hg2 : ¬d = 0 := by grind
  have hdi1 : ∀ᶠ x in 𝓝 t, (¬c ^ 2 = 0 ∧ ¬d = 0) ∧ ¬d + (c ^ 2 * d) * x ^ 2 = 0 ∨ P.powDefined
    (2 * c ^ 2 * d * (d + c ^ 2 * d * x ^ 2)) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbbi] with x hba hbb hbc hbd hbbi
    have hba0 := hba.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbc0 := K.ne_zero _ _ hbc
    have hbd0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbd
    have hbd1 : d + c ^ 2 * d * x ^ 2 ≠ 0 := fun h => hbd0 (by rw [h]; simp)
    have hbbi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbi
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => a + b * I.arctan ((c * v)⁻¹)) hd2.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => (c * v)⁻¹) (atc.arctan _ hbb.self_of_nhds)
    (((hasDerivAt_id' t).const_mul _).fun_inv (by grind))).const_mul _).const_add _)).mul_const
    _).fun_neg).fun_add ((((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => a + b * I.arctan ((c * v)⁻¹)) hbc.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => (c * v)⁻¹) (atc.arctan _ hbb.self_of_nhds)
    (((hasDerivAt_id' t).const_mul _).fun_inv (by grind))).const_mul _).const_add _))).fun_mul
    ((((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _).const_mul _).fun_inv
    (by grind))).fun_neg)).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.arctan ((c * t)⁻¹)) (p + (-1)) = P.pow (a + b * I.arctan ((c * t)⁻¹))
    p / (a + b * I.arctan ((c * t)⁻¹)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbc0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp2 : P.pow (a + b * I.arctan ((c * t)⁻¹)) (p + 1) = P.pow (a + b * I.arctan ((c * t)⁻¹)) p
    * (a + b * I.arctan ((c * t)⁻¹)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbc0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hbbi hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * I.arctan ((c * t)⁻¹)) (p + (-1)) = W1 at *
  generalize P.pow (a + b * I.arctan ((c * t)⁻¹)) (p + 1) = W2 at *
  generalize P.pow (a + b * I.arctan ((c * t)⁻¹)) p = W3 at *
  generalize I.arctan ((c * t)⁻¹) = z1 at *
  have hfa1 : 1 + (c * t)⁻¹ ^ 2 = (1 + c ^ 2 * t ^ 2) * ((c * t) ^ 2)⁻¹ := by field_simp <;> ring
  have hfa2 : d + c ^ 2 * d * t ^ 2 = d * (1 + c ^ 2 * t ^ 2) := by ring
  simp only [hfa1, hfa2] at *
  have hzW0 : 1 + c ^ 2 * t ^ 2 ≠ 0 := left_ne_zero_of_mul hbbi0
  generalize hzW : 1 + c ^ 2 * t ^ 2 = zW at *
  generalize hz5 : a + b * z1 = z5 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz5
  grind

theorem rubi05_03_04Rule074XSquaredTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredReductionNondegenerate_holds_real : rubi05_03_04Rule074XSquaredTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredReductionNondegenerate.HoldsForAllExponents .real :=
  rubi05_03_04Rule074XSquaredTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real ArctanDerivativeLaws.real StrictOrderLaws.real

omit [CharZero 𝕜] in
/-- 5.3.4 #45: splitting into two integrals. -/
theorem rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (atc : ArctanDerivativeLaws I) (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionListCopyNondegenerate.conditions
      rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionListCopyNondegenerate.body rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionListCopyNondegenerate.result
      rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb, hbc⟩, hbd⟩ := hF
  obtain ⟨ho1, hl1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.1 _ hl1
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (c * x) ^ 2 = 0 ∨ P.powDefined (1 + (c * x) ^ 2) (-1) :=
    hbb.mono fun x h => Or.inl (atc.ne _ h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbd.self_of_nhds
  have hbbi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (f * t) (m + (-2)) = P.pow (f * t) m / (f * t) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1]
  clear hba hbb hbc hbd hbbi hd1 h1 h2 hp1
  generalize P.pow (a + b * I.arctan (c * t)) p = W1 at *
  generalize P.pow (f * t) (m + (-2)) = W2 at *
  generalize I.arctan (c * t) = z1 at *
  generalize P.pow (f * t) m = W3 at *
  have hfa1 : 1 + (c * t) ^ 2 = 1 + c ^ 2 * t ^ 2 := by ring
  simp only [hfa1] at *
  generalize hzW : 1 + c ^ 2 * t ^ 2 = zW at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz3 : a + b * z1 = z3 at *
  generalize hz4 : d + e * t ^ 2 = z4 at *
  field_simp
  subst hz3 hz4
  grind

theorem rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionListCopyNondegenerate_holds_real : rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real ArctanDerivativeLaws.real StrictOrderLaws.real
    Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

omit [CharZero 𝕜] in
/-- 5.3.4 #46: splitting into two integrals. -/
theorem rubi05_03_04Rule054XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (atc : ArctanDerivativeLaws I) (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule054XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansionNondegenerate.conditions
      rubi05_03_04Rule054XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansionNondegenerate.body rubi05_03_04Rule054XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansionNondegenerate.result
      rubi05_03_04Rule054XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi05_03_04Rule054XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, ⟨hbb, hbc⟩, hbd⟩, hbe⟩ := hF
  obtain ⟨ho1, hl1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.1 _ hl1
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (c * x)⁻¹ ^ 2 = 0 ∨ P.powDefined (1 + (c * x)⁻¹ ^ 2) (-1) :=
    hbc.mono fun x h => Or.inl (atc.ne _ h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  obtain ⟨hbba0, hbbb0⟩ :=
    hbb.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbe.self_of_nhds
  have hbci0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbci.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (f * t) (m + (-2)) = P.pow (f * t) m / (f * t) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1]
  clear hba hbb hbc hbd hbe hbci hd1 h1 h2 hp1
  generalize P.pow (a + b * I.arctan ((c * t)⁻¹)) p = W1 at *
  generalize P.pow (f * t) (m + (-2)) = W2 at *
  generalize I.arctan ((c * t)⁻¹) = z1 at *
  generalize P.pow (f * t) m = W3 at *
  have hfa1 : 1 + (c * t)⁻¹ ^ 2 = (1 + c ^ 2 * t ^ 2) * ((c * t) ^ 2)⁻¹ := by field_simp <;> ring
  simp only [hfa1] at *
  have hzW0 : 1 + c ^ 2 * t ^ 2 ≠ 0 := left_ne_zero_of_mul hbci0
  generalize hzW : 1 + c ^ 2 * t ^ 2 = zW at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz6 : a + b * z1 = z6 at *
  generalize hz7 : d + e * t ^ 2 = z7 at *
  field_simp
  subst hz6 hz7
  grind

theorem rubi05_03_04Rule054XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansionNondegenerate_holds_real : rubi05_03_04Rule054XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansionNondegenerate.HoldsForAllExponents .real :=
  rubi05_03_04Rule054XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real ArctanDerivativeLaws.real StrictOrderLaws.real
    Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

/-- 5.3.4 #47: splitting into two integrals. -/
theorem rubi05_03_04Rule055XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (atc : ArctanDerivativeLaws I) (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule055XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionNondegenerate.conditions
      rubi05_03_04Rule055XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionNondegenerate.body rubi05_03_04Rule055XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionNondegenerate.result
      rubi05_03_04Rule055XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi05_03_04Rule055XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb, hbc⟩, hbd⟩ := hF
  obtain ⟨ho1, hl1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (c * x) ^ 2 = 0 ∨ P.powDefined (1 + (c * x) ^ 2) (-1) :=
    hbb.mono fun x h => Or.inl (atc.ne _ h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbd.self_of_nhds
  have hbbi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 2) :=
    hba.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hg1 : ¬f ^ 2 = 0 := by grind
  have hg2 : ¬f = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (f * t) (m + 2) = P.pow (f * t) m * (f * t) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hbd hbbi hd1 h1 h2 hp1
  generalize P.pow (a + b * I.arctan (c * t)) p = W1 at *
  generalize P.pow (f * t) (m + 2) = W2 at *
  generalize I.arctan (c * t) = z1 at *
  generalize P.pow (f * t) m = W3 at *
  have hfa1 : 1 + (c * t) ^ 2 = 1 + c ^ 2 * t ^ 2 := by ring
  simp only [hfa1] at *
  generalize hzW : 1 + c ^ 2 * t ^ 2 = zW at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz3 : a + b * z1 = z3 at *
  generalize hz4 : d + e * t ^ 2 = z4 at *
  field_simp
  subst hz3 hz4
  grind

theorem rubi05_03_04Rule055XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionNondegenerate_holds_real : rubi05_03_04Rule055XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionNondegenerate.HoldsForAllExponents .real :=
  rubi05_03_04Rule055XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real ArctanDerivativeLaws.real StrictOrderLaws.real
    Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

/-- 5.3.4 #48: splitting into two integrals. -/
theorem rubi05_03_04Rule056XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (atc : ArctanDerivativeLaws I) (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule056XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansionNondegenerate.conditions
      rubi05_03_04Rule056XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansionNondegenerate.body rubi05_03_04Rule056XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansionNondegenerate.result
      rubi05_03_04Rule056XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi05_03_04Rule056XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, ⟨hbb, hbc⟩, hbd⟩, hbe⟩ := hF
  obtain ⟨ho1, hl1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (c * x)⁻¹ ^ 2 = 0 ∨ P.powDefined (1 + (c * x)⁻¹ ^ 2) (-1) :=
    hbc.mono fun x h => Or.inl (atc.ne _ h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  obtain ⟨hbba0, hbbb0⟩ :=
    hbb.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbe.self_of_nhds
  have hbci0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbci.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 2) :=
    hba.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hg1 : ¬f ^ 2 = 0 := by grind
  have hg2 : ¬f = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (f * t) (m + 2) = P.pow (f * t) m * (f * t) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hbd hbe hbci hd1 h1 h2 hp1
  generalize P.pow (a + b * I.arctan ((c * t)⁻¹)) p = W1 at *
  generalize P.pow (f * t) (m + 2) = W2 at *
  generalize I.arctan ((c * t)⁻¹) = z1 at *
  generalize P.pow (f * t) m = W3 at *
  have hfa1 : 1 + (c * t)⁻¹ ^ 2 = (1 + c ^ 2 * t ^ 2) * ((c * t) ^ 2)⁻¹ := by field_simp <;> ring
  simp only [hfa1] at *
  have hzW0 : 1 + c ^ 2 * t ^ 2 ≠ 0 := left_ne_zero_of_mul hbci0
  generalize hzW : 1 + c ^ 2 * t ^ 2 = zW at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz6 : a + b * z1 = z6 at *
  generalize hz7 : d + e * t ^ 2 = z7 at *
  field_simp
  subst hz6 hz7
  grind

theorem rubi05_03_04Rule056XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansionNondegenerate_holds_real : rubi05_03_04Rule056XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansionNondegenerate.HoldsForAllExponents .real :=
  rubi05_03_04Rule056XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialExpansionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real ArctanDerivativeLaws.real StrictOrderLaws.real
    Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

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

/-- 5.3.4 #60: lowering `p` by 1. -/
theorem rubi05_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (atc : ArctanDerivativeLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionNondegenerate.conditions
      rubi05_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionNondegenerate.body rubi05_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionNondegenerate.result
      rubi05_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi05_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env
    "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, ⟨hbb, hbc⟩, hbd⟩ := hF
  obtain ⟨he1, ho1, hn1, hn2, hn3⟩ := hcs
  subst he1
  have ho1n := oc.ne _ _ ho1
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (c * x)⁻¹ ^ 2 = 0 ∨ P.powDefined (1 + (c * x)⁻¹ ^ 2) (-1) :=
    hbc.mono fun x h => Or.inl (atc.ne _ h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  obtain ⟨hbba0, hbbb0⟩ :=
    hbb.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbci0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbci.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.arctan ((c * x)⁻¹)) (p + (-1)) :=
    hbd.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + c ^ 2 * d * x ^ 2) (q + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬(c ^ 2 * d) = 0 := by grind
  have hg2 : ¬c = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => d + c ^ 2 * d * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.arctan ((c * v)⁻¹)) hbd.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => (c * v)⁻¹) (atc.arctan _ hbc.self_of_nhds)
    (((hasDerivAt_id' t).const_mul _).fun_inv (by grind))).const_mul _).const_add _))).mul_const
    _).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.arctan ((c * t)⁻¹)) (p + (-1)) = P.pow (a + b * I.arctan ((c * t)⁻¹))
    p / (a + b * I.arctan ((c * t)⁻¹)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbd0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbd0)).symm
  have hp2 : P.pow (d + c ^ 2 * d * t ^ 2) (q + 1) = P.pow (d + c ^ 2 * d * t ^ 2) q *
    (d + c ^ 2 * d * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hbci hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * I.arctan ((c * t)⁻¹)) (p + (-1)) = W1 at *
  generalize P.pow (a + b * I.arctan ((c * t)⁻¹)) p = W2 at *
  generalize P.pow (d + c ^ 2 * d * t ^ 2) (q + 1) = W3 at *
  generalize P.pow (d + c ^ 2 * d * t ^ 2) q = W4 at *
  generalize I.arctan ((c * t)⁻¹) = z1 at *
  have hfa1 : 1 + (c * t)⁻¹ ^ 2 = (1 + c ^ 2 * t ^ 2) * ((c * t) ^ 2)⁻¹ := by field_simp <;> ring
  have hfa2 : d + c ^ 2 * d * t ^ 2 = d * (1 + c ^ 2 * t ^ 2) := by ring
  simp only [hfa1, hfa2] at *
  have hzW0 : 1 + c ^ 2 * t ^ 2 ≠ 0 := left_ne_zero_of_mul hbci0
  generalize hzW : 1 + c ^ 2 * t ^ 2 = zW at *
  have hfd_d : d ≠ 0 := by grind
  generalize hz6 : a + b * z1 = z6 at *
  generalize hw1 : q + 1 = w1 at *
  field_simp
  subst hw1 hz6
  grind

theorem rubi05_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionNondegenerate_holds_real : rubi05_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionNondegenerate.HoldsForAllExponents .real :=
  rubi05_03_04Rule068XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real ArctanDerivativeLaws.real StrictOrderLaws.real

/-- 5.3.4 #62: raising `p` by 2. -/
theorem rubi05_03_04Rule070XTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (atc : ArctanDerivativeLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule070XTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredReductionNondegenerate.conditions
      rubi05_03_04Rule070XTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredReductionNondegenerate.body rubi05_03_04Rule070XTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredReductionNondegenerate.result
      rubi05_03_04Rule070XTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi05_03_04Rule070XTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨hba, hbb⟩, hbc⟩, hbd⟩ := hF
  obtain ⟨he1, hl1, hn1, ⟨hn2, hn3⟩, hn4⟩ := hcs
  subst he1
  have hl1 := ord.2 _ hl1
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (c * x)⁻¹ ^ 2 = 0 ∨ P.powDefined (1 + (c * x)⁻¹ ^ 2) (-1) :=
    hbb.mono fun x h => Or.inl (atc.ne _ h)
  obtain ⟨hbaa0, hbab0⟩ :=
    hba.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbd.self_of_nhds
  have hbbi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.arctan ((c * x)⁻¹)) (p + 2) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.arctan ((c * x)⁻¹)) (p + 1) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬b = 0 := by grind
  have hdi1 : ∀ᶠ x in 𝓝 t, (((¬b = 0 ∧ ¬c = 0) ∧ ¬d = 0) ∧ ¬p + 1 = 0) ∧ ¬d + (c ^ 2 * d) * x ^ 2 =
    0 ∨ P.powDefined (b * c * d * (p + 1) * (d + c ^ 2 * d * x ^ 2)) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbbi] with x hba hbb hbc hbd hbbi
    have hba0 := hba.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbc0 := K.ne_zero _ _ hbc
    have hbd0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbd
    have hbd1 : d + c ^ 2 * d * x ^ 2 ≠ 0 := fun h => hbd0 (by rw [h]; simp)
    have hbbi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbi
    exact Or.inl (by grind)
  have hdi2 : ∀ᶠ x in 𝓝 t, (((¬b ^ 2 = 0 ∧ ¬(c ^ 2 * d) = 0) ∧ ¬p + 1 = 0) ∧ ¬p + 2 = 0) ∧ ¬d +
    (c ^ 2 * d) * x ^ 2 = 0 ∨ P.powDefined (b ^ 2 * (c ^ 2 * d) * (p + 1) * (p + 2) *
    (d + c ^ 2 * d * x ^ 2)) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbbi] with x hba hbb hbc hbd hbbi
    have hba0 := hba.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbc0 := K.ne_zero _ _ hbc
    have hbd0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbd
    have hbd1 : d + c ^ 2 * d * x ^ 2 ≠ 0 := fun h => hbd0 (by rw [h]; simp)
    have hbbi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbi
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => a + b * I.arctan ((c * v)⁻¹)) hd2.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => (c * v)⁻¹) (atc.arctan _ hbb.self_of_nhds)
    (((hasDerivAt_id' t).const_mul _).fun_inv (by grind))).const_mul _).const_add _))).fun_mul
    ((((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _).const_mul _).fun_inv
    (by grind))).fun_neg).fun_add ((((((hasDerivAt_id' t).fun_pow 2).const_mul _).add_const
    _).fun_mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.arctan ((c * v)⁻¹)) hd1.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => (c * v)⁻¹) (atc.arctan _ hbb.self_of_nhds)
    (((hasDerivAt_id' t).const_mul _).fun_inv (by grind))).const_mul _).const_add _))).fun_mul
    ((((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _).const_mul _).fun_inv
    (by grind)))).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.arctan ((c * t)⁻¹)) (p + 1) = P.pow (a + b * I.arctan ((c * t)⁻¹)) p
    * (a + b * I.arctan ((c * t)⁻¹)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbc0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (a + b * I.arctan ((c * t)⁻¹)) (p + 2) = P.pow (a + b * I.arctan ((c * t)⁻¹)) p
    * (a + b * I.arctan ((c * t)⁻¹)) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbc0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hbbi hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * I.arctan ((c * t)⁻¹)) (p + 1) = W1 at *
  generalize P.pow (a + b * I.arctan ((c * t)⁻¹)) (p + 2) = W2 at *
  generalize P.pow (a + b * I.arctan ((c * t)⁻¹)) p = W3 at *
  generalize I.arctan ((c * t)⁻¹) = z1 at *
  have hfa1 : 1 + (c * t)⁻¹ ^ 2 = (1 + c ^ 2 * t ^ 2) * ((c * t) ^ 2)⁻¹ := by field_simp <;> ring
  have hfa2 : d + c ^ 2 * d * t ^ 2 = d * (1 + c ^ 2 * t ^ 2) := by ring
  simp only [hfa1, hfa2] at *
  have hzW0 : 1 + c ^ 2 * t ^ 2 ≠ 0 := left_ne_zero_of_mul hbbi0
  generalize hzW : 1 + c ^ 2 * t ^ 2 = zW at *
  have hfd_d : d ≠ 0 := by grind
  generalize hz5 : a + b * z1 = z5 at *
  generalize hw1 : p + 1 = w1 at *
  generalize hw2 : p + 2 = w2 at *
  field_simp
  subst hw1 hw2 hz5
  grind

theorem rubi05_03_04Rule070XTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredReductionNondegenerate_holds_real : rubi05_03_04Rule070XTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredReductionNondegenerate.HoldsForAllExponents .real :=
  rubi05_03_04Rule070XTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real ArctanDerivativeLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

/-- 5.3.4 #63: raising `q` by 1. -/
theorem rubi05_03_04Rule071XSquaredTimesQuadraticBinomialPowerTimesLinearInArctanReductionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (atc : ArctanDerivativeLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule071XSquaredTimesQuadraticBinomialPowerTimesLinearInArctanReductionListCopyNondegenerate.conditions
      rubi05_03_04Rule071XSquaredTimesQuadraticBinomialPowerTimesLinearInArctanReductionListCopyNondegenerate.body rubi05_03_04Rule071XSquaredTimesQuadraticBinomialPowerTimesLinearInArctanReductionListCopyNondegenerate.result
      rubi05_03_04Rule071XSquaredTimesQuadraticBinomialPowerTimesLinearInArctanReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi05_03_04Rule071XSquaredTimesQuadraticBinomialPowerTimesLinearInArctanReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e3 (x : 𝕜) : P.pow x 3 = x ^ 3 := by exact_mod_cast K.pow_int x 3
  simp only [e3] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨he1, hl1, hn1, ⟨hn2, hn3⟩, hn4⟩ := hcs
  subst he1
  have hl1 := ord.2 _ hl1
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (c * x) ^ 2 = 0 ∨ P.powDefined (1 + (c * x) ^ 2) (-1) :=
    hbb.mono fun x h => Or.inl (atc.ne _ h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbbi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + c ^ 2 * d * x ^ 2) (q + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬c ^ 2 = 0 := by grind
  have hg2 : ¬q + 1 = 0 := by grind
  have hg3 : ¬c = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => d + c ^ 2 * d * v ^ 2) hd1.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).const_mul _).mul_const
    _).fun_neg).fun_add ((((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => d + c ^ 2 * d * v ^ 2) hd1.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (((hasDerivAt_fun_comp (f := fun v => c * v) (atc.arctan _ hbb.self_of_nhds)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _)).mul_const _)).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + c ^ 2 * d * t ^ 2) (q + 1) = P.pow (d + c ^ 2 * d * t ^ 2) q *
    (d + c ^ 2 * d * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbbi hd1 h1 hp1
  generalize P.pow (d + c ^ 2 * d * t ^ 2) (q + 1) = W1 at *
  generalize P.pow (d + c ^ 2 * d * t ^ 2) q = W2 at *
  generalize I.arctan (c * t) = z1 at *
  have hfa1 : d + c ^ 2 * d * t ^ 2 = d * (1 + c ^ 2 * t ^ 2) := by ring
  have hfa2 : 1 + (c * t) ^ 2 = 1 + c ^ 2 * t ^ 2 := by ring
  simp only [hfa1, hfa2] at *
  generalize hzW : 1 + c ^ 2 * t ^ 2 = zW at *
  generalize hw1 : (q + 1) ^ 2 = w1 at *
  generalize hw2 : q + 1 = w2 at *
  field_simp
  subst hw1 hw2
  grind

theorem rubi05_03_04Rule071XSquaredTimesQuadraticBinomialPowerTimesLinearInArctanReductionListCopyNondegenerate_holds_real : rubi05_03_04Rule071XSquaredTimesQuadraticBinomialPowerTimesLinearInArctanReductionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi05_03_04Rule071XSquaredTimesQuadraticBinomialPowerTimesLinearInArctanReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real ArctanDerivativeLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

/-- 5.3.4 #67: lowering `m` by 2 and raising `q` by 1. -/
theorem rubi05_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (atc : ArctanDerivativeLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanReductionNondegenerate.conditions
      rubi05_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanReductionNondegenerate.body rubi05_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanReductionNondegenerate.result
      rubi05_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi05_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨he1, he2, hl1, ⟨hn1, hn2⟩, hn3⟩ := hcs
  subst he1
  have hl1 := ord.2 _ hl1
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (c * x) ^ 2 = 0 ∨ P.powDefined (1 + (c * x) ^ 2) (-1) :=
    hbc.mono fun x h => Or.inl (atc.ne _ h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbci0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbci.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + c ^ 2 * d * x ^ 2) (q + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hg1 : ¬c ^ 2 = 0 := by grind
  have hg2 : ¬m = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => f * v) hba.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => d + c ^ 2 * d * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_add
    ((((((K.hasDerivAt_comp_div (f := fun v => f * v) hd3.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => d + c ^ 2 * d * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (((hasDerivAt_fun_comp (f := fun v => c * v) (atc.arctan _ hbc.self_of_nhds)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _)).mul_const _).fun_neg)).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (d + c ^ 2 * d * t ^ 2) (q + 1) = P.pow (d + c ^ 2 * d * t ^ 2) q *
    (d + c ^ 2 * d * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (f * t) (m + (-1)) = P.pow (f * t) m / (f * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp3 : P.pow (f * t) (m + (-2)) = P.pow (f * t) m / (f * t) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hbci hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (d + c ^ 2 * d * t ^ 2) (q + 1) = W1 at *
  generalize P.pow (d + c ^ 2 * d * t ^ 2) q = W2 at *
  generalize P.pow (f * t) (m + (-1)) = W3 at *
  generalize P.pow (f * t) (m + (-2)) = W4 at *
  generalize I.arctan (c * t) = z1 at *
  generalize P.pow (f * t) m = W5 at *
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
  field_simp
  grind

theorem rubi05_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanReductionNondegenerate_holds_real : rubi05_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanReductionNondegenerate.HoldsForAllExponents .real :=
  rubi05_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real ArctanDerivativeLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

/-- 5.3.4 #69: splitting into two integrals. -/
theorem rubi05_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (atc : ArctanDerivativeLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate.conditions
      rubi05_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate.body rubi05_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate.result
      rubi05_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi05_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨he1, he2, hl1, hl2, ⟨hn1, hn2⟩, hn3⟩ := hcs
  subst he1
  have hl1 := ord.2 _ hl1
  have hl2 := ord.1 _ hl2
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (c * x) ^ 2 = 0 ∨ P.powDefined (1 + (c * x) ^ 2) (-1) :=
    hbc.mono fun x h => Or.inl (atc.ne _ h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbci0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbci.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.arctan (c * x)) (p + (-2)) :=
    hbd.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (d + c ^ 2 * d * x ^ 2) (q + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd4 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.arctan (c * x)) (p + (-1)) :=
    hbd.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd5 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hg1 : ¬c ^ 2 = 0 := by grind
  have hg2 : ¬m = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((((((((K.hasDerivAt_comp_div (f := fun v => f * v) hba.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => d + c ^ 2 * d * v ^ 2) hd3.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.arctan (c * v)) hd4.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * v) (atc.arctan _ hbc.self_of_nhds)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).mul_const _).fun_add
    ((((((K.hasDerivAt_comp_div (f := fun v => f * v) hd5.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => d + c ^ 2 * d * v ^ 2) hd3.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.arctan (c * v)) hbd.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * v) (atc.arctan _ hbc.self_of_nhds)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).mul_const _).fun_neg)).fun_add
    ((h1.const_mul _).fun_neg)).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.arctan (c * t)) (p + (-1)) = P.pow (a + b * I.arctan (c * t)) p /
    (a + b * I.arctan (c * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbd0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbd0)).symm
  have hp2 : P.pow (a + b * I.arctan (c * t)) (p + (-2)) = P.pow (a + b * I.arctan (c * t)) p /
    (a + b * I.arctan (c * t)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbd0 p (p + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbd0)).symm
  have hp3 : P.pow (d + c ^ 2 * d * t ^ 2) (q + 1) = P.pow (d + c ^ 2 * d * t ^ 2) q *
    (d + c ^ 2 * d * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp4 : P.pow (f * t) (m + (-1)) = P.pow (f * t) m / (f * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp5 : P.pow (f * t) (m + (-2)) = P.pow (f * t) m / (f * t) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2, hp3, hp4, hp5]
  clear hba hbb hbc hbd hbci hd1 hd2 hd3 hd4 hd5 h1 h2 hp1 hp2 hp3 hp4 hp5
  generalize P.pow (a + b * I.arctan (c * t)) (p + (-1)) = W1 at *
  generalize P.pow (a + b * I.arctan (c * t)) (p + (-2)) = W2 at *
  generalize P.pow (d + c ^ 2 * d * t ^ 2) (q + 1) = W3 at *
  generalize P.pow (a + b * I.arctan (c * t)) p = W4 at *
  generalize P.pow (d + c ^ 2 * d * t ^ 2) q = W5 at *
  generalize P.pow (f * t) (m + (-1)) = W6 at *
  generalize P.pow (f * t) (m + (-2)) = W7 at *
  generalize I.arctan (c * t) = z1 at *
  generalize P.pow (f * t) m = W8 at *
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
  field_simp
  subst hz4
  grind

theorem rubi05_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate_holds_real : rubi05_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi05_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real ArctanDerivativeLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

/-- 5.3.4 #72: raising `q` by 1. -/
theorem rubi05_03_04Rule072XSquaredTimesQuadraticBinomialPowerTimesLinearInArccotReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (atc : ArctanDerivativeLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule072XSquaredTimesQuadraticBinomialPowerTimesLinearInArccotReduction.conditions
      rubi05_03_04Rule072XSquaredTimesQuadraticBinomialPowerTimesLinearInArccotReduction.body rubi05_03_04Rule072XSquaredTimesQuadraticBinomialPowerTimesLinearInArccotReduction.result
      rubi05_03_04Rule072XSquaredTimesQuadraticBinomialPowerTimesLinearInArccotReduction.integrals := by
  intro env hcs t hF
  simp [rubi05_03_04Rule072XSquaredTimesQuadraticBinomialPowerTimesLinearInArccotReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e3 (x : 𝕜) : P.pow x 3 = x ^ 3 := by exact_mod_cast K.pow_int x 3
  simp only [e3] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨he1, hl1, hn1⟩ := hcs
  subst he1
  have hl1 := ord.2 _ hl1
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (c * x)⁻¹ ^ 2 = 0 ∨ P.powDefined (1 + (c * x)⁻¹ ^ 2) (-1) :=
    hbc.mono fun x h => Or.inl (atc.ne _ h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  obtain ⟨hbba0, hbbb0⟩ :=
    hbb.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbci0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbci.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + c ^ 2 * d * x ^ 2) (q + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬(c) ^ 3 = 0 := by grind
  have hg2 : ¬d = 0 := by grind
  have hg3 : ¬(q + 1) ^ 2 = 0 := by grind
  have hg4 : ¬c ^ 2 = 0 := by grind
  have hg5 : ¬q + 1 = 0 := by grind
  have hg6 : ¬c = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => d + c ^ 2 * d * v ^ 2) hd1.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).const_mul _).mul_const _).fun_add
    ((((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp_div (f := fun v => d + c ^ 2 * d * v ^ 2)
    hd1.self_of_nhds ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (((hasDerivAt_fun_comp (f := fun v => (c * v)⁻¹) (atc.arctan _ hbc.self_of_nhds)
    (((hasDerivAt_id' t).const_mul _).fun_inv (by grind))).const_mul _).const_add _)).mul_const
    _)).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + c ^ 2 * d * t ^ 2) (q + 1) = P.pow (d + c ^ 2 * d * t ^ 2) q *
    (d + c ^ 2 * d * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hbci hd1 h1 hp1
  generalize P.pow (d + c ^ 2 * d * t ^ 2) (q + 1) = W1 at *
  generalize P.pow (d + c ^ 2 * d * t ^ 2) q = W2 at *
  generalize I.arctan ((c * t)⁻¹) = z1 at *
  have hfa1 : 1 + (c * t)⁻¹ ^ 2 = (1 + c ^ 2 * t ^ 2) * ((c * t) ^ 2)⁻¹ := by field_simp <;> ring
  have hfa2 : d + c ^ 2 * d * t ^ 2 = d * (1 + c ^ 2 * t ^ 2) := by ring
  simp only [hfa1, hfa2] at *
  have hzW0 : 1 + c ^ 2 * t ^ 2 ≠ 0 := left_ne_zero_of_mul hbci0
  generalize hzW : 1 + c ^ 2 * t ^ 2 = zW at *
  generalize hw1 : (q + 1) ^ 2 = w1 at *
  generalize hw2 : q + 1 = w2 at *
  field_simp
  subst hw1 hw2
  grind

/-- 5.3.4 #76: lowering `m` by 2 and raising `q` by 1. -/
theorem rubi05_03_04Rule076XPowerTimesQuadraticBinomialPowerTimesLinearInArccotReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (atc : ArctanDerivativeLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule076XPowerTimesQuadraticBinomialPowerTimesLinearInArccotReduction.conditions
      rubi05_03_04Rule076XPowerTimesQuadraticBinomialPowerTimesLinearInArccotReduction.body rubi05_03_04Rule076XPowerTimesQuadraticBinomialPowerTimesLinearInArccotReduction.result
      rubi05_03_04Rule076XPowerTimesQuadraticBinomialPowerTimesLinearInArccotReduction.integrals := by
  intro env hcs t hF
  simp [rubi05_03_04Rule076XPowerTimesQuadraticBinomialPowerTimesLinearInArccotReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨he1, he2, hl1⟩ := hcs
  subst he1
  have hl1 := ord.2 _ hl1
  have hbdi : ∀ᶠ x in 𝓝 t, ¬1 + (c * x)⁻¹ ^ 2 = 0 ∨ P.powDefined (1 + (c * x)⁻¹ ^ 2) (-1) :=
    hbd.mono fun x h => Or.inl (atc.ne _ h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  obtain ⟨hbca0, hbcb0⟩ :=
    hbc.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbdi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbdi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + c ^ 2 * d * x ^ 2) (q + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hg1 : ¬c = 0 := by grind
  have hg2 : ¬d = 0 := by grind
  have hg3 : ¬m ^ 2 = 0 := by grind
  have hg4 : ¬c ^ 2 = 0 := by grind
  have hg5 : ¬m = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((K.hasDerivAt_comp_div (f := fun v => f * v) hba.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => d + c ^ 2 * d * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_neg).fun_add
    ((((((K.hasDerivAt_comp_div (f := fun v => f * v) hd3.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => d + c ^ 2 * d * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (((hasDerivAt_fun_comp (f := fun v => (c * v)⁻¹) (atc.arctan _ hbd.self_of_nhds)
    (((hasDerivAt_id' t).const_mul _).fun_inv (by grind))).const_mul _).const_add _)).mul_const
    _).fun_neg)).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (d + c ^ 2 * d * t ^ 2) (q + 1) = P.pow (d + c ^ 2 * d * t ^ 2) q *
    (d + c ^ 2 * d * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (f * t) (m + (-1)) = P.pow (f * t) m / (f * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp3 : P.pow (f * t) (m + (-2)) = P.pow (f * t) m / (f * t) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hbd hbdi hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (d + c ^ 2 * d * t ^ 2) (q + 1) = W1 at *
  generalize P.pow (d + c ^ 2 * d * t ^ 2) q = W2 at *
  generalize P.pow (f * t) (m + (-1)) = W3 at *
  generalize P.pow (f * t) (m + (-2)) = W4 at *
  generalize I.arctan ((c * t)⁻¹) = z1 at *
  generalize P.pow (f * t) m = W5 at *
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
  field_simp
  grind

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

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi05_03_04Rule059XTimesPowerOfLinearInArctanOverQuadraticBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ac : ArctanDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule059XTimesPowerOfLinearInArctanOverQuadraticBinomialReduction.conditions rubi05_03_04Rule059XTimesPowerOfLinearInArctanOverQuadraticBinomialReduction.body rubi05_03_04Rule059XTimesPowerOfLinearInArctanOverQuadraticBinomialReduction.result rubi05_03_04Rule059XTimesPowerOfLinearInArctanOverQuadraticBinomialReduction.integrals := by
  refine L.reduction_holds (derivative% rubi05_03_04Rule059XTimesPowerOfLinearInArctanOverQuadraticBinomialReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi05_03_04Rule059XTimesPowerOfLinearInArctanOverQuadraticBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  obtain ⟨rfl, -, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨⟨H7, H8⟩, H9⟩ := hF
  have hp1 := L.shift (v := a + b * I.arctan (c * x)) (e := p + 1) (r := P.pow (a + b
      * I.arctan (c * x)) p * (a + b * I.arctan (c * x))) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * I.arctan (c * x)) (e := p + 1 + -1) (r := P.pow (a + b
      * I.arctan (c * x)) p) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2]
  have hn1 : p + 1 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  have hn2 : b * c * d * (p + 1) ≠ 0 := by
    rw [show b * c * d * (p + 1) = b * c * d * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H2) (H3)) (H5)) (hn1)
  refine ⟨⟨H7, hp1.1⟩, ⟨⟨⟨⟨H7, hp1.1⟩, hn2⟩, hn2⟩, fun _ => FunctionHasDerivativeAt.arctan ac H7 rfl⟩, ?_⟩
  have hx1 : 1 + (c * x) ^ 2 ≠ 0 := (ac.ne _ H7)
  have hn3 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.arctan (c * x) = X1 at *
  generalize P.pow (a + b * X1) p = X2 at *
  generalize eD1 : 1 + (c * x) ^ 2 = D1 at *
  generalize eD2 : p + 1 = D2 at *
  generalize eD3 : d + c ^ 2 * d * x ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi05_03_04Rule059XTimesPowerOfLinearInArctanOverQuadraticBinomialReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule059XTimesPowerOfLinearInArctanOverQuadraticBinomialReduction.heads rubi05_03_04Rule059XTimesPowerOfLinearInArctanOverQuadraticBinomialReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule059XTimesPowerOfLinearInArctanOverQuadraticBinomialReduction.heads], fun E _ =>
    rubi05_03_04Rule059XTimesPowerOfLinearInArctanOverQuadraticBinomialReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi05_03_04Rule059XTimesPowerOfLinearInArctanOverQuadraticBinomialReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule059XTimesPowerOfLinearInArctanOverQuadraticBinomialReduction.heads rubi05_03_04Rule059XTimesPowerOfLinearInArctanOverQuadraticBinomialReduction .complex :=
  holdsForAllExponentsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule059XTimesPowerOfLinearInArctanOverQuadraticBinomialReduction.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi05_03_04Rule059XTimesPowerOfLinearInArctanOverQuadraticBinomialReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (ArctanDerivativeLaws.complex_away_from_log_cut E)

theorem rubi05_03_04Rule060XTimesPowerOfLinearInArccotOverQuadraticBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ac : ArctanDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule060XTimesPowerOfLinearInArccotOverQuadraticBinomialReduction.conditions rubi05_03_04Rule060XTimesPowerOfLinearInArccotOverQuadraticBinomialReduction.body rubi05_03_04Rule060XTimesPowerOfLinearInArccotOverQuadraticBinomialReduction.result rubi05_03_04Rule060XTimesPowerOfLinearInArccotOverQuadraticBinomialReduction.integrals := by
  refine L.reduction_holds (derivative% rubi05_03_04Rule060XTimesPowerOfLinearInArccotOverQuadraticBinomialReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi05_03_04Rule060XTimesPowerOfLinearInArccotOverQuadraticBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  obtain ⟨rfl, -, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨⟨⟨H7, H8⟩, H9⟩, H10⟩ := hF
  have hp1 := L.shift (v := a + b * I.arctan (c * x)⁻¹) (e := p + 1) (r := P.pow (a + b
      * I.arctan (c * x)⁻¹) p * (a + b * I.arctan (c * x)⁻¹)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * I.arctan (c * x)⁻¹) (e := p + 1 + -1) (r := P.pow (a + b
      * I.arctan (c * x)⁻¹) p) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2]
  have hn1 : p + 1 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  have hn2 : b * c * d * (p + 1) ≠ 0 := by
    rw [show b * c * d * (p + 1) = b * c * d * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H2) (H3)) (H5)) (hn1)
  refine ⟨⟨⟨H7, H8⟩, hp1.1⟩, ⟨⟨⟨⟨⟨H7, H8⟩, hp1.1⟩, hn2⟩, hn2⟩, fun _ => FunctionHasDerivativeAt.arctan ac H8 rfl⟩,
      ?_⟩
  have hn3 : x ≠ 0 := fun h => H7 (by linear_combination c * h)
  have hx1 : 1 + (c * x)⁻¹ ^ 2 ≠ 0 := (ac.ne _ H8)
  have hn4 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.arctan (c * x)⁻¹ = X1 at *
  generalize P.pow (a + b * X1) p = X2 at *
  generalize eD1 : 1 + (c * x)⁻¹ ^ 2 = D1 at *
  generalize eD2 : p + 1 = D2 at *
  generalize eD3 : d + c ^ 2 * d * x ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi05_03_04Rule060XTimesPowerOfLinearInArccotOverQuadraticBinomialReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule060XTimesPowerOfLinearInArccotOverQuadraticBinomialReduction.heads rubi05_03_04Rule060XTimesPowerOfLinearInArccotOverQuadraticBinomialReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule060XTimesPowerOfLinearInArccotOverQuadraticBinomialReduction.heads], fun E _ =>
    rubi05_03_04Rule060XTimesPowerOfLinearInArccotOverQuadraticBinomialReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi05_03_04Rule060XTimesPowerOfLinearInArccotOverQuadraticBinomialReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule060XTimesPowerOfLinearInArccotOverQuadraticBinomialReduction.heads rubi05_03_04Rule060XTimesPowerOfLinearInArccotOverQuadraticBinomialReduction .complex :=
  holdsForAllExponentsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule060XTimesPowerOfLinearInArccotOverQuadraticBinomialReduction.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi05_03_04Rule060XTimesPowerOfLinearInArccotOverQuadraticBinomialReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (ArctanDerivativeLaws.complex_away_from_log_cut E)

theorem rubi05_03_04Rule063XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) (ac : ArctanDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule063XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialReduction.conditions rubi05_03_04Rule063XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialReduction.body rubi05_03_04Rule063XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialReduction.result rubi05_03_04Rule063XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialReduction.integrals := by
  refine L.reduction_holds (derivative% rubi05_03_04Rule063XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi05_03_04Rule063XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "p" = p,
      env "d" = d, env "e" = e at *
  obtain ⟨rfl, Ho1, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨⟨H7, H8, H9⟩, H10⟩ := hF
  have hp1 := L.shift (v := a + b * I.arctan (c * x)) (e := p + 1) (r := P.pow (a + b
      * I.arctan (c * x)) p * (a + b * I.arctan (c * x))) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := f * x) (e := m + -1) (r := P.pow (f * x) m * (f * x)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * I.arctan (c * x)) (e := p + 1 + -1) (r := P.pow (a + b
      * I.arctan (c * x)) p) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := f * x) (e := m + -1 * 1) (r := P.pow (f * x) m * (f
      * x)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn1 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : b * c * d * (p + 1) ≠ 0 := by
    rw [show b * c * d * (p + 1) = b * c * d * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H3) (H4)) (H5)) (hn1)
  refine ⟨⟨hp4.1, H8, hp1.1⟩, ⟨⟨⟨⟨H7, H8, hp1.1⟩, hn2⟩, hn2⟩, fun _ => FunctionHasDerivativeAt.arctan ac H8 rfl⟩,
      ?_⟩
  have hn3 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H7) (by linear_combination f * h)
  have hx1 : 1 + (c * x) ^ 2 ≠ 0 := (ac.ne _ H8)
  have hn4 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.arctan (c * x) = X1 at *
  generalize P.pow (f * x) m = X2 at *
  generalize P.pow (a + b * X1) p = X3 at *
  generalize eD1 : 1 + (c * x) ^ 2 = D1 at *
  generalize eD2 : p + 1 = D2 at *
  generalize eD3 : d + c ^ 2 * d * x ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi05_03_04Rule063XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule063XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialReduction.heads rubi05_03_04Rule063XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule063XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialReduction.heads], fun E _ =>
    rubi05_03_04Rule063XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (NatCombinationOfPositiveDifferencesNonzeroLaw.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi05_03_04Rule063XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule063XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialReduction.heads rubi05_03_04Rule063XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialReduction .complex :=
  holdsForAllExponentsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule063XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialReduction.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi05_03_04Rule063XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (NatCombinationOfPositiveDifferencesNonzeroLaw.complex_away_from_log_cut E) (ArctanDerivativeLaws.complex_away_from_log_cut E)

theorem rubi05_03_04Rule063XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialReductionListCopy_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I)
    (ac : ArctanDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule063XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialReductionListCopy.conditions rubi05_03_04Rule063XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialReductionListCopy.body
        rubi05_03_04Rule063XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialReductionListCopy.result rubi05_03_04Rule063XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialReductionListCopy.integrals := by
  refine L.reduction_holds (derivative% rubi05_03_04Rule063XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialReductionListCopy) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi05_03_04Rule063XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialReductionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "p" = p,
      env "d" = d, env "e" = e at *
  obtain ⟨rfl, Ho1, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨⟨H7, H8, H9⟩, H10⟩ := hF
  have hp1 := L.shift (v := a + b * I.arctan (c * x)) (e := p + 1) (r := P.pow (a + b
      * I.arctan (c * x)) p * (a + b * I.arctan (c * x))) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := f * x) (e := m + -1) (r := P.pow (f * x) m * (f * x)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * I.arctan (c * x)) (e := p + 1 + -1) (r := P.pow (a + b
      * I.arctan (c * x)) p) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := f * x) (e := m + -1 * 1) (r := P.pow (f * x) m * (f
      * x)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn1 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : b * c * d * (p + 1) ≠ 0 := by
    rw [show b * c * d * (p + 1) = b * c * d * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H3) (H4)) (H5)) (hn1)
  refine ⟨⟨hp4.1, H8, hp1.1⟩, ⟨⟨⟨⟨H7, H8, hp1.1⟩, hn2⟩, hn2⟩, fun _ => FunctionHasDerivativeAt.arctan ac H8 rfl⟩,
      ?_⟩
  have hn3 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H7) (by linear_combination f * h)
  have hx1 : 1 + (c * x) ^ 2 ≠ 0 := (ac.ne _ H8)
  have hn4 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.arctan (c * x) = X1 at *
  generalize P.pow (f * x) m = X2 at *
  generalize P.pow (a + b * X1) p = X3 at *
  generalize eD1 : 1 + (c * x) ^ 2 = D1 at *
  generalize eD2 : p + 1 = D2 at *
  generalize eD3 : d + c ^ 2 * d * x ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi05_03_04Rule063XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialReductionListCopy_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule063XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialReductionListCopy.heads rubi05_03_04Rule063XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialReductionListCopy .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule063XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialReductionListCopy.heads], fun E _ =>
    rubi05_03_04Rule063XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialReductionListCopy_holds_of_laws (InterpretationLaws.realWithHeads E) (NatCombinationOfPositiveDifferencesNonzeroLaw.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi05_03_04Rule063XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialReductionListCopy_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule063XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialReductionListCopy.heads rubi05_03_04Rule063XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialReductionListCopy .complex :=
  holdsForAllExponentsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule063XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialReductionListCopy.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ =>
      rubi05_03_04Rule063XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialReductionListCopy_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (NatCombinationOfPositiveDifferencesNonzeroLaw.complex_away_from_log_cut E) (ArctanDerivativeLaws.complex_away_from_log_cut E)

theorem rubi05_03_04Rule064XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) (ac : ArctanDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule064XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialReduction.conditions rubi05_03_04Rule064XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialReduction.body rubi05_03_04Rule064XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialReduction.result rubi05_03_04Rule064XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialReduction.integrals := by
  refine L.reduction_holds (derivative% rubi05_03_04Rule064XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi05_03_04Rule064XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "p" = p,
      env "d" = d, env "e" = e at *
  obtain ⟨rfl, Ho1, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨⟨H7, ⟨H8, H9⟩, H10⟩, H11⟩ := hF
  have hp1 := L.shift (v := a + b * I.arctan (c * x)⁻¹) (e := p + 1) (r := P.pow (a + b
      * I.arctan (c * x)⁻¹) p * (a + b * I.arctan (c * x)⁻¹)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := f * x) (e := m + -1) (r := P.pow (f * x) m * (f * x)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * I.arctan (c * x)⁻¹) (e := p + 1 + -1) (r := P.pow (a + b
      * I.arctan (c * x)⁻¹) p) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := f * x) (e := m + -1 * 1) (r := P.pow (f * x) m * (f
      * x)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn1 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : b * c * d * (p + 1) ≠ 0 := by
    rw [show b * c * d * (p + 1) = b * c * d * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H3) (H4)) (H5)) (hn1)
  refine ⟨⟨hp4.1, ⟨H8, H9⟩, hp1.1⟩, ⟨⟨⟨⟨H7, ⟨H8, H9⟩, hp1.1⟩, hn2⟩, hn2⟩,
      fun _ => FunctionHasDerivativeAt.arctan ac H9 rfl⟩, ?_⟩
  have hn3 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H7) (by linear_combination f * h)
  have hx1 : 1 + (c * x)⁻¹ ^ 2 ≠ 0 := (ac.ne _ H9)
  have hn4 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.arctan (c * x)⁻¹ = X1 at *
  generalize P.pow (f * x) m = X2 at *
  generalize P.pow (a + b * X1) p = X3 at *
  generalize eD1 : 1 + (c * x)⁻¹ ^ 2 = D1 at *
  generalize eD2 : p + 1 = D2 at *
  generalize eD3 : d + c ^ 2 * d * x ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi05_03_04Rule064XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule064XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialReduction.heads rubi05_03_04Rule064XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule064XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialReduction.heads], fun E _ =>
    rubi05_03_04Rule064XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (NatCombinationOfPositiveDifferencesNonzeroLaw.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi05_03_04Rule064XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule064XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialReduction.heads rubi05_03_04Rule064XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialReduction .complex :=
  holdsForAllExponentsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule064XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialReduction.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi05_03_04Rule064XPowerTimesPowerOfLinearInArccotOverQuadraticBinomialReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (NatCombinationOfPositiveDifferencesNonzeroLaw.complex_away_from_log_cut E) (ArctanDerivativeLaws.complex_away_from_log_cut E)

theorem rubi05_03_04Rule069XTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) (ac : ArctanDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule069XTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredReduction.conditions rubi05_03_04Rule069XTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredReduction.body rubi05_03_04Rule069XTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredReduction.result rubi05_03_04Rule069XTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredReduction.integrals := by
  refine L.reduction_holds (derivative% rubi05_03_04Rule069XTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi05_03_04Rule069XTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  obtain ⟨rfl, Ho1, H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨⟨H6, H7⟩, H8⟩ := hF
  have hp1 := L.shift (v := a + b * I.arctan (c * x)) (e := p + 1) (r := P.pow (a + b
      * I.arctan (c * x)) p * (a + b * I.arctan (c * x))) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * I.arctan (c * x)) (e := p + 2) (r := P.pow (a + b
      * I.arctan (c * x)) p * (a + b * I.arctan (c * x)) ^ 2) 1 2 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * I.arctan (c * x)) (e := p + 1 + -1) (r := P.pow (a + b
      * I.arctan (c * x)) p) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := a + b * I.arctan (c * x)) (e := p + 2 + -1) (r := P.pow (a + b
      * I.arctan (c * x)) p * (a + b * I.arctan (c * x))) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn1 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : c ^ 2 * x ^ 2 + 1 ≠ 0 := fun h => (ac.ne _ H6) (by linear_combination h)
  have hn3 : b * c * d * (p + 1) * (d + c ^ 2 * d * x ^ 2) ≠ 0 := by
    rw [show b * c * d * (p + 1) * (d + c ^ 2 * d * x ^ 2) = (p + 1) * b * c * d ^ 2 * (c ^ 2
        * x ^ 2 + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hn1) (H2)) (H3)) (pow_ne_zero _ H4))
        (hn2)
  have hn4 : p + 2 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  have hn5 : b ^ 2 * (c ^ 2 * d) * (p + 1) * (p + 2) * (d + c ^ 2 * d * x ^ 2) ≠ 0 := by
    rw [show b ^ 2 * (c ^ 2 * d) * (p + 1) * (p + 2) * (d + c ^ 2 * d * x ^ 2) = (p + 1)
        * (p + 2) * b ^ 2 * c ^ 2 * d ^ 2 * (c ^ 2 * x ^ 2 + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hn1) (hn4))
        (pow_ne_zero _ H2)) (pow_ne_zero _ H3)) (pow_ne_zero _ H4)) (hn2)
  have hn6 : b ^ 2 * (p + 1) * (p + 2) ≠ 0 := by
    rw [show b ^ 2 * (p + 1) * (p + 2) = (p + 1) * (p + 2) * b ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (hn1) (hn4)) (pow_ne_zero _ H2)
  refine ⟨⟨⟨H6, hp2.1⟩, H8⟩, ⟨⟨⟨⟨⟨H6, hp1.1⟩, hn3⟩, ⟨H6, hp2.1⟩, hn5⟩, hn6⟩,
      fun _ => FunctionHasDerivativeAt.arctan ac H6 rfl, fun _ => FunctionHasDerivativeAt.arctan ac H6 rfl⟩, ?_⟩
  have hx1 : 1 + (c * x) ^ 2 ≠ 0 := (ac.ne _ H6)
  have hn7 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn8 : d + c ^ 2 * d * x ^ 2 ≠ 0 := by
    rw [show d + c ^ 2 * d * x ^ 2 = d * (c ^ 2 * x ^ 2 + 1) by ring]
    exact mul_ne_zero (H4) (hn2)
  have hn9 : p + 2 ≠ 0 := fun h => hn4 (by linear_combination h)
  generalize I.arctan (c * x) = X1 at *
  generalize P.pow (a + b * X1) p = X2 at *
  generalize eD1 : 1 + (c * x) ^ 2 = D1 at *
  generalize eD2 : p + 1 = D2 at *
  generalize eD3 : d + c ^ 2 * d * x ^ 2 = D3 at *
  generalize eD4 : p + 2 = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  ring

theorem rubi05_03_04Rule069XTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule069XTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredReduction.heads rubi05_03_04Rule069XTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule069XTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredReduction.heads], fun E _ =>
    rubi05_03_04Rule069XTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (NatCombinationOfPositiveDifferencesNonzeroLaw.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi05_03_04Rule069XTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule069XTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredReduction.heads rubi05_03_04Rule069XTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredReduction .complex :=
  holdsForAllExponentsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule069XTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredReduction.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi05_03_04Rule069XTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (NatCombinationOfPositiveDifferencesNonzeroLaw.complex_away_from_log_cut E) (ArctanDerivativeLaws.complex_away_from_log_cut E)

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionListCopy_holds_complex_integer_exponents : rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionListCopy.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionListCopyNondegenerate) rfl []
    (by simp [rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionListCopy, rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionListCopyNondegenerate]) (by simp)
    rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionListCopyNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionListCopy_holds_real : rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionListCopy.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionListCopyNondegenerate) rfl []
    (by simp [rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionListCopy, rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionListCopyNondegenerate]) (by simp)
    rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionListCopyNondegenerate_holds_real

theorem OSR.Rubi.rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionListCopy_holds_real_integer_exponents : rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionListCopyNondegenerate) rfl []
    (by simp [rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionListCopy, rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionListCopyNondegenerate]) (by simp)
    rubi05_03_04Rule053XPowerTimesPowerOfLinearInArctanOverQuadraticBinomialExpansionListCopyNondegenerate_holds_real_integer_exponents

