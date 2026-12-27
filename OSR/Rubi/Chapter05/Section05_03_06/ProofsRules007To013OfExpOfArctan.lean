module

public import OSR.Rubi.Chapter05.Section05_03_06.StatedRules007To078
public import OSR.Rubi.Chapter07.Section07_03_06.StatedRules001To011OfExpOfArctanhTimesPowersOfLinear
public import OSR.Toolkit.IntegerPowerSteps
public import OSR.Toolkit.WeightedRecurrence
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.IntegrationFindings
import OSR.Rubi.Chapter05.Section05_03_06.ProofsReciprocalPowers -- shake: keep (proof discovery)
import OSR.SymbolicDerivative.IntervalBounds
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 5.3.6: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus

def rubi05_03_06Rule007FunctionTimesBinomialPowerTimesExpOfArctanRewritingNondegenerate : CalculusRule := {rubi05_03_06Rule007FunctionTimesBinomialPowerTimesExpOfArctanRewriting with
  id := rubi05_03_06Rule007FunctionTimesBinomialPowerTimesExpOfArctanRewriting.id ++ "Nondegenerate"
  conditions := [.eq (.app2 .add (.pow (.var "c") (.int (2))) (.app2 .mul (.pow (.var "a") (.int (2))) (.pow (.var "d") (.int (2))))) (.int (0)), .int (.var "p")] ++ [.ne (.var "d") (.int 0),
    .ne (.var "u") (.int 0), .ne (.var "c") (.int 0), .ne (.var "p") (.int 0),
    .ne (.var "n") (.int 0), .ne (.var "a") (.int 0)]}

end

section
open OSR OSR.Calculus OSR.Toolkit
variable {K : Type} [NontriviallyNormedField K] [CharZero K]
open Lean.Parser.Tactic
local syntax "project" simpArgs (location)? : tactic
macro_rules
  | `(tactic| project [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

theorem rubi05_03_06Rule007FunctionTimesBinomialPowerTimesExpOfArctanRewritingNondegenerate_weightedRecurrenceStep (I : FieldInterpretation K) : WeightedRecurrenceStep I rubi05_03_06Rule007FunctionTimesBinomialPowerTimesExpOfArctanRewritingNondegenerate.conditions rubi05_03_06Rule007FunctionTimesBinomialPowerTimesExpOfArctanRewritingNondegenerate.body rubi05_03_06Rule007FunctionTimesBinomialPowerTimesExpOfArctanRewritingNondegenerate.integrals[0].2 _root_.OSR.Toolkit.dPowerP := by
  intro env gs x u src
  have two : I.toInt? (2:K)=some 2 := by simpa using I.toInt?_cast 2
  have neg : I.toInt? (-1:K)=some (-1) := by simpa using I.toInt?_cast (-1)
  have ig := gs rubi05_03_06Rule007FunctionTimesBinomialPowerTimesExpOfArctanRewritingNondegenerate.conditions[1] (by exact List.getElem_mem ..)
  obtain ⟨j,hj⟩ := ig.2
  change I.toInt? (env "p")=some j at hj
  have hd := gs rubi05_03_06Rule007FunctionTimesBinomialPowerTimesExpOfArctanRewritingNondegenerate.conditions[2] (by exact List.getElem_mem ..)
  project [rubi05_03_06Rule007FunctionTimesBinomialPowerTimesExpOfArctanRewritingNondegenerate,rubi05_03_06Rule007FunctionTimesBinomialPowerTimesExpOfArctanRewriting,Condition.Holds,Defined,eval] at hd
  project [rubi05_03_06Rule007FunctionTimesBinomialPowerTimesExpOfArctanRewritingNondegenerate,rubi05_03_06Rule007FunctionTimesBinomialPowerTimesExpOfArctanRewriting,_root_.OSR.Toolkit.dPowerP,assignmentWithUAndX,Defined,eval,two,neg,hj,hd] at src ⊢
  have hx := src.1.1
  have eq : env "c" + env "d"*x⁻¹ = env "d"*(1 + env "c"*x*(env "d")⁻¹)/x := by
    field_simp [hx,hd]
    ring
  have law := zpow_eq_mul_zpow_mul_inv_zpow _ _ _ _ j eq src.1.2
  have Uok := fun (h : j<0) => (law.1 h).2
  have Xok := zpow_ne_zero j hx
  constructor
  · exact by grind
  · rw [law.2]
    ring

theorem rubi05_03_06Rule007FunctionTimesBinomialPowerTimesExpOfArctanRewritingNondegenerate_holds_complex_integer_exponents : rubi05_03_06Rule007FunctionTimesBinomialPowerTimesExpOfArctanRewritingNondegenerate.Holds .complex := scaled_rewriting_holds_of_weighted_recurrence (by decide) (rubi05_03_06Rule007FunctionTimesBinomialPowerTimesExpOfArctanRewritingNondegenerate_weightedRecurrenceStep .complex)

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K] [CharZero K]

def Section05_03_06.sampleWithGivenD (scale : K) (s : String) : K :=
  if s="d" then scale else if s="p" ∨ s="u" then 1 else 0

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K] [CharZero K]
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem Section05_03_06.d_ne_zero_of_residual_defined (r : CalculusRule) (member : r=rubi05_03_06Rule007FunctionTimesBinomialPowerTimesExpOfArctanRewriting ∨ r=rubi07_03_06Rule009FunctionTimesBinomialPowerTimesExpOfArctanhRewriting) (I : FieldInterpretation K)
    (env : String → K) (x : K)
    (src : Defined I (Function.update env "x" x) r.integrals[0]!.2) : env "d"≠0 := by
  have neg : I.toInt? (-1:K)=some (-1) := by simpa using I.toInt?_cast (-1)
  intro z
  rcases member with h|h <;> subst r <;> simp [rubi05_03_06Rule007FunctionTimesBinomialPowerTimesExpOfArctanRewriting,rubi07_03_06Rule009FunctionTimesBinomialPowerTimesExpOfArctanhRewriting,Defined,eval,z,neg] at src

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi05_03_06Rule013ExpOfArctanOverQuadraticBinomialClosedForm with non-degeneracy conditions (numerically checked) -/
def rubi05_03_06Rule013ExpOfArctanOverQuadraticBinomialClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi05_03_06Rule013ExpOfArctanOverQuadraticBinomialClosedFormNondegenerate"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:13"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.app2 .mul (.var "a") (.var "x"))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .mul (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.app2 .mul (.var "a") (.var "x"))))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.var "n")) (.int (-1))))
  independent := ["a", "c", "d", "n"]
  conditions := [.eq (.var "d") (.app2 .mul (.pow (.var "a") (.int 2)) (.var "c")),
    .ne (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.var "n")) (.int 0)]
  priority := 12023
  description := "RUBI 5.3.6 #13"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:13" "5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent.m#13"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi05_03_06Rule013ExpOfArctanOverQuadraticBinomialClosedFormNondegenerate_holds_real_integer_exponents : rubi05_03_06Rule013ExpOfArctanOverQuadraticBinomialClosedFormNondegenerate.Holds .real := by
  show AntiderivativeHoldsUnderConditions FieldInterpretation.real "x" rubi05_03_06Rule013ExpOfArctanOverQuadraticBinomialClosedFormNondegenerate.conditions rubi05_03_06Rule013ExpOfArctanOverQuadraticBinomialClosedFormNondegenerate.body
    rubi05_03_06Rule013ExpOfArctanOverQuadraticBinomialClosedFormNondegenerate.result
  intro env hc t _
  have hW : env "a" * env "c" * env "n" ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.var "n")) (.int 0))
      (by simp [rubi05_03_06Rule013ExpOfArctanOverQuadraticBinomialClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hrel : env "d" = env "a" ^ 2 * env "c" := by
    have h := hc (.eq (.var "d") (.app2 .mul (.pow (.var "a") (.int 2)) (.var "c")))
      (by simp [rubi05_03_06Rule013ExpOfArctanOverQuadraticBinomialClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] using h
  have hW' := hW
  simp only [mul_ne_zero_iff] at hW'
  obtain ⟨⟨ha, hcz⟩, hn⟩ := hW'
  refine ⟨?_, ?_⟩
  · filter_upwards with w
    simp [rubi05_03_06Rule013ExpOfArctanOverQuadraticBinomialClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, ha, hcz, hn]
  · have hfun : (fun w => eval FieldInterpretation.real (Function.update env "x" w) rubi05_03_06Rule013ExpOfArctanOverQuadraticBinomialClosedFormNondegenerate.result) =
        fun w => Real.exp (env "n" * Real.arctan (env "a" * w)) *
          (env "a" * env "c" * env "n")⁻¹ := by
      funext w; simp [rubi05_03_06Rule013ExpOfArctanOverQuadraticBinomialClosedFormNondegenerate, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one]
    have hE : eval FieldInterpretation.real (Function.update env "x" t) rubi05_03_06Rule013ExpOfArctanOverQuadraticBinomialClosedFormNondegenerate.body =
        Real.exp (env "n" * Real.arctan (env "a" * t)) * (env "c" + env "d" * t ^ 2)⁻¹ := by
      simp [rubi05_03_06Rule013ExpOfArctanOverQuadraticBinomialClosedFormNondegenerate, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two]
    rw [hfun, hE]
    have hA := ((Real.hasDerivAt_arctan' _).comp t
      ((hasDerivAt_id' t).const_mul (env "a"))).const_mul (env "n")
    refine ((hA.exp).mul_const _).congr_deriv ?_
    have hpos : 0 < 1 + (env "a" * t) ^ 2 := by positivity
    rw [hrel]
    simp only [Function.comp_apply]
    field_simp

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi05_03_06Rule007FunctionTimesBinomialPowerTimesExpOfArctanRewriting_holds_complex_integer_exponents : rubi05_03_06Rule007FunctionTimesBinomialPowerTimesExpOfArctanRewriting.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi05_03_06Rule007FunctionTimesBinomialPowerTimesExpOfArctanRewritingNondegenerate) rfl []
    (by simp [rubi05_03_06Rule007FunctionTimesBinomialPowerTimesExpOfArctanRewriting, rubi05_03_06Rule007FunctionTimesBinomialPowerTimesExpOfArctanRewritingNondegenerate]) (by simp)
    rubi05_03_06Rule007FunctionTimesBinomialPowerTimesExpOfArctanRewritingNondegenerate_holds_complex_integer_exponents

