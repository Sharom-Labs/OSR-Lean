module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_06.StatedRules007To078
public import OSR.Toolkit.IntegerPowerSteps
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.WeightedRecurrence
import Mathlib.Data.String.Basic
import OSR.Rubi.Chapter05.Section05_03_06.ProofsReciprocalPowers -- shake: keep (proof discovery)
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.SymbolicDerivative.IntervalBounds

@[expose] public section
noncomputable section

/-! # Rubi section 5.3.6: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.Toolkit
variable {K : Type} [NontriviallyNormedField K] [CharZero K]
open Lean.Parser.Tactic
local syntax "project" simpArgs (location)? : tactic
macro_rules
  | `(tactic| project [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

theorem rubi05_03_06Rule032FunctionTimesBinomialPowerTimesExpOfArctanRewriting_weightedRecurrenceStep (I : FieldInterpretation K) : WeightedRecurrenceStep I rubi05_03_06Rule032FunctionTimesBinomialPowerTimesExpOfArctanRewriting.conditions rubi05_03_06Rule032FunctionTimesBinomialPowerTimesExpOfArctanRewriting.body rubi05_03_06Rule032FunctionTimesBinomialPowerTimesExpOfArctanRewriting.integrals[0].2 _root_.OSR.Toolkit.dPowerP := by
  intro env gs x u src
  have two : I.toInt? (2:K)=some 2 := by simpa using I.toInt?_cast 2
  have neg : I.toInt? (-1:K)=some (-1) := by simpa using I.toInt?_cast (-1)
  have ig := gs rubi05_03_06Rule032FunctionTimesBinomialPowerTimesExpOfArctanRewriting.conditions[1] (by exact List.getElem_mem ..)
  obtain ⟨j,hj⟩ := ig.2
  change I.toInt? (env "p")=some j at hj
  have rel := gs rubi05_03_06Rule032FunctionTimesBinomialPowerTimesExpOfArctanRewriting.conditions[0] (by exact List.getElem_mem ..)
  project [rubi05_03_06Rule032FunctionTimesBinomialPowerTimesExpOfArctanRewriting,Condition.Holds,Defined,eval,two] at rel
  have dbl : I.toInt? (2*env "p")=some (2*j) := (I.toInt?_eq ..).2 (by rw [(I.toInt?_eq ..).1 hj];push_cast;ring)
  project [rubi05_03_06Rule032FunctionTimesBinomialPowerTimesExpOfArctanRewriting,_root_.OSR.Toolkit.dPowerP,assignmentWithUAndX,Defined,eval,two,neg,hj,dbl] at src ⊢
  have hx := src.1.1
  have eq : env "c" + env "d"*(x^2)⁻¹ = env "d"*(1 + env "a"^2*x^2)/(x^2) := by
    field_simp [hx]
    linear_combination x^2*rel
  have law := zpow_eq_mul_zpow_mul_inv_zpow _ _ _ _ j eq src.1.2
  have Uok := fun (h : j<0) => (law.1 h).2
  have Xok := zpow_ne_zero j hx
  have D := fun (h : j<0) => (law.1 h).1
  have X2 := zpow_ne_zero (2*j) hx
  have xx : (x^2)^j = x^(2*j) := by rw [zpow_mul]; norm_num
  rw [xx] at law
  refine ⟨D,?_,?_⟩
  · exact by have angle := src.2; grind
  · rw [law.2]
    ring

theorem rubi05_03_06Rule032FunctionTimesBinomialPowerTimesExpOfArctanRewriting_holds_real_integer_exponents : rubi05_03_06Rule032FunctionTimesBinomialPowerTimesExpOfArctanRewriting.Holds .real := scaled_rewriting_holds_of_weighted_recurrence (by decide) (rubi05_03_06Rule032FunctionTimesBinomialPowerTimesExpOfArctanRewriting_weightedRecurrenceStep .real)

theorem rubi05_03_06Rule032FunctionTimesBinomialPowerTimesExpOfArctanRewriting_holds_complex_integer_exponents : rubi05_03_06Rule032FunctionTimesBinomialPowerTimesExpOfArctanRewriting.Holds .complex := scaled_rewriting_holds_of_weighted_recurrence (by decide) (rubi05_03_06Rule032FunctionTimesBinomialPowerTimesExpOfArctanRewriting_weightedRecurrenceStep .complex)

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

end OSR.Rubi

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi05_03_06Rule042FunctionTimesExpOfArccotOfLinearRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_06Rule042FunctionTimesExpOfArccotOfLinearRewriting.conditions rubi05_03_06Rule042FunctionTimesExpOfArccotOfLinearRewriting.body rubi05_03_06Rule042FunctionTimesExpOfArccotOfLinearRewriting.result rubi05_03_06Rule042FunctionTimesExpOfArccotOfLinearRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi05_03_06Rule042FunctionTimesExpOfArccotOfLinearRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_zero] at hc hF ⊢
  generalize env "u" = u, env "n" = n, env "c" = c, env "a" = a, env "b" = b at *
  obtain ⟨H1, H2, H3, H4⟩ := hc
  obtain ⟨H5, H6⟩ := hF
  have ha1 : (a * c⁻¹ + b * x * c⁻¹)⁻¹ = c * (a + b * x)⁻¹ := by field_simp
  simp only [ha1]
  have hn1 : a * c⁻¹ + b * x * c⁻¹ ≠ 0 := by
    rw [show a * c⁻¹ + b * x * c⁻¹ = ((a + b * x)) / (c) by (field_simp)]
    exact div_ne_zero (H5) (H3)
  exact ⟨⟨⟨⟨H3, H3⟩, hn1⟩, H6⟩, trivial⟩

theorem rubi05_03_06Rule042FunctionTimesExpOfArccotOfLinearRewriting_holds_real : rubi05_03_06Rule042FunctionTimesExpOfArccotOfLinearRewriting.HoldsForAllExponents .real := rubi05_03_06Rule042FunctionTimesExpOfArccotOfLinearRewriting_holds_of_laws InterpretationLaws.real

theorem rubi05_03_06Rule042FunctionTimesExpOfArccotOfLinearRewriting_holds_off_all_cuts : rubi05_03_06Rule042FunctionTimesExpOfArccotOfLinearRewriting.HoldsOffAllCuts .complex := rubi05_03_06Rule042FunctionTimesExpOfArccotOfLinearRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi05_03_06Rule042FunctionTimesExpOfArccotOfLinearRewriting_holds_complex : rubi05_03_06Rule042FunctionTimesExpOfArccotOfLinearRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi05_03_06Rule042FunctionTimesExpOfArccotOfLinearRewriting_holds_off_all_cuts

end

end OSR.Rubi
