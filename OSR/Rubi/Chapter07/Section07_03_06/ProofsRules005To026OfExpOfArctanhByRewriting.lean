module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_06.StatedRules001To011OfExpOfArctanhTimesPowersOfLinear
public import OSR.Rubi.Chapter07.Section07_03_06.StatedRules013To037OfExpOfArctanhTimesPowersOfQuadraticBinomial
public import OSR.Toolkit.IntegerPowerSteps
public import OSR.Toolkit.LinearCombinationFunctions
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.WeightedRecurrence
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.Rubi.Chapter07.Section07_03_06.ProofsReciprocalPowers -- shake: keep (proof discovery)
import OSR.SymbolicDerivative.IntervalBounds
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.6: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology

theorem Section07_03_06.rewriting_holds_real_of_pointwise_eq {F H:Expr} {cs:List Condition}
    (point: ∀ (env:String→ℝ), (∀ g ∈ cs, g.Holds FieldInterpretation.real env) → ∀ w,
      let E := Function.update env "x" w
      Defined FieldInterpretation.real E F → Defined FieldInterpretation.real E H ∧ eval FieldInterpretation.real E F = eval FieldInterpretation.real E H) :
    ReductionHolds FieldInterpretation.real "x" cs F (.var "I1") [("I1",H)] := by
  intro env guards t source
  constructor
  · intro j hj; simp only [List.mem_singleton] at hj; subst j
    filter_upwards [source] with w hw using (point env guards w hw).1
  · intro Φ slopes
    refine ⟨Eventually.of_forall (fun _ => trivial),?_⟩
    rw [(point env guards t source.self_of_nhds).2]
    simpa [eval,assignmentWithIntegralValues] using slopes ("I1",H) (by simp)

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_zero
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem Section07_03_06.intValue_half_eq_sub_of_intValue_add_half {r n : ℝ} {p j : ℤ} (h : intValue? r=some p)
    (h' : intValue? (r+n*2⁻¹)=some j) : intValue? (n*2⁻¹)=some (j-p) := by
  apply (intValue?_eq_some_iff _ _).2
  push_cast
  linarith [(intValue?_eq_some_iff _ _).1 h,(intValue?_eq_some_iff _ _).1 h']

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_zero
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_inv_two_eq_none _root_.OSR.Toolkit.intValue_real_neg_half_eq_none _root_.OSR.Toolkit.intValue_real_inv_two_eq_none _root_.OSR.Toolkit.intValue_real_half_eq_none _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_zero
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
open OSR OSR.Calculus

def rubi07_03_06Rule009FunctionTimesBinomialPowerTimesExpOfArctanhRewritingNondegenerate : CalculusRule := {rubi07_03_06Rule009FunctionTimesBinomialPowerTimesExpOfArctanhRewriting with
  id := rubi07_03_06Rule009FunctionTimesBinomialPowerTimesExpOfArctanhRewriting.id ++ "Nondegenerate"
  conditions := [.eq (.app2 .add (.pow (.var "c") (.int (2))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "a") (.int (2)))) (.pow (.var "d") (.int (2))))) (.int (0)), .int (.var "p")] ++ [.ne (.var "d") (.int 0)]}

end

section
open OSR OSR.Calculus OSR.Toolkit
variable {K : Type} [NontriviallyNormedField K] [CharZero K]
open Lean.Parser.Tactic
local syntax "project" simpArgs (location)? : tactic
macro_rules
  | `(tactic| project [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

theorem rubi07_03_06Rule009FunctionTimesBinomialPowerTimesExpOfArctanhRewritingNondegenerate_weightedRecurrenceStep (I : FieldInterpretation K) : WeightedRecurrenceStep I rubi07_03_06Rule009FunctionTimesBinomialPowerTimesExpOfArctanhRewritingNondegenerate.conditions rubi07_03_06Rule009FunctionTimesBinomialPowerTimesExpOfArctanhRewritingNondegenerate.body rubi07_03_06Rule009FunctionTimesBinomialPowerTimesExpOfArctanhRewritingNondegenerate.integrals[0].2 _root_.OSR.Toolkit.dPowerP := by
  intro env gs x u src
  have two : I.toInt? (2:K)=some 2 := by simpa using I.toInt?_cast 2
  have neg : I.toInt? (-1:K)=some (-1) := by simpa using I.toInt?_cast (-1)
  have ig := gs rubi07_03_06Rule009FunctionTimesBinomialPowerTimesExpOfArctanhRewritingNondegenerate.conditions[1] (by exact List.getElem_mem ..)
  obtain ⟨j,hj⟩ := ig.2
  change I.toInt? (env "p")=some j at hj
  have hd := gs rubi07_03_06Rule009FunctionTimesBinomialPowerTimesExpOfArctanhRewritingNondegenerate.conditions[2] (by exact List.getElem_mem ..)
  project [rubi07_03_06Rule009FunctionTimesBinomialPowerTimesExpOfArctanhRewritingNondegenerate,rubi07_03_06Rule009FunctionTimesBinomialPowerTimesExpOfArctanhRewriting,Condition.Holds,Defined,eval] at hd
  project [rubi07_03_06Rule009FunctionTimesBinomialPowerTimesExpOfArctanhRewritingNondegenerate,rubi07_03_06Rule009FunctionTimesBinomialPowerTimesExpOfArctanhRewriting,_root_.OSR.Toolkit.dPowerP,assignmentWithUAndX,Defined,eval,two,neg,hj,hd] at src ⊢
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

theorem rubi07_03_06Rule009FunctionTimesBinomialPowerTimesExpOfArctanhRewritingNondegenerate_holds_real_integer_exponents : rubi07_03_06Rule009FunctionTimesBinomialPowerTimesExpOfArctanhRewritingNondegenerate.Holds .real := scaled_rewriting_holds_of_weighted_recurrence (by decide) (rubi07_03_06Rule009FunctionTimesBinomialPowerTimesExpOfArctanhRewritingNondegenerate_weightedRecurrenceStep .real)

theorem rubi07_03_06Rule009FunctionTimesBinomialPowerTimesExpOfArctanhRewritingNondegenerate_holds_complex_integer_exponents : rubi07_03_06Rule009FunctionTimesBinomialPowerTimesExpOfArctanhRewritingNondegenerate.Holds .complex := scaled_rewriting_holds_of_weighted_recurrence (by decide) (rubi07_03_06Rule009FunctionTimesBinomialPowerTimesExpOfArctanhRewritingNondegenerate_weightedRecurrenceStep .complex)

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K] [CharZero K]
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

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

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

end

section
open OSR.Toolkit
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

theorem rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : FieldInterpretation 𝕜}
    {P : PowerExtension I} (L : InverseFunctionLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting.conditions rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting.body rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting.result rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "u" = u, env "c" = c, env "d" = d, env "p" = p, env "n" = n, env "a" = a at *
  obtain ⟨⟨hx, hC⟩, hA⟩ := hF
  obtain ⟨h1, h2, h3, h4⟩ := L.exp_mul_arctanh n hA
  have e : 1 + -1 * a * x = 1 + -(a * x) := by ring
  rw [e]
  exact ⟨⟨⟨⟨hx, hC⟩, h1⟩, h2, h3⟩, by rw [h4]; ring⟩

theorem rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_real : rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting.HoldsForAllExponents .real := rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_of_laws InverseFunctionLawsNearPoint.real

theorem rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_off_all_cuts : rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting.HoldsOffAllCuts .complex := rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_of_laws InverseFunctionLawsNearPoint.complex

theorem rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_complex : rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi07_03_06Rule011FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi07_03_06Rule009FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_complex_integer_exponents : rubi07_03_06Rule009FunctionTimesBinomialPowerTimesExpOfArctanhRewriting.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi07_03_06Rule009FunctionTimesBinomialPowerTimesExpOfArctanhRewritingNondegenerate) rfl []
    (by simp [rubi07_03_06Rule009FunctionTimesBinomialPowerTimesExpOfArctanhRewriting, rubi07_03_06Rule009FunctionTimesBinomialPowerTimesExpOfArctanhRewritingNondegenerate]) (by simp)
    rubi07_03_06Rule009FunctionTimesBinomialPowerTimesExpOfArctanhRewritingNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi07_03_06Rule009FunctionTimesBinomialPowerTimesExpOfArctanhRewriting_holds_real_integer_exponents : rubi07_03_06Rule009FunctionTimesBinomialPowerTimesExpOfArctanhRewriting.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi07_03_06Rule009FunctionTimesBinomialPowerTimesExpOfArctanhRewritingNondegenerate) rfl []
    (by simp [rubi07_03_06Rule009FunctionTimesBinomialPowerTimesExpOfArctanhRewriting, rubi07_03_06Rule009FunctionTimesBinomialPowerTimesExpOfArctanhRewritingNondegenerate]) (by simp)
    rubi07_03_06Rule009FunctionTimesBinomialPowerTimesExpOfArctanhRewritingNondegenerate_holds_real_integer_exponents

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi07_03_06Rule006TwoLinearPowersTimesExpOfArctanhRewritingCopyFrom07_03_03_holds_of_laws [CharZero 𝕜] (L : InverseFunctionLawsNearPoint I P) [PowerOfConjugatesLaw I P] :
    ReductionHoldsForAllExponents I P "x" rubi07_03_06Rule006TwoLinearPowersTimesExpOfArctanhRewritingCopyFrom07_03_03.conditions rubi07_03_06Rule006TwoLinearPowersTimesExpOfArctanhRewritingCopyFrom07_03_03.body rubi07_03_06Rule006TwoLinearPowersTimesExpOfArctanhRewritingCopyFrom07_03_03.result rubi07_03_06Rule006TwoLinearPowersTimesExpOfArctanhRewritingCopyFrom07_03_03.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_06Rule006TwoLinearPowersTimesExpOfArctanhRewritingCopyFrom07_03_03, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "c" = c, env "d" = d, env "p" = p,
      env "n" = n, env "a" = a at *
  obtain ⟨hq, ⟨k, hk⟩, -, -, -, -, hc0, -⟩ := hc
  obtain ⟨⟨h1, h2⟩, h3⟩ := hF
  obtain rfl : n = ((2 * k + 1 : ℤ) : 𝕜) := by push_cast; linear_combination 2 * hk
  have hv := L.pow.ne_zero _ _ h2
  obtain ⟨d1, d2, d3, h4⟩ := L.exp_mul_arctanh ((2 * k + 1 : ℤ) : 𝕜) h3
  have h11 : I.lt 0 (1 : 𝕜) := by simpa using L.lt_nat 1 one_ne_zero
  have h12 := L.conj (1 + a * x) (1 + -(a * x)) 1 1 (((2 * k + 1 : ℤ) : 𝕜) * 2⁻¹)
    (.inr ⟨h11, h11⟩) (by ring)
  have h13 := h12.1.2 ⟨d1, d2⟩
  have h14 : c + d * x = c * (1 + -(a * x)) := by linear_combination x * hq
  have h15 : 1 + -(a * x) ≠ 0 := fun h => hv (by rw [h14, h, mul_zero])
  have p1 := L.shift (e := p + -1 * ((2 * k + 1 : ℤ) : 𝕜)) 1 (-(2 * k + 1)) h2 rfl
    (by push_cast; ring) rfl
  have p2 := L.pow_eq_of_zpow_eq (e := ((2 * k + 1 : ℤ) : 𝕜)) (2 * k + 1) hc0 rfl rfl
  have p3 := L.shift (e := ((2 * k + 1 : ℤ) : 𝕜)) 2 0 d2 rfl (by push_cast; ring) rfl
  have p4 := L.pow_eq_of_zpow_eq (e := ((2 * k + 1 : ℤ) : 𝕜)) (2 * k + 1) h15 rfl rfl
  have h16 := p4.2.symm.trans p3.2
  rw [show 1 + -1 * a ^ 2 * x ^ 2 = (1 + a * x) * (1 + -(a * x)) by ring, h12.2 h13, h4, p1.2, p2.2]
  refine ⟨⟨⟨h1, p1.1⟩, h13⟩, p2.1, ?_⟩
  have h17 : (c + d * x) ^ (-(2 * k + 1)) =
      (c ^ (2 * k + 1))⁻¹ * (P.pow (1 + -(a * x)) (((2 * k + 1 : ℤ) : 𝕜) * 2⁻¹) ^ 2)⁻¹ := by
    rw [h14, zpow_neg, mul_zpow, h16, zpow_zero, mul_one, mul_inv, zpow_ofNat]
  have h18 : c ^ (2 * k + 1) ≠ 0 := zpow_ne_zero _ hc0
  rw [h17, zpow_one]
  field_simp

theorem rubi07_03_06Rule006TwoLinearPowersTimesExpOfArctanhRewritingCopyFrom07_03_03_holds_real : rubi07_03_06Rule006TwoLinearPowersTimesExpOfArctanhRewritingCopyFrom07_03_03.HoldsForAllExponents .real := rubi07_03_06Rule006TwoLinearPowersTimesExpOfArctanhRewritingCopyFrom07_03_03_holds_of_laws InverseFunctionLawsNearPoint.real

theorem rubi07_03_06Rule006TwoLinearPowersTimesExpOfArctanhRewritingCopyFrom07_03_03_holds_complex : rubi07_03_06Rule006TwoLinearPowersTimesExpOfArctanhRewritingCopyFrom07_03_03.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi07_03_06Rule006TwoLinearPowersTimesExpOfArctanhRewritingCopyFrom07_03_03_holds_of_laws InverseFunctionLawsNearPoint.complex

theorem rubi07_03_06Rule006TwoLinearPowersTimesExpOfArctanhRewriting_holds_of_laws [CharZero 𝕜] (L : InverseFunctionLawsNearPoint I P) [PowerOfConjugatesLaw I P] :
    ReductionHoldsForAllExponents I P "x" rubi07_03_06Rule006TwoLinearPowersTimesExpOfArctanhRewriting.conditions rubi07_03_06Rule006TwoLinearPowersTimesExpOfArctanhRewriting.body rubi07_03_06Rule006TwoLinearPowersTimesExpOfArctanhRewriting.result rubi07_03_06Rule006TwoLinearPowersTimesExpOfArctanhRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_06Rule006TwoLinearPowersTimesExpOfArctanhRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "c" = c, env "d" = d, env "p" = p,
      env "n" = n, env "a" = a at *
  obtain ⟨hq, ⟨k, hk⟩, -, -, -, -, hc0, -⟩ := hc
  obtain ⟨⟨h1, h2⟩, h3⟩ := hF
  obtain rfl : n = ((2 * k + 1 : ℤ) : 𝕜) := by push_cast; linear_combination 2 * hk
  have hv := L.pow.ne_zero _ _ h2
  obtain ⟨d1, d2, d3, h4⟩ := L.exp_mul_arctanh ((2 * k + 1 : ℤ) : 𝕜) h3
  have h11 : I.lt 0 (1 : 𝕜) := by simpa using L.lt_nat 1 one_ne_zero
  have h12 := L.conj (1 + a * x) (1 + -(a * x)) 1 1 (((2 * k + 1 : ℤ) : 𝕜) * 2⁻¹)
    (.inr ⟨h11, h11⟩) (by ring)
  have h13 := h12.1.2 ⟨d1, d2⟩
  have h14 : c + d * x = c * (1 + -(a * x)) := by linear_combination x * hq
  have h15 : 1 + -(a * x) ≠ 0 := fun h => hv (by rw [h14, h, mul_zero])
  have p1 := L.shift (e := p + -1 * ((2 * k + 1 : ℤ) : 𝕜)) 1 (-(2 * k + 1)) h2 rfl
    (by push_cast; ring) rfl
  have p2 := L.pow_eq_of_zpow_eq (e := ((2 * k + 1 : ℤ) : 𝕜)) (2 * k + 1) hc0 rfl rfl
  have p3 := L.shift (e := ((2 * k + 1 : ℤ) : 𝕜)) 2 0 d2 rfl (by push_cast; ring) rfl
  have p4 := L.pow_eq_of_zpow_eq (e := ((2 * k + 1 : ℤ) : 𝕜)) (2 * k + 1) h15 rfl rfl
  have h16 := p4.2.symm.trans p3.2
  rw [show 1 + -1 * a ^ 2 * x ^ 2 = (1 + a * x) * (1 + -(a * x)) by ring, h12.2 h13, h4, p1.2, p2.2]
  refine ⟨⟨⟨h1, p1.1⟩, h13⟩, p2.1, ?_⟩
  have h17 : (c + d * x) ^ (-(2 * k + 1)) =
      (c ^ (2 * k + 1))⁻¹ * (P.pow (1 + -(a * x)) (((2 * k + 1 : ℤ) : 𝕜) * 2⁻¹) ^ 2)⁻¹ := by
    rw [h14, zpow_neg, mul_zpow, h16, zpow_zero, mul_one, mul_inv, zpow_ofNat]
  have h18 : c ^ (2 * k + 1) ≠ 0 := zpow_ne_zero _ hc0
  rw [h17, zpow_one]
  field_simp

theorem rubi07_03_06Rule006TwoLinearPowersTimesExpOfArctanhRewriting_holds_real : rubi07_03_06Rule006TwoLinearPowersTimesExpOfArctanhRewriting.HoldsForAllExponents .real := rubi07_03_06Rule006TwoLinearPowersTimesExpOfArctanhRewriting_holds_of_laws InverseFunctionLawsNearPoint.real

theorem rubi07_03_06Rule006TwoLinearPowersTimesExpOfArctanhRewriting_holds_complex : rubi07_03_06Rule006TwoLinearPowersTimesExpOfArctanhRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi07_03_06Rule006TwoLinearPowersTimesExpOfArctanhRewriting_holds_of_laws InverseFunctionLawsNearPoint.complex

theorem rubi07_03_06Rule007FunctionTimesLinearPowerTimesExpOfArctanhRewriting_holds_of_laws [CharZero 𝕜] (L : InverseFunctionLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_06Rule007FunctionTimesLinearPowerTimesExpOfArctanhRewriting.conditions rubi07_03_06Rule007FunctionTimesLinearPowerTimesExpOfArctanhRewriting.body rubi07_03_06Rule007FunctionTimesLinearPowerTimesExpOfArctanhRewriting.result rubi07_03_06Rule007FunctionTimesLinearPowerTimesExpOfArctanhRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_06Rule007FunctionTimesLinearPowerTimesExpOfArctanhRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "u" = u, env "c" = c, env "d" = d, env "p" = p, env "n" = n, env "a" = a at *
  obtain ⟨-, hc0, H1, H2, -⟩ := hc
  obtain ⟨h1, h2⟩ := hF
  obtain ⟨d1, d2, d3, h3⟩ := L.exp_mul_arctanh n h2
  rw [show c + d * x = c * (1 + d * x * c⁻¹) by field_simp] at h1 ⊢
  obtain ⟨e1, e2, e3⟩ := L.scale c _ p hc0 h1
  rw [show -1 * a * x = -(a * x) by ring, h3, e3]
  exact ⟨⟨⟨⟨H2, e2⟩, d1⟩, d2, d3⟩, e1, by ring⟩

theorem rubi07_03_06Rule007FunctionTimesLinearPowerTimesExpOfArctanhRewriting_holds_real : rubi07_03_06Rule007FunctionTimesLinearPowerTimesExpOfArctanhRewriting.HoldsForAllExponents .real := rubi07_03_06Rule007FunctionTimesLinearPowerTimesExpOfArctanhRewriting_holds_of_laws InverseFunctionLawsNearPoint.real

theorem rubi07_03_06Rule007FunctionTimesLinearPowerTimesExpOfArctanhRewriting_holds_off_all_cuts : rubi07_03_06Rule007FunctionTimesLinearPowerTimesExpOfArctanhRewriting.HoldsOffAllCuts .complex := rubi07_03_06Rule007FunctionTimesLinearPowerTimesExpOfArctanhRewriting_holds_of_laws InverseFunctionLawsNearPoint.complex

theorem rubi07_03_06Rule007FunctionTimesLinearPowerTimesExpOfArctanhRewriting_holds_complex : rubi07_03_06Rule007FunctionTimesLinearPowerTimesExpOfArctanhRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi07_03_06Rule007FunctionTimesLinearPowerTimesExpOfArctanhRewriting_holds_off_all_cuts

theorem rubi07_03_06Rule008FunctionTimesLinearPowerTimesExpOfArctanhRewriting_holds_of_laws [CharZero 𝕜] (L : InverseFunctionLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_06Rule008FunctionTimesLinearPowerTimesExpOfArctanhRewriting.conditions rubi07_03_06Rule008FunctionTimesLinearPowerTimesExpOfArctanhRewriting.body rubi07_03_06Rule008FunctionTimesLinearPowerTimesExpOfArctanhRewriting.result rubi07_03_06Rule008FunctionTimesLinearPowerTimesExpOfArctanhRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_06Rule008FunctionTimesLinearPowerTimesExpOfArctanhRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "u" = u, env "c" = c, env "d" = d, env "p" = p, env "n" = n, env "a" = a at *
  obtain ⟨h1, h2⟩ := hF
  obtain ⟨d1, d2, d3, h3⟩ := L.exp_mul_arctanh n h2
  rw [show -1 * a * x = -(a * x) by ring, h3]
  exact ⟨⟨⟨h1, d1⟩, d2, d3⟩, by ring⟩

theorem rubi07_03_06Rule008FunctionTimesLinearPowerTimesExpOfArctanhRewriting_holds_complex : rubi07_03_06Rule008FunctionTimesLinearPowerTimesExpOfArctanhRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi07_03_06Rule008FunctionTimesLinearPowerTimesExpOfArctanhRewriting_holds_of_laws InverseFunctionLawsNearPoint.complex

theorem rubi07_03_06Rule019QuadraticBinomialPowerTimesExpOfArctanhRewriting_holds_of_laws [CharZero 𝕜] (L : InverseFunctionLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_06Rule019QuadraticBinomialPowerTimesExpOfArctanhRewriting.conditions rubi07_03_06Rule019QuadraticBinomialPowerTimesExpOfArctanhRewriting.body rubi07_03_06Rule019QuadraticBinomialPowerTimesExpOfArctanhRewriting.result rubi07_03_06Rule019QuadraticBinomialPowerTimesExpOfArctanhRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_06Rule019QuadraticBinomialPowerTimesExpOfArctanhRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "p" = p, env "n" = n, env "a" = a at *
  obtain ⟨hq, -, -, ⟨k, hk⟩, -⟩ := hc
  obtain ⟨h1, h2⟩ := hF
  obtain rfl : n = 2 * (k : 𝕜) := by linear_combination 2 * hk
  obtain ⟨h3, h4, h5⟩ := L.exp_arctanh k h2
  have h6 : c + d * x ^ 2 = c * ((1 + a * x) * (1 + -(a * x))) := by
    linear_combination x ^ 2 * hq
  have hv := L.pow.ne_zero _ _ h1
  have hc0 : c ≠ 0 := fun h => hv (by rw [h6, h, zero_mul])
  have p1 := L.shift (e := p + -1 * (2 * (k : 𝕜)) * 2⁻¹) 1 (-k) h1 rfl (by push_cast; ring) rfl
  have p2 := L.pow_eq_of_zpow_eq (e := 2 * (k : 𝕜) * 2⁻¹) k hc0 (by ring) rfl
  have p3 := L.pow_eq_of_zpow_eq (e := 2 * (k : 𝕜)) (k + k) h3 (by push_cast; ring) rfl
  rw [h5, p1.2, p2.2, p3.2]
  refine ⟨⟨p1.1, p3.1⟩, p2.1, ?_⟩
  have h7 : c ^ k ≠ 0 := zpow_ne_zero k hc0
  have h8 : (1 + a * x) ^ k ≠ 0 := zpow_ne_zero k h3
  have h9 : (1 + -(a * x)) ^ k ≠ 0 := zpow_ne_zero k h4
  rw [zpow_neg, h6, mul_zpow, mul_zpow, mul_zpow, inv_zpow, zpow_add₀ h3, zpow_one]
  field_simp

theorem rubi07_03_06Rule019QuadraticBinomialPowerTimesExpOfArctanhRewriting_holds_complex : rubi07_03_06Rule019QuadraticBinomialPowerTimesExpOfArctanhRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi07_03_06Rule019QuadraticBinomialPowerTimesExpOfArctanhRewriting_holds_of_laws InverseFunctionLawsNearPoint.complex

theorem rubi07_03_06Rule020QuadraticBinomialPowerTimesExpOfArctanhRewriting_holds_of_laws [CharZero 𝕜] (L : InverseFunctionLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_06Rule020QuadraticBinomialPowerTimesExpOfArctanhRewriting.conditions rubi07_03_06Rule020QuadraticBinomialPowerTimesExpOfArctanhRewriting.body rubi07_03_06Rule020QuadraticBinomialPowerTimesExpOfArctanhRewriting.result rubi07_03_06Rule020QuadraticBinomialPowerTimesExpOfArctanhRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_06Rule020QuadraticBinomialPowerTimesExpOfArctanhRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "p" = p, env "n" = n, env "a" = a at *
  obtain ⟨hq, -, -, ⟨k, hk⟩, -⟩ := hc
  obtain ⟨h1, h2⟩ := hF
  obtain rfl : n = 2 * (k : 𝕜) := by linear_combination 2 * hk
  obtain ⟨h3, h4, h5⟩ := L.exp_arctanh k h2
  have h6 : c + d * x ^ 2 = c * ((1 + a * x) * (1 + -(a * x))) := by
    linear_combination x ^ 2 * hq
  have hv := L.pow.ne_zero _ _ h1
  have hc0 : c ≠ 0 := fun h => hv (by rw [h6, h, zero_mul])
  have p1 := L.shift (e := p + 2 * (k : 𝕜) * 2⁻¹) 1 k h1 rfl (by push_cast; ring) rfl
  have p2 := L.pow_eq_of_zpow_eq (e := 2 * (k : 𝕜) * 2⁻¹) k hc0 (by ring) rfl
  have p3 := L.pow_eq_of_zpow_eq (e := 2 * (k : 𝕜)) (k + k) h4 (by push_cast; ring) rfl
  have h7 : c ^ k ≠ 0 := zpow_ne_zero k hc0
  have h8 : (1 + a * x) ^ k ≠ 0 := zpow_ne_zero k h3
  have h9 : (1 + -(a * x)) ^ k ≠ 0 := zpow_ne_zero k h4
  rw [show 1 + -1 * a * x = 1 + -(a * x) by ring, h5, p1.2, p2.2, p3.2]
  refine ⟨⟨p1.1, p3.1, zpow_ne_zero _ h4⟩, ⟨p2.1, h7⟩, ?_⟩
  rw [h6, mul_zpow, mul_zpow, mul_zpow, inv_zpow, zpow_add₀ h4, zpow_one]
  field_simp

theorem rubi07_03_06Rule020QuadraticBinomialPowerTimesExpOfArctanhRewriting_holds_complex : rubi07_03_06Rule020QuadraticBinomialPowerTimesExpOfArctanhRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi07_03_06Rule020QuadraticBinomialPowerTimesExpOfArctanhRewriting_holds_of_laws InverseFunctionLawsNearPoint.complex

theorem rubi07_03_06Rule005LinearPowerTimesExpOfArctanhRewriting_holds_of_laws [CharZero 𝕜] (L : InverseFunctionLawsNearPoint I P) [PowerOfConjugatesLaw I P] :
    ReductionHoldsForAllExponents I P "x" rubi07_03_06Rule005LinearPowerTimesExpOfArctanhRewriting.conditions rubi07_03_06Rule005LinearPowerTimesExpOfArctanhRewriting.body rubi07_03_06Rule005LinearPowerTimesExpOfArctanhRewriting.result rubi07_03_06Rule005LinearPowerTimesExpOfArctanhRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_06Rule005LinearPowerTimesExpOfArctanhRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "p" = p, env "n" = n, env "a" = a at *
  obtain ⟨hq, ⟨k, hk⟩, -, hc0, -⟩ := hc
  obtain ⟨h2, h3⟩ := hF
  obtain rfl : n = ((2 * k + 1 : ℤ) : 𝕜) := by push_cast; linear_combination 2 * hk
  have hv := L.pow.ne_zero _ _ h2
  obtain ⟨d1, d2, d3, h4⟩ := L.exp_mul_arctanh ((2 * k + 1 : ℤ) : 𝕜) h3
  have h11 : I.lt 0 (1 : 𝕜) := by simpa using L.lt_nat 1 one_ne_zero
  have h12 := L.conj (1 + a * x) (1 + -(a * x)) 1 1 (((2 * k + 1 : ℤ) : 𝕜) * 2⁻¹)
    (.inr ⟨h11, h11⟩) (by ring)
  have h13 := h12.1.2 ⟨d1, d2⟩
  have h14 : c + d * x = c * (1 + -(a * x)) := by linear_combination x * hq
  have h15 : 1 + -(a * x) ≠ 0 := fun h => hv (by rw [h14, h, mul_zero])
  have p1 := L.shift (e := p + -1 * ((2 * k + 1 : ℤ) : 𝕜)) 1 (-(2 * k + 1)) h2 rfl
    (by push_cast; ring) rfl
  have p2 := L.pow_eq_of_zpow_eq (e := ((2 * k + 1 : ℤ) : 𝕜)) (2 * k + 1) hc0 rfl rfl
  have p3 := L.shift (e := ((2 * k + 1 : ℤ) : 𝕜)) 2 0 d2 rfl (by push_cast; ring) rfl
  have p4 := L.pow_eq_of_zpow_eq (e := ((2 * k + 1 : ℤ) : 𝕜)) (2 * k + 1) h15 rfl rfl
  have h16 := p4.2.symm.trans p3.2
  rw [show 1 + -1 * a ^ 2 * x ^ 2 = (1 + a * x) * (1 + -(a * x)) by ring, h12.2 h13, h4, p1.2, p2.2]
  refine ⟨⟨p1.1, h13⟩, p2.1, ?_⟩
  have h17 : (c + d * x) ^ (-(2 * k + 1)) =
      (c ^ (2 * k + 1))⁻¹ * (P.pow (1 + -(a * x)) (((2 * k + 1 : ℤ) : 𝕜) * 2⁻¹) ^ 2)⁻¹ := by
    rw [h14, zpow_neg, mul_zpow, h16, zpow_zero, mul_one, mul_inv, zpow_ofNat]
  have h18 : c ^ (2 * k + 1) ≠ 0 := zpow_ne_zero _ hc0
  rw [h17, zpow_one]
  field_simp

theorem rubi07_03_06Rule005LinearPowerTimesExpOfArctanhRewriting_holds_real : rubi07_03_06Rule005LinearPowerTimesExpOfArctanhRewriting.HoldsForAllExponents .real := rubi07_03_06Rule005LinearPowerTimesExpOfArctanhRewriting_holds_of_laws InverseFunctionLawsNearPoint.real

theorem rubi07_03_06Rule005LinearPowerTimesExpOfArctanhRewriting_holds_complex : rubi07_03_06Rule005LinearPowerTimesExpOfArctanhRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi07_03_06Rule005LinearPowerTimesExpOfArctanhRewriting_holds_of_laws InverseFunctionLawsNearPoint.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi07_03_06Rule014QuadraticBinomialPowerTimesExpOfArctanhReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_06Rule014QuadraticBinomialPowerTimesExpOfArctanhReduction.conditions rubi07_03_06Rule014QuadraticBinomialPowerTimesExpOfArctanhReduction.body
        rubi07_03_06Rule014QuadraticBinomialPowerTimesExpOfArctanhReduction.result rubi07_03_06Rule014QuadraticBinomialPowerTimesExpOfArctanhReduction.integrals := by
  refine L.reduction_holds (derivative% rubi07_03_06Rule014QuadraticBinomialPowerTimesExpOfArctanhReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_06Rule014QuadraticBinomialPowerTimesExpOfArctanhReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "p" = p, env "n" = n, env "a" = a at *
  obtain ⟨hq1, Ho1, Ho2, H1, ⟨k1, hi1⟩, H2, H3, H4⟩ := hc
  obtain rfl : p = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain rfl : d = -(a ^ 2 * c) := by linear_combination hq1
  obtain ⟨H5, H6⟩ := hF
  have hp1 := L.shift (v := c + (-(a ^ 2 * c))
      * x ^ 2) (e := (k1 : 𝕜) / 2 + 1) (r := P.pow (c + (-(a ^ 2 * c)) * x ^ 2) ((k1 : 𝕜) / 2)
      * (c + (-(a ^ 2 * c)) * x ^ 2)) 1 1 H5 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := c + (-(a ^ 2 * c))
      * x ^ 2) (e := (k1 : 𝕜) / 2 + 1 + -1) (r := P.pow (c + (-(a ^ 2 * c))
      * x ^ 2) ((k1 : 𝕜) / 2)) 1 0 H5 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2]
  refine ⟨⟨hp1.1, H6⟩, ⟨⟨⟨⟨hp1.1, H6⟩, mul_ne_zero (mul_ne_zero (H4) (H2)) (H1)⟩,
      mul_ne_zero (H2) (H1)⟩, fun _ => FunctionHasDerivativeAt.arctanh ic H6 rfl⟩, ?_⟩
  have hn1 : a * x - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H6)
      (by linear_combination (-(a * x) - 1) * h)
  have hn2 : a * x + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H6)
      (by linear_combination (-(a * x) + 1) * h)
  have hn3 : 1 + -(a * x) ^ 2 ≠ 0 := by
    rw [show 1 + -(a * x) ^ 2 = (-1) * (a * x - 1) * (a * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)
  generalize P.pow (c + (-(a ^ 2 * c)) * x ^ 2) ((k1 : 𝕜) / 2) = X1 at *
  generalize I.fn .arctanh (a * x) = X2 at *
  generalize I.exp (n * X2) = X3 at *
  generalize eD1 : 1 + -(a * x) ^ 2 = D1 at *
  generalize eD2 : n ^ 2 + -1 * 4 * ((k1 : 𝕜) / 2 + 1) ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi07_03_06Rule014QuadraticBinomialPowerTimesExpOfArctanhReduction_holds_real : rubi07_03_06Rule014QuadraticBinomialPowerTimesExpOfArctanhReduction.HoldsForAllExponents .real :=
    rubi07_03_06Rule014QuadraticBinomialPowerTimesExpOfArctanhReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi07_03_06Rule014QuadraticBinomialPowerTimesExpOfArctanhReduction_holds_complex : rubi07_03_06Rule014QuadraticBinomialPowerTimesExpOfArctanhReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi07_03_06Rule014QuadraticBinomialPowerTimesExpOfArctanhReduction_holds_of_laws InterpretationLaws.complex .complex

theorem rubi07_03_06Rule023XTimesQuadraticBinomialPowerTimesExpOfArctanhReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_06Rule023XTimesQuadraticBinomialPowerTimesExpOfArctanhReduction.conditions rubi07_03_06Rule023XTimesQuadraticBinomialPowerTimesExpOfArctanhReduction.body rubi07_03_06Rule023XTimesQuadraticBinomialPowerTimesExpOfArctanhReduction.result rubi07_03_06Rule023XTimesQuadraticBinomialPowerTimesExpOfArctanhReduction.integrals := by
  refine L.reduction_holds (derivative% rubi07_03_06Rule023XTimesQuadraticBinomialPowerTimesExpOfArctanhReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_06Rule023XTimesQuadraticBinomialPowerTimesExpOfArctanhReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "p" = p, env "n" = n, env "a" = a at *
  obtain ⟨hq1, Ho1, Ho2, ⟨k1, hi1⟩, H1, H2, H3⟩ := hc
  obtain rfl : p = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain rfl : d = -(a ^ 2 * c) := by linear_combination hq1
  obtain ⟨H4, H5⟩ := hF
  have hp1 := L.shift (v := c + (-(a ^ 2 * c))
      * x ^ 2) (e := (k1 : 𝕜) / 2 + 1) (r := P.pow (c + (-(a ^ 2 * c)) * x ^ 2) ((k1 : 𝕜) / 2)
      * (c + (-(a ^ 2 * c)) * x ^ 2)) 1 1 H4 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := c + (-(a ^ 2 * c))
      * x ^ 2) (e := (k1 : 𝕜) / 2 + 1 + -1) (r := P.pow (c + (-(a ^ 2 * c))
      * x ^ 2) ((k1 : 𝕜) / 2)) 1 0 H4 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2]
  have hn1 : (k1 : 𝕜) + 2 ≠ 0 := fun h => O.combination _ _ _ _ 1 1 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : 2 * (-(a ^ 2 * c)) * ((k1 : 𝕜) / 2 + 1) ≠ 0 := by
    rw [show 2 * (-(a ^ 2 * c)) * ((k1 : 𝕜) / 2 + 1) = (-1) * c * ((k1 : 𝕜) + 2)
        * a ^ 2 by (field_simp)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H1)) (hn1)) (pow_ne_zero _ H3)
  refine ⟨⟨H4, H5⟩, ⟨⟨⟨⟨hp1.1, H5⟩, hn2⟩, hn2⟩, fun _ => FunctionHasDerivativeAt.arctanh ic H5 rfl⟩, ?_⟩
  have hn3 : a * x - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H5)
      (by linear_combination (-(a * x) - 1) * h)
  have hn4 : a * x + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H5)
      (by linear_combination (-(a * x) + 1) * h)
  have hn5 : 1 + -(a * x) ^ 2 ≠ 0 := by
    rw [show 1 + -(a * x) ^ 2 = (-1) * (a * x - 1) * (a * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn3)) (hn4)
  have hn6 : (k1 : 𝕜) / 2 + 1 ≠ 0 := by
    rw [show (k1 : 𝕜) / 2 + 1 = (1 / 2) * ((k1 : 𝕜) + 2) by (field_simp)]
    exact mul_ne_zero (by norm_num) (hn1)
  generalize P.pow (c + (-(a ^ 2 * c)) * x ^ 2) ((k1 : 𝕜) / 2) = X1 at *
  generalize I.fn .arctanh (a * x) = X2 at *
  generalize I.exp (n * X2) = X3 at *
  generalize eD1 : 1 + -(a * x) ^ 2 = D1 at *
  generalize eD2 : (k1 : 𝕜) / 2 + 1 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi07_03_06Rule023XTimesQuadraticBinomialPowerTimesExpOfArctanhReduction_holds_real : rubi07_03_06Rule023XTimesQuadraticBinomialPowerTimesExpOfArctanhReduction.HoldsForAllExponents .real := rubi07_03_06Rule023XTimesQuadraticBinomialPowerTimesExpOfArctanhReduction_holds_of_laws InterpretationLaws.real .real .real

theorem rubi07_03_06Rule023XTimesQuadraticBinomialPowerTimesExpOfArctanhReduction_holds_complex : rubi07_03_06Rule023XTimesQuadraticBinomialPowerTimesExpOfArctanhReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi07_03_06Rule023XTimesQuadraticBinomialPowerTimesExpOfArctanhReduction_holds_of_laws InterpretationLaws.complex .complex .complex

theorem rubi07_03_06Rule026XSquaredTimesQuadraticBinomialPowerTimesExpOfArctanhReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_06Rule026XSquaredTimesQuadraticBinomialPowerTimesExpOfArctanhReduction.conditions rubi07_03_06Rule026XSquaredTimesQuadraticBinomialPowerTimesExpOfArctanhReduction.body rubi07_03_06Rule026XSquaredTimesQuadraticBinomialPowerTimesExpOfArctanhReduction.result rubi07_03_06Rule026XSquaredTimesQuadraticBinomialPowerTimesExpOfArctanhReduction.integrals := by
  refine L.reduction_holds (derivative% rubi07_03_06Rule026XSquaredTimesQuadraticBinomialPowerTimesExpOfArctanhReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_06Rule026XSquaredTimesQuadraticBinomialPowerTimesExpOfArctanhReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "p" = p, env "n" = n, env "a" = a at *
  obtain ⟨hq1, Ho1, Ho2, H1, ⟨k1, hi1⟩, H2, H3, H4⟩ := hc
  obtain rfl : p = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain rfl : d = -(a ^ 2 * c) := by linear_combination hq1
  obtain ⟨H5, H6⟩ := hF
  have hp1 := L.shift (v := c + (-(a ^ 2 * c))
      * x ^ 2) (e := (k1 : 𝕜) / 2 + 1) (r := P.pow (c + (-(a ^ 2 * c)) * x ^ 2) ((k1 : 𝕜) / 2)
      * (c + (-(a ^ 2 * c)) * x ^ 2)) 1 1 H5 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := c + (-(a ^ 2 * c))
      * x ^ 2) (e := (k1 : 𝕜) / 2 + 1 + -1) (r := P.pow (c + (-(a ^ 2 * c))
      * x ^ 2) ((k1 : 𝕜) / 2)) 1 0 H5 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2]
  refine ⟨⟨hp1.1, H6⟩, ⟨⟨⟨⟨hp1.1, H6⟩, mul_ne_zero (mul_ne_zero (H4) (H3)) (H1)⟩,
      mul_ne_zero (H3) (H1)⟩, fun _ => FunctionHasDerivativeAt.arctanh ic H6 rfl⟩, ?_⟩
  have hn1 : a * x - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H6)
      (by linear_combination (-(a * x) - 1) * h)
  have hn2 : a * x + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H6)
      (by linear_combination (-(a * x) + 1) * h)
  have hn3 : 1 + -(a * x) ^ 2 ≠ 0 := by
    rw [show 1 + -(a * x) ^ 2 = (-1) * (a * x - 1) * (a * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)
  generalize P.pow (c + (-(a ^ 2 * c)) * x ^ 2) ((k1 : 𝕜) / 2) = X1 at *
  generalize I.fn .arctanh (a * x) = X2 at *
  generalize I.exp (n * X2) = X3 at *
  generalize eD1 : 1 + -(a * x) ^ 2 = D1 at *
  generalize eD2 : n ^ 2 + -1 * 4 * ((k1 : 𝕜) / 2 + 1) ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi07_03_06Rule026XSquaredTimesQuadraticBinomialPowerTimesExpOfArctanhReduction_holds_real : rubi07_03_06Rule026XSquaredTimesQuadraticBinomialPowerTimesExpOfArctanhReduction.HoldsForAllExponents .real := rubi07_03_06Rule026XSquaredTimesQuadraticBinomialPowerTimesExpOfArctanhReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi07_03_06Rule026XSquaredTimesQuadraticBinomialPowerTimesExpOfArctanhReduction_holds_complex : rubi07_03_06Rule026XSquaredTimesQuadraticBinomialPowerTimesExpOfArctanhReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi07_03_06Rule026XSquaredTimesQuadraticBinomialPowerTimesExpOfArctanhReduction_holds_of_laws InterpretationLaws.complex .complex

end

end OSR.Rubi
