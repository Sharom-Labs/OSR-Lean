module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_01_06.StatedRules001To037
public import OSR.Toolkit.InverseSine
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.ReductionScale

@[expose] public section
noncomputable section

/-! # Rubi section 5.1.6: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_add_one _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_add_neg_one _root_.OSR.Toolkit.intValue_real_intCast _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_zero
open OSR.SymbolicDerivative OSR.Toolkit OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "ruleSimp" simpArgs (location)? : tactic
macro_rules
| `(tactic| ruleSimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
local macro "basicGuard" : tactic =>
  `(tactic| (repeat' apply And.intro) <;> first | assumption | omega | positivity | tauto | linarith | skip)

def rubi05_01_06Rule029PowerOfArccosOfXPowerOverXSubstitutionNondegenerate.sampleAssignment (key : String) : ℝ := if key="n" ∨ key="p" then 1 else 0

/-- `rubi05_01_06Rule029PowerOfArccosOfXPowerOverXSubstitutionNondegenerate`, stated through its shared definition. -/
def rubi05_01_06Rule029PowerOfArccosOfXPowerOverXSubstitutionNondegenerate : CalculusRule := rubi05_01_06Rule029PowerOfArccosOfXPowerOverXSubstitutionNondegenerateCopy

/-- counterexample: The source admits a = 0 while the residual is undefined. Add a ≠ 0. -/
theorem rubi05_01_06Rule029PowerOfArccosOfXPowerOverXSubstitutionNondegenerate_not_holds_real_integer_exponents : ¬ rubi05_01_06Rule029PowerOfArccosOfXPowerOverXSubstitutionNondegenerate.Holds .real := by
  show ¬ rubi05_01_06Rule029PowerOfArccosOfXPowerOverXSubstitutionNondegenerateCopy.Holds .real
  show ¬ SubstitutionHolds FieldInterpretation.real "x" rubi05_01_06Rule029PowerOfArccosOfXPowerOverXSubstitutionNondegenerateCopy.conditions rubi05_01_06Rule029PowerOfArccosOfXPowerOverXSubstitutionNondegenerateCopy.body rubi05_01_06Rule029PowerOfArccosOfXPowerOverXSubstitutionNondegenerateCopy.result rubi05_01_06Rule029PowerOfArccosOfXPowerOverXSubstitutionNondegenerateCopy.integrals rubi05_01_06Rule029PowerOfArccosOfXPowerOverXSubstitutionNondegenerateCopy.substs
  apply not_substitutionHolds_of_residual_integrand_undefined rubi05_01_06Rule029PowerOfArccosOfXPowerOverXSubstitutionNondegenerate.sampleAssignment (1:ℝ)
  · norm_num [rubi05_01_06Rule029PowerOfArccosOfXPowerOverXSubstitutionNondegenerateCopy, rubi05_01_06Rule029PowerOfArccosOfXPowerOverXSubstitutionNondegenerate.sampleAssignment, Condition.Holds, Defined, eval, FieldInterpretation.real]
  · filter_upwards [eventually_ne_nhds (by norm_num : (1:ℝ)≠0)] with w hw
    norm_num [rubi05_01_06Rule029PowerOfArccosOfXPowerOverXSubstitutionNondegenerateCopy, rubi05_01_06Rule029PowerOfArccosOfXPowerOverXSubstitutionNondegenerate.sampleAssignment, Defined, eval, FieldInterpretation.real, hw]
  · refine ⟨_,List.mem_cons_self,?_⟩
    norm_num [rubi05_01_06Rule029PowerOfArccosOfXPowerOverXSubstitutionNondegenerateCopy, rubi05_01_06Rule029PowerOfArccosOfXPowerOverXSubstitutionNondegenerate.sampleAssignment, substitutedValueAt, Defined, eval, FieldInterpretation.real, Real.cos_pi_div_two]

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_add_one _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_add_neg_one _root_.OSR.Toolkit.intValue_real_intCast
open OSR.SymbolicDerivative OSR.Toolkit OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "ruleSimp" simpArgs (location)? : tactic
macro_rules
| `(tactic| ruleSimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
local macro "finishField" : tactic => `(tactic| field_simp [*] <;> ring)
local macro "basicGuard" : tactic =>
  `(tactic| (repeat' apply And.intro) <;> first | assumption | omega | positivity | tauto | linarith | skip)

/-- Preserve the original transform; exclude the constant argument that maps to a pole of tan. -/
def rubi05_01_06Rule029PowerOfArccosOfXPowerOverXSubstitutionNondegenerateCorrectedTemplate : CalculusRule := { rubi05_01_06Rule029PowerOfArccosOfXPowerOverXSubstitutionNondegenerateCopy with
  conditions := .ne (.var "a") (.int 0) :: rubi05_01_06Rule029PowerOfArccosOfXPowerOverXSubstitutionNondegenerateCopy.conditions }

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
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi05_01_06Rule026PowerOfLinearInArcsinOfQuadraticBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_06Rule026PowerOfLinearInArcsinOfQuadraticBinomialReduction.conditions (undefinedAtZerosOf rubi05_01_06Rule026PowerOfLinearInArcsinOfQuadraticBinomialReduction.body rubi05_01_06Rule026PowerOfLinearInArcsinOfQuadraticBinomialReduction.excluded) rubi05_01_06Rule026PowerOfLinearInArcsinOfQuadraticBinomialReduction.result
        rubi05_01_06Rule026PowerOfLinearInArcsinOfQuadraticBinomialReduction.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi05_01_06Rule026PowerOfLinearInArcsinOfQuadraticBinomialReduction) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi05_01_06Rule026PowerOfLinearInArcsinOfQuadraticBinomialReduction, undefinedAtZerosOf, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, zero_div, add_zero,
    IsDifferentiableTerm] at hc hF hN ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨hq1, Ho1, H1, H2, H3, H4⟩ := hc
  obtain ⟨⟨H6, H7⟩, H5⟩ := hF
  have hp1 := L.shift (v := a + b * I.fn .arcsin (c + d * x ^ 2)) (e := n + 2) (r := P.pow (a + b
      * I.fn .arcsin (c + d * x ^ 2)) n * (a + b * I.fn .arcsin (c + d * x ^ 2)) ^ 2) 1 2 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * I.fn .arcsin (c + d * x ^ 2)) (e := n + 1) (r := P.pow (a + b
      * I.fn .arcsin (c + d * x ^ 2)) n * (a + b * I.fn .arcsin (c + d * x ^ 2))) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * I.fn .arcsin (c + d
      * x ^ 2)) (e := n + 2 + -1) (r := P.pow (a + b * I.fn .arcsin (c + d * x ^ 2)) n * (a + b
      * I.fn .arcsin (c + d * x ^ 2))) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.shift (v := a + b * I.fn .arcsin (c + d
      * x ^ 2)) (e := n + 1 + -1) (r := P.pow (a + b * I.fn .arcsin (c + d * x ^ 2)) n) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn1 : n + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : n + 2 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  have hn3 : 4 * b ^ 2 * (n + 1) * (n + 2) ≠ 0 := by
    rw [show 4 * b ^ 2 * (n + 1) * (n + 2) = 4 * (n + 1) * (n + 2) * b ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)) (pow_ne_zero _ H2)
  have hn4 : 2 * b * d * (n + 1) * x ≠ 0 := by
    rw [show 2 * b * d * (n + 1) * x = 2 * b * d * x * (n + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H2)) (H4)) (H5)) (hn1)
  have hn5 : 1 - (c + d * x ^ 2) ^ 2 ≠ 0 := one_sub_sq_ne_zero_of_arcsin_quadratic ic (a := c) (b := d) (x := x)
      (hN.mono fun v hv => Eq.mp (congrArg (I.fnDefined .arcsin) (by ring)) hv.1.1) H4 H5 (by ring)
  have hn6 : (-1) * 2 * c * d * x ^ 2 - d ^ 2
      * x ^ 4 ≠ 0 := fun h => hn5 (by linear_combination h + (-1) * hq1)
  have hn7 : 2 * c + d * x ^ 2 ≠ 0 := fun h => hn6 (by linear_combination -(d * x ^ 2) * h)
  have hn8 : -2 * c * d * x ^ 2 + -1 * d ^ 2 * x ^ 4 ≠ 0 := by
    rw [show -2 * c * d * x ^ 2 + -1 * d ^ 2 * x ^ 4 = (-1) * d * x ^ 2 * (2 * c + d
        * x ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (pow_ne_zero _ H5)) (hn7)
  refine ⟨⟨H6, hp1.1⟩, ⟨⟨⟨⟨⟨H6, hp1.1⟩, hn3⟩, ⟨(Eq.mp (congrArg (I.rootDefined · 2)
      (by linear_combination (-1) * hq1)) (ic.arcsin_root _ H6)), H6, hp2.1⟩, hn4⟩, hn3⟩,
      fun _ => FunctionHasDerivativeAt.arcsin ic H6 hn5 rfl, fun _ => hn8, fun _ => FunctionHasDerivativeAt.arcsin ic H6 hn5 rfl⟩,
      ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.fn .arcsin (c + d * x ^ 2)) n * (a
      * I.root (1 + -(c + d * x ^ 2) ^ 2) 2 + I.fn .arcsin (c + d * x ^ 2) * b
      * I.root (1 + -(c + d * x ^ 2) ^ 2) 2 + 4 * b * c * n + 4 * b * c + 2 * b * d * n
      * x ^ 2 + 2 * b * d * x ^ 2)) / (2 * b * I.root (1 + -(c + d * x ^ 2) ^ 2) 2 * (n + 1) * (2
      * c + d * x ^ 2))) (show I.root (-2 * c * d * x ^ 2 + -1 * d ^ 2
      * x ^ 4) 2 = I.root (1 + -(c + d
      * x ^ 2) ^ 2) 2 from congrArg (I.root · 2) (by linear_combination (1) * hq1)) ?_
  have hs1 := L.root_sq (1 + -(c + d
      * x ^ 2) ^ 2) ((Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (ic.arcsin_root _ H6)))
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.fn .arcsin (c + d * x ^ 2)) n
      * (a + I.fn .arcsin (c + d * x ^ 2) * b)) / (2 * b * I.root (1 + -(c + d * x ^ 2) ^ 2) 2
      * (n + 1) * (2 * c + d * x ^ 2))) hs1 ?_
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.fn .arcsin (c + d * x ^ 2)) n
      * (a + I.fn .arcsin (c + d * x ^ 2) * b))) / (2 * b * I.root (1 + -(c + d * x ^ 2) ^ 2) 2
      * (n + 1) * (2 * c + d * x ^ 2))) hq1 ?_
  have hn9 : c + d * x ^ 2 - 1 ≠ 0 := fun h => hn5 (by linear_combination (-c - d * x ^ 2 - 1) * h)
  have hn10 : c + d * x ^ 2 + 1 ≠ 0 := fun h => hn5 (by linear_combination (-c - d * x ^ 2 + 1) * h)
  have hn11 : 1 + -(c + d * x ^ 2) ^ 2 ≠ 0 := by
    rw [show 1 + -(c + d * x ^ 2) ^ 2 = (-1) * (c + d * x ^ 2 - 1) * (c + d * x ^ 2 + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn9)) (hn10)
  have hx1 : I.root (1 + -(c + d
      * x ^ 2) ^ 2) 2 ≠ 0 := (L.root_ne_zero (Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (ic.arcsin_root _ H6)) hn11)
  have hn12 : n + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn13 : n + 2 ≠ 0 := fun h => hn2 (by linear_combination h)
  have hn14 : 2 * c + d * x ^ 2 ≠ 0 := fun h => hn7 (by linear_combination h)
  generalize I.fn .arcsin (c + d * x ^ 2) = X1 at *
  generalize P.pow (a + b * X1) n = X2 at *
  generalize I.root (1 + -(c + d * x ^ 2) ^ 2) 2 = X3 at *
  generalize I.root (-2 * c * d * x ^ 2 + -1 * d ^ 2 * x ^ 4) 2 = X4 at *
  generalize eD1 : n + 1 = D1 at *
  generalize eD2 : n + 2 = D2 at *
  generalize eD3 : -2 * c * d * x ^ 2 + -1 * d ^ 2 * x ^ 4 = D3 at *
  generalize eD4 : 2 * c + d * x ^ 2 = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  ring

theorem rubi05_01_06Rule026PowerOfLinearInArcsinOfQuadraticBinomialReduction_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_06Rule026PowerOfLinearInArcsinOfQuadraticBinomialReduction.heads rubi05_01_06Rule026PowerOfLinearInArcsinOfQuadraticBinomialReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_06Rule026PowerOfLinearInArcsinOfQuadraticBinomialReduction.heads], fun E _ =>
    ⟨excludedPointsAreIsolated_x _ _,
        rubi05_01_06Rule026PowerOfLinearInArcsinOfQuadraticBinomialReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (NatCombinationOfPositiveDifferencesNonzeroLaw.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩⟩

theorem rubi05_01_06Rule026PowerOfLinearInArcsinOfQuadraticBinomialReduction_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_06Rule026PowerOfLinearInArcsinOfQuadraticBinomialReduction.heads rubi05_01_06Rule026PowerOfLinearInArcsinOfQuadraticBinomialReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_06Rule026PowerOfLinearInArcsinOfQuadraticBinomialReduction.heads], fun E _ =>
    ⟨excludedPointsAreIsolated_x _ _,
        rubi05_01_06Rule026PowerOfLinearInArcsinOfQuadraticBinomialReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) (NatCombinationOfPositiveDifferencesNonzeroLaw.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E)⟩⟩

theorem rubi05_01_06Rule027PowerOfLinearInArccosOfQuadraticBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_06Rule027PowerOfLinearInArccosOfQuadraticBinomialReduction.conditions (undefinedAtZerosOf rubi05_01_06Rule027PowerOfLinearInArccosOfQuadraticBinomialReduction.body rubi05_01_06Rule027PowerOfLinearInArccosOfQuadraticBinomialReduction.excluded) rubi05_01_06Rule027PowerOfLinearInArccosOfQuadraticBinomialReduction.result
        rubi05_01_06Rule027PowerOfLinearInArccosOfQuadraticBinomialReduction.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi05_01_06Rule027PowerOfLinearInArccosOfQuadraticBinomialReduction) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi05_01_06Rule027PowerOfLinearInArccosOfQuadraticBinomialReduction, undefinedAtZerosOf, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, zero_div, add_zero,
    IsDifferentiableTerm] at hc hF hN ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨hq1, Ho1, H1, H2, H3, H4⟩ := hc
  obtain ⟨⟨H6, H7⟩, H5⟩ := hF
  have hp1 := L.shift (v := a + b * I.fn .arccos (c + d * x ^ 2)) (e := n + 2) (r := P.pow (a + b
      * I.fn .arccos (c + d * x ^ 2)) n * (a + b * I.fn .arccos (c + d * x ^ 2)) ^ 2) 1 2 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * I.fn .arccos (c + d * x ^ 2)) (e := n + 1) (r := P.pow (a + b
      * I.fn .arccos (c + d * x ^ 2)) n * (a + b * I.fn .arccos (c + d * x ^ 2))) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * I.fn .arccos (c + d
      * x ^ 2)) (e := n + 2 + -1) (r := P.pow (a + b * I.fn .arccos (c + d * x ^ 2)) n * (a + b
      * I.fn .arccos (c + d * x ^ 2))) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.shift (v := a + b * I.fn .arccos (c + d
      * x ^ 2)) (e := n + 1 + -1) (r := P.pow (a + b * I.fn .arccos (c + d * x ^ 2)) n) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn1 : n + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : n + 2 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  have hn3 : 4 * b ^ 2 * (n + 1) * (n + 2) ≠ 0 := by
    rw [show 4 * b ^ 2 * (n + 1) * (n + 2) = 4 * (n + 1) * (n + 2) * b ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)) (pow_ne_zero _ H2)
  have hn4 : 2 * b * d * (n + 1) * x ≠ 0 := by
    rw [show 2 * b * d * (n + 1) * x = 2 * b * d * x * (n + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H2)) (H4)) (H5)) (hn1)
  have hn5 : 1 - (c + d * x ^ 2) ^ 2 ≠ 0 := one_sub_sq_ne_zero_of_arccos_quadratic ic (a := c) (b := d) (x := x)
      (hN.mono fun v hv => Eq.mp (congrArg (I.fnDefined .arccos) (by ring)) hv.1.1) H4 H5 (by ring)
  have hn6 : (-1) * 2 * c * d * x ^ 2 - d ^ 2
      * x ^ 4 ≠ 0 := fun h => hn5 (by linear_combination h + (-1) * hq1)
  have hn7 : 2 * c + d * x ^ 2 ≠ 0 := fun h => hn6 (by linear_combination -(d * x ^ 2) * h)
  have hn8 : -2 * c * d * x ^ 2 + -1 * d ^ 2 * x ^ 4 ≠ 0 := by
    rw [show -2 * c * d * x ^ 2 + -1 * d ^ 2 * x ^ 4 = (-1) * d * x ^ 2 * (2 * c + d
        * x ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (pow_ne_zero _ H5)) (hn7)
  refine ⟨⟨H6, hp1.1⟩, ⟨⟨⟨⟨⟨H6, hp1.1⟩, hn3⟩, ⟨(Eq.mp (congrArg (I.rootDefined · 2)
      (by linear_combination (-1) * hq1)) (ic.arcsin_root _ ((ic.arccos_iff _).1 H6))), H6, hp2.1⟩,
      hn4⟩, hn3⟩, fun _ => FunctionHasDerivativeAt.arccos ic H6 hn5 rfl, fun _ => hn8,
      fun _ => FunctionHasDerivativeAt.arccos ic H6 hn5 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.fn .arccos (c + d * x ^ 2)) n * (-(a
      * I.root (1 + -(c + d * x ^ 2) ^ 2) 2) - I.fn .arccos (c + d * x ^ 2) * b
      * I.root (1 + -(c + d * x ^ 2) ^ 2) 2 + 4 * b * c * n + 4 * b * c + 2 * b * d * n
      * x ^ 2 + 2 * b * d * x ^ 2)) / (2 * b * I.root (1 + -(c + d * x ^ 2) ^ 2) 2 * (n + 1) * (2
      * c + d * x ^ 2))) (show I.root (-2 * c * d * x ^ 2 + -1 * d ^ 2
      * x ^ 4) 2 = I.root (1 + -(c + d
      * x ^ 2) ^ 2) 2 from congrArg (I.root · 2) (by linear_combination (1) * hq1)) ?_
  have hs1 := L.root_sq (1 + -(c + d
      * x ^ 2) ^ 2) ((Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (ic.arcsin_root _
          ((ic.arccos_iff _).1 H6))))
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.fn .arccos (c + d * x ^ 2)) n
      * (a + I.fn .arccos (c + d * x ^ 2) * b))) / (2 * b * I.root (1 + -(c + d * x ^ 2) ^ 2) 2
      * (n + 1) * (2 * c + d * x ^ 2))) hs1 ?_
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.fn .arccos (c + d * x ^ 2)) n
      * (a + I.fn .arccos (c + d * x ^ 2) * b)) / (2 * b * I.root (1 + -(c + d * x ^ 2) ^ 2) 2
      * (n + 1) * (2 * c + d * x ^ 2))) hq1 ?_
  have hn9 : c + d * x ^ 2 - 1 ≠ 0 := fun h => hn5 (by linear_combination (-c - d * x ^ 2 - 1) * h)
  have hn10 : c + d * x ^ 2 + 1 ≠ 0 := fun h => hn5 (by linear_combination (-c - d * x ^ 2 + 1) * h)
  have hn11 : 1 + -(c + d * x ^ 2) ^ 2 ≠ 0 := by
    rw [show 1 + -(c + d * x ^ 2) ^ 2 = (-1) * (c + d * x ^ 2 - 1) * (c + d * x ^ 2 + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn9)) (hn10)
  have hx1 : I.root (1 + -(c + d
      * x ^ 2) ^ 2) 2 ≠ 0 := (L.root_ne_zero (Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (ic.arcsin_root _ ((ic.arccos_iff _).1 H6))) hn11)
  have hn12 : n + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn13 : n + 2 ≠ 0 := fun h => hn2 (by linear_combination h)
  have hn14 : 2 * c + d * x ^ 2 ≠ 0 := fun h => hn7 (by linear_combination h)
  generalize I.fn .arccos (c + d * x ^ 2) = X1 at *
  generalize P.pow (a + b * X1) n = X2 at *
  generalize I.root (1 + -(c + d * x ^ 2) ^ 2) 2 = X3 at *
  generalize I.root (-2 * c * d * x ^ 2 + -1 * d ^ 2 * x ^ 4) 2 = X4 at *
  generalize eD1 : n + 1 = D1 at *
  generalize eD2 : n + 2 = D2 at *
  generalize eD3 : -2 * c * d * x ^ 2 + -1 * d ^ 2 * x ^ 4 = D3 at *
  generalize eD4 : 2 * c + d * x ^ 2 = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  ring

theorem rubi05_01_06Rule027PowerOfLinearInArccosOfQuadraticBinomialReduction_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_06Rule027PowerOfLinearInArccosOfQuadraticBinomialReduction.heads rubi05_01_06Rule027PowerOfLinearInArccosOfQuadraticBinomialReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_06Rule027PowerOfLinearInArccosOfQuadraticBinomialReduction.heads], fun E _ =>
    ⟨excludedPointsAreIsolated_x _ _,
        rubi05_01_06Rule027PowerOfLinearInArccosOfQuadraticBinomialReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (NatCombinationOfPositiveDifferencesNonzeroLaw.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩⟩

theorem rubi05_01_06Rule027PowerOfLinearInArccosOfQuadraticBinomialReduction_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_06Rule027PowerOfLinearInArccosOfQuadraticBinomialReduction.heads rubi05_01_06Rule027PowerOfLinearInArccosOfQuadraticBinomialReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_06Rule027PowerOfLinearInArccosOfQuadraticBinomialReduction.heads], fun E _ =>
    ⟨excludedPointsAreIsolated_x _ _,
        rubi05_01_06Rule027PowerOfLinearInArccosOfQuadraticBinomialReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) (NatCombinationOfPositiveDifferencesNonzeroLaw.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E)⟩⟩

end

end OSR.Rubi

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi05_01_06Rule030FunctionTimesPowerOfArccscOfBinomialRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_06Rule030FunctionTimesPowerOfArccscOfBinomialRewriting.conditions rubi05_01_06Rule030FunctionTimesPowerOfArccscOfBinomialRewriting.body rubi05_01_06Rule030FunctionTimesPowerOfArccscOfBinomialRewriting.result rubi05_01_06Rule030FunctionTimesPowerOfArccscOfBinomialRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi05_01_06Rule030FunctionTimesPowerOfArccscOfBinomialRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_zero] at hc hF ⊢
  generalize env "u" = u, env "c" = c, env "a" = a, env "b" = b, env "n" = n, env "m" = m at *
  obtain ⟨H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨⟨⟨H6, H7⟩, H8⟩, H9⟩ := hF
  have hn1 : P.pow x n * b + a ≠ 0 := fun h => H7 (by linear_combination h)
  have ha1 : (a * c⁻¹ + b * P.pow x n * c⁻¹)⁻¹ = c * (a + b * P.pow x n)⁻¹ := by field_simp
  simp only [ha1]
  have hn2 : a * c⁻¹ + b * P.pow x n * c⁻¹ ≠ 0 := by
    rw [show a * c⁻¹ + b * P.pow x n * c⁻¹ = ((P.pow x n
        * b + a)) / (c) by (generalize P.pow x n = X1 at *; field_simp; ring)]
    exact div_ne_zero (hn1) (H2)
  exact ⟨⟨⟨⟨⟨H2, H6, H2⟩, hn2⟩, H8⟩, H9⟩, trivial⟩

theorem rubi05_01_06Rule030FunctionTimesPowerOfArccscOfBinomialRewriting_holds_real : rubi05_01_06Rule030FunctionTimesPowerOfArccscOfBinomialRewriting.HoldsForAllExponents .real := rubi05_01_06Rule030FunctionTimesPowerOfArccscOfBinomialRewriting_holds_of_laws InterpretationLaws.real

theorem rubi05_01_06Rule030FunctionTimesPowerOfArccscOfBinomialRewriting_holds_off_all_cuts : rubi05_01_06Rule030FunctionTimesPowerOfArccscOfBinomialRewriting.HoldsOffAllCuts .complex := rubi05_01_06Rule030FunctionTimesPowerOfArccscOfBinomialRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi05_01_06Rule030FunctionTimesPowerOfArccscOfBinomialRewriting_holds_complex : rubi05_01_06Rule030FunctionTimesPowerOfArccscOfBinomialRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi05_01_06Rule030FunctionTimesPowerOfArccscOfBinomialRewriting_holds_off_all_cuts

theorem rubi05_01_06Rule031FunctionTimesPowerOfArcsecOfBinomialRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_06Rule031FunctionTimesPowerOfArcsecOfBinomialRewriting.conditions rubi05_01_06Rule031FunctionTimesPowerOfArcsecOfBinomialRewriting.body rubi05_01_06Rule031FunctionTimesPowerOfArcsecOfBinomialRewriting.result rubi05_01_06Rule031FunctionTimesPowerOfArcsecOfBinomialRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi05_01_06Rule031FunctionTimesPowerOfArcsecOfBinomialRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_zero] at hc hF ⊢
  generalize env "u" = u, env "c" = c, env "a" = a, env "b" = b, env "n" = n, env "m" = m at *
  obtain ⟨H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨⟨⟨H6, H7⟩, H8⟩, H9⟩ := hF
  have hn1 : P.pow x n * b + a ≠ 0 := fun h => H7 (by linear_combination h)
  have ha1 : (a * c⁻¹ + b * P.pow x n * c⁻¹)⁻¹ = c * (a + b * P.pow x n)⁻¹ := by field_simp
  simp only [ha1]
  have hn2 : a * c⁻¹ + b * P.pow x n * c⁻¹ ≠ 0 := by
    rw [show a * c⁻¹ + b * P.pow x n * c⁻¹ = ((P.pow x n
        * b + a)) / (c) by (generalize P.pow x n = X1 at *; field_simp; ring)]
    exact div_ne_zero (hn1) (H2)
  exact ⟨⟨⟨⟨⟨H2, H6, H2⟩, hn2⟩, H8⟩, H9⟩, trivial⟩

theorem rubi05_01_06Rule031FunctionTimesPowerOfArcsecOfBinomialRewriting_holds_real : rubi05_01_06Rule031FunctionTimesPowerOfArcsecOfBinomialRewriting.HoldsForAllExponents .real := rubi05_01_06Rule031FunctionTimesPowerOfArcsecOfBinomialRewriting_holds_of_laws InterpretationLaws.real

theorem rubi05_01_06Rule031FunctionTimesPowerOfArcsecOfBinomialRewriting_holds_off_all_cuts : rubi05_01_06Rule031FunctionTimesPowerOfArcsecOfBinomialRewriting.HoldsOffAllCuts .complex := rubi05_01_06Rule031FunctionTimesPowerOfArcsecOfBinomialRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi05_01_06Rule031FunctionTimesPowerOfArcsecOfBinomialRewriting_holds_complex : rubi05_01_06Rule031FunctionTimesPowerOfArcsecOfBinomialRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi05_01_06Rule031FunctionTimesPowerOfArcsecOfBinomialRewriting_holds_off_all_cuts

end

end OSR.Rubi
