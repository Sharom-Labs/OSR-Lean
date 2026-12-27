module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_01_04.StatedRules039To060OfXPowerOverSqrtQuadraticBinomialAndGeneralForms
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.SymbolicDerivative.OneIntegral
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.InverseSine
import OSR.Toolkit.InverseTrigonometric
import OSR.Toolkit.PowerSplit
import OSR.Toolkit.SummandsAndFactors
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 5.1.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def rubi05_01_04Rule051XTimesQuadraticBinomialPowerTimesLinearInArcsinReductionCopy : CalculusRule where
  id := "integration.release4173_5_1_4_r51"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.1 Inverse sine/5.1.4 (f x)^m (d+e x^2)^p (a+b arcsin(c x))^n.m:51"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int (2))))) (.var "p"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var "c") (.var "x"))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int (2))))) (.app2 .add (.var "p") (.int (1)))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var "c") (.var "x")))))) (.pow (.app2 .mul (.app2 .mul (.int (2)) (.var "e")) (.app2 .add (.var "p") (.int (1)))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.pow (.app2 .mul (.app2 .mul (.int (2)) (.var "e")) (.app2 .add (.var "p") (.int (1)))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int (2))))) (.app2 .add (.var "p") (.int (1)))) (.pow (.app2 .root (.app2 .add (.int (1)) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int (2)))) (.pow (.var "x") (.int (2))))) (.int (2))) (.int (-1)))))]
  conditions := [.ne (.app2 .add (.app2 .mul (.pow (.var "c") (.int (2))) (.var "d")) (.var "e")) (.int (0)), .ne (.var "p") (.int (-1))]
  independent := ["a", "b", "c", "d", "e", "p"]
  priority := 5319
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "5 Inverse trig functions/5.1 Inverse sine/5.1.4 (f x)^m (d+e x^2)^p (a+b arcsin(c x))^n.m#51", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi05_01_04Rule051XTimesQuadraticBinomialPowerTimesLinearInArcsinReduction with non-degeneracy conditions (numerically checked) -/
def rubi05_01_04Rule051XTimesQuadraticBinomialPowerTimesLinearInArcsinReductionNondegenerate : CalculusRule where
  id := "integration.rubi05_01_04Rule051XTimesQuadraticBinomialPowerTimesLinearInArcsinReductionNondegenerate"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.4 (f x)^m (d+e x^2)^p (a+b arcsin(c x))^n:45"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var "c") (.var "x"))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var "c") (.var "x")))))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1))) (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "p"]
  conditions := [.ne (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .ne (.var "p") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 11974
  description := "RUBI 5.1.4 #45"
  provenance := _root_.OSR.Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.4 (f x)^m (d+e x^2)^p (a+b arcsin(c x))^n:45" "5 Inverse trig functions/5.1 Inverse sine/5.1.4 (f x)^m (d+e x^2)^p (a+b arcsin(c x))^n.m#45"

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

set_option maxHeartbeats 1400000 in
theorem rubi05_01_04Rule051XTimesQuadraticBinomialPowerTimesLinearInArcsinReductionNondegenerate_holds_real_integer_exponents : rubi05_01_04Rule051XTimesQuadraticBinomialPowerTimesLinearInArcsinReductionNondegenerate.Holds .real := by
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.real rubi05_01_04Rule051XTimesQuadraticBinomialPowerTimesLinearInArcsinReductionNondegenerate.body (leftSummandOrSelf rubi05_01_04Rule051XTimesQuadraticBinomialPowerTimesLinearInArcsinReductionNondegenerate.result)
    ((rubi05_01_04Rule051XTimesQuadraticBinomialPowerTimesLinearInArcsinReductionNondegenerate.integrals[0]!).2) (leftFactorOfRightSummandOrOne rubi05_01_04Rule051XTimesQuadraticBinomialPowerTimesLinearInArcsinReductionNondegenerate.result)
    (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hp : intValue? (env "p") with _ | kp
  · have hh := hF.self_of_nhds
    invSimp [rubi05_01_04Rule051XTimesQuadraticBinomialPowerTimesLinearInArcsinReductionNondegenerate, Defined, eval, FieldInterpretation.real, hp] at hh
  have ep := (intValue?_eq_some_iff _ _).1 hp
  have g1 := hcs _ (List.mem_cons_of_mem _ List.mem_cons_self)
  invSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, ep] at g1
  have g2 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  invSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, ep] at g2
  have hh := Toolkit.mem_open_interval_of_eventually_closed (c := env "c") (t := t) (by
    filter_upwards [hF] with w hw
    invSimp [rubi05_01_04Rule051XTimesQuadraticBinomialPowerTimesLinearInArcsinReductionNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, FieldInterpretation.real, DerivativeLaws.real, sqrt_one_sub_mul_sq_eq_sqrt_one_add_neg, Real.sqrt_eq_zero', ep] at hw
    clear * - hw
    tauto)
  have hrad := one_sub_sq_mul_sq_pos hh
  have hsr := Real.sqrt_pos.2 hrad
  have hsr0 := hsr.ne'
  have hsq := Real.sq_sqrt hrad.le
  obtain ⟨hleft,hright⟩ := hh
  have hbound : (env "c")^2*t^2 < 1 := by linarith only [hrad]
  have hDom := hF.self_of_nhds
  invSimp [rubi05_01_04Rule051XTimesQuadraticBinomialPowerTimesLinearInArcsinReductionNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, FieldInterpretation.real, DerivativeLaws.real, sqrt_one_sub_mul_sq_eq_sqrt_one_add_neg, Real.sqrt_eq_zero', ep] at hDom
  repeat' casesm* _ ∧ _
  clear hcs hF
  have hP : kp<0 → (env "d"+env "e"*t^2) ≠0 := by assumption
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals invSimp [rubi05_01_04Rule051XTimesQuadraticBinomialPowerTimesLinearInArcsinReductionNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, FieldInterpretation.real, DerivativeLaws.real, sqrt_one_sub_mul_sq_eq_sqrt_one_add_neg, Real.sqrt_eq_zero', ep]
  case refine_6 =>
    rw [real_zpow_add_one_of_neg_imp_ne_zero hP]
    generalize (env "d"+env "e"*t^2)^kp=P
    generalize (Real.sqrt (1+ -((env "c")^2*t^2)))=R at hsr0 hsq ⊢
    field_simp [*]
    ring
  all_goals (repeat' apply And.intro) <;> underGuard

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 5.1.4 #45: raising `p` by 1. -/
theorem rubi05_01_04Rule051XTimesQuadraticBinomialPowerTimesLinearInArcsinReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_04Rule051XTimesQuadraticBinomialPowerTimesLinearInArcsinReductionNondegenerate.conditions
      rubi05_01_04Rule051XTimesQuadraticBinomialPowerTimesLinearInArcsinReductionNondegenerate.body rubi05_01_04Rule051XTimesQuadraticBinomialPowerTimesLinearInArcsinReductionNondegenerate.result
      rubi05_01_04Rule051XTimesQuadraticBinomialPowerTimesLinearInArcsinReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi05_01_04Rule051XTimesQuadraticBinomialPowerTimesLinearInArcsinReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hn2, hn3, hn4⟩ := hcs
  have hbbn := ic.eventually_root_defined_and_ne_zero_of_arcsin_mul (r := fun x => 1 + (-(c ^ 2 * x ^ 2))) hbb (fun x => by ring)
  have hbbr2 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + (-(c ^ 2 * x ^ 2))) 2 := hbbn.1
  have hbbs2 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + (-(c ^ 2 * x ^ 2))) 2 = 0 ∨ P.powDefined
    (I.root (1 + (-(c ^ 2 * x ^ 2))) 2) (-1) :=
    hbbn.2.mono fun _ h => Or.inl h
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbbr22 := ic.root_sq _ hbbr2.self_of_nhds
  have hbbs2u0 := ic.radicand_ne_zero_of_root_ne_zero hbbr2.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs2.self_of_nhds)
  have hbbs20 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs2.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x ^ 2) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + -(c ^ 2 * x ^ 2)) 2 = 0 ∨ P.powDefined
    (I.root (1 + (-(c ^ 2 * x ^ 2))) 2) (-1) := by
    filter_upwards [hba, hbb, hbbr2, hbbs2] with x hba hbb hbbr2 hbbs2
    have hba0 := K.ne_zero _ _ hba
    have hbbs20 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs2
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => d + e * v ^ 2) hd1.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).fun_mul
    (((hasDerivAt_fun_comp (f := fun v => c * v) (ic.hasDerivAt_arcsin (r := 1 + (-(c ^ 2 * t ^ 2))) hbb.self_of_nhds
    hbbs20 (by ring)) ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _)).mul_const
    _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * t ^ 2) (p + 1) = P.pow (d + e * t ^ 2) p * (d + e * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbbr2 hbbs2 hd1 h1 hp1
  generalize I.root (1 + (-(c ^ 2 * t ^ 2))) 2 = z1 at *
  generalize P.pow (d + e * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (d + e * t ^ 2) p = W2 at *
  generalize I.fn UnaryOperation.arcsin (c * t) = z2 at *
  generalize hz1 : d + e * t ^ 2 = z1 at *
  generalize hw1 : c ^ 2 * d + e = w1 at *
  generalize hw2 : p + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1
  grind

theorem rubi05_01_04Rule051XTimesQuadraticBinomialPowerTimesLinearInArcsinReductionNondegenerate_holds_real : rubi05_01_04Rule051XTimesQuadraticBinomialPowerTimesLinearInArcsinReductionNondegenerate.HoldsForAllExponents .real :=
  rubi05_01_04Rule051XTimesQuadraticBinomialPowerTimesLinearInArcsinReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi05_01_04Rule051XTimesQuadraticBinomialPowerTimesLinearInArcsinReductionNondegenerate_holds_off_all_cuts : rubi05_01_04Rule051XTimesQuadraticBinomialPowerTimesLinearInArcsinReductionNondegenerate.HoldsOffAllCuts .complex :=
  rubi05_01_04Rule051XTimesQuadraticBinomialPowerTimesLinearInArcsinReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

theorem rubi05_01_04Rule051XTimesQuadraticBinomialPowerTimesLinearInArcsinReductionNondegenerate_holds_complex : rubi05_01_04Rule051XTimesQuadraticBinomialPowerTimesLinearInArcsinReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi05_01_04Rule051XTimesQuadraticBinomialPowerTimesLinearInArcsinReductionNondegenerate_holds_off_all_cuts

end

section
open OSR.Toolkit
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

theorem rubi05_01_04Rule049XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting_holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : FieldInterpretation 𝕜}
    {P : PowerExtension I} (L : InterpretationLaws I P)
    (H : ∀ u p, P.powDefined u p → (¬∃ k : ℤ, p = k) → I.rootDefined u 2) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_04Rule049XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting.conditions rubi05_01_04Rule049XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting.body rubi05_01_04Rule049XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting.result rubi05_01_04Rule049XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi05_01_04Rule049XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "p" = p, env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  have hD : P.powDefined (d + e * x ^ 2) p := by tauto
  have hr := H _ _ hD hc
  have h0 := L.pow.ne_zero _ _ hD
  have hn := L.root_ne_zero hr h0
  obtain ⟨a1, a2⟩ := L.alg.add _ p 2⁻¹ hD (L.root_pow _ 2⁻¹ hr h0)
  rw [one_mul, a2, L.pow_half _ h0]
  refine ⟨by tauto, ?_⟩
  generalize I.root (d + e * x ^ 2) 2 = r at *
  field_simp

theorem rubi05_01_04Rule049XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting_holds_real : rubi05_01_04Rule049XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting.HoldsForAllExponents .real := rubi05_01_04Rule049XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting_holds_of_laws InterpretationLaws.real root_defined_of_pow_defined_of_not_int_real

theorem rubi05_01_04Rule049XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting_holds_complex : rubi05_01_04Rule049XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi05_01_04Rule049XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting_holds_of_laws InterpretationLaws.complex root_defined_of_pow_defined_of_not_int_complex

theorem rubi05_01_04Rule050XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting_holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : FieldInterpretation 𝕜}
    {P : PowerExtension I} (L : InterpretationLaws I P)
    (H : ∀ u p, P.powDefined u p → (¬∃ k : ℤ, p = k) → I.rootDefined u 2) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_04Rule050XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting.conditions rubi05_01_04Rule050XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting.body rubi05_01_04Rule050XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting.result rubi05_01_04Rule050XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi05_01_04Rule050XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "p" = p, env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  have hD : P.powDefined (d + e * x ^ 2) p := by tauto
  have hr := H _ _ hD hc
  have h0 := L.pow.ne_zero _ _ hD
  have hn := L.root_ne_zero hr h0
  obtain ⟨a1, a2⟩ := L.alg.add _ p 2⁻¹ hD (L.root_pow _ 2⁻¹ hr h0)
  rw [one_mul, a2, L.pow_half _ h0]
  refine ⟨by tauto, ?_⟩
  generalize I.root (d + e * x ^ 2) 2 = r at *
  field_simp

theorem rubi05_01_04Rule050XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting_holds_real : rubi05_01_04Rule050XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting.HoldsForAllExponents .real := rubi05_01_04Rule050XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting_holds_of_laws InterpretationLaws.real root_defined_of_pow_defined_of_not_int_real

theorem rubi05_01_04Rule050XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting_holds_complex : rubi05_01_04Rule050XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi05_01_04Rule050XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting_holds_of_laws InterpretationLaws.complex root_defined_of_pow_defined_of_not_int_complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi05_01_04Rule051XTimesQuadraticBinomialPowerTimesLinearInArcsinReduction_holds_complex : rubi05_01_04Rule051XTimesQuadraticBinomialPowerTimesLinearInArcsinReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi05_01_04Rule051XTimesQuadraticBinomialPowerTimesLinearInArcsinReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi05_01_04Rule051XTimesQuadraticBinomialPowerTimesLinearInArcsinReduction, rubi05_01_04Rule051XTimesQuadraticBinomialPowerTimesLinearInArcsinReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [rubi05_01_04Rule051XTimesQuadraticBinomialPowerTimesLinearInArcsinReduction])
      have h1 := h (.ne (.var "p") (.int (-1))) (by simp [rubi05_01_04Rule051XTimesQuadraticBinomialPowerTimesLinearInArcsinReduction])
      have h2 := h (.ne (.var "e") (.int 0)) (by simp [rubi05_01_04Rule051XTimesQuadraticBinomialPowerTimesLinearInArcsinReduction])
      have h3 := h (.ne (.var "p") (.int 0)) (by simp [rubi05_01_04Rule051XTimesQuadraticBinomialPowerTimesLinearInArcsinReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi05_01_04Rule051XTimesQuadraticBinomialPowerTimesLinearInArcsinReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi05_01_04Rule051XTimesQuadraticBinomialPowerTimesLinearInArcsinReduction_holds_real : rubi05_01_04Rule051XTimesQuadraticBinomialPowerTimesLinearInArcsinReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi05_01_04Rule051XTimesQuadraticBinomialPowerTimesLinearInArcsinReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi05_01_04Rule051XTimesQuadraticBinomialPowerTimesLinearInArcsinReduction, rubi05_01_04Rule051XTimesQuadraticBinomialPowerTimesLinearInArcsinReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [rubi05_01_04Rule051XTimesQuadraticBinomialPowerTimesLinearInArcsinReduction])
      have h1 := h (.ne (.var "p") (.int (-1))) (by simp [rubi05_01_04Rule051XTimesQuadraticBinomialPowerTimesLinearInArcsinReduction])
      have h2 := h (.ne (.var "e") (.int 0)) (by simp [rubi05_01_04Rule051XTimesQuadraticBinomialPowerTimesLinearInArcsinReduction])
      have h3 := h (.ne (.var "p") (.int 0)) (by simp [rubi05_01_04Rule051XTimesQuadraticBinomialPowerTimesLinearInArcsinReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi05_01_04Rule051XTimesQuadraticBinomialPowerTimesLinearInArcsinReductionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi05_01_04Rule051XTimesQuadraticBinomialPowerTimesLinearInArcsinReduction_holds_real_integer_exponents : rubi05_01_04Rule051XTimesQuadraticBinomialPowerTimesLinearInArcsinReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi05_01_04Rule051XTimesQuadraticBinomialPowerTimesLinearInArcsinReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi05_01_04Rule051XTimesQuadraticBinomialPowerTimesLinearInArcsinReduction, rubi05_01_04Rule051XTimesQuadraticBinomialPowerTimesLinearInArcsinReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [rubi05_01_04Rule051XTimesQuadraticBinomialPowerTimesLinearInArcsinReduction])
      have h1 := h (.ne (.var "p") (.int (-1))) (by simp [rubi05_01_04Rule051XTimesQuadraticBinomialPowerTimesLinearInArcsinReduction])
      have h2 := h (.ne (.var "e") (.int 0)) (by simp [rubi05_01_04Rule051XTimesQuadraticBinomialPowerTimesLinearInArcsinReduction])
      have h3 := h (.ne (.var "p") (.int 0)) (by simp [rubi05_01_04Rule051XTimesQuadraticBinomialPowerTimesLinearInArcsinReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi05_01_04Rule051XTimesQuadraticBinomialPowerTimesLinearInArcsinReductionNondegenerate_holds_real_integer_exponents
