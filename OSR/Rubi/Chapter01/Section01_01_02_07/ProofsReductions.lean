module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_07.StatedRules001To016WithPowersOfLinearAndQuadraticBinomial
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.TrigReduction
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.7: reduction formulas and closed results, for every exponent -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_02_07Rule008LinearPowerTimesQuadraticBinomialPowerClosedForm_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_07Rule008LinearPowerTimesQuadraticBinomialPowerClosedForm.conditions rubi01_01_02_07Rule008LinearPowerTimesQuadraticBinomialPowerClosedForm.body rubi01_01_02_07Rule008LinearPowerTimesQuadraticBinomialPowerClosedForm.result rubi01_01_02_07Rule008LinearPowerTimesQuadraticBinomialPowerClosedForm.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_07Rule008LinearPowerTimesQuadraticBinomialPowerClosedForm) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_07Rule008LinearPowerTimesQuadraticBinomialPowerClosedForm, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨hq1, hq2, H1, H2⟩ := hc
  have hn1 : d ^ 2 ≠ 0 := by
    rw [show d ^ 2 = d ^ 2 by ring]
    exact pow_ne_zero _ H1
  obtain rfl : a = -(b * c ^ 2) / d ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain rfl : n = -p := by linear_combination hq2
  obtain ⟨H3, H4⟩ := hF
  have hp1 := L.shift (v := c + d * x) (e := (-p) + -1 * 1) (r := P.pow (c + d * x) (-p) * (c + d * x)⁻¹) 1 (-1) H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := -(b * c ^ 2) / d ^ 2 + b * x ^ 2) (e := p + 1) (r := P.pow (-(b * c ^ 2) / d ^ 2 + b * x ^ 2) p * (-(b * c ^ 2) / d ^ 2 + b * x ^ 2)) 1 1 H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := c + d * x) (e := (-p) + -1 * 1 + -1) (r := P.pow (c + d * x) (-p) * ((c + d * x) ^ 2)⁻¹) 1 (-2) H3 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := -(b * c ^ 2) / d ^ 2 + b * x ^ 2) (e := p + 1 + -1) (r := P.pow (-(b * c ^ 2) / d ^ 2 + b * x ^ 2) p) 1 0 H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn2 : b ≠ 0 := fun h => (L.pow.ne_zero _ _ H4) (by
    rw [show -(b * c ^ 2) / d ^ 2 + b * x ^ 2 = b * ((-c + d * x) * (c + d * x) / d ^ 2) by (field_simp <;> ring), h, zero_mul])
  have hn3 : b * (p + 1) ≠ 0 := by
    rw [show b * (p + 1) = b * (p + 1) by ring]
    exact mul_ne_zero (hn2) (H2)
  refine ⟨⟨⟨hp1.1, hp2.1⟩, hn3⟩, ?_⟩
  have hx1 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H3)
  generalize P.pow (c + d * x) (-p) = X1 at *
  generalize P.pow (-(b * c ^ 2) / d ^ 2 + b * x ^ 2) p = X2 at *
  generalize eD1 : c + d * x = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_02_07Rule008LinearPowerTimesQuadraticBinomialPowerClosedForm_holds_real : rubi01_01_02_07Rule008LinearPowerTimesQuadraticBinomialPowerClosedForm.HoldsForAllExponents .real := (rubi01_01_02_07Rule008LinearPowerTimesQuadraticBinomialPowerClosedForm_holds_of_laws InterpretationLaws.real).antiderivative_holds_of_no_integrals

theorem rubi01_01_02_07Rule008LinearPowerTimesQuadraticBinomialPowerClosedForm_holds_complex : rubi01_01_02_07Rule008LinearPowerTimesQuadraticBinomialPowerClosedForm.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| (rubi01_01_02_07Rule008LinearPowerTimesQuadraticBinomialPowerClosedForm_holds_of_laws InterpretationLaws.complex).antiderivative_holds_of_no_integrals

end

/-! ## Refutations at exponent minus one -/

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.FractionalPower.RealCounterexample Filter Topology

local macro "complex_result_domain" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| norm_num [$ts,*, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
    Function.update, evalWithPowers, FieldInterpretation.complex, ComplexFunctions.sqrt,
    intValue?_eq_some_iff, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables,
    CalculusRule.residualIntegralHoles, PrincipalDomain.complex, PowerExtension.complex,
    assignmentWithIntegralValues])

/-- Preserve the literal source and result under the original release pattern and tests. -/
def rubi01_01_02_07Rule008LinearPowerTimesQuadraticBinomialPowerClosedFormAsPrinted : CalculusRule :=
  { rubi01_01_02_07Rule008LinearPowerTimesQuadraticBinomialPowerClosedForm with
    id := rubi01_01_02_07Rule008LinearPowerTimesQuadraticBinomialPowerClosedForm.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p.m:8"
    conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "d") (.int 2)))) (.int 0),
      .eq (.app2 .add (.var "n") (.var "p")) (.int 0),
      .ne (.var "c") (.int 0),
      .ne (.var "d") (.int 0),
      .ne (.var "n") (.int 0),
      .ne (.var "a") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "p") (.int 0)] }

/-- The literal term is undefined at `2` with `p = -1`, although the source is regular. -/
theorem rubi01_01_02_07Rule008LinearPowerTimesQuadraticBinomialPowerClosedFormAsPrinted_not_holds_real :
    ¬ rubi01_01_02_07Rule008LinearPowerTimesQuadraticBinomialPowerClosedFormAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_01_02_07Rule008LinearPowerTimesQuadraticBinomialPowerClosedFormAsPrinted
  let env : String → ℝ := fun s => if s = "a" then -1 else if s = "p" then -1 else 1
  refine not_holdsOnDomain_of_closed_form_undefined (r := r) rfl env (2 : ℝ) ?_ ?_ ?_
  · real_defined [r, rubi01_01_02_07Rule008LinearPowerTimesQuadraticBinomialPowerClosedForm, rubi01_01_02_07Rule008LinearPowerTimesQuadraticBinomialPowerClosedFormAsPrinted, env]
  · have hQ : ∀ᶠ v : ℝ in 𝓝 2, 0 < -1 + v ^ 2 :=
      (show ContinuousAt (fun v : ℝ => -1 + v ^ 2) 2 by fun_prop).eventually
        (lt_mem_nhds (by norm_num))
    have hL : ∀ᶠ v : ℝ in 𝓝 2, 0 < 1 + v :=
      (show ContinuousAt (fun v : ℝ => 1 + v) 2 by fun_prop).eventually
        (lt_mem_nhds (by norm_num))
    filter_upwards [hQ, hL] with v hQ hL
    real_defined [r, rubi01_01_02_07Rule008LinearPowerTimesQuadraticBinomialPowerClosedForm, rubi01_01_02_07Rule008LinearPowerTimesQuadraticBinomialPowerClosedFormAsPrinted, env, hQ, hL, hQ.ne', hL.ne']
  · real_defined [r, rubi01_01_02_07Rule008LinearPowerTimesQuadraticBinomialPowerClosedForm, rubi01_01_02_07Rule008LinearPowerTimesQuadraticBinomialPowerClosedFormAsPrinted, env]

/-- The literal term is undefined at `2` with `p = -1`, although the source is regular. -/
theorem rubi01_01_02_07Rule008LinearPowerTimesQuadraticBinomialPowerClosedFormAsPrinted_not_holds_complex :
    ¬ rubi01_01_02_07Rule008LinearPowerTimesQuadraticBinomialPowerClosedFormAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_01_02_07Rule008LinearPowerTimesQuadraticBinomialPowerClosedFormAsPrinted
  let env : String → ℂ := fun s => if s = "a" then -1 else if s = "p" then -1 else 1
  refine not_holdsOnDomain_of_closed_form_undefined (r := r) rfl env (2 : ℂ) ?_ ?_ ?_
  · complex_result_domain [r, rubi01_01_02_07Rule008LinearPowerTimesQuadraticBinomialPowerClosedForm, rubi01_01_02_07Rule008LinearPowerTimesQuadraticBinomialPowerClosedFormAsPrinted, env]
  · have hQ : ∀ᶠ v : ℂ in 𝓝 2, -1 + v ^ 2 ∈ Complex.slitPlane :=
      (show ContinuousAt (fun v : ℂ => -1 + v ^ 2) 2 by fun_prop).eventually
        (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
    have hL : ∀ᶠ v : ℂ in 𝓝 2, 1 + v ∈ Complex.slitPlane :=
      (show ContinuousAt (fun v : ℂ => 1 + v) 2 by fun_prop).eventually
        (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
    filter_upwards [hQ, hL] with v hQ hL
    complex_result_domain [r, rubi01_01_02_07Rule008LinearPowerTimesQuadraticBinomialPowerClosedForm, rubi01_01_02_07Rule008LinearPowerTimesQuadraticBinomialPowerClosedFormAsPrinted, env, hQ, hL, Complex.slitPlane_ne_zero hQ, Complex.slitPlane_ne_zero hL]
  · complex_result_domain [r, rubi01_01_02_07Rule008LinearPowerTimesQuadraticBinomialPowerClosedForm, rubi01_01_02_07Rule008LinearPowerTimesQuadraticBinomialPowerClosedFormAsPrinted, env]

end

end OSR.Rubi
