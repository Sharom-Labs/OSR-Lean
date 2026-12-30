module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_07.StatedRules001To014AndVersion4_16Rules003To011
public import OSR.Rubi.Stated.Common
import OSR.FractionalPower.PrincipalValues.DoubledExponents
import OSR.Toolkit.LinearCombination
import OSR.Toolkit.RootQuadraticReadings
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

/-! # Complex counterexamples to raising an order through three square roots -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private def sample {𝕜 : Type} [RCLike 𝕜] (test : ℕ) (s : String) : 𝕜 :=
  if s = "m" then -2 else if s = "A" then 0 else
    if s = "c" ∧ test ≠ 0 ∨ s = "e" ∧ test ≠ 1 ∨ s = "g" ∧ test ≠ 2 then 2 else 1

private theorem neighborhood : ∀ᶠ x : ℂ in 𝓝 0, (1 + x ∈ Complex.slitPlane) ∧ (2 + x ∈ Complex.slitPlane) :=
  ((continuousAt_const.add continuousAt_id).eventually_mem (Complex.isOpen_slitPlane.mem_nhds (by simp : 1 + (0 : ℂ) ∈ Complex.slitPlane))).and
    ((continuousAt_const.add continuousAt_id).eventually_mem (Complex.isOpen_slitPlane.mem_nhds (by simp : 2 + (0 : ℂ) ∈ Complex.slitPlane)))

private theorem neighborhood_real : ∀ᶠ x : ℝ in 𝓝 0, 0 < 1 + x ∧ 0 < 2 + x := by
  have h : ∀ᶠ x : ℝ in 𝓝 0, x ∈ Set.Ioo (-1) 1 := isOpen_Ioo.mem_nhds (by norm_num)
  filter_upwards [h] with x hx
  exact ⟨by linarith [hx.1], by linarith [hx.1]⟩

/-- The literal release recurrence and its pattern and order selectors. -/
def rubi01_01_01_07Rule008LinearPowerTimesLinearOverThreeSqrtsOfLinearReductionAsPrinted : CalculusRule where
  id := rubi01_01_01_07Rule008LinearPowerTimesLinearOverThreeSqrtsOfLinearReduction.id ++ "AsPrinted"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.7 P(x) (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m:8"
  shape := rubi01_01_01_07Rule008LinearPowerTimesLinearOverThreeSqrtsOfLinearReduction.shape
  x := rubi01_01_01_07Rule008LinearPowerTimesLinearOverThreeSqrtsOfLinearReduction.x
  body := rubi01_01_01_07Rule008LinearPowerTimesLinearOverThreeSqrtsOfLinearReduction.body
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.var "B"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1)))) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.app2 .add (.app2 .mul (.var "b") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "h")))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.app2 .add (.app2 .mul (.var "b") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "h")))) (.int (-1)))) (.var "I1"))))
  integrals := rubi01_01_01_07Rule008LinearPowerTimesLinearOverThreeSqrtsOfLinearReduction.integrals
  independent := rubi01_01_01_07Rule008LinearPowerTimesLinearOverThreeSqrtsOfLinearReduction.independent
  conditions := [.int (.app2 .mul (.int 2) (.var "m")),
    .gt (.int (-1)) (.var "m"),
    .ne (.var "b") (.int 0),
    .ne (.var "B") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "h") (.int 0)]
  priority := rubi01_01_01_07Rule008LinearPowerTimesLinearOverThreeSqrtsOfLinearReduction.priority
  description := "Rubi 4.17.3.0 1.1.1.7 #8"
  provenance := OSR.Rubi.Stated.Common.releaseProvenance "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.7 P(x) (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m#8"

/-- The literal release recurrence and its pattern and order selectors. -/
def rubi01_01_01_07Rule013LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReductionAsPrinted : CalculusRule where
  id := rubi01_01_01_07Rule013LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReduction.id ++ "AsPrinted"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.7 P(x) (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m:13"
  shape := rubi01_01_01_07Rule013LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReduction.shape
  x := rubi01_01_01_07Rule013LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReduction.x
  body := rubi01_01_01_07Rule013LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReduction.body
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.var "B"))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1)))) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.app2 .add (.app2 .mul (.var "b") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "h")))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.app2 .add (.app2 .mul (.var "b") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "h")))) (.int (-1)))) (.var "I1"))))
  integrals := rubi01_01_01_07Rule013LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReduction.integrals
  independent := rubi01_01_01_07Rule013LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReduction.independent
  conditions := [.int (.app2 .mul (.int 2) (.var "m")),
    .gt (.int (-1)) (.var "m"),
    .ne (.var "b") (.int 0),
    .ne (.var "B") (.int 0),
    .ne (.var "C") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "h") (.int 0)]
  priority := rubi01_01_01_07Rule013LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReduction.priority
  description := "Rubi 4.17.3.0 1.1.1.7 #13"
  provenance := OSR.Rubi.Stated.Common.releaseProvenance "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.7 P(x) (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m#13"

/-- The literal release recurrence and its pattern and order selectors. -/
def rubi01_01_01_07Rule014LinearPowerTimesQuadraticBinomialOverThreeSqrtsOfLinearReductionAsPrinted : CalculusRule where
  id := rubi01_01_01_07Rule014LinearPowerTimesQuadraticBinomialOverThreeSqrtsOfLinearReduction.id ++ "AsPrinted"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.7 P(x) (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m:14"
  shape := rubi01_01_01_07Rule014LinearPowerTimesQuadraticBinomialOverThreeSqrtsOfLinearReduction.shape
  x := rubi01_01_01_07Rule014LinearPowerTimesQuadraticBinomialOverThreeSqrtsOfLinearReduction.x
  body := rubi01_01_01_07Rule014LinearPowerTimesQuadraticBinomialOverThreeSqrtsOfLinearReduction.body
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1)))) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.app2 .add (.app2 .mul (.var "b") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "h")))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.app2 .add (.app2 .mul (.var "b") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "h")))) (.int (-1)))) (.var "I1"))))
  integrals := rubi01_01_01_07Rule014LinearPowerTimesQuadraticBinomialOverThreeSqrtsOfLinearReduction.integrals
  independent := rubi01_01_01_07Rule014LinearPowerTimesQuadraticBinomialOverThreeSqrtsOfLinearReduction.independent
  conditions := [.int (.app2 .mul (.int 2) (.var "m")),
    .gt (.int (-1)) (.var "m"),
    .ne (.var "b") (.int 0),
    .ne (.var "C") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "h") (.int 0)]
  priority := rubi01_01_01_07Rule014LinearPowerTimesQuadraticBinomialOverThreeSqrtsOfLinearReduction.priority
  description := "Rubi 4.17.3.0 1.1.1.7 #14"
  provenance := OSR.Rubi.Stated.Common.releaseProvenance "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.7 P(x) (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m#14"

/-- Any one of the three fixed determinants can vanish while all four bases are regular. -/
private theorem rubi01_01_01_07Rule008LinearPowerTimesLinearOverThreeSqrtsOfLinearReductionAsPrinted_fails_at (test : Fin 3) :
    ¬ rubi01_01_01_07Rule008LinearPowerTimesLinearOverThreeSqrtsOfLinearReductionAsPrinted.HoldsForAllExponents .complex := by
  intro h
  let r := rubi01_01_01_07Rule008LinearPowerTimesLinearOverThreeSqrtsOfLinearReductionAsPrinted
  let I := FieldInterpretation.complex
  let P := PowerExtension.complex
  have hz : ¬ r.HoldsOnDomain I P (HasValueOffCuts I P .complex r.varyingVariables) (ConditionHoldsWithPrincipalValues I P .complex) r.body := by
    refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ (sample test) 0 ?_ ?_ ?_
    · intro u hu
      simp [r, rubi01_01_01_07Rule008LinearPowerTimesLinearOverThreeSqrtsOfLinearReductionAsPrinted, rubi01_01_01_07Rule008LinearPowerTimesLinearOverThreeSqrtsOfLinearReduction] at hu
      subst u
      rfl
    · fin_cases test <;> norm_num [I, P, r, rubi01_01_01_07Rule008LinearPowerTimesLinearOverThreeSqrtsOfLinearReductionAsPrinted, ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers,
        FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, sample, intValue?_eq_some_iff]
    · filter_upwards [neighborhood] with x hx
      have h1 := sqrt_ne_zero (Complex.slitPlane_ne_zero hx.1)
      have h2 := sqrt_ne_zero (Complex.slitPlane_ne_zero hx.2)
      fin_cases test <;> norm_num [I, P, r, rubi01_01_01_07Rule008LinearPowerTimesLinearOverThreeSqrtsOfLinearReductionAsPrinted, rubi01_01_01_07Rule008LinearPowerTimesLinearOverThreeSqrtsOfLinearReduction, Function.update, HasValueOffCuts, evalWithPowers,
        FieldInterpretation.complex, sample, CalculusRule.varyingVariables, Expr.variesWith, Expr.varList, Expr.closed, CalculusRule.residualIntegralHoles, String.reduceEq, List.any_cons, List.any_nil,
        PowerExtension.complex, hx.1, hx.2, h1, h2, Complex.slitPlane_ne_zero,
        intValue?_eq_some_iff, exists_int_eq_neg_one_iff]
    · intro Φ hG
      fin_cases test <;> norm_num [r, rubi01_01_01_07Rule008LinearPowerTimesLinearOverThreeSqrtsOfLinearReductionAsPrinted, rubi01_01_01_07Rule008LinearPowerTimesLinearOverThreeSqrtsOfLinearReduction, I, P, HasValueOffCuts, evalWithPowers, assignmentWithIntegralValues,
        Function.update, sample, CalculusRule.varyingVariables, Expr.variesWith, Expr.varList, Expr.closed, CalculusRule.residualIntegralHoles, String.reduceEq, List.any_cons, List.any_nil,
        FieldInterpretation.complex, PrincipalDomain.complex, intValue?_eq_some_iff, exists_int_eq_neg_one_iff] at hG
  exact hz h

/-- At `x = 0`, all four bases are regular, but the written prefactor divides by a zero affine determinant. -/
theorem rubi01_01_01_07Rule008LinearPowerTimesLinearOverThreeSqrtsOfLinearReductionAsPrinted_not_holds_complex :
    ¬ rubi01_01_01_07Rule008LinearPowerTimesLinearOverThreeSqrtsOfLinearReductionAsPrinted.HoldsForAllExponents .complex :=
  rubi01_01_01_07Rule008LinearPowerTimesLinearOverThreeSqrtsOfLinearReductionAsPrinted_fails_at 0

/-- Any one of the three fixed determinants can vanish while all four bases are regular. -/
private theorem rubi01_01_01_07Rule013LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReductionAsPrinted_fails_at (test : Fin 3) :
    ¬ rubi01_01_01_07Rule013LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReductionAsPrinted.HoldsForAllExponents .complex := by
  intro h
  let r := rubi01_01_01_07Rule013LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReductionAsPrinted
  let I := FieldInterpretation.complex
  let P := PowerExtension.complex
  have hz : ¬ r.HoldsOnDomain I P (HasValueOffCuts I P .complex r.varyingVariables) (ConditionHoldsWithPrincipalValues I P .complex) r.body := by
    refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ (sample test) 0 ?_ ?_ ?_
    · intro u hu
      simp [r, rubi01_01_01_07Rule013LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReductionAsPrinted, rubi01_01_01_07Rule013LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReduction] at hu
      subst u
      rfl
    · fin_cases test <;> norm_num [I, P, r, rubi01_01_01_07Rule013LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReductionAsPrinted, ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers,
        FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, sample, intValue?_eq_some_iff]
    · filter_upwards [neighborhood] with x hx
      have h1 := sqrt_ne_zero (Complex.slitPlane_ne_zero hx.1)
      have h2 := sqrt_ne_zero (Complex.slitPlane_ne_zero hx.2)
      fin_cases test <;> norm_num [I, P, r, rubi01_01_01_07Rule013LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReductionAsPrinted, rubi01_01_01_07Rule013LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReduction, Function.update, HasValueOffCuts, evalWithPowers,
        FieldInterpretation.complex, sample, CalculusRule.varyingVariables, Expr.variesWith, Expr.varList, Expr.closed, CalculusRule.residualIntegralHoles, String.reduceEq, List.any_cons, List.any_nil,
        PowerExtension.complex, hx.1, hx.2, h1, h2, Complex.slitPlane_ne_zero,
        intValue?_eq_some_iff, exists_int_eq_neg_one_iff]
    · intro Φ hG
      fin_cases test <;> norm_num [r, rubi01_01_01_07Rule013LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReductionAsPrinted, rubi01_01_01_07Rule013LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReduction, I, P, HasValueOffCuts, evalWithPowers, assignmentWithIntegralValues,
        Function.update, sample, CalculusRule.varyingVariables, Expr.variesWith, Expr.varList, Expr.closed, CalculusRule.residualIntegralHoles, String.reduceEq, List.any_cons, List.any_nil,
        FieldInterpretation.complex, PrincipalDomain.complex, intValue?_eq_some_iff, exists_int_eq_neg_one_iff] at hG
  exact hz h

/-- At `x = 0`, all four bases are regular, but the written prefactor divides by a zero affine determinant. -/
theorem rubi01_01_01_07Rule013LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReductionAsPrinted_not_holds_complex :
    ¬ rubi01_01_01_07Rule013LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReductionAsPrinted.HoldsForAllExponents .complex :=
  rubi01_01_01_07Rule013LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReductionAsPrinted_fails_at 0

/-- Any one of the three fixed determinants can vanish while all four bases are regular. -/
private theorem rubi01_01_01_07Rule014LinearPowerTimesQuadraticBinomialOverThreeSqrtsOfLinearReductionAsPrinted_fails_at (test : Fin 3) :
    ¬ rubi01_01_01_07Rule014LinearPowerTimesQuadraticBinomialOverThreeSqrtsOfLinearReductionAsPrinted.HoldsForAllExponents .complex := by
  intro h
  let r := rubi01_01_01_07Rule014LinearPowerTimesQuadraticBinomialOverThreeSqrtsOfLinearReductionAsPrinted
  let I := FieldInterpretation.complex
  let P := PowerExtension.complex
  have hz : ¬ r.HoldsOnDomain I P (HasValueOffCuts I P .complex r.varyingVariables) (ConditionHoldsWithPrincipalValues I P .complex) r.body := by
    refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ (sample test) 0 ?_ ?_ ?_
    · intro u hu
      simp [r, rubi01_01_01_07Rule014LinearPowerTimesQuadraticBinomialOverThreeSqrtsOfLinearReductionAsPrinted, rubi01_01_01_07Rule014LinearPowerTimesQuadraticBinomialOverThreeSqrtsOfLinearReduction] at hu
      subst u
      rfl
    · fin_cases test <;> norm_num [I, P, r, rubi01_01_01_07Rule014LinearPowerTimesQuadraticBinomialOverThreeSqrtsOfLinearReductionAsPrinted, ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers,
        FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, sample, intValue?_eq_some_iff]
    · filter_upwards [neighborhood] with x hx
      have h1 := sqrt_ne_zero (Complex.slitPlane_ne_zero hx.1)
      have h2 := sqrt_ne_zero (Complex.slitPlane_ne_zero hx.2)
      fin_cases test <;> norm_num [I, P, r, rubi01_01_01_07Rule014LinearPowerTimesQuadraticBinomialOverThreeSqrtsOfLinearReductionAsPrinted, rubi01_01_01_07Rule014LinearPowerTimesQuadraticBinomialOverThreeSqrtsOfLinearReduction, Function.update, HasValueOffCuts, evalWithPowers,
        FieldInterpretation.complex, sample, CalculusRule.varyingVariables, Expr.variesWith, Expr.varList, Expr.closed, CalculusRule.residualIntegralHoles, String.reduceEq, List.any_cons, List.any_nil,
        PowerExtension.complex, hx.1, hx.2, h1, h2, Complex.slitPlane_ne_zero,
        intValue?_eq_some_iff, exists_int_eq_neg_one_iff]
    · intro Φ hG
      fin_cases test <;> norm_num [r, rubi01_01_01_07Rule014LinearPowerTimesQuadraticBinomialOverThreeSqrtsOfLinearReductionAsPrinted, rubi01_01_01_07Rule014LinearPowerTimesQuadraticBinomialOverThreeSqrtsOfLinearReduction, I, P, HasValueOffCuts, evalWithPowers, assignmentWithIntegralValues,
        Function.update, sample, CalculusRule.varyingVariables, Expr.variesWith, Expr.varList, Expr.closed, CalculusRule.residualIntegralHoles, String.reduceEq, List.any_cons, List.any_nil,
        FieldInterpretation.complex, PrincipalDomain.complex, intValue?_eq_some_iff, exists_int_eq_neg_one_iff] at hG
  exact hz h

/-- At `x = 0`, all four bases are regular, but the written prefactor divides by a zero affine determinant. -/
theorem rubi01_01_01_07Rule014LinearPowerTimesQuadraticBinomialOverThreeSqrtsOfLinearReductionAsPrinted_not_holds_complex :
    ¬ rubi01_01_01_07Rule014LinearPowerTimesQuadraticBinomialOverThreeSqrtsOfLinearReductionAsPrinted.HoldsForAllExponents .complex :=
  rubi01_01_01_07Rule014LinearPowerTimesQuadraticBinomialOverThreeSqrtsOfLinearReductionAsPrinted_fails_at 0

/-- Any one of the three fixed determinants can vanish while all four bases are regular. -/
private theorem rubi01_01_01_07Rule008LinearPowerTimesLinearOverThreeSqrtsOfLinearReductionAsPrinted_fails_real_at (test : Fin 3) :
    ¬ rubi01_01_01_07Rule008LinearPowerTimesLinearOverThreeSqrtsOfLinearReductionAsPrinted.HoldsForAllExponents .real := by
  intro h
  let r := rubi01_01_01_07Rule008LinearPowerTimesLinearOverThreeSqrtsOfLinearReductionAsPrinted
  let I := FieldInterpretation.real
  let P := PowerExtension.real
  have hz : ¬ r.HoldsOnDomain I P (DefinedWithPowers I P) (ConditionHoldsWithPowers I P) r.body := by
    refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ (sample test) 0 ?_ ?_ ?_
    · intro u hu
      simp [r, rubi01_01_01_07Rule008LinearPowerTimesLinearOverThreeSqrtsOfLinearReductionAsPrinted, rubi01_01_01_07Rule008LinearPowerTimesLinearOverThreeSqrtsOfLinearReduction] at hu
      subst u
      rfl
    · fin_cases test <;> norm_num [I, P, r, rubi01_01_01_07Rule008LinearPowerTimesLinearOverThreeSqrtsOfLinearReductionAsPrinted, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
        FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, sample, intValue?_eq_some_iff]
    · filter_upwards [neighborhood_real] with x hx
      have h1 := Real.sqrt_ne_zero'.2 hx.1
      have h2 := Real.sqrt_ne_zero'.2 hx.2
      fin_cases test <;> norm_num [I, P, r, rubi01_01_01_07Rule008LinearPowerTimesLinearOverThreeSqrtsOfLinearReductionAsPrinted, rubi01_01_01_07Rule008LinearPowerTimesLinearOverThreeSqrtsOfLinearReduction, Function.update, DefinedWithPowers, evalWithPowers,
        FieldInterpretation.real, sample, CalculusRule.varyingVariables, Expr.variesWith, Expr.varList, Expr.closed, CalculusRule.residualIntegralHoles, String.reduceEq, List.any_cons, List.any_nil,
        PowerExtension.real, hx.1, hx.2, hx.1.ne', hx.2.ne', hx.1.le, hx.2.le, h1, h2,
        intValue?_eq_some_iff, exists_int_eq_neg_one_iff]
    · intro Φ hG
      have hd := (InterpretationLaws.real.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hG
      fin_cases test <;> norm_num [r, rubi01_01_01_07Rule008LinearPowerTimesLinearOverThreeSqrtsOfLinearReductionAsPrinted, rubi01_01_01_07Rule008LinearPowerTimesLinearOverThreeSqrtsOfLinearReduction, TermIsDefined, exprValue, assignmentWithIntegralValues,
        Function.update, sample] at hd
  exact hz h

/-- At `x = 0`, all four bases are regular, but the written prefactor divides by a zero affine determinant. -/
theorem rubi01_01_01_07Rule008LinearPowerTimesLinearOverThreeSqrtsOfLinearReductionAsPrinted_not_holds_real :
    ¬ rubi01_01_01_07Rule008LinearPowerTimesLinearOverThreeSqrtsOfLinearReductionAsPrinted.HoldsForAllExponents .real :=
  rubi01_01_01_07Rule008LinearPowerTimesLinearOverThreeSqrtsOfLinearReductionAsPrinted_fails_real_at 0

/-- Any one of the three fixed determinants can vanish while all four bases are regular. -/
private theorem rubi01_01_01_07Rule013LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReductionAsPrinted_fails_real_at (test : Fin 3) :
    ¬ rubi01_01_01_07Rule013LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReductionAsPrinted.HoldsForAllExponents .real := by
  intro h
  let r := rubi01_01_01_07Rule013LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReductionAsPrinted
  let I := FieldInterpretation.real
  let P := PowerExtension.real
  have hz : ¬ r.HoldsOnDomain I P (DefinedWithPowers I P) (ConditionHoldsWithPowers I P) r.body := by
    refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ (sample test) 0 ?_ ?_ ?_
    · intro u hu
      simp [r, rubi01_01_01_07Rule013LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReductionAsPrinted, rubi01_01_01_07Rule013LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReduction] at hu
      subst u
      rfl
    · fin_cases test <;> norm_num [I, P, r, rubi01_01_01_07Rule013LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReductionAsPrinted, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
        FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, sample, intValue?_eq_some_iff]
    · filter_upwards [neighborhood_real] with x hx
      have h1 := Real.sqrt_ne_zero'.2 hx.1
      have h2 := Real.sqrt_ne_zero'.2 hx.2
      fin_cases test <;> norm_num [I, P, r, rubi01_01_01_07Rule013LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReductionAsPrinted, rubi01_01_01_07Rule013LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReduction, Function.update, DefinedWithPowers, evalWithPowers,
        FieldInterpretation.real, sample, CalculusRule.varyingVariables, Expr.variesWith, Expr.varList, Expr.closed, CalculusRule.residualIntegralHoles, String.reduceEq, List.any_cons, List.any_nil,
        PowerExtension.real, hx.1, hx.2, hx.1.ne', hx.2.ne', hx.1.le, hx.2.le, h1, h2,
        intValue?_eq_some_iff, exists_int_eq_neg_one_iff]
    · intro Φ hG
      have hd := (InterpretationLaws.real.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hG
      fin_cases test <;> norm_num [r, rubi01_01_01_07Rule013LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReductionAsPrinted, rubi01_01_01_07Rule013LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReduction, TermIsDefined, exprValue, assignmentWithIntegralValues,
        Function.update, sample] at hd
  exact hz h

/-- At `x = 0`, all four bases are regular, but the written prefactor divides by a zero affine determinant. -/
theorem rubi01_01_01_07Rule013LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReductionAsPrinted_not_holds_real :
    ¬ rubi01_01_01_07Rule013LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReductionAsPrinted.HoldsForAllExponents .real :=
  rubi01_01_01_07Rule013LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReductionAsPrinted_fails_real_at 0

/-- Any one of the three fixed determinants can vanish while all four bases are regular. -/
private theorem rubi01_01_01_07Rule014LinearPowerTimesQuadraticBinomialOverThreeSqrtsOfLinearReductionAsPrinted_fails_real_at (test : Fin 3) :
    ¬ rubi01_01_01_07Rule014LinearPowerTimesQuadraticBinomialOverThreeSqrtsOfLinearReductionAsPrinted.HoldsForAllExponents .real := by
  intro h
  let r := rubi01_01_01_07Rule014LinearPowerTimesQuadraticBinomialOverThreeSqrtsOfLinearReductionAsPrinted
  let I := FieldInterpretation.real
  let P := PowerExtension.real
  have hz : ¬ r.HoldsOnDomain I P (DefinedWithPowers I P) (ConditionHoldsWithPowers I P) r.body := by
    refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ (sample test) 0 ?_ ?_ ?_
    · intro u hu
      simp [r, rubi01_01_01_07Rule014LinearPowerTimesQuadraticBinomialOverThreeSqrtsOfLinearReductionAsPrinted, rubi01_01_01_07Rule014LinearPowerTimesQuadraticBinomialOverThreeSqrtsOfLinearReduction] at hu
      subst u
      rfl
    · fin_cases test <;> norm_num [I, P, r, rubi01_01_01_07Rule014LinearPowerTimesQuadraticBinomialOverThreeSqrtsOfLinearReductionAsPrinted, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
        FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, sample, intValue?_eq_some_iff]
    · filter_upwards [neighborhood_real] with x hx
      have h1 := Real.sqrt_ne_zero'.2 hx.1
      have h2 := Real.sqrt_ne_zero'.2 hx.2
      fin_cases test <;> norm_num [I, P, r, rubi01_01_01_07Rule014LinearPowerTimesQuadraticBinomialOverThreeSqrtsOfLinearReductionAsPrinted, rubi01_01_01_07Rule014LinearPowerTimesQuadraticBinomialOverThreeSqrtsOfLinearReduction, Function.update, DefinedWithPowers, evalWithPowers,
        FieldInterpretation.real, sample, CalculusRule.varyingVariables, Expr.variesWith, Expr.varList, Expr.closed, CalculusRule.residualIntegralHoles, String.reduceEq, List.any_cons, List.any_nil,
        PowerExtension.real, hx.1, hx.2, hx.1.ne', hx.2.ne', hx.1.le, hx.2.le, h1, h2,
        intValue?_eq_some_iff, exists_int_eq_neg_one_iff]
    · intro Φ hG
      have hd := (InterpretationLaws.real.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hG
      fin_cases test <;> norm_num [r, rubi01_01_01_07Rule014LinearPowerTimesQuadraticBinomialOverThreeSqrtsOfLinearReductionAsPrinted, rubi01_01_01_07Rule014LinearPowerTimesQuadraticBinomialOverThreeSqrtsOfLinearReduction, TermIsDefined, exprValue, assignmentWithIntegralValues,
        Function.update, sample] at hd
  exact hz h

/-- At `x = 0`, all four bases are regular, but the written prefactor divides by a zero affine determinant. -/
theorem rubi01_01_01_07Rule014LinearPowerTimesQuadraticBinomialOverThreeSqrtsOfLinearReductionAsPrinted_not_holds_real :
    ¬ rubi01_01_01_07Rule014LinearPowerTimesQuadraticBinomialOverThreeSqrtsOfLinearReductionAsPrinted.HoldsForAllExponents .real :=
  rubi01_01_01_07Rule014LinearPowerTimesQuadraticBinomialOverThreeSqrtsOfLinearReductionAsPrinted_fails_real_at 0

end OSR.Rubi
